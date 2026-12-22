package serit.kernel

import scala.collection.mutable

import Expr.*

/** Signatures and constructor orders required by the literal rules in [[Literals]]. The
  * implementation of an operation is trusted once its type has been checked.
  */
private[kernel] object Prelude:
  // The enum factory widens the result to Expr. These constants need the name field of Const.
  private def const(name: String*): Const = new Const(Name(name*), Nil)
  private def function(domains: Expr*)(result: Expr): Expr =
    domains.foldRight(result)(Pi(Name("x"), _, _))
  private def typeAt(level: Level): Expr = Sort(Level.Succ(level))

  val nat = const("Nat")
  val zero = const("Nat", "zero")
  val succ = const("Nat", "succ")
  val bool = const("Bool")
  val boolFalse = const("Bool", "false")
  val boolTrue = const("Bool", "true")
  val byteArray = const("ByteArray")
  private val byteArrayMk = const("ByteArray", "mk")
  val size = const("ByteArray", "size")
  val getAsNat = const("ByteArray", "getAsNat!")
  val uint8 = const("UInt8")
  val uint8OfNat = const("UInt8", "ofNat")
  private val array = Name("Array")
  val arrayMk = array.str("mk")
  val string = const("String")
  private val ofByteArray = const("String", "ofByteArray")
  private val validUTF8 = const("ByteArray", "IsValidUTF8")
  val (list, listNil, listCons) = (Name("List"), Name("List", "nil"), Name("List", "cons"))

  private def listOf(level: Level, element: Expr): Expr = App(Const(list, List(level)), element)

  // Lean 4.36 expands strings through lists of characters.
  val stringOfList = const("String", "ofList")
  private val char = const("Char")
  val charOfNat = const("Char", "ofNat")
  private val chars = listOf(Level.Zero, char)
  val nil = App(Const(listNil, List(Level.Zero)), char)
  val cons = App(Const(listCons, List(Level.Zero)), char)

  enum Part derives CanEqual:
    case Naturals, Booleans, ByteArrays, Strings, LegacyStrings
    case Size, GetAsNat

    /** The operation's type is checked. Its computation is trusted. */
    case Operation(name: Name, result: Const)

  private final case class Ask(name: Name, asInLean: Constant => Boolean)

  /** Prelude checks stay valid as the environment grows because names cannot be redeclared. */
  final class Known:
    private[Prelude] val parts = mutable.HashSet.empty[Part]

  /** Decline a shortcut if a required declaration is missing or has the wrong shape. Lean reduces
    * by name. con-leche supplies `Nat` itself and declines unfamiliar string signatures.
    * TODO(disagreement): use the general rules where the prelude rule is only a shortcut.
    */
  def require(part: Part)(using Checker): Check[Unit] =
    val known = memo.prelude.parts
    if known(part) then Check.ok
    else
      asks(part).find(ask => !stated.get(ask.name).exists(ask.asInLean)) match
        case Some(ask) => Left(KernelError.ForeignPrelude(ask.name))
        case None      =>
          known += part
          Check.ok

  /** Reject a literal with a missing dependency because its expansion would be ill typed. Lean
    * assigns it a type anyway. con-leche supplies `Nat` and declines strings with missing
    * dependencies. TODO(disagreement): revisit if Lean changes what literals denote.
    */
  def requireForLiteral(part: Part)(using Checker): Check[Unit] =
    if memo.prelude.parts(part) then Check.ok
    else
      asks(part).find(ask => stated.get(ask.name).isEmpty) match
        case Some(ask) => Left(KernelError.UnknownConstant(ask.name))
        case None      => require(part)

  private def listDeclarations: List[Ask] = List(
    typedAt(list)(u => function(typeAt(u))(typeAt(u))),
    // List.nil {α : Type u} : List α
    typedAt(listNil)(u => Pi(Name("α"), typeAt(u), listOf(u, BVar(0)))),
    // List.cons {α : Type u} : α → List α → List α
    typedAt(listCons): u =>
      Pi(Name("α"), typeAt(u), function(BVar(0), listOf(u, BVar(1)))(listOf(u, BVar(2))))
  )

  private def asks(part: Part): List[Ask] = part match
    case Part.Naturals   => dataType(nat, zero -> nat, succ -> function(nat)(nat))
    case Part.Booleans   => dataType(bool, boolFalse -> bool, boolTrue -> bool)
    case Part.ByteArrays =>
      def arrayOf(u: Level, a: Expr) = App(Const(array, List(u)), a)
      val bytes = arrayOf(Level.Zero, uint8)
      asks(Part.Naturals) ++ listDeclarations ++ List(
        typed(uint8, typeAt(Level.Zero)),
        typed(uint8OfNat, function(nat)(uint8)),
        typedAt(array)(u => function(typeAt(u))(typeAt(u))),
        // Array.mk {α : Type u} : List α → Array α
        typedAt(arrayMk): u =>
          Pi(Name("α"), typeAt(u), function(listOf(u, BVar(0)))(arrayOf(u, BVar(1))))
      ) ++ dataType(byteArray, byteArrayMk -> function(bytes)(byteArray))
    case Part.Strings =>
      // String.ofByteArray (bytes : ByteArray) : ByteArray.IsValidUTF8 bytes → String
      val ctor = Pi(Name("bytes"), byteArray, function(App(validUTF8, BVar(0)))(string))
      asks(Part.ByteArrays) ++ dataType(string, ofByteArray -> ctor) :+
        typed(validUTF8, function(byteArray)(Prop))
    case Part.Size                    => List(typed(size, function(byteArray)(nat)))
    case Part.GetAsNat                => List(typed(getAsNat, function(byteArray, nat)(nat)))
    case Part.Operation(name, result) =>
      val ofResult = if result == nat then Nil else asks(Part.Booleans)
      asks(Part.Naturals) ++ ofResult :+ typed(new Const(name, Nil), function(nat, nat)(result))

    case Part.LegacyStrings =>
      asks(Part.Naturals) ++ listDeclarations ++ List(
        typed(string, typeAt(Level.Zero)),
        typed(char, typeAt(Level.Zero)),
        typed(charOfNat, function(nat)(char)),
        typed(stringOfList, function(chars)(string))
      )

  /** Match the signature structurally, with no universe parameters. */
  private def typed(constant: Const, tpe: Expr): Ask =
    Ask(constant.name, _.sig == Signature(constant.name, Nil, tpe))

  /** Allow any name for the single universe parameter in `tpe`. */
  private def typedAt(name: Name)(tpe: Level => Expr): Ask =
    Ask(
      name,
      _.sig match
        case Signature(_, List(u), declared) => declared == tpe(Level.Param(u))
        case _                               => false
    )

  /** Check the inductive declaration and constructor order. A definition with the signature of
    * `Nat.succ` could return zero on every input, contradicting literal reduction.
    */
  private def dataType(tpe: Const, ctors: (Const, Expr)*): List[Ask] =
    val ofType = Ask(
      tpe.name,
      {
        case declared: Constant.Inductive =>
          declared.sig == Signature(tpe.name, Nil, typeAt(Level.Zero))
          && declared.numParams == 0 && declared.numIndices == 0 && declared.numNested == 0
          && declared.all == List(tpe.name)
          && declared.ctors == ctors.toList.map((ctor, _) => ctor.name)
        case _ => false
      }
    )
    val ofCtors = ctors.toList.zipWithIndex.map:
      case ((ctor, ctorType), index) =>
        Ask(
          ctor.name,
          {
            case declared: Constant.Constructor =>
              declared.sig == Signature(ctor.name, Nil, ctorType)
              && declared.induct == tpe.name && declared.index == index
            case _ => false
          }
        )
    ofType :: ofCtors
  end dataType
end Prelude
