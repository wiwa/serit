package serit.kernel

import java.nio.charset.StandardCharsets.UTF_8

import scala.collection.immutable.ArraySeq

import Expr.*

/** Types, reductions and constructor forms of literals. [[Prelude]] checks the declarations
  * required by each rule. Native operations assume the standard definitions.
  */
private[kernel] object Literals:
  import Check.flatMapSome
  import Prelude.{Part, requireForLiteral}
  import Reduce.whnf

  private def lit(n: BigInt): Expr = Lit(Literal.Nat(n))

  def natType(using Checker): Check[Checked] =
    requireForLiteral(Part.Naturals).map(_ => Checked.declared(Prelude.nat))

  def stringType(text: String)(using Checker): Check[Checked] =
    // A host-constructed string can contain a lone surrogate. Encoding it would silently
    // replace it with a different character.
    if text.codePoints.anyMatch(c => c >= 0xd800 && c <= 0xdfff) then
      Left(
        KernelError
          .InvalidDeclaration(Prelude.string.name, "a string contains an unpaired surrogate")
      )
    else
      val part = stated.rules match
        case Rules.Lean438 => Part.Strings
        case Rules.Lean436 => Part.LegacyStrings
      requireForLiteral(part).map(_ => Checked.declared(Prelude.string))

  def byteArrayType(using Checker): Check[Checked] =
    if stated.rules == Rules.Lean436 then
      Left(
        KernelError
          .InvalidDeclaration(Prelude.byteArray.name, "byte array literals require Lean 4.38")
      )
    else requireForLiteral(Part.ByteArrays).map(_ => Checked.declared(Prelude.byteArray))

  /** Lean's default size limit for a numeral, in bytes. */
  private val maxBytes = 128L * 1024 * 1024

  /** Lean bounds exponents and left shifts of nonzero values by a 32-bit unsigned count. */
  private val maxCount = BigInt(0xffffffffL)

  /** Count bytes of the value. Lean counts machine words and con-leche uses 64-bit words. This
    * changes the estimate for powers and shifts near the limit (see `design.md`).
    * TODO(disagreement): compare the estimates when updating Lean's arithmetic rules.
    */
  private def bytes(n: BigInt): Long = (n.bitLength + 7) / 8

  def requireSize(n: BigInt): Check[Unit] =
    Check.require(bytes(n) <= maxBytes, KernelError.TooLarge("a number literal"))

  private def sized(n: BigInt): Check[Expr] = requireSize(n).map(_ => lit(n))

  /** Arithmetic also accepts the constructor `Nat.zero` as the literal 0. */
  def natValue(e: Expr)(using Checker): Check[Option[BigInt]] = e match
    case Lit(Literal.Nat(n)) => Right(Some(n))
    case Prelude.zero        => Prelude.require(Part.Naturals).map(_ => Some(BigInt(0)))
    case _                   => Right(None)

  /** A positive numeral and an explicit successor both expose a predecessor. */
  def pred(e: Checked)(using Checker): Check[Option[Checked]] = e match
    case Lit(Literal.Nat(n)) if n > 0  => Right(Some(Checked.number(n - 1)))
    case Checked.App(Prelude.succ, of) => Prelude.require(Part.Naturals).map(_ => Some(of))
    case _                             => Right(None)

  /** Arithmetic checks the operations' types and trusts their definitions. With a redefined
    * operation, computing on literals can disagree with unfolding, allowing a proof of `False`.
    * Lean's standard prelude satisfies the assumption.
    *
    * Lean and nanoda also trust these operations. Lean4Lean and con-leche check definitions,
    * including some that vary by release. TODO(disagreement): check operation bodies and decline
    * unfamiliar definitions.
    */
  private val arithmetic: Map[String, (BigInt, BigInt) => Check[BigInt]] = Map(
    "add" -> ((a, b) => Right(a + b)),
    "sub" -> ((a, b) => Right((a - b).max(0))),
    "mul" -> ((a, b) => Right(a * b)),
    "div" -> ((a, b) => Right(if b == 0 then BigInt(0) else a / b)),
    "mod" -> ((a, b) => Right(if b == 0 then a else a % b)),
    "gcd" -> ((a, b) => Right(a.gcd(b))),
    "land" -> ((a, b) => Right(a & b)),
    "lor" -> ((a, b) => Right(a | b)),
    "xor" -> ((a, b) => Right(a ^ b)),
    "shiftRight" -> ((a, b) => Right(if b >= a.bitLength then BigInt(0) else a >> b.toInt)),
    "shiftLeft" -> { (a, b) =>
      if a == 0 then Right(BigInt(0))
      else if b > maxCount || bytes(a) + (b / 8).toLong + 1 > maxBytes then
        Left(KernelError.TooLarge("Nat.shiftLeft"))
      else Right(a << b.toInt)
    },
    "pow" -> { (a, b) =>
      if b > maxCount then Left(KernelError.TooLarge("Nat.pow"))
      else if b == 0 then Right(BigInt(1))
      else if a <= 1 then Right(a)
      else if bytes(a) > maxBytes / b.toLong then Left(KernelError.TooLarge("Nat.pow"))
      // `b` is now at most `maxBytes`, which fits an `Int`.
      else Right(a.pow(b.toInt))
    }
  )

  private val comparisons: Map[String, (BigInt, BigInt) => Boolean] =
    Map("beq" -> (_ == _), "ble" -> (_ <= _))

  private final case class Operation(part: Part, compute: (BigInt, BigInt) => Check[Expr]):
    def apply(a: BigInt, b: BigInt)(using Checker): Check[Expr] =
      Prelude.require(part).flatMap(_ => compute(a, b))

  private val operations: Map[Name, Operation] =
    def named(operation: String, result: Const)(
        compute: (BigInt, BigInt) => Check[Expr]
    ): (Name, Operation) =
      val name = Name("Nat", operation)
      val part = Part.Operation(name, result)
      name -> Operation(part, compute)
    val onNumbers = arithmetic.map: (operation, compute) =>
      named(operation, Prelude.nat)((a, b) => compute(a, b).flatMap(sized))
    val onTruth = comparisons.map: (operation, compare) =>
      named(operation, Prelude.bool)((a, b) =>
        Right(if compare(a, b) then Prelude.boolTrue else Prelude.boolFalse)
      )
    onNumbers ++ onTruth

  private def bytesOf(e: Checked)(using Checker): Check[Option[ArraySeq[Byte]]] =
    whnf(e).map:
      case Lit(Literal.Bytes(bytes)) => Some(bytes)
      case _                         => None

  /** Byte arrays compute on their literal form. Materialize the list only for a projection. */
  def project(typeName: Name, index: Int, value: Literal)(using Checker): Check[Option[Checked]] =
    (value, index) match
      case (Literal.Str(text), 0) if typeName == Prelude.string.name =>
        val bytes = ArraySeq.unsafeWrapArray(text.getBytes(UTF_8))
        byteArrayType.map(_ => Some(Checked.byteArray(bytes)))
      case (Literal.Bytes(bytes), 0) if typeName == Prelude.byteArray.name =>
        requireForLiteral(Part.ByteArrays).map(_ => Some(byteArrayData(bytes)))
      case _ => Right(None)

  /** The data of a byte literal is `@Array.mk UInt8 [UInt8.ofNat b₀, …]`.
    * `Prelude.requireForLiteral(Part.ByteArrays)` checks the signatures used here.
    */
  private def byteArrayData(bytes: ArraySeq[Byte]): Checked =
    def atUInt8(name: Name) = Checked.declared(App(Const(name, List(Level.Zero)), Prelude.uint8))
    val ofNat = Checked.declared(Prelude.uint8OfNat)
    val prepend = atUInt8(Prelude.listCons)
    val items = bytes.foldRight(atUInt8(Prelude.listNil)): (b, rest) =>
      val byte = Checked.applied(ofNat, List(Checked.number(b & 0xff)))
      Checked.applied(prepend, List(byte, rest))
    Checked.applied(atUInt8(Prelude.arrayMk), List(items))

  /** Reduce a primitive operation when its operands evaluate to literals. */
  def reduce(e: Checked)(using Checker): Check[Option[Checked]] = e match
    case Checked.App(Prelude.size, arg) if stated.rules == Rules.Lean438 =>
      bytesOf(arg).flatMapSome: bytes =>
        Prelude.require(Part.Size).map(_ => Checked.number(bytes.length))
    case Checked.App(Checked.App(Prelude.getAsNat, arg), index) if stated.rules == Rules.Lean438 =>
      bytesOf(arg).flatMap:
        case None        => Right(None)
        case Some(bytes) =>
          whnf(index)
            .flatMap(natValue)
            .flatMapSome: i =>
              val value = if i < bytes.length then bytes(i.toInt) & 0xff else 0
              Prelude.require(Part.GetAsNat).map(_ => Checked.number(value))
    case Checked.App(Prelude.succ, arg) =>
      whnf(arg)
        .flatMap(natValue)
        .flatMapSome: n =>
          Prelude.require(Part.Naturals).flatMap(_ => sized(n + 1)).map(e.reducesTo)
    case Checked.App(Checked.App(Const(name, Nil), a), b) =>
      operations.get(name) match
        case Some(compute) =>
          whnf(a)
            .flatMap(natValue)
            .flatMap:
              case Some(x) =>
                whnf(b).flatMap(natValue).flatMapSome(y => compute(x, y).map(e.reducesTo))
              case None => Right(None)
        case None => Right(None)
    case _ => Right(None)

  /** The number `n` with its outermost constructor visible. */
  def natConstructor(n: BigInt)(using Checker): Check[Checked] =
    requireForLiteral(Part.Naturals).map: _ =>
      if n == 0 then Checked.declared(Prelude.zero)
      else Checked.applied(Checked.declared(Prelude.succ), List(Checked.number(n - 1)))

  /** Recognises the syntax of `Bool.true` without validating its declaration. */
  def isTrue(name: Name, levels: List[Level]): Boolean =
    name == Prelude.boolTrue.name && levels.isEmpty

  /** Lean 4.36 expands a string as `String.ofList` applied to a list of characters. */
  def stringConstructor(s: String)(using Checker): Check[Checked] =
    requireForLiteral(Part.LegacyStrings).map(_ => writeString(s))

  private def writeString(s: String): Checked =
    // Part.LegacyStrings checks the domains. In particular, Char.ofNat takes a Nat.
    val (ofNat, ofList) =
      (Checked.declared(Prelude.charOfNat), Checked.declared(Prelude.stringOfList))
    val (empty, prepend) = (Checked.declared(Prelude.nil), Checked.declared(Prelude.cons))
    val written = s.codePoints.toArray.foldRight(empty): (codePoint, rest) =>
      val character = Checked.applied(ofNat, List(Checked.number(codePoint)))
      Checked.applied(prepend, List(character, rest))
    Checked.applied(ofList, List(written))

  /** Recognises `String.ofList` by name. [[stringConstructor]] checks its signature. */
  def writesStrings(name: Name, levels: List[Level]): Boolean =
    name == Prelude.stringOfList.name && levels.isEmpty

  /** Lean 4.36 exposes a literal's constructor for a projection or recursor. */
  def legacyConstructor(e: Checked)(using Checker): Check[Checked] = e match
    case Lit(Literal.Nat(n)) => natConstructor(n)
    case Lit(Literal.Str(s)) => stringConstructor(s).flatMap(whnf)
    case _                   => Right(e)
end Literals
