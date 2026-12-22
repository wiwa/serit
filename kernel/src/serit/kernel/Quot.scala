package serit.kernel

import Expr.*
import Reduce.whnf

/** `Quot r` identifies elements of `α` related by `r`. The kernel supplies four constants and two
  * reduction rules.
  */
private[kernel] object Quot:
  val name: Name = Name("Quot")
  private val mk = name.str("mk")
  private val lift = name.str("lift")
  private val ind = name.str("ind")
  private val eqName = Name("Eq")

  val names: Set[Name] = Set(name, mk, lift, ind)

  private def arrow(domain: Expr, result: Expr): Expr = Pi(Name("a"), domain, result)

  /** The first quotient record introduces all four constants, even if it is `Quot.mk`. */
  def declare(stated: Stated): Check[Stated] =
    for
      generated <- Checker.run(stated, Nil)(constants)
      after <- stated.declare(generated)
      _ <- Check.each(generated): constant =>
        Checker.run(after, constant.sig.levelParams):
          Decls.requireSignature(constant.sig).map(_ => ())
    yield after

  /** The signature of `Quot.lift` depends on the declaration of `Eq`. */
  def constants(using Checker): Check[List[Constant]] =
    requireEq().map(_ => generated)

  private def generated(using Checker): List[Constant] =
    val (uName, vName) = (Name("u"), Name("v"))
    val (u, v) = (Level.Param(uName), Level.Param(vName))
    def quotient(name: Name, levelParams: List[Name], kind: QuotKind)(binders: FVar*)(
        result: Expr
    ) = Constant.Quot(Signature(name, levelParams, Expr.pis(binders.toVector, result)), kind)

    val alpha = placeholder(Name("α"), Sort(u))
    val r = placeholder(Name("r"), arrow(alpha, arrow(alpha, Prop)))
    val quot = Const(name, List(u)).applyTo(List(alpha, r))
    val (a, b) = (placeholder(Name("a"), alpha), placeholder(Name("b"), alpha))
    def mkOf(a: Expr) = Const(mk, List(u)).applyTo(List(alpha, r, a))

    val target = placeholder(Name("β"), Sort(v))
    val f = placeholder(Name("f"), arrow(alpha, target))
    val related = r.applyTo(List(a, b))
    val sameImage = Const(eqName, List(v)).applyTo(List(target, App(f, a), App(f, b)))
    val respects = Expr.pis(Vector(a, b), arrow(related, sameImage))

    val property = placeholder(Name("β"), arrow(quot, Prop))
    val onMk = placeholder(Name("mk"), Expr.pis(Vector(a), App(property, mkOf(a))))
    val q = placeholder(Name("q"), quot)

    List(
      // Quot.{u} : {α : Sort u} → (r : α → α → Prop) → Sort (max 1 u)
      // Lean 4.36 uses Sort u instead.
      quotient(name, List(uName), QuotKind.Type)(alpha, r)(Sort(stated.rules.quotientLevel(u))),
      // Quot.mk.{u} : {α : Sort u} → (r : α → α → Prop) → (a : α) → Quot r
      quotient(mk, List(uName), QuotKind.Ctor)(alpha, r, a)(quot),
      // Quot.lift.{u, v} : {α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β) →
      //   (∀ a b : α, r a b → f a = f b) → Quot r → β
      quotient(lift, List(uName, vName), QuotKind.Lift)(alpha, r, target, f)(
        arrow(respects, arrow(quot, target))
      ),
      // Quot.ind.{u} : {α : Sort u} → {r : α → α → Prop} → {β : Quot r → Prop} →
      //   (mk : ∀ a : α, β (Quot.mk r a)) → (q : Quot r) → β q
      quotient(ind, List(uName), QuotKind.Ind)(alpha, r, property, onMk, q)(App(property, q))
    )
  end generated

  /** `Eq` must be `Eq.{u} : {α : Sort u} → α → α → Prop` with the single constructor
    * `Eq.refl.{u} : {α : Sort u} → (a : α) → Eq a a`.
    */
  private def requireEq()(using Checker): Check[Unit] =
    def invalid(reason: String) = Left(KernelError.InvalidDeclaration(name, reason))
    def alphaAt(level: Name) = placeholder(Name("α"), Sort(Level.Param(level)))
    // Keep a missing Eq distinct from a malformed one so Env.add can detect a forward reference.
    val refl = constant(eqName).flatMap:
      case Constant.Inductive(sig = Signature(_, List(u), tpe), ctors = List(reflName)) =>
        val alpha = alphaAt(u)
        if tpe != Expr.pis(Vector(alpha), arrow(alpha, arrow(alpha, Prop))) then
          invalid("Eq has an unexpected type")
        else constant(reflName)
      case _ =>
        invalid("Eq is not an inductive type with one universe parameter and one constructor")
    refl.flatMap: ctor =>
      ctor.sig match
        case Signature(_, List(u), tpe) =>
          val alpha = alphaAt(u)
          val a = placeholder(Name("a"), alpha)
          val reflexivity = Const(eqName, List(Level.Param(u))).applyTo(List(alpha, a, a))
          if tpe != Expr.pis(Vector(alpha, a), reflexivity) then
            invalid("Eq.refl has an unexpected type")
          else Check.ok
        case _ => invalid("Eq.refl has an unexpected type")
  end requireEq

  // Quot.lift {α} {r} {β} f h q    and    Quot.ind {α} {r} {β} h q

  /** Zero-based position of `f` in `Quot.lift` and `h` in `Quot.ind`, counting implicit arguments.
    */
  val functionAt = 3

  /** Position of the quotient argument `q` in each eliminator. */
  def quotientAt(kind: QuotKind): Option[Int] = kind match
    case QuotKind.Lift                 => Some(5)
    case QuotKind.Ind                  => Some(4)
    case QuotKind.Type | QuotKind.Ctor => None

  /** The environment must identify both the eliminator and the constructor as quotient constants.
    * An ordinary definition named `Quot.lift` has no quotient reduction rule.
    *
    *   - `Quot.lift f h (Quot.mk r a) ↦ f a`
    *   - `Quot.ind h (Quot.mk r a) ↦ h a`
    */
  def reduce(kind: QuotKind, args: List[Checked])(using Checker): Check[Option[Expr]] =
    def isQuotMk(e: Expr): Boolean = e match
      case Const(called, _) => find[Constant.Quot](called).exists(_.kind == QuotKind.Ctor)
      case _                => false
    quotientAt(kind) match
      case Some(position) if position < args.length =>
        whnf(args(position)).map:
          case Apps(head, List(_, _, value)) if isQuotMk(head) =>
            Some(App(args(functionAt), value).applyTo(args.drop(position + 1)))
          case _ => None
      case _ => Right(None)
end Quot
