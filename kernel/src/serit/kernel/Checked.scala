package serit.kernel

import scala.collection.immutable.ArraySeq

/** A term typable in the current environment under its free-variable hypotheses, with no loose
  * bound variables. Reduction and definitional equality rely on this invariant. The constructors
  * below mark the points where callers must establish it.
  *
  * Typability is a property of Lean's theory. A reduct retains that property even when the
  * checker's incomplete equality algorithm would refuse the reduct.
  */
private[kernel] type Checked = Checked.Term

private[kernel] object Checked:
  opaque type Term <: Expr = Expr

  /** For [[Infer]] only. The typing rule must establish that `e` is well typed. */
  def checked(e: Expr): Term = e

  /** The declaration must justify `e` at the supplied universe levels. For a specialised constant
    * such as `List.cons Char`, the caller must also check the argument against the signature.
    * [[Env.add]] ensures that even declarations still being checked must pass before acceptance.
    */
  def declared(e: Expr): Term = e

  /** `Sort u : Sort (u + 1)`. [[Infer]] checks that the level parameters in the input are declared.
    */
  def sort(level: Level): Term = Expr.Sort(level)

  /** Requires `n ≥ 0` and the declaration of `Nat` checked by [[Literals]]. */
  def number(n: BigInt): Term = Expr.Lit(Literal.Nat(n))

  /** Requires the declarations checked by [[Literals.byteArrayType]]. */
  def byteArray(bytes: ArraySeq[Byte]): Term = Expr.Lit(Literal.Bytes(bytes))

  /** Requires a variable from [[fresh]]. A [[placeholder]] can have an unchecked type. */
  def typeOf(variable: Expr.FVar): Term = variable.tpe

  /** `part` must come from a checked term under the given binders, outermost first. Each variable's
    * type must be definitionally equal to its binder's domain after opening the earlier binders.
    */
  def opened(part: Expr, variables: IndexedSeq[Expr.FVar]): Term = part.instantiate(variables)

  def opened(part: Expr, variable: Expr.FVar): Term = part.instantiate(variable)

  /** The caller must check that each argument fits the corresponding domain of `fn`. */
  def applied(fn: Term, args: Iterable[Term]): Term = fn.applyTo(args)

  /** Use a variable introduced by [[fresh]] at its checked domain. */
  def variable(x: Expr.FVar): Term = x

  /** Close a checked body over its fresh variables in binder order. */
  def abstracted(variables: Vector[Expr.FVar], body: Term): Term = Expr.lams(variables, body)

  /** Requires a type with eta and an in-range field. For proofs, the type must be predicative so
    * that the projection cannot expose data.
    */
  def projection(typeName: Name, index: Int, struct: Term): Term =
    Expr.Proj(typeName, index, struct)

  /** The type of `fn` must reduce to a function type with domain `domain`. */
  def etaExpansion(fn: Term, name: Name, domain: Term): Term =
    Expr.Lam(name, domain, Expr.App(fn, Expr.BVar(0)))

  extension (e: Term)
    /** The caller must justify `reduct` by a reduction rule for `e`. Subject reduction then gives
      * it the type of `e`.
      */
    def reducesTo(reduct: Expr): Term = reduct

  /** `f a b` matches `Apps(f, List(a, b))`. A bare `f` matches `Apps(f, Nil)`. */
  object Apps:
    def unapply(e: Term): (Term, List[Term]) = (e.head, e.args)

  object App:
    def unapply(e: Term): Option[(Term, Term)] = e match
      case Expr.App(fn, arg) => Some((fn, arg))
      case _                 => None

  object Proj:
    def unapply(e: Term): Option[(Name, Int, Term)] = e match
      case Expr.Proj(typeName, index, struct) => Some((typeName, index, struct))
      case _                                  => None

  /** The body is still under its binder and must be opened before use as a checked term. */
  object Lam:
    def unapply(e: Term): Option[(Name, Term, Expr)] = e match
      case Expr.Lam(name, domain, body) => Some((name, domain, body))
      case _                            => None

  /** The codomain is still under its binder. */
  object Pi:
    def unapply(e: Term): Option[(Name, Term, Expr)] = e match
      case Expr.Pi(name, domain, body) => Some((name, domain, body))
      case _                           => None
end Checked
