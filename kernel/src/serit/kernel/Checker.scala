package serit.kernel

import scala.annotation.tailrec
import scala.collection.mutable
import scala.reflect.TypeTest

private[kernel] type Check[+A] = Either[KernelError, A]

private[kernel] object Check:
  val ok: Check[Unit] = Right(())

  def require(condition: Boolean, error: => KernelError): Check[Unit] =
    if condition then ok else Left(error)

  /** Checks the items in order, stopping at the first error. */
  def each[A](items: IterableOnce[A])(check: A => Check[Unit]): Check[Unit] =
    items.iterator.map(check).find(_.isLeft).getOrElse(ok)

  /** Collects the results in order, stopping at the first error. */
  def traverse[A, B](items: IterableOnce[A])(check: A => Check[B]): Check[List[B]] =
    val iterator = items.iterator
    val results = List.newBuilder[B]
    @tailrec def go(): Check[List[B]] =
      if !iterator.hasNext then Right(results.result())
      else
        check(iterator.next()) match
          case Right(result) =>
            results += result
            go()
          case Left(error) => Left(error)
    go()

  /** Stops at the first error or false result. */
  def all[A](items: IterableOnce[A])(check: A => Check[Boolean]): Check[Boolean] =
    items.iterator.map(check).find(_ != Right(true)).getOrElse(Right(true))

  def cached[K, V](entries: mutable.Map[K, V], key: K)(compute: => Check[V]): Check[V] =
    entries.get(key) match
      case Some(value) => Right(value)
      case None        =>
        compute.map: value =>
          entries.update(key, value)
          value

  extension (result: Check[Boolean])
    def and(next: => Check[Boolean]): Check[Boolean] =
      result.flatMap(value => if value then next else Right(false))

    def or(next: => Check[Boolean]): Check[Boolean] =
      result.flatMap(value => if value then Right(true) else next)

  extension [A](result: Check[Option[A]])
    /** Tries the next rule after a miss. An error ends the check. */
    def orTry(next: => Check[Option[A]]): Check[Option[A]] =
      result.flatMap:
        case found @ Some(_) => Right(found)
        case None            => next

    def flatMapSome[B](f: A => Check[B]): Check[Option[B]] =
      result.flatMap:
        case Some(value) => f(value).map(Some(_))
        case None        => Right(None)
end Check

/** The context for one declaration. Its memo and fresh-variable counter belong to that check. */
private[kernel] final class Checker private (
    val stated: Stated,
    val levelParams: Set[Name],
    val eager: Boolean,
    val memo: Checker.Memo,
    ids: Checker.Ids
):
  /** An extension can see the caller's variables, so their IDs must stay distinct. Cached results
    * can mention temporary constants and must go out of scope with them.
    */
  def extended(added: Iterable[Constant]): Check[Checker] =
    stated.declare(added).map(larger => Checker(larger, levelParams, eager, Checker.Memo(), ids))

  def eagerly: Checker = Checker(stated, levelParams, eager = true, memo, ids)

  def nextFVarId(): Long = ids.next()
end Checker

private[kernel] object Checker:
  /** Keep caches local to one check. Sharing equalities between workers can make stack exhaustion
    * depend on which worker finishes first. See the measurements in `design.md`.
    */
  final class Memo:
    val types = Infer.Known()
    val reducts = Reduce.Known()
    val equalities = DefEq.Known()
    val eta = Eta.Known()

    val prelude = Prelude.Known()

  private final class Ids:
    private var last = 0L
    def next(): Long =
      last += 1
      last

  /** Runs a check with a fresh memo. Stack exhaustion becomes [[KernelError.TooDeep]]. The depth at
    * which it occurs can vary as the JVM compiles the recursive rules.
    */
  def run[A](stated: Stated, levelParams: List[Name])(body: Checker ?=> Check[A]): Check[A] =
    try body(using Checker(stated, levelParams.toSet, eager = false, Memo(), Ids()))
    catch case _: StackOverflowError => Left(KernelError.TooDeep)
end Checker

private[kernel] def memo(using checker: Checker): Checker.Memo = checker.memo

private[kernel] def stated(using checker: Checker): Stated = checker.stated

/** `body` receives the extended environment when it runs. An object constructed with
  * `(using Checker)` before this call would still see the smaller environment.
  */
private[kernel] def extending[A](added: Iterable[Constant])(body: Checker ?=> Check[A])(using
    checker: Checker
): Check[A] =
  checker.extended(added).flatMap(larger => body(using larger))

/** An argument of the form `eagerReduce _ _` enables arithmetic and `Bool` tests even when the
  * terms being compared contain free variables.
  */
private[kernel] def eagerly[A](body: Checker ?=> Check[A])(using checker: Checker): Check[A] =
  body(using checker.eagerly)

/** A fresh hypothesis `name : tpe` for checking under a binder. */
private[kernel] def fresh(name: Name, tpe: Checked)(using Checker): Expr.FVar =
  placeholder(name, tpe)

/** Opens up to `atMost` leading Pi binders without reducing `tpe`. */
private[kernel] def telescope(
    tpe: Checked,
    atMost: Int = Int.MaxValue
)(using Checker): (fvars: Vector[Expr.FVar], rest: Checked) =
  @tailrec def go(
      tpe: Checked,
      fvars: Vector[Expr.FVar]
  ): (fvars: Vector[Expr.FVar], rest: Checked) =
    tpe match
      case Checked.Pi(name, domain, body) if fvars.length < atMost =>
        val fvar = fresh(name, domain)
        go(Checked.opened(body, fvar), fvars :+ fvar)
      case rest => (fvars, rest)
  go(tpe, Vector.empty)

/** For building terms before their types are known. Bind the variable with `Expr.pis` or
  * `Expr.lams` and check the whole term before using it.
  */
private[kernel] def placeholder(name: Name, tpe: Expr)(using checker: Checker): Expr.FVar =
  // The enum factory widens the return type to Expr. Callers need Expr.FVar.
  new Expr.FVar(checker.nextFVarId(), name, tpe)

private[kernel] def constant(name: Name)(using Checker): Check[Constant] =
  stated.get(name).toRight(KernelError.UnknownConstant(name))

private[kernel] def find[C <: Constant](
    name: Name
)(using Checker, TypeTest[Constant, C]): Option[C] =
  stated.get(name) match
    case Some(c: C) => Some(c)
    case _          => None
