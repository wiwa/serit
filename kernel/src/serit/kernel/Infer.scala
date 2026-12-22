package serit.kernel

import scala.annotation.tailrec
import scala.collection.immutable.BitSet
import scala.collection.mutable

import Expr.*

/** [[check]] validates a term and infers its type. [[typeOf]] may assume a [[Checked]] term. */
private[kernel] object Infer:
  import DefEq.isDefEq
  import Reduce.whnf

  final class Known:
    /** Keep the checked cache separate. A type inferred from a term alone cannot attest that the
      * term passed checking.
      */
    private[Infer] val checked = mutable.HashMap.empty[Expr, Checked]
    private[Infer] val workedOut = mutable.HashMap.empty[Expr, Checked]

    private[Infer] val proofPlaces = mutable.HashMap.empty[Name, BitSet]

  /** Every free variable in `e` must already be a valid hypothesis of this check. Bind any
    * [[placeholder]] variables before submitting the term.
    */
  def check(e: Expr)(using Checker): Check[(term: Checked, tpe: Checked)] =
    infer(e, checking = true).map(tpe => (Checked.checked(e), tpe))

  def typeOf(e: Checked)(using Checker): Check[Checked] = infer(e, checking = false)

  /** Returns `u` for `tpe : Sort u`, or an error if `tpe` is not a type. */
  def sortOf(tpe: Checked)(using Checker): Check[Level] = inferSort(tpe, checking = false)

  private def inferSort(tpe: Expr, checking: Boolean)(using Checker): Check[Level] =
    infer(tpe, checking).flatMap: sort =>
      whnf(sort).flatMap:
        case Sort(level) => Right(level)
        case _           => Left(KernelError.NotASort(tpe, sort))

  def requireSort(tpe: Expr)(using Checker): Check[Checked] =
    inferSort(tpe, checking = true).map(_ => Checked.checked(tpe))

  /** If the type of `tpe` fails to reduce to a sort, propagate the error. Returning `false` in that
    * case could allow a projection to extract data from a proof.
    */
  def isProposition(tpe: Checked)(using Checker): Check[Boolean] = sortOf(tpe).map(_.isZero)

  /** Zero-based positions whose domains are propositions for every choice of earlier arguments and
    * universe levels. Only binders visible in the declared type are candidates.
    */
  def proofPlaces(const: Constant)(using Checker): Check[BitSet] =
    Check.cached(memo.types.proofPlaces, const.name):
      val binders = telescope(Checked.declared(const.sig.tpe)).fvars
      val places = BitSet.newBuilder
      Check
        .each(binders.iterator.zipWithIndex): (binder, place) =>
          isProposition(Checked.typeOf(binder)).map: isProof =>
            if isProof then places += place
        .map(_ => places.result())

  def requireType(e: Expr, expected: Checked)(using Checker): Check[Checked] =
    check(e).flatMap: (term, actual) =>
      isDefEq(actual, expected).flatMap: equal =>
        if equal then Right(term) else Left(KernelError.TypeMismatch(e, expected, actual))

  /** When `checking` is false the caller supplies a term already known to be well typed. Only the
    * checking path can promote an arbitrary `Expr` through [[check]].
    */
  private def infer(e: Expr, checking: Boolean)(using Checker): Check[Checked] =
    def cached(tpe: => Check[Checked]): Check[Checked] =
      val known = if checking then memo.types.checked else memo.types.workedOut
      Check.cached(known, e)(tpe)
    e match
      case BVar(_)        => Left(KernelError.LooseBoundVariable(e))
      case variable: FVar => Right(Checked.typeOf(variable))
      case Sort(level)    =>
        val declared = if checking then requireDeclared(level) else Check.ok
        declared.map(_ => Checked.sort(Level.Succ(level)))
      case Lit(Literal.Nat(n))   => Literals.requireSize(n).flatMap(_ => Literals.natType)
      case Lit(Literal.Str(s))   => Literals.stringType(s)
      case Lit(Literal.Bytes(_)) => Literals.byteArrayType
      case Const(name, levels)   => cached(inferConst(name, levels, checking))
      case App(_, _)             => cached(inferApp(e.head, e.args, checking))
      case Lam(_, _, _)          =>
        cached:
          openLams(e, checking).flatMap: (fvars, body) =>
            infer(body, checking).map(tpe => Checked.checked(Expr.pis(fvars, tpe)))
      case Pi(name, domain, body) =>
        cached:
          for
            domainLevel <- inferSort(domain, checking)
            variable = fresh(name, Checked.checked(domain))
            bodyLevel <- inferSort(body.instantiate(variable), checking)
          yield Checked.sort(Level.IMax(domainLevel, bodyLevel))
      // Substitute immediately. All occurrences share one copy of the value.
      case Let(_, tpe, value, body) =>
        cached:
          val checkedValue =
            if checking then requireSort(tpe).flatMap(requireType(value, _)).map(_ => ())
            else Check.ok
          checkedValue.flatMap(_ => infer(body.instantiate(value), checking))
      case Proj(typeName, index, struct) => cached(inferProj(e, typeName, index, struct, checking))
    end match
  end infer

  def requireDeclared(level: Level)(using checker: Checker): Check[Unit] =
    Check.require(level.paramsAmong(checker.levelParams), KernelError.UndeclaredLevelParam(level))

  private def inferConst(name: Name, levels: List[Level], checking: Boolean)(using
      Checker
  ): Check[Checked] =
    constant(name).flatMap: const =>
      val expected = const.sig.levelParams.length
      if levels.length != expected then
        Left(KernelError.WrongLevelCount(name, expected, levels.length))
      else
        val declared = if checking then Check.each(levels)(requireDeclared) else Check.ok
        declared.map(_ => Checked.declared(const.typeAt(levels)))

  /** Batching `pending` avoids rebuilding the remaining function type for each argument. */
  private def inferApp(head: Expr, args: List[Expr], checking: Boolean)(using
      Checker
  ): Check[Checked] =
    def checkArg(arg: Expr, domain: Expr, pending: Vector[Expr]): Check[Unit] =
      check(arg).flatMap: (_, actual) =>
        val expected = Checked.checked(domain.instantiate(pending))
        val fits =
          if isEagerReduce(arg) then eagerly(isDefEq(actual, expected))
          else isDefEq(actual, expected)
        fits.flatMap: equal =>
          Check.require(equal, KernelError.TypeMismatch(arg, expected, actual))

    /** `tpe.instantiate(pending)` is the type of the application prefix consumed so far. Each
      * pending argument fits its binder by `checkArg` or because the input was checked.
      */
    @tailrec def go(tpe: Expr, pending: Vector[Expr], args: List[Expr]): Check[Checked] =
      (tpe, args) match
        case (_, Nil)                           => Right(Checked.checked(tpe.instantiate(pending)))
        case (Pi(_, domain, body), arg :: rest) =>
          val checked = if checking then checkArg(arg, domain, pending) else Check.ok
          checked match
            case Left(error) => Left(error)
            case Right(())   => go(body, pending :+ arg, rest)
        case (_, arg :: _) =>
          val applied = Checked.checked(tpe.instantiate(pending))
          whnf(applied) match
            case Right(pi @ Pi(_, _, _)) => go(pi, Vector.empty, args)
            case Right(_)                => Left(KernelError.NotAFunction(arg, applied))
            case Left(error)             => Left(error)
    infer(head, checking).flatMap(go(_, Vector.empty, args))
  end inferApp

  /** Whether `e` is `eagerReduce _ _`, which asks that its type be compared [[eagerly]]. */
  def isEagerReduce(e: Expr): Boolean = e match
    case App(App(Const(Name.Str(Name.Anonymous, "eagerReduce"), _), _), _) => true
    case _                                                                 => false

  /** Opens successive lambdas with fresh variables. Later domains can mention earlier variables. */
  private def openLams(e: Expr, checking: Boolean)(using
      Checker
  ): Check[(fvars: Vector[FVar], body: Expr)] =
    @tailrec def go(e: Expr, fvars: Vector[FVar]): Check[(fvars: Vector[FVar], body: Expr)] =
      e match
        case Lam(name, domain, body) =>
          val opened = domain.instantiate(fvars)
          val domainType = if checking then requireSort(opened) else Right(Checked.checked(opened))
          domainType match
            case Left(error)  => Left(error)
            case Right(value) => go(body, fvars :+ fresh(name, value))
        case _ => Right((fvars, e.instantiate(fvars)))
    go(e, Vector.empty)

  /** Projection from a proof must yield a proof. The same restriction applies to earlier fields
    * used in the projected field's type, since a dependency can expose data.
    */
  private def inferProj(
      e: Expr,
      typeName: Name,
      index: Int,
      struct: Expr,
      checking: Boolean
  )(using Checker): Check[Checked] =
    def invalid(reason: String) = Left(KernelError.InvalidProjection(e, reason))
    def constructor(structType: Checked): Check[Checked] =
      (structType, find[Constant.Inductive](typeName)) match
        // The check justifying hasProjections may still be running. Check the count before .head.
        case (Checked.Apps(Const(`typeName`, levels), args), Some(ind))
            if ind.hasProjections && ind.ctors.sizeIs == 1 &&
              args.length == ind.numParams + ind.numIndices =>
          // Constructor parameters precede fields. The indices belong to the result type.
          Right(
            Checked.applied(
              Checked.declared(Const(ind.ctors.head, levels)),
              args.take(ind.numParams)
            )
          )
        case _ => invalid(s"the term is not of a structure type $typeName")

    /** `tpe` is the constructor's type after its parameters and `field` fields. */
    @tailrec def fieldType(tpe: Checked, field: Int, inProp: Boolean): Check[Checked] =
      whnf(tpe) match
        case Right(Checked.Pi(_, domain, _)) if field == index =>
          val allowed = if inProp then isProposition(domain) else Right(true)
          allowed.flatMap: isProof =>
            if isProof then Right(domain) else invalid("a proof has no data to project")
        case Right(Checked.Pi(_, domain, body)) =>
          val allowed = if inProp && !body.isClosed then isProposition(domain) else Right(true)
          allowed match
            case Left(error)  => Left(error)
            case Right(false) => invalid("a later field depends on data in a proof")
            case Right(true)  =>
              // Later field types can depend on this projection.
              val rest = Checked.checked(body.instantiate(Proj(typeName, field, struct)))
              fieldType(rest, field + 1, inProp)
        case Right(_)    => invalid(s"$typeName has no field $index")
        case Left(error) => Left(error)

    for
      structType <- infer(struct, checking).flatMap(whnf(_))
      ctorApplied <- constructor(structType)
      inProp <- isProposition(structType)
      ctorType <- typeOf(ctorApplied)
      result <- fieldType(ctorType, 0, inProp)
    yield result
  end inferProj
end Infer
