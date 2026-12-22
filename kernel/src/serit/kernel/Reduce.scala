package serit.kernel

import scala.annotation.tailrec
import scala.collection.mutable

import Expr.*

/** Weak head reduction for type inference and definitional equality. */
private[kernel] object Reduce:
  import DefEq.isDefEq
  import Infer.{isProposition, typeOf}

  final class Known:
    private[Reduce] val whnfs = mutable.HashMap.empty[Checked, Checked]
    private[Reduce] val whnfCores = mutable.HashMap.empty[Checked, Checked]

    /** Both the constant's universe instance and the term being instantiated belong in the key. */
    private[Reduce] val atLevels = mutable.HashMap.empty[(Expr, Expr), Expr]

  /** Reduce `e` to weak head normal form, reducing arguments only as needed. */
  def whnf(e: Checked)(using Checker): Check[Checked] = e match
    case BVar(_) | FVar(_, _, _) | Sort(_) | Lit(_) | Lam(_, _, _) | Pi(_, _, _) => Right(e)
    case _ => Check.cached(memo.reducts.whnfs, e)(whnfLoop(e))

  /** Compute literal arithmetic before unfolding the operation's definition. */
  @tailrec private def whnfLoop(e: Checked)(using Checker): Check[Checked] =
    whnfCore(e) match
      case Left(error) => Left(error)
      case Right(core) =>
        Literals.reduce(core) match
          case Left(error)        => Left(error)
          case Right(Some(value)) => Right(value)
          case Right(None)        =>
            unfoldable(core) match
              case Some(definition) => whnfLoop(unfold(core, definition))
              case None             => Right(core)

  /** `value` still uses the declaration's universe parameters. */
  final case class Unfoldable(head: Const, constant: Constant, value: Expr)

  def unfoldable(e: Expr)(using Checker): Option[Unfoldable] = e.head match
    case head @ Const(name, levels) =>
      for
        constant <- stated.get(name)
        value <- constant.unfolding
        if constant.sig.levelParams.length == levels.length
      yield Unfoldable(head, constant, value)
    case _ => None

  /** Unfold the head of `e` and substitute its arguments before evaluating the body. */
  def unfold(e: Checked, definition: Unfoldable)(using Checker): Checked =
    val body = atLevelsOf(definition.head, definition.constant, definition.value)
    e.reducesTo(beta(body, e.args))

  /** Share the instantiated body or recursor rule across uses of `c` at the same levels. */
  private def atLevelsOf(head: Const, c: Constant, e: Expr)(using Checker): Expr =
    if head.levels.isEmpty then e
    else memo.reducts.atLevels.getOrElseUpdate((head, e), c.at(head.levels)(e))

  /** Performs beta, let, projection, recursor and quotient reduction. Leaves definitions at the
    * head for [[DefEq]] to unfold selectively. With `cheapProj`, a projection can stay stuck
    * because the structure underneath it is reduced with the same restriction.
    *
    * Callers test for progress by comparing the result with `e`.
    */
  def whnfCore(e: Checked, cheapProj: Boolean = false)(using Checker): Check[Checked] = e match
    case BVar(_) | FVar(_, _, _) | Sort(_) | Lit(_) | Lam(_, _, _) | Pi(_, _, _) | Const(_, _) =>
      Right(e)
    case _ =>
      memo.reducts.whnfCores.get(e) match
        case Some(known) => Right(known)
        case None        => reduceCore(e, cheapProj)

  private def reduceCore(e: Checked, cheapProj: Boolean)(using Checker): Check[Checked] =
    /** Cache only the full projection strategy. A cheap result may still reduce. */
    def keep(result: Checked): Checked =
      if !cheapProj then memo.reducts.whnfCores(e) = result
      result

    def step(reduct: Expr): Check[Checked] = whnfCore(e.reducesTo(reduct), cheapProj)
    e match
      case Let(_, _, value, body)                => step(body.instantiate(value)).map(keep)
      case Checked.Proj(typeName, index, struct) =>
        val reducedStruct = if cheapProj then whnfCore(struct, cheapProj) else whnf(struct)
        reducedStruct
          .flatMap(field(typeName, index, _))
          .flatMap:
            case Some(value) => step(value).map(keep)
            case None        => Right(keep(e))
      case Checked.Apps(head, args) =>
        whnfCore(head, cheapProj).flatMap:
          case lam @ Lam(_, _, _)                 => step(beta(lam, args)).map(keep)
          case reducedHead if reducedHead != head => step(reducedHead.applyTo(args)).map(keep)
          case _                                  =>
            // Caching rule attempts here can retain an entry for every constructor encountered.
            byRule(head, args).flatMap:
              case Some(stepped) => step(stepped)
              case None          => Right(e)
    end match
  end reduceCore

  private def byRule(head: Checked, args: List[Checked])(using Checker): Check[Option[Expr]] =
    head match
      case head @ Const(name, _) =>
        stated.get(name) match
          case Some(rec: Constant.Recursor) => reduceRecursor(head, rec, args)
          case Some(quot: Constant.Quot)    => Quot.reduce(quot.kind, args)
          case _                            => Right(None)
      case _ => Right(None)

  /** Substitute arguments for consecutive lambdas in one traversal of the body. */
  private def beta(fn: Expr, args: List[Expr]): Expr =
    @tailrec def go(fn: Expr, taken: Vector[Expr], args: List[Expr]): Expr = (fn, args) match
      case (Lam(_, _, body), arg :: rest) => go(body, taken :+ arg, rest)
      case _                              => fn.instantiate(taken).applyTo(args)
    go(fn, Vector.empty, args)

  /** Recognises constructor applications, including partial applications. */
  def constructorApp(
      e: Checked
  )(using Checker): Option[(Constant.Constructor, List[Checked])] =
    e match
      case Checked.Apps(Const(name, _), args) => find[Constant.Constructor](name).map((_, args))
      case _                                  => None

  /** Field indices start at zero and exclude the constructor's parameters. */
  def field(typeName: Name, index: Int, struct: Checked)(using Checker): Check[Option[Checked]] =
    def fromCtor(value: Checked) =
      constructorApp(value).flatMap: (ctor, args) =>
        if ctor.induct == typeName then args.lift(ctor.numParams + index) else None
    struct match
      case Lit(Literal.Str(_)) if stated.rules == Rules.Lean436 =>
        Literals.legacyConstructor(struct).map(fromCtor)
      case Lit(value) => Literals.project(typeName, index, value)
      case _          => Right(fromCtor(struct))

  /** Iota reduction for a constructor `C` with rule `rhs`. Here `shared` consists of the
    * parameters, motives and minor premises. The indices locate the major premise and drop out of
    * the reduct.
    * {{{
    * rec shared indices (C params fields) extra  ↦  rhs shared fields extra
    * }}}
    */
  def reduceRecursor(
      head: Const,
      rec: Constant.Recursor,
      args: List[Checked]
  )(using Checker): Check[Option[Expr]] =
    val (beforeMajor, fromMajor) = args.splitAt(rec.majorIndex)
    fromMajor match
      case major :: after
          if rec.rules.nonEmpty && rec.sig.levelParams.length == head.levels.length =>
        // An auxiliary recursor can have rules even when its restored major type forbids them.
        majorInductive(rec).flatMap(find[Constant.Inductive]) match
          case Some(ind) if ind.permitsRecursorReduction =>
            asConstructor(ind, rec, major).map: built =>
              for
                (ctor, ctorArgs) <- constructorApp(built)
                rule <- rec.rules.find(_.ctor == ctor.name)
                if ctorArgs.length >= rule.numFields
              yield atLevelsOf(head, rec, rule.rhs)
                .applyTo(beforeMajor.take(rec.numShared))
                .applyTo(ctorArgs.takeRight(rule.numFields))
                .applyTo(after)
          case _ => Right(None)
      case _ => Right(None)
    end match
  end reduceRecursor

  /** The major premise identifies the inductive type even for an auxiliary recursor. */
  def majorInductive(rec: Constant.Recursor): Option[Name] =
    @tailrec def go(tpe: Expr, binders: Int): Option[Name] = tpe match
      case Pi(_, domain, body) =>
        if binders > 0 then go(body, binders - 1)
        else
          domain.head match
            case Const(name, _) => Some(name)
            case _              => None
      case _ => None
    go(rec.sig.tpe, rec.majorIndex)

  private def asConstructor(
      ind: Constant.Inductive,
      rec: Constant.Recursor,
      major: Checked
  )(using Checker): Check[Checked] =
    val byK =
      if rec.k then constructorByK(ind.name, rec.numParams, major)
      else Right(None)
    byK.flatMap: candidate =>
      val term = candidate.getOrElse(major)
      stated.rules match
        case Rules.Lean438 =>
          // Proofs need not normalize. Eta exposes the constructor without evaluating a proof.
          for
            proof <- typeOf(term).flatMap(isProposition)
            reduced <- if proof then Right(term) else whnf(term)
            built <- reduced match
              case Lit(Literal.Nat(n)) => Literals.natConstructor(n)
              case _                   => constructorByEta(ind.name, reduced)
          yield built
        case Rules.Lean436 =>
          whnf(term).flatMap:
            case lit @ Lit(_) => Literals.legacyConstructor(lit)
            case reduced      => constructorByEta(ind.name, reduced)
  end asConstructor

  /** The `k` flag identifies a proposition with one fieldless constructor. If the constructor
    * proves the same proposition as `major`, proof irrelevance permits substitution. For example,
    * `Eq.rec` can reduce on a variable `h : a = a` by treating it as `Eq.refl a`.
    */
  private def constructorByK(induct: Name, numParams: Int, major: Checked)(using
      Checker
  ): Check[Option[Checked]] =
    typeOf(major)
      .flatMap(whnf)
      .flatMap: tpe =>
        (tpe, find[Constant.Inductive](induct).flatMap(_.ctors.headOption)) match
          case (Checked.Apps(Const(`induct`, levels), args), Some(ctor)) =>
            // The constructor takes the parameters. Its result must also match the indices.
            val candidate =
              Checked.applied(Checked.declared(Const(ctor, levels)), args.take(numParams))
            typeOf(candidate).flatMap(isDefEq(tpe, _)).map(equal => Option.when(equal)(candidate))
          case _ => Right(None)

  /** Structure eta sees `e` as the constructor applied to its projections. Lean 4.38 permits this
    * for proofs too, since an eta type must be predicative.
    */
  private def constructorByEta(induct: Name, e: Checked)(using Checker): Check[Checked] =
    if constructorApp(e).isDefined then Right(e)
    else
      structureCtor(induct) match
        case None       => Right(e)
        case Some(ctor) =>
          typeOf(e)
            .flatMap(whnf(_))
            .flatMap:
              case tpe @ Checked.Apps(Const(`induct`, levels), args) =>
                val allowed = stated.rules match
                  case Rules.Lean438 => Right(true)
                  case Rules.Lean436 => isProposition(tpe).map(!_)
                allowed.map: expand =>
                  if !expand then e
                  else
                    val fields = (0 until ctor.numFields).map(Checked.projection(induct, _, e))
                    val ctorAtLevels = Checked.declared(Const(ctor.name, levels))
                    Checked.applied(ctorAtLevels, args.take(ctor.numParams) ++ fields)
              case _ => Right(e)

  def structureCtor(name: Name)(using Checker): Option[Constant.Constructor] =
    find[Constant.Inductive](name)
      .filter(_.hasEta)
      .flatMap(_.ctors.headOption)
      .flatMap(find[Constant.Constructor](_))
end Reduce
