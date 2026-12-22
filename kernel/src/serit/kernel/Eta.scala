package serit.kernel

import scala.collection.mutable

import Expr.*

/** Eta and unit-like equality after the two heads have stopped reducing. */
private[kernel] object Eta:
  import Check.{and, or, orTry}
  import DefEq.isDefEq
  import Infer.{isProposition, typeOf}
  import Reduce.{constructorApp, majorInductive, reduceRecursor, structureCtor, whnf}

  final class Known:
    private[Eta] val unitLike = mutable.HashMap.empty[Checked, Boolean]

  def equal(t: Checked, s: Checked)(using Checker): Check[Boolean] =
    val expansion = (t, s) match
      case (Lam(_, _, _), Lam(_, _, _))       => Right(false)
      case (Lam(_, _, _), _)                  => function(t, s)
      case (_, Lam(_, _, _))                  => function(s, t)
      case _ if stated.rules == Rules.Lean438 => partialRecursor(t, s).or(partialRecursor(s, t))
      case _                                  => Right(false)
    expansion
      .or(structure(t, s))
      .or(structure(s, t))
      .or:
        stated.rules match
          case Rules.Lean438 => unitLike(t, s)
          case Rules.Lean436 => legacy(t, s)

  /** If only `t` is a lambda, compare it with the eta expansion `fun x => s x`. */
  private def function(t: Checked, s: Checked)(using Checker): Check[Boolean] =
    typeOf(s)
      .flatMap(whnf(_))
      .flatMap:
        case Checked.Pi(name, domain, _) => isDefEq(t, Checked.etaExpansion(s, name, domain))
        case _                           => Right(false)

  /** A recursor can compute on a variable by K or structure eta. Expand through the missing major
    * premise only when an actual iota step follows. Otherwise expansion could repeat.
    */
  private def partialRecursor(t: Checked, s: Checked)(using Checker): Check[Boolean] =
    val Checked.Apps(head, args) = s
    head match
      case fn @ Const(name, _) =>
        find[Constant.Recursor](name) match
          case Some(rec)
              if rec.rules.nonEmpty &&
                (rec.k || majorInductive(rec).flatMap(structureCtor).isDefined) =>
            val missing = rec.majorIndex + 1 - args.length
            if missing <= 0 then Right(false)
            else
              typeOf(s).flatMap: tpe =>
                val xs = telescope(tpe, missing).fvars
                val more = xs.map(Checked.variable)
                if more.length != missing then Right(false)
                else
                  reduceRecursor(fn, rec, args ++ more).flatMap:
                    case Some(rhs) =>
                      val body = Checked.applied(s, more).reducesTo(rhs)
                      isDefEq(t, Checked.abstracted(xs, body))
                    case None => Right(false)
          case _ => Right(false)
      case _ => Right(false)
    end match
  end partialRecursor

  /** Compare a constructor's fields with the projections of `t`. Once the two types agree, the same
    * fresh arguments can saturate both sides of a partial application. DefEq has already tried
    * proof irrelevance. Lean 4.38 also requires an eta type to be predicative.
    */
  private def structure(t: Checked, s: Checked)(using Checker): Check[Boolean] =
    constructorApp(s) match
      case Some((ctor, args)) if structureCtor(ctor.induct).isDefined =>
        val missing = ctor.numParams + ctor.numFields - args.length
        if missing < 0 || (missing > 0 && stated.rules == Rules.Lean436) then Right(false)
        else
          for
            left <- typeOf(t)
            right <- typeOf(s)
            equal <- isDefEq(left, right).and:
              val xs = telescope(right, missing).fvars.map(Checked.variable)
              if xs.length != missing then Right(false)
              else
                val applied = Checked.applied(t, xs)
                val fields = (args ++ xs).drop(ctor.numParams)
                Check.all(fields.iterator.zipWithIndex): (arg, i) =>
                  isDefEq(Checked.projection(ctor.induct, i, applied), arg)
          yield equal
      case _ => Right(false)

  /** Two values of a unit-like type are equal. We still have to compare the types. */
  private def unitLike(t: Checked, s: Checked)(using Checker): Check[Boolean] =
    typeOf(t)
      .flatMap(whnf(_))
      .flatMap: tpe =>
        isUnitLike(tpe).and(typeOf(s).flatMap(isDefEq(tpe, _)))

  /** Test a dependent function at a fresh variable. For a structure, specialize the constructor to
    * the parameters before inspecting fields, which can depend on earlier fields.
    */
  private def isUnitLike(tpe: Checked)(using Checker): Check[Boolean] =
    Check.cached(memo.eta.unitLike, tpe):
      whnf(tpe).flatMap:
        case Checked.Pi(name, domain, body) =>
          isUnitLike(Checked.opened(body, fresh(name, domain)))
        case Checked.Apps(Const(name, levels), params) =>
          structureCtor(name) match
            case Some(ctor) if params.length == ctor.numParams =>
              val applied = Checked.applied(Checked.declared(Const(ctor.name, levels)), params)
              typeOf(applied).flatMap: fields =>
                val xs = telescope(fields, ctor.numFields).fvars
                if xs.length != ctor.numFields then Right(false)
                else
                  Check.all(xs): field =>
                    val domain = Checked.typeOf(field)
                    isProposition(domain).or(isUnitLike(domain))
            case _ => Right(false)
        case _ => Right(false)

  /** Lean 4.36 compares strings through `String.ofList` and recognizes only fieldless units. */
  private def legacy(t: Checked, s: Checked)(using Checker): Check[Boolean] =
    def stringExpansion(t: Checked, s: Checked): Check[Option[Boolean]] = (t, s) match
      case (Lit(Literal.Str(text)), App(Const(name, levels), _))
          if Literals.writesStrings(name, levels) =>
        Literals.stringConstructor(text).flatMap(whnf(_)).flatMap(isDefEq(_, s)).map(Some(_))
      case _ => Right(None)
    stringExpansion(t, s)
      .orTry(stringExpansion(s, t))
      .flatMap:
        case Some(equal) => Right(equal)
        case None        =>
          typeOf(t)
            .flatMap(whnf(_))
            .flatMap: tpe =>
              tpe.head match
                case Const(name, _) if structureCtor(name).exists(_.numFields == 0) =>
                  typeOf(s).flatMap(isDefEq(tpe, _))
                case _ => Right(false)
  end legacy
end Eta
