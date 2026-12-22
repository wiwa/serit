package serit.kernel

import Expr.*

/** Check the constructors and recursors after restoring nested types. The whole generated block
  * must be in scope, with the universe parameters of the constant being checked.
  */
private[kernel] object Generated:
  def check(constant: Constant)(using Checker): Check[Unit] = constant match
    // Inductive.openTypes checked this signature and nested restoration leaves it unchanged.
    case _: Constant.Inductive      => Check.ok
    case ctor: Constant.Constructor => Decls.requireSignature(ctor.sig).map(_ => ())
    case rec: Constant.Recursor     => Decls.requireSignature(rec.sig).flatMap(checkRules(rec, _))
    case _ => Left(KernelError.InvalidInductive(constant.name, "unexpected constant in the block"))

  private def checkRules(rec: Constant.Recursor, tpe: Checked)(using Checker): Check[Unit] =
    def invalid(reason: String) = KernelError.InvalidInductive(rec.name, reason)
    val major = rec.majorIndex
    val binders = telescope(tpe, atMost = major + 1).fvars
    if binders.length <= major then Left(invalid("its type is too short"))
    else
      val shared = binders.take(rec.numShared)
      val indices = binders.slice(rec.numShared, major)
      val wrongMajor = invalid("its major premise is not of an inductive type")
      Checked.typeOf(binders(major)) match
        case Checked.Apps(Const(name, levels), args) =>
          // In Tree.rec_1 on List (Tree α), List's parameter is Tree α, while the recursor takes α.
          find[Constant.Inductive](name)
            .toRight(wrongMajor)
            .flatMap: family =>
              val (params, actual) = args.splitAt(family.numParams)
              // Reduction discards the indices. The major premise must determine each one.
              if actual != indices then Left(invalid("its major premise has the wrong indices"))
              else Check.each(rec.rules)(checkRule(rec, _, levels, shared, params))
        case _ => Left(wrongMajor)
    end if
  end checkRules

  /** Check both sides of `rec shared indices (C params fields) ↦ rhs shared fields`. Reducing the
    * left side could leave it stuck or discard an ill-typed argument by beta reduction.
    */
  private def checkRule(
      rec: Constant.Recursor,
      rule: RecursorRule,
      levels: List[Level],
      shared: Vector[FVar],
      params: List[Checked]
  )(using Checker): Check[Unit] =
    def invalid(reason: String) =
      KernelError.InvalidInductive(rec.name, s"its rule for ${rule.ctor} $reason")

    for
      ctor <- find[Constant.Constructor](rule.ctor).toRight(invalid("has no matching constructor"))
      applied <- Infer.check(Const(ctor.name, levels).applyTo(params))
      opened = telescope(applied.tpe)
      fields = opened.fvars
      _ <- Check.require(
        rule.numFields == ctor.numFields && fields.length == rule.numFields,
        invalid("has the wrong field count")
      )
      indices = opened.rest.args.drop(ctor.numParams)
      _ <- Check.require(indices.length == rec.numIndices, invalid("has the wrong index count"))
      built = applied.term.applyTo(fields)
      lhs <- Infer.check(
        Const(rec.name, rec.sig.levelParams.map(Level.Param(_)))
          .applyTo(shared)
          .applyTo(indices)
          .applyTo(List(built))
      )
      _ <- Check.require(!rule.rhs.info.hasFVars, invalid("has free variables"))
      _ <- Infer.requireType(rule.rhs.applyTo(shared).applyTo(fields), lhs.tpe)
    yield ()
    end for
  end checkRule
end Generated
