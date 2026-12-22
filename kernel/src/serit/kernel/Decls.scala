package serit.kernel

private[kernel] object Decls:
  import Infer.{isProposition, requireSort, requireType}

  /** Publish the claims for later declarations. A deferred check must use `before`, since the new
    * snapshot would let the declaration assume itself.
    */
  def prepare(
      before: Stated,
      declaration: Decl
  ): Check[(after: Stated, deferred: Option[() => Check[Unit]])] =
    def defer(claims: List[Constant])(check: => Check[Unit]) =
      before.declare(claims).map(after => (after, Some(() => check)))

    declaration match
      case Decl.Quot(record)    => before.addQuot(record).map(after => (after, None))
      case Decl.Plain(constant) =>
        defer(List(constant)):
          Checker.run(before, constant.sig.levelParams)(requirePlain(constant))
      case Decl.Inductive(decl, inFile) =>
        defer(inFile)(checkInductive(before, decl, inFile))

  private def checkInductive(
      before: Stated,
      decl: InductiveDecl,
      inFile: List[Constant]
  ): Check[Unit] =
    for
      generated <- Checker.run(before, decl.levelParams)(generatedAsStated(decl, inFile))
      after <- before.declare(generated)
      // A recursor may have an extra universe for the motive.
      _ <- Check.each(generated): constant =>
        Checker.run(after, constant.sig.levelParams)(Generated.check(constant))
    yield ()

  /** Later checks use the stated copies, so compare them with the generated constants. Binder names
    * may differ. Universe parameter names must agree.
    */
  private def generatedAsStated(
      decl: InductiveDecl,
      stated: List[Constant]
  )(using Checker): Check[List[Constant]] =
    Inductive
      .constants(decl)
      .flatMap: generated =>
        val byName = generated.map(c => c.name -> c).toMap
        val differing = stated.filterNot(c => byName.get(c.name).contains(c)).map(_.name)
        val unlisted = generated.map(_.name).diff(stated.map(_.name))
        (differing ++ unlisted).headOption match
          case Some(name) => Left(KernelError.NotAsGenerated(name))
          case None       => Right(generated)

  private def requirePlain(constant: Constant.Plain)(using Checker): Check[Unit] =
    requireSignature(constant.sig).flatMap: tpe =>
      constant match
        case Constant.Axiom(_)                  => Check.ok
        case Constant.Definition(sig, value, _) => requireValue(sig, tpe, value)
        case Constant.Opaque(sig, value)        => requireValue(sig, tpe, value)
        case Constant.Theorem(sig, value)       =>
          isProposition(tpe).flatMap:
            case true  => requireValue(sig, tpe, value)
            case false => Left(theoremOfData(sig.name))

  private def theoremOfData(name: Name): KernelError =
    KernelError.InvalidDeclaration(name, "the type of a theorem is not a proposition")

  private def requireWellFormed(sig: Signature): Check[Unit] =
    def invalid(reason: String) = Left(KernelError.InvalidDeclaration(sig.name, reason))
    if sig.levelParams.distinct.length != sig.levelParams.length then
      invalid("a universe parameter is repeated")
    else if sig.tpe.info.hasFVars then invalid("the type has free variables")
    else Check.ok

  private def requireNoFVars(name: Name, value: Expr): Check[Unit] =
    Check.require(
      !value.info.hasFVars,
      KernelError.InvalidDeclaration(name, "the value has free variables")
    )

  def requireSignature(sig: Signature)(using Checker): Check[Checked] =
    requireWellFormed(sig).flatMap(_ => requireSort(sig.tpe))

  private def requireValue(sig: Signature, tpe: Checked, value: Expr)(using Checker): Check[Unit] =
    requireNoFVars(sig.name, value).flatMap(_ => requireType(value, tpe)).map(_ => ())
end Decls
