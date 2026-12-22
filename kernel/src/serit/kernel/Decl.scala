package serit.kernel

/** Per-family choices in an inductive declaration. The kernel checks that each requested feature is
  * permitted, including agreement on the shared flags in a mutual block.
  */
final case class InductiveFlags(
    isImpredicative: Boolean = false,
    isK: Boolean = false,
    hasProjections: Boolean = false,
    hasEta: Boolean = false,
    hasLargeElim: Boolean = false
) derives CanEqual

/** Lean 4.38 requires flags on every family. Lean 4.36 requires them to be absent. */
final case class InductiveType(
    name: Name,
    tpe: Expr,
    ctors: List[(Name, Expr)],
    flags: Option[InductiveFlags] = None
) derives CanEqual

/** The block must contain at least one type. Its types and constructors share the first `numParams`
  * arguments.
  */
final case class InductiveDecl(levelParams: List[Name], numParams: Int, types: List[InductiveType])
    derives CanEqual

/** A declaration as supplied to the kernel.
  *
  * For quotients and inductive blocks, `stated` must match the constants the kernel generates.
  */
enum Decl derives CanEqual:
  /** An axiom, definition, theorem or opaque constant. */
  case Plain(constant: Constant.Plain)

  /** One of the four quotient constants. */
  case Quot(stated: Constant.Quot)

  /** Inductive types declared together, with their constructors and recursors. */
  case Inductive(decl: InductiveDecl, stated: List[Constant])

  /** Names explicitly present in this declaration. */
  def names: List[Name] = this match
    case Plain(constant)      => List(constant.name)
    case Quot(stated)         => List(stated.name)
    case Inductive(_, stated) => stated.map(_.name)

  /** Even a lone `Quot` record makes `Quot.lift` available to later declarations. */
  private[kernel] def supplies(name: Name): Boolean = this match
    case Quot(record) => record.name == name || serit.kernel.Quot.names(name)
    case _            => names.contains(name)
end Decl
