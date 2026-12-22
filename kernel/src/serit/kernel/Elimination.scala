package serit.kernel

import Expr.FVar

/** In Lean 4.38 only large recursors compute. In Lean 4.36 small recursors compute too. */
private[kernel] final case class Elimination(large: Boolean, computes: Boolean, k: Boolean)

private[kernel] object Elimination:
  /** Check each family in the flattened block, including the auxiliary families. The constructor
    * types and index counts have already been checked. All families share the result universe.
    */
  def check(
      types: List[Constant.Inductive],
      ctors: List[Constant.Constructor],
      level: Level
  ): Check[Elimination] =
    val first = types.head
    val mutual = types.sizeIs > 1

    def flags(ind: Constant.Inductive) =
      ind.info.flags.toRight(KernelError.InvalidInductive(ind.name, "missing feature flags"))

    def checkFamily(ind: Constant.Inductive, block: InductiveFlags): Check[Unit] =
      def invalid(reason: String) = Left(KernelError.InvalidInductive(ind.name, reason))
      flags(ind).flatMap: f =>
        if f.isImpredicative != block.isImpredicative || f.hasLargeElim != block.hasLargeElim then
          invalid("impredicativity and large elimination must agree throughout the block")
        else if f.isImpredicative && !level.isZero then
          invalid("an impredicative type must always live in Prop")
        else if f.isK && (mutual || !level.isZero || ctors.sizeIs != 1 || ctors.head.numFields != 0)
        then invalid("K requires a single proposition with one fieldless constructor")
        else if f.hasProjections && (ind.ctors.sizeIs != 1 || ind.numIndices != 0 || f.isImpredicative)
        then invalid("projections require one constructor, no indices and a predicative type")
        else if f.hasEta && (!f.hasProjections || ind.isRec) then
          invalid("eta requires projections and a nonrecursive type")
        else Check.ok

    for
      block <- flags(first)
      _ <- Check.each(types)(checkFamily(_, block))
      // Elimination into data must not distinguish proofs. An empty type has no cases,
      // K has one case without fields, and eta requires a single predicative constructor
      // whose fields must themselves be proofs whenever the family lives in Prop.
      fromProp = !mutual && (first.ctors.isEmpty || block.hasEta || block.isK)
      _ <- Check.require(
        !block.hasLargeElim || (!block.isImpredicative && (level.isNonZero || fromProp)),
        KernelError.InvalidInductive(first.name, "large elimination is not permitted")
      )
    yield Elimination(large = block.hasLargeElim, computes = block.hasLargeElim, k = block.isK)
  end check

  /** Lean 4.36 infers large elimination. A field of a single constructor cannot reveal data if it
    * is a proof or is determined by the indices. Even small recursors compute.
    */
  def infer(
      level: Level,
      mutual: Boolean,
      constructors: List[(fields: Vector[FVar], indices: List[Expr])]
  )(using Checker): Check[Elimination] =
    val large =
      if level.isNonZero then Right(true)
      else if mutual then Right(false)
      else
        constructors match
          case Nil        => Right(true)
          case List(ctor) =>
            Check.all(ctor.fields): field =>
              Infer.sortOf(Checked.typeOf(field)).map(_.isZero || ctor.indices.contains(field))
          case _ => Right(false)
    val k = !mutual && level.isZero && constructors.sizeIs == 1 && constructors.head.fields.isEmpty
    large.map(Elimination(_, computes = true, k = k))
  end infer
end Elimination
