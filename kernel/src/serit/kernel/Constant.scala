package serit.kernel

final case class Signature(name: Name, levelParams: List[Name], tpe: Expr) derives CanEqual

/** Definitional equality unfolds taller `Regular` definitions first. Heights guide the search and
  * supply no evidence of equality.
  */
enum Hints derives CanEqual:
  case Opaque
  case Abbrev
  case Regular(height: Long)

enum QuotKind derives CanEqual:
  case Type, Ctor, Lift, Ind

/** When the major premise starts with `ctor`, the recursor applies `rhs` to the parameters,
  * motives, minor premises and `numFields` constructor fields, in that order.
  */
final case class RecursorRule(ctor: Name, numFields: Int, rhs: Expr) derives CanEqual

/** Format 3.2 supplies feature flags. Format 3.1 reports the computed `isReflexive` bit. */
enum InductiveInfo derives CanEqual:
  case Explicit(features: InductiveFlags)
  case Legacy(isReflexive: Boolean)

  def flags: Option[InductiveFlags] = this match
    case Explicit(features) => Some(features)
    case Legacy(_)          => None

/** A constant of the environment. */
enum Constant derives CanEqual:
  case Axiom(sig: Signature)
  case Definition(sig: Signature, value: Expr, hints: Hints)
  case Theorem(sig: Signature, value: Expr)
  case Opaque(sig: Signature, value: Expr)
  case Quot(sig: Signature, kind: QuotKind)

  /** `all` lists the types in the original mutual block. `numNested` counts the auxiliary types
    * introduced while checking nested occurrences.
    */
  case Inductive(
      sig: Signature,
      numParams: Int,
      numIndices: Int,
      all: List[Name],
      ctors: List[Name],
      numNested: Int,
      isRec: Boolean,
      info: InductiveInfo
  )

  /** The `index`-th constructor of `induct`. */
  case Constructor(sig: Signature, induct: Name, index: Int, numParams: Int, numFields: Int)

  /** With `k`, the recursor can treat a proof as the sole constructor when their types agree. */
  case Recursor(
      sig: Signature,
      all: List[Name],
      numParams: Int,
      numIndices: Int,
      numMotives: Int,
      numMinors: Int,
      rules: List[RecursorRule],
      k: Boolean
  )

  def sig: Signature

  def name: Name = sig.name

  /** Supply one level per universe parameter. `zip` silently drops unmatched entries. */
  private[kernel] def at(levels: List[Level])(e: Expr): Expr =
    if !e.info.hasLevelParams then e
    else e.instantiateLevels(sig.levelParams.zip(levels).toMap)

  /** The type of this constant at the universe levels `levels`, one for each parameter. */
  private[kernel] def typeAt(levels: List[Level]): Expr = at(levels)(sig.tpe)

  /** Higher priorities unfold first. Theorems and definitions marked opaque have lowest priority.
    */
  private[kernel] def unfoldPriority: Long = this match
    case Definition(_, _, Hints.Abbrev)          => Long.MaxValue
    case Definition(_, _, Hints.Regular(height)) => height
    case _                                       => -1

  /** An opaque constant has a checked body that definitional equality cannot unfold. */
  private[kernel] def unfolding: Option[Expr] = this match
    case Definition(_, value, _) => Some(value)
    case Theorem(_, value)       => Some(value)
    case _                       => None
end Constant

object Constant:
  extension (ind: Inductive)
    private[kernel] def hasProjections: Boolean = ind.info match
      case InductiveInfo.Explicit(flags) => flags.hasProjections
      case InductiveInfo.Legacy(_)       => ind.ctors.sizeIs == 1

    private[kernel] def hasEta: Boolean = ind.info match
      case InductiveInfo.Explicit(flags) => flags.hasEta
      case InductiveInfo.Legacy(_) => ind.numIndices == 0 && !ind.isRec && ind.ctors.sizeIs == 1

    /** Lean 4.36 allows even small recursors to compute. */
    private[kernel] def permitsRecursorReduction: Boolean = ind.info match
      case InductiveInfo.Explicit(flags) => flags.hasLargeElim
      case InductiveInfo.Legacy(_)       => true

  extension (rec: Recursor)
    /** All rules take the parameters, motives and minor premises. Indices precede the major premise
      * in the recursor type but drop out of the reduct.
      */
    private[kernel] def numShared: Int = rec.numParams + rec.numMotives + rec.numMinors
    private[kernel] def majorIndex: Int = rec.numShared + rec.numIndices

  /** Constants checked directly from their declarations. */
  type Plain = Axiom | Definition | Theorem | Opaque
end Constant
