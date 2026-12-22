package serit.kernel

import scala.annotation.tailrec

/** A universe level: a natural number that may depend on universe parameters. */
enum Level derives CanEqual:
  case Zero
  case Succ(pred: Level)
  case Max(lhs: Level, rhs: Level)

  /** A function type has level 0 when its codomain has level 0, and `max lhs rhs` otherwise. */
  case IMax(lhs: Level, rhs: Level)
  case Param(name: Name)

  def hasParams: Boolean = this match
    case Zero       => false
    case Param(_)   => true
    case Succ(pred) => pred.hasParams
    case Max(a, b)  => a.hasParams || b.hasParams
    case IMax(a, b) => a.hasParams || b.hasParams

  /** Whether every parameter of this level is one of `declared`. */
  def paramsAmong(declared: Set[Name]): Boolean = this match
    case Zero       => true
    case Param(p)   => declared(p)
    case Succ(pred) => pred.paramsAmong(declared)
    case Max(a, b)  => a.paramsAmong(declared) && b.paramsAmong(declared)
    case IMax(a, b) => a.paramsAmong(declared) && b.paramsAmong(declared)

  /** Substitution must reproduce Lean's syntax because generated recursors for nested types are
    * compared structurally with the export. For example, substituting `u := 0, v := 0` into
    * `List.{max u v}` must give `List.{0}`. Lean's `instantiate` in `level.cpp` simplifies a `max`
    * or `imax` only when a child changes.
    */
  def instantiate(subst: Map[Name, Level]): Level =
    def binary(a: Level, b: Level)(rebuilt: (Level, Level) => Level): Level =
      val (a2, b2) = (a.instantiate(subst), b.instantiate(subst))
      if (a2 eq a) && (b2 eq b) then this else rebuilt(a2, b2)
    this match
      case Zero       => this
      case Param(p)   => subst.getOrElse(p, this)
      case Succ(pred) =>
        val pred2 = pred.instantiate(subst)
        if pred2 eq pred then this else Succ(pred2)
      case Max(a, b)  => binary(a, b)(Level.max)
      case IMax(a, b) => binary(a, b)(Level.imax)

  /** Whether this level is at most `that` under every assignment of the parameters.
    *
    * Lean 4.36 misses `max u (imax u v) = max u v`. Splitting on `v = 0` proves it. Like Lean 4.38,
    * serit compares levels for all assignments. Splitting can take exponential time in the number
    * of parameters under `imax`.
    */
  def <=(that: Level): Boolean = this == that || Level.leq(this, that, Set.empty, Set.empty)

  /** Whether the two levels are equal under every assignment of the parameters. */
  def ===(that: Level): Boolean = this == that || (this <= that && that <= this)

  /** Whether this level is always zero, so that its sort is `Prop`. */
  def isZero: Boolean = this <= Zero

  /** Whether this level is positive under every assignment. */
  def isNonZero: Boolean = Succ(Zero) <= this

  override def toString: String = this match
    case Zero       => "0"
    case Param(p)   => p.toString
    case Succ(pred) => s"($pred + 1)"
    case Max(a, b)  => s"(max $a $b)"
    case IMax(a, b) => s"(imax $a $b)"
end Level

object Level:
  /** Pointwise semantic equality of two universe instances of the same length. */
  def same(us: List[Level], vs: List[Level]): Boolean =
    us.length == vs.length && us.lazyZip(vs).forall(_ === _)

  def apply(n: Int): Level = Iterator.iterate(Zero)(Succ(_)).drop(n).next()

  /** Match Lean's `mk_max` for structural comparison. See [[Level.instantiate]]. */
  private def max(a: Level, b: Level): Level = (explicit(a), explicit(b)) match
    case (Some(m), Some(n)) => if m >= n then a else b
    case _                  =>
      if a == b || b == Zero then a
      else if a == Zero then b
      else if hasSide(b, a) then b
      else if hasSide(a, b) then a
      else
        val ((baseA, k), (baseB, l)) = (offset(a), offset(b))
        if baseA == baseB then (if k > l then a else b) else Max(a, b)

  private def hasSide(level: Level, side: Level): Boolean = level match
    case Max(x, y) => x == side || y == side
    case _         => false

  /** Match Lean's `mk_imax` for structural comparison. */
  private def imax(a: Level, b: Level): Level =
    if surelyPositive(b) then max(a, b)
    else if b == Zero then b
    else if a == Zero || a == Succ(Zero) then b
    else if a == b then a
    else IMax(a, b)

  /** `n`, if `level` is the number `n` written with `Succ` and `Zero`. */
  private def explicit(level: Level): Option[Int] = offset(level) match
    case (Zero, n) => Some(n)
    case _         => None

  /** `level` as `base + k`, where `base` is not a `Succ`. */
  private def offset(level: Level): (Level, Int) =
    @tailrec def go(level: Level, k: Int): (Level, Int) = level match
      case Succ(pred) => go(pred, k + 1)
      case other      => (other, k)
    go(level, 0)

  /** Whether `level` is positive by its form alone, as Lean's kernel judges it (`is_not_zero`). */
  private def surelyPositive(level: Level): Boolean = level match
    case Zero | Param(_) => false
    case Succ(_)         => true
    case Max(a, b)       => surelyPositive(a) || surelyPositive(b)
    case IMax(_, b)      => surelyPositive(b)

  /** The maximum of `const` and the terms `p + offset` in `params`, after resolving `imax`. */
  private final case class MaxPlus(const: Int, params: Map[Name, Int]):
    def succ: MaxPlus = MaxPlus(const + 1, params.view.mapValues(_ + 1).toMap)

    def max(that: MaxPlus): MaxPlus =
      val joined = that.params.foldLeft(params):
        case (acc, (p, k)) => acc.updated(p, acc.getOrElse(p, 0).max(k))
      MaxPlus(const.max(that.const), joined)

    def isZero: Boolean = const == 0 && params.isEmpty

    def isPositive: Boolean = const > 0 || params.values.exists(_ > 0)

    /** Setting all parameters to zero gives the minimum. */
    private def floor: Int = params.values.foldLeft(const)(_.max(_))

    /** `p + k` stays below `that` as `p` grows only if `that` has `p + k'` with `k <= k'`. */
    def <=(that: MaxPlus): Boolean =
      const <= that.floor && params.forall((p, k) => that.params.get(p).exists(k <= _))
  end MaxPlus

  /** `Left(p)` requests a case split on `p = 0` to resolve an `imax`. */
  private def maxPlus(level: Level, zero: Set[Name], positive: Set[Name]): Either[Name, MaxPlus] =
    level match
      case Zero                    => Right(MaxPlus(0, Map.empty))
      case Param(p) if zero(p)     => Right(MaxPlus(0, Map.empty))
      case Param(p) if positive(p) => Right(MaxPlus(0, Map(p -> 1)))
      case Param(p)                => Right(MaxPlus(0, Map(p -> 0)))
      case Succ(pred)              => maxPlus(pred, zero, positive).map(_.succ)
      case Max(a, b)               =>
        for x <- maxPlus(a, zero, positive); y <- maxPlus(b, zero, positive) yield x.max(y)
      case IMax(a, b) =>
        maxPlus(b, zero, positive).flatMap: y =>
          if y.isZero then Right(y)
          else if y.isPositive then maxPlus(a, zero, positive).map(_.max(y))
          else Left(y.params.keys.head)

  /** In the positive branch, write `p = q + 1` for an arbitrary natural `q`. [[maxPlus]] reuses the
    * name `p` for `q` on both sides of the inequality.
    */
  private def leq(a: Level, b: Level, zero: Set[Name], positive: Set[Name]): Boolean =
    val compared =
      for x <- maxPlus(a, zero, positive); y <- maxPlus(b, zero, positive) yield x <= y
    compared match
      case Right(result) => result
      case Left(p)       => leq(a, b, zero + p, positive) && leq(a, b, zero, positive + p)
end Level
