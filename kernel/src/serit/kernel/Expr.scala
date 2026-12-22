package serit.kernel

import java.util.HexFormat

import scala.annotation.tailrec
import scala.collection.immutable.ArraySeq
import scala.collection.mutable
import scala.util.hashing.MurmurHash3

enum Literal derives CanEqual:
  /** The public factory [[Literal.nat]] rejects negative values. */
  case Nat private[kernel] (value: BigInt)
  case Str(value: String)
  case Bytes(value: ArraySeq[Byte])

object Literal:
  def nat(n: BigInt): Option[Literal] = Option.when(n >= 0)(Nat(n))

/** A term of Lean's type theory.
  *
  * Bound variables use de Bruijn indices. `BVar(0)` refers to the nearest enclosing binder.
  * Equality ignores binder names, which are kept for diagnostics.
  */
enum Expr(private[kernel] val info: Info) derives CanEqual:
  /** Callers must supply an index from 0 through [[Expr.MaxBVarIndex]], inclusive. */
  case BVar(index: Int) extends Expr(Info(index, reach = index + 1))

  /** A hypothesis `name : tpe` introduced when opening a binder. Only the fresh `id` determines
    * equality, so variables from different checks must stay separate.
    */
  case FVar private[kernel] (id: Long, name: Name, tpe: Expr)
      extends Expr(Info(MurmurHash3.mix(1, id.toInt), hasFVars = true))
  case Sort(level: Level) extends Expr(Info(level.hashCode, hasLevelParams = level.hasParams))
  case Const(name: Name, levels: List[Level])
      extends Expr(
        Info(31 * name.hashCode + levels.hashCode, hasLevelParams = levels.exists(_.hasParams))
      )
  case App(fn: Expr, arg: Expr) extends Expr(Info.join(2, fn.info, arg.info))
  case Lam(name: Name, domain: Expr, body: Expr)
      extends Expr(Info.join(3, domain.info, body.info.underBinder))
  case Pi(name: Name, domain: Expr, body: Expr)
      extends Expr(Info.join(4, domain.info, body.info.underBinder))
  case Let(name: Name, tpe: Expr, value: Expr, body: Expr)
      extends Expr(Info.join(5, tpe.info, Info.join(6, value.info, body.info.underBinder)))
  case Lit(value: Literal) extends Expr(Info(value.hashCode))

  /** Field indices start at zero and exclude the parameters of `typeName`. */
  case Proj(typeName: Name, index: Int, struct: Expr)
      extends Expr(Info.join(31 * typeName.hashCode + index, struct.info, struct.info))

  override def hashCode: Int = info.hash

  /** Structural equality up to binder names. Identity and the stored summary settle most
    * comparisons without walking the terms.
    */
  override def equals(other: Any): Boolean = other match
    case that: Expr => (this eq that) || (info == that.info && Comparison().sameParts(this, that))
    case _          => false

  /** A closed term has no loose bound variables. It may contain `FVar`s. */
  def isClosed: Boolean = info.reach == 0

  /** This term applied to `args` in order. */
  def applyTo(args: Iterable[Expr]): Expr = args.foldLeft(this)(App(_, _))

  /** Both `f a b` and a bare `f` have head `f`. */
  @tailrec final def head: Expr = this match
    case App(fn, _) => fn.head
    case _          => this

  /** The arguments of `f a b` are `List(a, b)`. */
  def args: List[Expr] =
    @tailrec def go(e: Expr, args: List[Expr]): List[Expr] = e match
      case App(fn, arg) => go(fn, arg :: args)
      case _            => args
    go(this, Nil)

  def exists(p: Expr => Boolean): Boolean =
    // The predicate can see a shared node repeatedly. Only the first visit descends into it.
    val seen = mutable.HashSet.empty[Occurrence]
    def go(e: Expr): Boolean = p(e) || (e match
      case BVar(_) | FVar(_, _, _) | Sort(_) | Const(_, _) | Lit(_) => false
      case _ if !seen.add(Occurrence(e, 0))                         => false
      case App(fn, arg)                                             => go(fn) || go(arg)
      case Lam(_, domain, body)                                     => go(domain) || go(body)
      case Pi(_, domain, body)                                      => go(domain) || go(body)
      case Let(_, tpe, value, body) => go(tpe) || go(value) || go(body)
      case Proj(_, _, struct)       => go(struct))
    go(this)

  /** Pass each child and its binder depth to `f`. Reuse this node if all children retain their
    * identity, so that substitution preserves sharing.
    *
    * Inlining here and in [[rewrite]] avoids a function call per node during substitution.
    */
  private inline def mapChildren(depth: Int)(inline f: (Expr, Int) => Expr): Expr = this match
    case App(fn, arg) =>
      val (fn2, arg2) = (f(fn, depth), f(arg, depth))
      if (fn2 eq fn) && (arg2 eq arg) then this else App(fn2, arg2)
    case Lam(name, domain, body) =>
      val (domain2, body2) = (f(domain, depth), f(body, depth + 1))
      if (domain2 eq domain) && (body2 eq body) then this else Lam(name, domain2, body2)
    case Pi(name, domain, body) =>
      val (domain2, body2) = (f(domain, depth), f(body, depth + 1))
      if (domain2 eq domain) && (body2 eq body) then this else Pi(name, domain2, body2)
    case Let(name, tpe, value, body) =>
      val (tpe2, value2, body2) = (f(tpe, depth), f(value, depth), f(body, depth + 1))
      if (tpe2 eq tpe) && (value2 eq value) && (body2 eq body) then this
      else Let(name, tpe2, value2, body2)
    case Proj(typeName, index, struct) =>
      val struct2 = f(struct, depth)
      if struct2 eq struct then this else Proj(typeName, index, struct2)
    case _ => this

  /** A replacement from `at` stops descent at that node. Otherwise rewrite the children and
    * remember the result on long traversals. Expanding a shared graph as a tree can take
    * exponential time.
    *
    * Set `depthMatters = false` only if the same node can reuse its result under any number of
    * binders. The callback still receives the actual depth.
    */
  private inline def rewrite(depthMatters: Boolean = true)(
      inline at: (Expr, Int) => Option[Expr]
  ): Expr =
    lazy val done = mutable.HashMap.empty[Occurrence, Expr]
    var steps = 0
    def go(e: Expr, depth: Int): Expr = at(e, depth).getOrElse:
      e match
        case BVar(_) | FVar(_, _, _) | Sort(_) | Const(_, _) | Lit(_) => e
        case _                                                        =>
          steps += 1
          if steps < Expr.StepsBeforeSharing then e.mapChildren(depth)(go(_, _))
          else
            val key = Occurrence(e, if depthMatters then depth else 0)
            done.get(key) match
              case Some(result) => result
              case None         =>
                val result = e.mapChildren(depth)(go(_, _))
                done(key) = result
                result
    go(this, 0)
  end rewrite

  /** Replace outermost matches of `f`, leaving each replacement intact. */
  def replace(f: Expr => Option[Expr]): Expr = rewrite(depthMatters = false)((e, _) => f(e))

  /** Like [[replace]], with an explicit failure for a replacement that cannot be made. */
  private[kernel] def replaceChecked(f: Expr => Check[Option[Expr]]): Check[Expr] =
    val done = mutable.HashMap.empty[Occurrence, Expr]
    def go(e: Expr): Check[Expr] =
      f(e).flatMap:
        case Some(replacement) => Right(replacement)
        case None              =>
          e match
            case BVar(_) | FVar(_, _, _) | Sort(_) | Const(_, _) | Lit(_) => Right(e)
            case _ => Check.cached(done, Occurrence(e, 0))(children(e))

    def children(e: Expr): Check[Expr] = e match
      case App(fn, arg) =>
        for
          fn2 <- go(fn)
          arg2 <- go(arg)
        yield if (fn2 eq fn) && (arg2 eq arg) then e else App(fn2, arg2)
      case Lam(name, domain, body) =>
        for
          domain2 <- go(domain)
          body2 <- go(body)
        yield if (domain2 eq domain) && (body2 eq body) then e else Lam(name, domain2, body2)
      case Pi(name, domain, body) =>
        for
          domain2 <- go(domain)
          body2 <- go(body)
        yield if (domain2 eq domain) && (body2 eq body) then e else Pi(name, domain2, body2)
      case Let(name, tpe, value, body) =>
        for
          tpe2 <- go(tpe)
          value2 <- go(value)
          body2 <- go(body)
        yield
          if (tpe2 eq tpe) && (value2 eq value) && (body2 eq body) then e
          else Let(name, tpe2, value2, body2)
      case Proj(typeName, index, struct) =>
        go(struct).map(struct2 => if struct2 eq struct then e else Proj(typeName, index, struct2))
      case _ => Right(e)
    go(this)
  end replaceChecked

  /** Supply closed arguments in binder order, outermost first. The last replaces `BVar(0)`. Closed
    * arguments need no index shifting under additional binders.
    */
  def instantiate(args: IndexedSeq[Expr]): Expr =
    if args.isEmpty then this
    else
      rewrite(): (e, depth) =>
        e match
          case _ if e.info.reach <= depth                 => Some(e)
          case BVar(index) if index - depth < args.length =>
            Some(args(args.length - 1 - (index - depth)))
          case BVar(index) => Some(BVar(index - args.length))
          case _           => None

  def instantiate(arg: Expr): Expr = instantiate(IndexedSeq(arg))

  /** Bind the free variables, outermost first. For a closed term `e`,
    * `e.abstractOver(fvars).instantiate(fvars)` recovers `e`.
    */
  def abstractOver(fvars: IndexedSeq[FVar]): Expr =
    if fvars.isEmpty then this
    else
      rewrite(): (e, depth) =>
        e match
          case _ if !e.info.hasFVars => Some(e)
          case _: FVar               =>
            Some(fvars.lastIndexOf(e) match
              case -1 => e
              case i  => BVar(depth + fvars.length - 1 - i))
          case _ => None

  def instantiateLevels(subst: Map[Name, Level]): Expr =
    if subst.isEmpty then this
    else
      rewrite(depthMatters = false): (e, _) =>
        e match
          case _ if !e.info.hasLevelParams => Some(e)
          case Sort(level)                 => Some(Sort(level.instantiate(subst)))
          case Const(name, levels)         => Some(Const(name, levels.map(_.instantiate(subst))))
          case _                           => None

  override def toString: String = show(depth = 8)

  /** Limit diagnostic depth because printing a shared term in full can take exponential space. */
  private def show(depth: Int): String =
    def sub(e: Expr) = e.show(depth - 1)
    if depth == 0 then "…"
    else
      this match
        case BVar(index)               => s"#$index"
        case FVar(_, name, _)          => name.toString
        case Sort(level)               => s"Sort $level"
        case Const(name, _)            => name.toString
        case App(_, _)                 => (head :: args).map(sub).mkString("(", " ", ")")
        case Lam(name, domain, body)   => s"(fun $name : ${sub(domain)} => ${sub(body)})"
        case Pi(name, domain, body)    => s"(($name : ${sub(domain)}) -> ${sub(body)})"
        case Let(name, _, value, body) => s"(let $name := ${sub(value)}; ${sub(body)})"
        case Lit(Literal.Nat(n))       => n.toString
        case Lit(Literal.Bytes(data))  => s"ByteArray(0x${HexFormat.of().formatHex(data.toArray)})"
        case Lit(Literal.Str(s))       => s"\"$s\""
        case Proj(_, index, struct)    => s"${sub(struct)}.$index"
    end if
  end show
end Expr

object Expr:
  val Prop: Expr = Sort(Level.Zero)

  val MaxBVarIndex: Int = Info.MaxReach - 1

  /** Delay allocating the memo table for short rewrites and comparisons. Any fixed threshold bounds
    * the extra work before memoisation starts.
    */
  private[kernel] inline val StepsBeforeSharing = 64

  def const(name: Name, levels: Level*): Expr = Const(name, levels.toList)

  /** `body` closed over `fvars` by one binder each, outermost first. */
  private def bind(mk: (Name, Expr, Expr) => Expr)(fvars: IndexedSeq[FVar], body: Expr): Expr =
    fvars.indices.foldRight(body.abstractOver(fvars)): (i, inner) =>
      mk(fvars(i).name, fvars(i).tpe.abstractOver(fvars.take(i)), inner)

  /** The function type `(fvars...) -> body`. */
  def pis(fvars: IndexedSeq[FVar], body: Expr): Expr = bind(Pi(_, _, _))(fvars, body)

  /** The function `fun fvars... => body`. */
  def lams(fvars: IndexedSeq[FVar], body: Expr): Expr = bind(Lam(_, _, _))(fvars, body)
end Expr

/** `f a b` matches `Apps(f, List(a, b))`, and a bare `f` matches `Apps(f, Nil)`. */
private[kernel] object Apps:
  def unapply(e: Expr): (Expr, List[Expr]) = (e.head, e.args)

/** Two independently built copies of a term can each share subterms internally. Remembering pairs
  * avoids comparing the same two nodes once for every path to them.
  */
private final class Comparison:
  import Expr.*

  private var steps = 0
  private lazy val equalPairs = mutable.HashSet.empty[Comparison.Pair]

  private def same(a: Expr, b: Expr): Boolean = (a eq b) || (a.info == b.info && sameParts(a, b))

  def sameParts(a: Expr, b: Expr): Boolean = (a, b) match
    case (BVar(i), BVar(j))             => i == j
    case (FVar(x, _, _), FVar(y, _, _)) => x == y
    case (Sort(x), Sort(y))             => x == y
    case (Const(x, ls), Const(y, ks))   => x == y && ls == ks
    case (Lit(x), Lit(y))               => x == y
    case _                              =>
      steps += 1
      if steps < StepsBeforeSharing then sameCompound(a, b)
      else
        val pair = Comparison.Pair(a, b)
        if equalPairs(pair) then true
        else
          val equal = sameCompound(a, b)
          if equal then equalPairs += pair
          equal

  private def sameCompound(a: Expr, b: Expr): Boolean = (a, b) match
    case (App(f, x), App(g, y))             => same(f, g) && same(x, y)
    case (Lam(_, d, x), Lam(_, e, y))       => same(d, e) && same(x, y)
    case (Pi(_, d, x), Pi(_, e, y))         => same(d, e) && same(x, y)
    case (Let(_, t, v, x), Let(_, u, w, y)) => same(t, u) && same(v, w) && same(x, y)
    case (Proj(s, i, x), Proj(t, j, y))     => s == t && i == j && same(x, y)
    case _                                  => false
end Comparison

private object Comparison:
  /** Keys use object identity to avoid invoking structural equality recursively. */
  final class Pair(val a: Expr, val b: Expr):
    override def hashCode: Int = 31 * System.identityHashCode(a) + System.identityHashCode(b)
    override def equals(that: Any): Boolean = that match
      case pair: Pair => (pair.a eq a) && (pair.b eq b)
      case _          => false

/** Traversal key. Identity makes lookup cheap. Depth distinguishes occurrences where the same bound
  * variable index can refer to different binders.
  */
private[kernel] final class Occurrence(val e: Expr, val depth: Int):
  override def hashCode: Int = 31 * e.hashCode + depth
  override def equals(that: Any): Boolean = that match
    case key: Occurrence => (key.e eq e) && key.depth == depth
    case _               => false

/** A term's cached hash, reach and flags for free variables and universe parameters.
  *
  * Reach counts the enclosing binders needed to bind all loose variables. A closed term has reach 0
  * and `BVar(i)` has reach `i + 1`.
  */
private[kernel] opaque type Info = Long

private[kernel] object Info:
  given CanEqual[Info, Info] = CanEqual.derived

  private inline val ReachShift = 32
  private inline val ReachMask = 0x1fffffffL
  private inline val FVarsBit = 1L << 62
  private inline val LevelParamsBit = 1L << 61

  /** The greatest reach that fits in the summary. */
  inline val MaxReach = 0x1fffffff

  def apply(
      hash: Int,
      reach: Int = 0,
      hasFVars: Boolean = false,
      hasLevelParams: Boolean = false
  ): Info =
    require(reach >= 0 && reach <= MaxReach, "a bound variable index is out of range")
    (hash & 0xffffffffL) | (reach.toLong << ReachShift)
      | (if hasFVars then FVarsBit else 0L) | (if hasLevelParams then LevelParamsBit else 0L)

  /** The seed distinguishes node kinds that have the same children. */
  def join(seed: Int, a: Info, b: Info): Info =
    val hash = MurmurHash3.finalizeHash(MurmurHash3.mix(MurmurHash3.mix(seed, a.hash), b.hash), 2)
    Info(hash, a.reach.max(b.reach)) | ((a | b) & (FVarsBit | LevelParamsBit))

  extension (i: Info)
    def hash: Int = i.toInt
    def reach: Int = ((i >>> ReachShift) & ReachMask).toInt
    def hasFVars: Boolean = (i & FVarsBit) != 0
    def hasLevelParams: Boolean = (i & LevelParamsBit) != 0

    /** Each enclosing binder reduces the reach by one until the term is closed. */
    def underBinder: Info =
      if i.reach == 0 then i else i - (1L << ReachShift)
end Info
