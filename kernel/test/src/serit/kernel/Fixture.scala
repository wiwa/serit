package serit.kernel

import java.util.concurrent.atomic.AtomicLong

import DefEq.isDefEq
import Expr.*
import Infer.check
import Reduce.whnf

/** Shared test environment. `h1` and `h2` prove the same proposition `P`. The axioms `a` and `b`
  * are distinct elements of `A`. The structure `One` has no fields and `Prod` has two.
  */
object Fixture:
  private val ids = AtomicLong(1L << 40)

  /** Start test IDs well above the range used by fresh variables during checking. */
  def local(name: String, tpe: Expr): FVar = FVar(ids.incrementAndGet(), Name(name), tpe)

  def const(name: String*): Expr = Expr.const(Name(name*))
  def lit(n: Int): Expr = Lit(Literal.Nat(n))
  def arrow(domain: Expr, result: Expr): Expr = Pi(Name("x"), domain, result)

  val tpe: Expr = Sort(Level(1))
  val u: Level = Level.Param(Name("u"))
  val v: Level = Level.Param(Name("v"))

  val (nat, zero, succ) = (const("Nat"), const("Nat", "zero"), const("Nat", "succ"))
  val (one, prod, prodMk) = (const("One"), const("Prod"), const("Prod", "mk"))
  val (capA, a, b, f) = (const("A"), const("a"), const("b"), const("f"))
  val (h1, h2) = (const("h1"), const("h2"))
  val (two, idA, secret) = (const("two"), const("idA"), const("secret"))

  /** `Prod.mk A Nat a 0`. */
  val pair: Expr = prodMk.applyTo(List(capA, nat, a, zero))

  val natDecl: InductiveDecl = InductiveDecl(
    Nil,
    0,
    List(
      InductiveType(
        Name("Nat"),
        tpe,
        List(Name("Nat", "zero") -> nat, Name("Nat", "succ") -> arrow(nat, nat))
      )
    )
  )

  private val oneDecl =
    InductiveDecl(Nil, 0, List(InductiveType(Name("One"), tpe, List(Name("One", "mk") -> one))))

  private val prodDecl =
    val (alpha, beta) = (local("α", tpe), local("β", tpe))
    val (fst, snd) = (local("fst", alpha), local("snd", beta))
    val mk = Expr.pis(Vector(alpha, beta, fst, snd), prod.applyTo(List(alpha, beta)))
    val family = Expr.pis(Vector(alpha, beta), tpe)
    InductiveDecl(Nil, 2, List(InductiveType(Name("Prod"), family, List(Name("Prod", "mk") -> mk))))

  private def axiom(name: Name, tpe: Expr): Decl =
    Decl.Plain(Constant.Axiom(Signature(name, Nil, tpe)))

  private def definition(name: String, tpe: Expr, value: Expr): Decl =
    Decl.Plain(Constant.Definition(Signature(Name(name), Nil, tpe), value, Hints.Regular(1)))

  /** `id.{u} : (α : Sort u) → α → α`. */
  private val identity: Decl =
    val alpha = local("α", Sort(u))
    val x = local("x", alpha)
    val sig = Signature(Name("id"), List(Name("u")), Expr.pis(Vector(alpha, x), alpha))
    Decl.Plain(Constant.Definition(sig, Expr.lams(Vector(alpha, x), x), Hints.Regular(1)))

  private val plain: List[Decl] =
    val x = local("x", capA)
    List(
      axiom(Name("P"), Prop),
      axiom(Name("h1"), const("P")),
      axiom(Name("h2"), const("P")),
      axiom(Name("A"), tpe),
      axiom(Name("a"), capA),
      axiom(Name("b"), capA),
      axiom(Name("f"), arrow(capA, capA)),
      axiom(Name("Nat", "add"), arrow(nat, arrow(nat, nat))),
      definition("two", nat, App(succ, App(succ, zero))),
      definition("idA", arrow(capA, capA), Expr.lams(Vector(x), x)),
      Decl.Plain(Constant.Opaque(Signature(Name("secret"), Nil, capA), a)),
      identity
    )
  end plain

  /** Fail setup immediately if a fixture declaration fails to check. */
  private def broken(error: KernelError): Nothing =
    throw AssertionError(s"the fixture is not valid: $error") // scalafix:ok

  def added(env: Env, declaration: Decl): Env =
    env.add(Iterator(Right(declaration)), threads = 1) match
      case Right(next) => next
      case Left(error) => broken(error)

  def withFlags(decl: InductiveDecl, flags: InductiveFlags): InductiveDecl =
    decl.copy(types = decl.types.map(_.copy(flags = Some(flags))))

  /** Use the generated constants as the export's copy when building a valid fixture. */
  def inductive(env: Env, decl: InductiveDecl): Env =
    Checker.run(env.stated, decl.levelParams)(Inductive.constants(decl)) match
      case Right(generated) => added(env, Decl.Inductive(decl, generated))
      case Left(error)      => broken(error)

  /** Tests of inferred features use the Lean 4.36 rules. */
  val empty: Env = Env.empty(Rules.Lean436)

  val env: Env =
    val types = List(natDecl, oneDecl, prodDecl).foldLeft(empty)(inductive)
    plain.foldLeft(types)(added)

  /** The same declarations with explicit features, including structures with eta. */
  val current: Env =
    val large = InductiveFlags(hasLargeElim = true)
    val structure = large.copy(hasProjections = true, hasEta = true)
    val numbers = inductive(Env.empty(Rules.Lean438), withFlags(natDecl, large))
    val unit = inductive(numbers, withFlags(oneDecl, structure))
    val types = inductive(unit, withFlags(prodDecl, structure))
    plain.foldLeft(types)(added)

  /** Require test terms to pass the usual typing rules before reduction or comparison. */
  def checked(e: Expr)(using Checker): Check[Checked] = check(e).map(_.term)

  def checkedType(e: Expr)(using Checker): Check[Expr] = check(e).map(_.tpe)

  def equal(t: Expr, s: Expr)(using Checker): Check[Boolean] =
    for
      lhs <- checked(t)
      rhs <- checked(s)
      equal <- isDefEq(lhs, rhs)
    yield equal

  def reduced(e: Expr)(using Checker): Check[Expr] = checked(e).flatMap(whnf)

  /** Run the same judgement tests with either set of inductive declarations. */
  abstract class Checks(protected val base: Env) extends munit.FunSuite:
    protected def run[A](body: Checker ?=> Check[A]): Check[A] =
      Checker.run(base.stated, List(Name("u"), Name("v")))(body)
end Fixture
