package serit.kernel

import Expr.{const as _, *}
import Fixture.*

class DefEqSuite extends DefEqChecks(Fixture.current)
class LegacyDefEqSuite extends DefEqChecks(Fixture.env)

abstract class DefEqChecks(baseEnv: Env) extends Fixture.Checks(baseEnv):
  /** Whether `t` and `s` are found equal, asked in both orders. */
  private def equal(t: Expr, s: Expr)(using munit.Location): Boolean =
    val (one, other) = (run(Fixture.equal(t, s)), run(Fixture.equal(s, t)))
    assertEquals(one, other, s"the answer for $t and $s depends on their order")
    one match
      case Right(result) => result
      case Left(error)   => fail(s"could not compare $t and $s: $error")

  private val x = local("x", capA)

  private val huge = const("Nat", "pow").applyTo(List(lit(2), Lit(Literal.Nat(BigInt(1) << 40))))
  private val numbers =
    val pow = Signature(Name("Nat", "pow"), Nil, arrow(nat, arrow(nat, nat)))
    added(base, Decl.Plain(Constant.Axiom(pow)))

  private def unary(name: String, body: Expr, height: Long): Decl =
    val sig = Signature(Name(name), Nil, arrow(nat, nat))
    Decl.Plain(Constant.Definition(sig, Lam(Name("n"), nat, body), Hints.Regular(height)))

  private def repeat(result: Expr, base: Expr, level: Level): Expr =
    val motive = Lam(Name("n"), nat, result)
    val step = Lam(Name("n"), nat, Lam(Name("x"), result, BVar(0)))
    Expr.const(Name("Nat", "rec"), level).applyTo(List(motive, base, step, huge))

  test("proof irrelevance can decide equality without evaluating a proof"):
    val proof = repeat(const("P"), h1, Level.Zero)
    assertEquals(
      Checker.run(numbers.stated, Nil)(reduced(proof)),
      Left(KernelError.TooLarge("Nat.pow"))
    )
    assertEquals(Checker.run(numbers.stated, Nil)(Fixture.equal(proof, h2)), Right(true))

  test("an argument passed along a chain of calls can disappear before comparison"):
    val drop = unary("drop", zero, height = 1)
    val forward = unary("forward", App(const("drop"), App(succ, BVar(0))), height = 2)
    val env = added(added(numbers, drop), forward)
    def call(n: Expr) = App(const("forward"), n)
    assertEquals(Checker.run(env.stated, Nil)(Fixture.equal(call(huge), call(zero))), Right(true))

  test("a function ignoring an argument can itself be expensive to evaluate"):
    val w = Level.Param(Name("w"))
    val base = Let(Name("α"), Sort(Level.Succ(w)), Sort(w), zero)
    val sig = Signature(Name("costly"), List(Name("w")), arrow(nat, nat))
    val body = Lam(Name("n"), nat, repeat(nat, base, Level(1)))
    val env = added(numbers, Decl.Plain(Constant.Definition(sig, body, Hints.Regular(1))))
    def call(level: Level, n: Expr) = App(Expr.const(sig.name, level), n)
    val lhs = call(Level.Max(u, v), lit(0))
    for level <- List(Level.Max(u, v), Level.Max(v, u)) do
      val result = Checker.run(env.stated, List(Name("u"), Name("v"))):
        Fixture.equal(lhs, call(level, zero))
      assertEquals(result, Right(true))

  test("terms equal up to reduction are equal"):
    assert(equal(App(idA, a), a))
    assert(equal(App(f, App(idA, a)), App(f, a)))
    assert(equal(Let(Name("x"), capA, a, App(f, BVar(0))), App(f, a)))
    assert(equal(Proj(Name("Prod"), 0, pair), a))

  test("different constants are different, and an opaque constant is not its value"):
    assert(!equal(a, b))
    assert(!equal(App(f, a), App(f, b)))
    assert(!equal(App(idA, a), b))
    assert(!equal(secret, a))

  test("functions are equal when their bodies are, whatever their binders are called"):
    val y = local("y", capA)
    assert(equal(Expr.lams(Vector(x), App(idA, x)), Expr.lams(Vector(y), y)))
    assert(equal(Expr.pis(Vector(x), capA), Expr.pis(Vector(y), capA)))
    assert(!equal(Expr.lams(Vector(x), a), Expr.lams(Vector(x), b)))
    assert(!equal(arrow(capA, capA), arrow(nat, capA)))

  test("a function is equal to its eta expansion"):
    assert(equal(Expr.lams(Vector(x), App(f, x)), f))
    assert(equal(Expr.lams(Vector(x), App(idA, x)), idA))
    assert(!equal(Expr.lams(Vector(x), App(f, App(f, x))), f))

  test("two proofs of one proposition are equal, two elements of a type are not"):
    assert(equal(h1, h2))
    assert(!equal(a, b))
    assert(!equal(h1, a))

  test("two elements of a type with one constructor and no fields are equal"):
    assert(equal(local("x", one), local("y", one)))
    assert(equal(local("x", one), const("One", "mk")))
    assert(!equal(local("x", nat), local("y", nat)))

  test("a structure is equal to its constructor applied to its projections"):
    val p = local("p", prod.applyTo(List(capA, nat)))
    val fields = List(Proj(Name("Prod"), 0, p), Proj(Name("Prod"), 1, p))
    assert(equal(prodMk.applyTo(List(capA, nat) ++ fields), p))
    assert(!equal(prodMk.applyTo(List(capA, nat) ++ fields.take(1) :+ zero), p))

  test("a number literal is equal to the constructors it stands for"):
    assert(equal(lit(0), zero))
    assert(equal(lit(3), App(succ, lit(2))))
    assert(equal(lit(2), App(succ, App(succ, zero))))
    assert(equal(two, lit(2)))
    assert(equal(const("Nat", "add").applyTo(List(lit(2), lit(2))), lit(4)))
    assert(!equal(lit(2), lit(3)))
    assert(!equal(App(succ, local("n", nat)), zero))

  test("the successors of equal numbers are equal"):
    val n = local("n", nat)
    assert(equal(App(succ, n), App(succ, n)))
    assert(!equal(App(succ, n), App(succ, local("m", nat))))
    assert(!equal(App(succ, n), n))

  test("sorts are equal when their levels mean the same"):
    assert(equal(Sort(Level.Max(u, v)), Sort(Level.Max(v, u))))
    assert(equal(Sort(Level.Succ(Level.Max(u, v))), Sort(Level.Max(Level.Succ(u), Level.Succ(v)))))
    assert(equal(Sort(Level.IMax(u, Level.Zero)), Prop))
    assert(!equal(Sort(u), Sort(v)))
    assert(!equal(Sort(Level.IMax(u, v)), Sort(Level.Max(u, v))))

  test("a constant at different universe levels is not one constant"):
    val id = Name("id")
    assert(equal(Expr.const(id, Level.Max(u, v)), Expr.const(id, Level.Max(v, u))))
    assert(!equal(Expr.const(id, u), Expr.const(id, v)))
end DefEqChecks
