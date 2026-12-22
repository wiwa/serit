package serit.kernel

import Expr.{const as _, *}
import Fixture.*

class ReduceSuite extends ReduceChecks(Fixture.current)
class LegacyReduceSuite extends ReduceChecks(Fixture.env)

abstract class ReduceChecks(baseEnv: Env) extends Fixture.Checks(baseEnv):
  private def reduced(e: Expr): Check[Expr] = run(Fixture.reduced(e))

  /** `f` applied `major` times to `a`, by recursion on `major`. */
  private def iterated(major: Expr): Expr =
    val (n, sofar) = (local("n", nat), local("sofar", capA))
    val motive = Expr.lams(Vector(n), capA)
    val step = Expr.lams(Vector(n, sofar), App(f, sofar))
    Expr.const(Name("Nat", "rec"), Level(1)).applyTo(List(motive, a, step, major))

  test("a function applied to arguments takes them in"):
    val (x, y) = (local("x", capA), local("y", capA))
    val first = Expr.lams(Vector(x, y), x)
    assertEquals(reduced(first.applyTo(List(a, b))), Right(a))
    assertEquals(reduced(App(first, a)), Right(Expr.lams(Vector(y), a)))
    assertEquals(reduced(Expr.lams(Vector(x), f).applyTo(List(a, b))), Right(App(f, b)))

  test("a let puts its value in place"):
    assertEquals(reduced(Let(Name("x"), capA, a, App(f, BVar(0)))), Right(App(f, a)))

  test("a definition unfolds, at the universe levels given"):
    assertEquals(reduced(App(idA, a)), Right(a))
    assertEquals(reduced(Expr.const(Name("id"), Level(1)).applyTo(List(capA, a))), Right(a))

  test("an opaque constant and an axiom stay as they are"):
    assertEquals(reduced(secret), Right(secret))
    assertEquals(reduced(App(f, a)), Right(App(f, a)))

  test("a recursor takes the rule of its major premise's constructor"):
    assertEquals(reduced(iterated(zero)), Right(a))
    // Weak head reduction can leave the recursive call under f unevaluated.
    reduced(iterated(App(succ, zero))) match
      case Right(App(head, rest)) =>
        assertEquals(head, f)
        assertEquals(reduced(rest), Right(a))
      case other => fail(s"not one step of the recursion: $other")

  test("a recursor sees the constructor of a number literal"):
    assertEquals(reduced(iterated(lit(0))), Right(a))
    assertEquals(reduced(iterated(lit(2))), Right(App(f, iterated(lit(1)))))

  test("a recursor waits for a major premise that is not a constructor"):
    val n = local("n", nat)
    assertEquals(reduced(iterated(n)), Right(iterated(n)))

  test("a projection takes the field of a constructor"):
    assertEquals(reduced(Proj(Name("Prod"), 0, pair)), Right(a))
    assertEquals(reduced(Proj(Name("Prod"), 1, pair)), Right(zero))
    val p = local("p", prod.applyTo(List(capA, nat)))
    assertEquals(reduced(Proj(Name("Prod"), 0, p)), Right(Proj(Name("Prod"), 0, p)))

  test("arithmetic on numbers is computed, through definitions too"):
    val add = const("Nat", "add")
    assertEquals(reduced(add.applyTo(List(lit(2), lit(3)))), Right(lit(5)))
    assertEquals(reduced(App(succ, lit(2))), Right(lit(3)))
    assertEquals(reduced(two), Right(lit(2)))
    assertEquals(reduced(add.applyTo(List(two, two))), Right(lit(4)))

  test("arithmetic waits for arguments that are not numbers"):
    val n = local("n", nat)
    val sum = const("Nat", "add").applyTo(List(n, lit(1)))
    assertEquals(reduced(sum), Right(sum))
end ReduceChecks
