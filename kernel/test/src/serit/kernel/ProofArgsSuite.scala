package serit.kernel

import scala.collection.immutable.BitSet

import Expr.{const as _, *}
import Fixture.*

class ProofArgsSuite extends ProofArgsChecks(Fixture.current)
class LegacyProofArgsSuite extends ProofArgsChecks(Fixture.env)

abstract class ProofArgsChecks(baseEnv: Env) extends munit.FunSuite:
  private val prop = const("P")
  private val (g, d, dep) = (const("g"), const("d"), const("dep"))
  private def poly(level: Level) = Expr.const(Name("poly"), level)

  /** `g` and `d` have type `A → P → A`. The second argument of `dep : (p : Prop) → p → A` always
    * proves its first. In `poly.{u} : (α : Sort u) → α → A` that depends on `u`.
    */
  private val env: Env =
    val (x, h) = (local("x", capA), local("h", prop))
    val p = local("p", Prop)
    val alpha = local("α", Sort(u))
    val declarations = List[Constant.Plain](
      Constant.Axiom(Signature(Name("g"), Nil, Expr.pis(Vector(x, h), capA))),
      Constant.Definition(
        Signature(Name("d"), Nil, Expr.pis(Vector(x, h), capA)),
        Expr.lams(Vector(x, h), App(f, x)),
        Hints.Regular(1)
      ),
      Constant.Axiom(Signature(Name("dep"), Nil, Expr.pis(Vector(p, local("q", p)), capA))),
      Constant.Axiom(
        Signature(Name("poly"), List(Name("u")), Expr.pis(Vector(alpha, local("y", alpha)), capA))
      )
    ).map(constant => Right(Decl.Plain(constant)))
    baseEnv.add(declarations.iterator, threads = 1) match
      case Right(added) => added
      case Left(error)  => fail(s"the constants are not valid: $error")
  end env

  private def run[A](body: Checker ?=> Check[A]): Check[A] = Checker.run(env.stated, Nil)(body)

  private def places(name: String*): Check[BitSet] =
    run(constant(Name(name*)).flatMap(Infer.proofPlaces))

  private def equal(t: Expr, s: Expr)(using munit.Location): Boolean =
    val (one, other) = (run(Fixture.equal(t, s)), run(Fixture.equal(s, t)))
    assertEquals(one, other, s"the answer for $t and $s depends on their order")
    one match
      case Right(result) => result
      case Left(error)   => fail(s"could not compare $t and $s: $error")

  test("a constant takes a proof where its type has a binder that is a proposition"):
    assertEquals(places("g"), Right(BitSet(1)))
    assertEquals(places("d"), Right(BitSet(1)))
    assertEquals(places("f"), Right(BitSet.empty))
    assertEquals(places("Prod", "mk"), Right(BitSet.empty))
    assertEquals(places("two"), Right(BitSet.empty))

  test("the proposition may be an earlier argument"):
    assertEquals(places("dep"), Right(BitSet(1)))

  test("a type in a sort that is `Prop` only at some universe levels is not such a place"):
    assertEquals(places("poly"), Right(BitSet.empty))

  test("applications that differ only in the proofs they are given are equal"):
    assert(equal(g.applyTo(List(a, h1)), g.applyTo(List(a, h2))))
    assert(equal(dep.applyTo(List(prop, h1)), dep.applyTo(List(prop, h2))))
    assert(equal(d.applyTo(List(a, h1)), d.applyTo(List(a, h2))))
    assert(equal(g.applyTo(List(App(idA, a), h1)), g.applyTo(List(a, h2))))

  test("applications that differ in another argument are different, whatever the proofs"):
    assert(!equal(g.applyTo(List(a, h1)), g.applyTo(List(b, h1))))
    assert(!equal(g.applyTo(List(a, h1)), g.applyTo(List(b, h2))))
    assert(!equal(d.applyTo(List(a, h1)), d.applyTo(List(b, h2))))

  test("where a constant does not always take a proof, the arguments are compared"):
    assert(equal(poly(Level(0)).applyTo(List(prop, h1)), poly(Level(0)).applyTo(List(prop, h2))))
    assert(!equal(poly(Level(1)).applyTo(List(capA, a)), poly(Level(1)).applyTo(List(capA, b))))
end ProofArgsChecks
