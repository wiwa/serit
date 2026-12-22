package serit.kernel

import Expr.{const as _, *}
import Fixture.{env as legacy, *}

class FeaturesSuite extends munit.FunSuite:
  private val large = InductiveFlags(hasLargeElim = true)
  private val structure = large.copy(hasProjections = true, hasEta = true)
  private val token = const("Token")
  private val mk = Name("Token", "mk")

  private def declaration(flags: InductiveFlags): InductiveDecl =
    val family = InductiveType(Name("Token"), tpe, List(mk -> token), Some(flags))
    InductiveDecl(Nil, 0, List(family))

  private def generate(decl: InductiveDecl, in: Env = current) =
    Checker.run(in.stated, Nil)(Inductive.constants(decl))

  test("the format choice applies to every inductive in the environment"):
    assert(generate(natDecl, Env.empty(Rules.Lean438)).isLeft)
    assert(generate(declaration(large), Env.empty(Rules.Lean436)).isLeft)
    val block = declaration(structure)
    val Right(generated) = generate(block): @unchecked
    val mismatch = Decl.Inductive(declaration(large), generated)
    assertEquals(
      current.add(Iterator(Right(mismatch)), threads = 2).left.toOption,
      Some(KernelError.NotAsGenerated(Name("Token")))
    )

  test("an enabled feature needs its premises"):
    val invalid = List(
      declaration(large.copy(isImpredicative = true)),
      declaration(large.copy(isK = true)),
      declaration(large.copy(hasEta = true)),
      withFlags(natDecl, structure.copy(hasEta = false))
    )
    for decl <- invalid do
      val result = generate(decl, Env.empty(Rules.Lean438))
      assert(result.left.exists(_.isInstanceOf[KernelError.InvalidInductive]), decl.toString)

  test("a mutual block cannot mix large and small elimination"):
    val first = declaration(large)
    val other = InductiveType(Name("Empty"), tpe, Nil, Some(InductiveFlags()))
    assert(generate(first.copy(types = first.types :+ other)).isLeft)

  test("a small recursor computes in Lean 4.36 and stays stuck in Lean 4.38"):
    val cases = List(Name("Token", "left") -> token, Name("Token", "right") -> token)
    val decl = InductiveDecl(Nil, 0, List(InductiveType(Name("Token"), Prop, cases)))
    val motive = Lam(Name("t"), token, const("P"))
    val term = const("Token", "rec").applyTo(List(motive, h1, h2, const("Token", "left")))

    val small = withFlags(decl, InductiveFlags(isImpredicative = true))
    val newer = inductive(current, small)
    val older = inductive(legacy, decl)
    assertEquals(Checker.run(newer.stated, Nil)(reduced(term)), Right(term))
    assertEquals(Checker.run(older.stated, Nil)(reduced(term)), Right(h1))

  test("a single constructor permits projections and eta only when requested"):
    val box = const("Box")
    val arg = local("n", nat)
    val x = local("x", box)
    val field = Proj(Name("Box"), 0, x)
    val built = App(const("Box", "mk"), field)
    for flags <- List(large, large.copy(hasProjections = true), structure) do
      val ctor = Name("Box", "mk") -> Expr.pis(Vector(arg), box)
      val family = InductiveType(Name("Box"), tpe, List(ctor), Some(flags))
      val env = inductive(current, InductiveDecl(Nil, 0, List(family)))
      val result = Checker.run(env.stated, Nil)(equal(x, built))
      if flags.hasProjections then assertEquals(result, Right(flags.hasEta))
      else assert(result.left.exists(_.isInstanceOf[KernelError.InvalidProjection]))

  test("unit-like equality depends on all field types at the actual parameters"):
    def same(t: Expr)(using Checker) = equal(local("x", t), local("y", t))
    val yes = prod.applyTo(List(one, arrow(nat, one)))
    val no = prod.applyTo(List(one, arrow(nat, nat)))
    val result = Checker.run(current.stated, Nil):
      for
        unit <- same(yes)
        data <- same(no)
        different <- equal(local("x", yes), local("y", one))
      yield (unit, data, different)
    assertEquals(result, Right((true, false, false)))
    assertEquals(Checker.run(legacy.stated, Nil)(same(yes)), Right(false))

  test("a partial constructor can agree with a function at its missing field"):
    val params = List(nat, one)
    val f = local("f", arrow(one, prod.applyTo(params)))
    val first = Proj(Name("Prod"), 0, App(f, const("One", "mk")))
    val partial = prodMk.applyTo(params :+ first)
    assertEquals(Checker.run(current.stated, Nil)(equal(f, partial)), Right(true))
    assertEquals(Checker.run(legacy.stated, Nil)(equal(f, partial)), Right(false))

  test("a partial recursor can compute by structure eta on a fresh major premise"):
    val params = List(nat, nat)
    val pair = prod.applyTo(params)
    val f = local("f", arrow(pair, nat))
    val x = local("x", nat)
    val y = local("y", nat)
    val motive = Lam(Name("p"), pair, nat)
    val minor = Expr.lams(Vector(x, y), App(f, prodMk.applyTo(params ++ List(x, y))))
    val rec = Expr.const(Name("Prod", "rec"), Level(1)).applyTo(params ++ List(motive, minor))
    assertEquals(Checker.run(current.stated, Nil)(equal(rec, f)), Right(true))
    assertEquals(Checker.run(legacy.stated, Nil)(equal(rec, f)), Right(false))

  test("a partial recursor can compute by K on a fresh proof"):
    val family = InductiveType(Name("Token"), Prop, List(mk -> token), Some(large.copy(isK = true)))
    val env = inductive(current, InductiveDecl(Nil, 0, List(family)))
    val f = local("f", arrow(token, nat))
    val motive = Lam(Name("p"), token, nat)
    val rec = Expr.const(Name("Token", "rec"), Level(1))
    val partial = rec.applyTo(List(motive, App(f, Expr.const(mk))))
    assertEquals(Checker.run(env.stated, Nil)(equal(f, partial)), Right(true))
end FeaturesSuite
