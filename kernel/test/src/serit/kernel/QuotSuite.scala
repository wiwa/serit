package serit.kernel

import Expr.*
import Fixture.{a, arrow, b, capA, f, local, u}

class QuotSuite extends munit.FunSuite:
  private val (quot, mk) = (Name("Quot"), Name("Quot", "mk"))
  private val (lift, ind) = (Name("Quot", "lift"), Name("Quot", "ind"))

  private def valid[A](result: Check[A])(using munit.Location): A = result match
    case Right(value) => value
    case Left(error)  => fail(s"the setup is not valid: $error")

  private def added(
      env: Env,
      declarations: Decl*
  ): Check[Env] =
    env.add(declarations.iterator.map(Right(_)), threads = 1)

  private def withType(env: Env, decl: InductiveDecl): Env =
    val generated = valid(Checker.run(env.stated, decl.levelParams)(Inductive.constants(decl)))
    valid(added(env, Decl.Inductive(decl, generated)))

  /** Build `Eq.{u} (α : Sort u) (a : α) : α → Prop`. Each name in `more` adds another constructor
    * with the same type as `Eq.refl`.
    */
  private def equality(more: String*): InductiveDecl =
    val alpha = local("α", Sort(u))
    val x = local("a", alpha)
    val reflexivity =
      Expr.pis(Vector(alpha, x), Expr.const(Name("Eq"), u).applyTo(List(alpha, x, x)))
    val family = Expr.pis(Vector(alpha, x), arrow(alpha, Prop))
    val ctors = ("refl" +: more).toList.map(ctor => Name("Eq", ctor) -> reflexivity)
    InductiveDecl(List(Name("u")), 2, List(InductiveType(Name("Eq"), family, ctors)))

  private val withEq = withType(Fixture.env, equality())

  private def quotients(env: Env): Check[List[Constant.Quot]] =
    Checker.run(env.stated, Nil)(Quot.constants).map(_.collect { case c: Constant.Quot => c })

  private val records = valid(quotients(withEq))
  private val typeRecord = Decl.Quot(records.find(_.name == quot).getOrElse(fail("missing Quot")))
  private val env = valid(added(withEq, records.map(Decl.Quot(_))*))

  private def run[A](body: Checker ?=> Check[A]): Check[A] = Checker.run(env.stated, Nil)(body)

  // Quotient of A by r.
  private val r = local("r", arrow(capA, arrow(capA, Prop)))
  private val quotient = Expr.const(quot, Level(1)).applyTo(List(capA, r))
  private def classOf(x: Expr) = Expr.const(mk, Level(1)).applyTo(List(capA, r, x))

  /** A proof that `g : A → target` gives related elements the same image. */
  private def respects(g: Expr, target: Expr = capA): FVar =
    val (x, y) = (local("x", capA), local("y", capA))
    val sameImage = Expr.const(Name("Eq"), Level(1)).applyTo(List(target, App(g, x), App(g, y)))
    local("h", Expr.pis(Vector(x, y), arrow(r.applyTo(List(x, y)), sameImage)))

  /** `g : A → target` lifted to the quotient and applied to `q`, given the proof `h`. */
  private def lifted(g: Expr, h: Expr, q: Expr, target: Expr = capA): Expr =
    Expr.const(lift, Level(1), Level(1)).applyTo(List(capA, r, target, g, h, q))

  test("the header determines the universe of Quot, even when Quot.mk comes first"):
    val flags = InductiveFlags(isK = true, hasLargeElim = true)
    val modern = withType(Fixture.current, Fixture.withFlags(equality(), flags))
    val newer = valid(quotients(modern))
    val latestType = newer.find(_.name == quot).getOrElse(fail("missing Quot"))
    val ctor = newer.find(_.name == mk).getOrElse(fail("missing Quot.mk"))
    val next = valid(added(modern, Decl.Quot(ctor), Decl.Quot(latestType)))
    val alpha = local("α", Sort(u))
    val relation = arrow(alpha, arrow(alpha, Prop))
    val expected = Expr.pis(Vector(alpha), arrow(relation, Sort(Level.Max(Level(1), u))))
    assertEquals(next.get(quot).map(_.sig.tpe), Some(expected))
    assert(added(modern, typeRecord).isLeft)
    assert(added(withEq, Decl.Quot(latestType)).isLeft)

  test("the four constants, with their kinds and universe parameters"):
    val found = records.map(c => (c.name, c.kind, c.sig.levelParams.length))
    val expected = List(
      (quot, QuotKind.Type, 1),
      (mk, QuotKind.Ctor, 1),
      (lift, QuotKind.Lift, 2),
      (ind, QuotKind.Ind, 1)
    )
    assertEquals(found, expected)

  test("the kernel's own check accepts the types it generates"):
    for constant <- records do
      val checked =
        Checker.run(env.stated, constant.sig.levelParams)(
          Decls.requireSignature(constant.sig)
        )
      assert(checked.isRight, s"the type of ${constant.name}: $checked")

  test("a missing Eq is a forward reference only if a later declaration supplies it"):
    val eqName = Name("Eq")
    val decl = equality()
    val constants =
      valid(Checker.run(Fixture.env.stated, decl.levelParams)(Inductive.constants(decl)))
    val later = Decl.Inductive(decl, constants)
    for threads <- List(1, 4) do
      def failure(decls: Decl*) =
        Fixture.env.add(decls.iterator.map(Right(_)), threads).left.toOption
      assertEquals(failure(typeRecord), Some(KernelError.UnknownConstant(eqName)))
      assertEquals(failure(typeRecord, later), Some(KernelError.ForwardRef(eqName)))

  test("a quotient needs Eq to have the right shape"):
    def refused(env: Env)(using munit.Location): Unit = added(env, typeRecord) match
      case Left(KernelError.InvalidDeclaration(`quot`, _)) => ()
      case other => fail(s"expected the quotient to be refused, got $other")
    val eqAxiom = Decl.Plain(Constant.Axiom(Signature(Name("Eq"), Nil, Prop)))
    refused(valid(added(Fixture.env, eqAxiom)))
    refused(withType(Fixture.env, equality("other")))

  test("stating Quot.mk before Quot enters all four, as Lean's checker accepts"):
    val (mkFirst, rest) = records.partition(_.name == mk)
    val after = valid(added(withEq, (mkFirst ++ rest).map(Decl.Quot(_))*))
    assertEquals(List(quot, mk, lift, ind).map(after.get(_).isDefined), List.fill(4)(true))

  test("quotient constants without Quot are not valid, as Lean's checker finds"):
    val stated = records.filter(_.name != quot).map(Decl.Quot(_))
    assertEquals(added(withEq, stated*).left.toOption, Some(KernelError.UnknownConstant(quot)))

  test("each quotient record can appear once, even across calls to Env.add"):
    val onlyType = valid(added(withEq, typeRecord))
    for record <- records do
      val decl = Decl.Quot(record)
      if record.name != quot then assert(added(onlyType, decl).isRight)
      val duplicate = Some(KernelError.AlreadyDeclared(record.name))
      assertEquals(added(env, decl).left.toOption, duplicate)
      assertEquals(added(withEq, decl, decl).left.toOption, duplicate)

  test("Quot supplies Quot.lift even when there is no separate lift record"):
    val h = respects(f)
    val lhs = lifted(f, h, classOf(a))
    val eq = Expr.const(Name("Eq"), Level(1)).applyTo(List(capA, lhs, a))
    val sig = Signature(Name("useLift"), Nil, Expr.pis(Vector(r, h), eq))
    val use = Decl.Plain(Constant.Axiom(sig))
    assert(added(withEq, typeRecord, use).isRight)
    for threads <- List(1, 4) do
      def failure(decls: Decl*) = withEq.add(decls.iterator.map(Right(_)), threads).left.toOption
      val forward = Some(KernelError.ForwardRef(lift))
      assertEquals(failure(use, typeRecord), forward)
      // The duplicate stops the caller before it can enter Quot, regardless of worker timing.
      assertEquals(failure(use, use, typeRecord), forward)
      assertEquals(failure(use), Some(KernelError.UnknownConstant(lift)))

  test("a declaration must state the kernel's own constant"):
    val other: Constant.Quot =
      Constant.Quot(Signature(lift, List(Name("u"), Name("v")), Prop), QuotKind.Lift)
    assertEquals(
      added(withEq, Decl.Quot(other)).left.toOption,
      Some(KernelError.NotAsGenerated(lift))
    )

  test("a lifted function applied to a class is the function applied to its element"):
    assertEquals(run(Fixture.reduced(lifted(f, respects(f), classOf(a)))), Right(App(f, a)))
    val toFunctions = arrow(capA, capA)
    val g = local("g", arrow(capA, toFunctions))
    val applied = App(lifted(g, respects(g, toFunctions), classOf(a), toFunctions), b)
    assertEquals(run(Fixture.reduced(applied)), Right(g.applyTo(List(a, b))))

  test("a property shown for classes holds of a class by the proof for its element"):
    val property = local("β", arrow(quotient, Prop))
    val x = local("x", capA)
    val onClasses = local("mk", Expr.pis(Vector(x), App(property, classOf(x))))
    val proof = Expr.const(ind, Level(1)).applyTo(List(capA, r, property, onClasses, classOf(a)))
    assertEquals(run(Fixture.reduced(proof)), Right(App(onClasses, a)))

  test("the quotient is reduced to find its class, and a rule waits where there is none"):
    val viaIdentity = Expr.const(Name("id"), Level(1)).applyTo(List(quotient, classOf(a)))
    assertEquals(run(Fixture.reduced(lifted(f, respects(f), viaIdentity))), Right(App(f, a)))
    val q = local("q", quotient)
    val waiting = lifted(f, respects(f), q)
    assertEquals(run(Fixture.reduced(waiting)), Right(waiting))
    // The partial application still needs a proof and the quotient argument.
    val partial = Expr.const(lift, Level(1), Level(1)).applyTo(List(capA, r, capA, f))
    assertEquals(run(Fixture.reduced(partial)), Right(partial))

  test("a constant that is only called Quot.lift has no rule"):
    def axiom(name: Name, tpe: Expr) = Decl.Plain(Constant.Axiom(Signature(name, Nil, tpe)))
    // Give the impostors the right arities. A rule that checked only names and positions would fire.
    def from(domains: Expr*) = domains.foldRight(capA)(arrow)
    val liftType = from(capA, capA, capA, arrow(capA, capA), capA, capA)
    val named = valid(added(Fixture.env, axiom(mk, from(capA, capA, capA)), axiom(lift, liftType)))
    val term = Expr.const(lift).applyTo(List(a, a, a, f, a, Expr.const(mk).applyTo(List(a, a, a))))
    assertEquals(Checker.run(named.stated, Nil)(Fixture.reduced(term)), Right(term))

  test("a lifted function has the type of its results, if it respects the relation"):
    val q = local("q", quotient)
    assertEquals(run(Fixture.checkedType(lifted(f, respects(f), q))), Right(capA))
    // The proof must refer to the function being lifted.
    val g = local("g", arrow(capA, capA))
    run(Fixture.checkedType(lifted(f, respects(g), q))) match
      case Left(KernelError.TypeMismatch(_, _, _)) => ()
      case other                                   => fail(s"expected a type mismatch, got $other")
end QuotSuite
