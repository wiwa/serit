package serit.kernel

import Expr.*
import Fixture.{arrow, local, nat, succ, tpe, u, zero}

class InductiveSuite extends munit.FunSuite:
  private def family(name: String, tpe: Expr)(ctors: (String, Expr)*): InductiveType =
    InductiveType(
      Name(name),
      tpe,
      ctors.toList.map((ctor, ctorType) => Name(name, ctor) -> ctorType)
    )

  private def generated(
      env: Stated,
      decl: InductiveDecl
  ): Check[List[Constant]] =
    Checker.run(env, decl.levelParams)(Inductive.constants(decl))

  /** The recursor called `name` among the constants generated for `decl`. */
  private def recursor(env: Stated, decl: InductiveDecl, name: Name): Constant.Recursor =
    generated(env, decl) match
      case Right(constants) =>
        constants
          .collectFirst { case rec: Constant.Recursor if rec.name == name => rec }
          .getOrElse(fail(s"no recursor $name among ${constants.map(_.name)}"))
      case Left(error) => fail(s"the declaration is not valid: $error")

  private def assertInvalid(env: Stated, decl: InductiveDecl)(using munit.Location): Unit =
    generated(env, decl) match
      case Left(KernelError.InvalidInductive(_, _)) => ()
      case other => fail(s"expected an invalid inductive type, got $other")

  private val natDecl =
    InductiveDecl(Nil, 0, List(family("Nat", tpe)("zero" -> nat, "succ" -> arrow(nat, nat))))

  /** `Same.{u} (α : Sort u) (a : α) : α → Prop` with `refl : Same α a a`: equality. */
  private val sameDecl =
    val same = Expr.const(Name("Same"), u)
    val alpha = local("α", Sort(u))
    val a = local("a", alpha)
    val refl = Expr.pis(Vector(alpha, a), same.applyTo(List(alpha, a, a)))
    InductiveDecl(
      List(Name("u")),
      2,
      List(family("Same", Expr.pis(Vector(alpha, a), arrow(alpha, Prop)))("refl" -> refl))
    )

  private val p = local("p", Prop)
  private val q = local("q", Prop)

  /** A proposition `name p q` with the constructors `ctors`, given the two parameters. */
  private def connective(name: String)(ctors: (String, Expr => Vector[FVar])*): InductiveDecl =
    val self = Expr.const(Name(name)).applyTo(List(p, q))
    val built = ctors.map((ctor, fields) => ctor -> Expr.pis(Vector(p, q) ++ fields(self), self))
    InductiveDecl(Nil, 2, List(family(name, Expr.pis(Vector(p, q), Prop))(built*)))

  test("the recursor of Nat has the type and the rules of the theory"):
    val natRec = Expr.const(Name("Nat", "rec"), u)
    val motive = local("motive", arrow(nat, Sort(u)))
    val onZero = local("zero", App(motive, zero))
    val n = local("n", nat)
    val ih = local("ih", App(motive, n))
    val onSucc = local("succ", Expr.pis(Vector(n, ih), App(motive, App(succ, n))))
    val t = local("t", nat)
    val shared = Vector(motive, onZero, onSucc)
    val rec = recursor(Fixture.empty.stated, natDecl, Name("Nat", "rec"))

    assertEquals(rec.sig.levelParams, List(Name("u")))
    assertEquals(rec.sig.tpe, Expr.pis(shared :+ t, App(motive, t)))
    assertEquals((rec.numParams, rec.numIndices, rec.numMotives, rec.numMinors), (0, 0, 1, 2))
    assert(!rec.k)
    val recursed = natRec.applyTo(shared :+ n)
    assertEquals(
      rec.rules,
      List(
        RecursorRule(Name("Nat", "zero"), 0, Expr.lams(shared, onZero)),
        RecursorRule(
          Name("Nat", "succ"),
          1,
          Expr.lams(shared :+ n, onSucc.applyTo(List(n, recursed)))
        )
      )
    )

  test("the constants of a declaration are its types, constructors and recursors, in that order"):
    val names = generated(Fixture.empty.stated, natDecl).map(_.map(_.name.toString))
    assertEquals(names, Right(List("Nat", "Nat.zero", "Nat.succ", "Nat.rec")))

  test("Lean 4.36 marks recursion under a function as reflexive"):
    def flags(env: Stated, decl: InductiveDecl) = generated(env, decl).map: constants =>
      constants.collect { case ind: Constant.Inductive => (ind.isRec, ind.info) }
    val w = Expr.const(Name("W"))
    val reflexive = InductiveDecl(Nil, 0, List(family("W", tpe)("sup" -> arrow(arrow(nat, w), w))))
    assertEquals(
      flags(Fixture.empty.stated, natDecl),
      Right(List((true, InductiveInfo.Legacy(false))))
    )
    assertEquals(
      flags(Fixture.env.stated, reflexive),
      Right(List((true, InductiveInfo.Legacy(true))))
    )

  test("Lean 4.36 infers K for a proposition with one fieldless constructor"):
    val rec = recursor(Fixture.empty.stated, sameDecl, Name("Same", "rec"))
    assert(rec.k)
    assertEquals((rec.numParams, rec.numIndices, rec.numMinors), (2, 1, 1))

  test("the universe parameter of the motive avoids the declaration's own"):
    val rec = recursor(Fixture.empty.stated, sameDecl, Name("Same", "rec"))
    assertEquals(rec.sig.levelParams, List(Name("u_1"), Name("u")))

  test("Lean 4.36 infers large elimination when the proof reveals no data"):
    // Both fields are proofs, so elimination into data cannot distinguish proofs of Both.
    val both = connective("Both")("intro" -> (_ => Vector(local("left", p), local("right", q))))
    // An eliminator into data could distinguish inl from inr.
    val either = connective("Either")(
      "inl" -> (_ => Vector(local("h", p))),
      "inr" -> (_ => Vector(local("h", q)))
    )
    // The witness is data that the indices do not determine.
    val witness = connective("Witness")("intro" -> (_ => Vector(local("n", nat), local("h", p))))
    def motiveParams(env: Stated, decl: InductiveDecl) =
      recursor(env, decl, decl.types.head.name.str("rec")).sig.levelParams
    assertEquals(motiveParams(Fixture.empty.stated, both), List(Name("u")))
    assertEquals(motiveParams(Fixture.empty.stated, either), Nil)
    assertEquals(motiveParams(Fixture.env.stated, witness), Nil)

  test("a recursive proof field allows inferred large elimination only in the older rules"):
    val loop = Expr.const(Name("Loop"))
    val decl = InductiveDecl(Nil, 0, List(family("Loop", Prop)("step" -> arrow(loop, loop))))
    val rec = recursor(Fixture.empty.stated, decl, Name("Loop", "rec"))
    assertEquals(rec.sig.levelParams, List(Name("u")))
    assertEquals(rec.rules.length, 1)
    assert(!rec.k)
    val large = InductiveFlags(hasLargeElim = true)
    assertInvalid(Fixture.current.stated, Fixture.withFlags(decl, large))
    val small = Fixture.withFlags(decl, InductiveFlags())
    val newer = recursor(Fixture.current.stated, small, Name("Loop", "rec"))
    assertEquals(newer.sig.levelParams, Nil)
    assertEquals(newer.rules, Nil)

  test("types declared together share motives, and each gets a recursor"):
    val (even, odd) = (Expr.const(Name("Even")), Expr.const(Name("Odd")))
    val decl = InductiveDecl(
      Nil,
      0,
      List(
        family("Even", tpe)("zero" -> even, "next" -> arrow(odd, even)),
        family("Odd", tpe)("next" -> arrow(even, odd))
      )
    )
    val recs = generated(Fixture.empty.stated, decl).map: constants =>
      constants.collect:
        case rec: Constant.Recursor =>
          (rec.name.toString, rec.numMotives, rec.numMinors, rec.rules.length)
    assertEquals(recs, Right(List(("Even.rec", 2, 3, 2), ("Odd.rec", 2, 3, 1))))

  test("a type may occur in its fields only strictly positively"):
    val bad = Expr.const(Name("Bad"))
    val negative =
      InductiveDecl(Nil, 0, List(family("Bad", tpe)("mk" -> arrow(arrow(bad, bad), bad))))
    assertInvalid(Fixture.empty.stated, negative)

  test("only impredicative propositions can have fields above their own universe"):
    val big = Expr.const(Name("Big"))
    val tooLarge = InductiveDecl(Nil, 0, List(family("Big", tpe)("mk" -> arrow(tpe, big))))
    val proposition = InductiveDecl(Nil, 0, List(family("Big", Prop)("mk" -> arrow(tpe, big))))
    assertInvalid(Fixture.empty.stated, tooLarge)
    assert(generated(Fixture.empty.stated, proposition).isRight)

    val predicative = Fixture.withFlags(proposition, InductiveFlags())
    val impredicative = Fixture.withFlags(proposition, InductiveFlags(isImpredicative = true))
    assertInvalid(Fixture.current.stated, predicative)
    assert(generated(Fixture.current.stated, impredicative).isRight)

  test("a constructor must build its own type, at the declaration's parameters"):
    val other = InductiveDecl(Nil, 0, List(family("Other", tpe)("mk" -> nat)))
    assertInvalid(Fixture.env.stated, other)
    // `Box (α : Type) : Type` with `mk : Box Nat → Box α`.
    val box = Expr.const(Name("Box"))
    val alpha = local("α", tpe)
    val mk = Expr.pis(Vector(alpha), arrow(App(box, nat), App(box, alpha)))
    val nonUniform = InductiveDecl(Nil, 1, List(family("Box", arrow(tpe, tpe))("mk" -> mk)))
    assertInvalid(Fixture.env.stated, nonUniform)

  test("what a declaration states must be what the kernel generates"):
    val constants = generated(Fixture.empty.stated, natDecl).getOrElse(fail("Nat is not valid"))
    def adding(stated: List[Constant]) =
      Fixture.empty
        .add(Iterator(Right(Decl.Inductive(natDecl, stated))), threads = 1)
        .left
        .toOption
    val forged = constants.map:
      case rec: Constant.Recursor => rec.copy(k = true)
      case other                  => other
    val extra: Constant = Constant.Axiom(Signature(Name("Nat", "extra"), Nil, nat))
    assertEquals(adding(constants), None)
    assertEquals(adding(forged), Some(KernelError.NotAsGenerated(Name("Nat", "rec"))))
    assertEquals(adding(constants.init), Some(KernelError.NotAsGenerated(Name("Nat", "rec"))))
    assertEquals(adding(constants :+ extra), Some(KernelError.NotAsGenerated(Name("Nat", "extra"))))

  // Lean strips optParam A a from recursor binders by name. The prelude makes it reduce to A.
  test("an annotation around a field's type is left out only where it equals the type"):
    val (capA, x) = (local("A", tpe), local("a", tpe))
    def withOptParam(value: Expr) = Fixture.env.stated.declare(
      List(
        Constant.Definition(
          Signature(Name("optParam"), Nil, Expr.pis(Vector(capA, x), tpe)),
          Expr.lams(Vector(capA, x), value),
          Hints.Abbrev
        )
      )
    )
    val annotated = Expr.const(Name("optParam")).applyTo(List(Fixture.one, nat))
    val wrapped = Expr.const(Name("Wrapped"))
    val decl =
      InductiveDecl(Nil, 0, List(family("Wrapped", tpe)("mk" -> arrow(annotated, wrapped))))
    def recursorNamesIt(optParam: Expr): Check[Boolean] =
      withOptParam(optParam).map: stated =>
        recursor(stated, decl, Name("Wrapped", "rec")).sig.tpe.exists:
          case Const(name, _) => name == Name("optParam")
          case _              => false
    assertEquals(recursorNamesIt(capA), Right(false))
    // This definition returns the second argument. Stripping optParam One Nat would lose Nat.
    assertEquals(recursorNamesIt(x), Right(true))

  /** Simulate a generator error. Changing just the export would fail the comparison with the
    * generated constants before the kernel checked the rule.
    */
  private def checkRule(
      env: Env,
      family: Name,
      tpe: Expr,
      numIndices: Int,
      rule: RecursorRule
  ): Check[Unit] =
    val rec = Constant.Recursor(
      Signature(Name("R"), Nil, tpe),
      all = List(family),
      numParams = 0,
      numIndices = numIndices,
      numMotives = 0,
      numMinors = 0,
      rules = List(rule),
      k = false
    )
    env.stated.declare(List(rec)).flatMap(Checker.run(_, Nil)(Generated.check(rec)))
  end checkRule

  /** `R : One → Nat` with a single rule `R One.mk ↦ rhs`. */
  private def checkOne(
      rhs: Expr,
      ctor: Name = Name("One", "mk"),
      numFields: Int = 0
  ): Check[Unit] =
    val rule = RecursorRule(ctor, numFields, rhs)
    checkRule(Fixture.env, Name("One"), arrow(Fixture.one, nat), numIndices = 0, rule)

  private def invalidRecursor(reason: String): Check[Unit] =
    Left(KernelError.InvalidInductive(Name("R"), reason))

  test("a well-typed right side must have the type of the left side"):
    assertEquals(checkOne(zero), Right(()))
    assertEquals(checkOne(Prop), Left(KernelError.TypeMismatch(Prop, nat, tpe)))

  test("a wrong field count cannot make a rule pass by leaving the recursor stuck"):
    val result = checkOne(Expr.const(Name("missing")), numFields = 1)
    assertEquals(result, invalidRecursor("its rule for One.mk has the wrong field count"))

  test("the right side is checked before beta reduction can discard an ill-typed argument"):
    val rhs = App(Lam(Name("unused"), nat, zero), Prop)
    assertEquals(checkOne(rhs), Left(KernelError.TypeMismatch(Prop, nat, tpe)))

  test("a free variable in a rule invalidates the recursor"):
    assertEquals(
      checkOne(local("x", nat)),
      invalidRecursor("its rule for One.mk has free variables")
    )

  test("a recursor applied to the wrong constructor is refused before checking the right side"):
    val result = checkOne(Expr.const(Name("missing")), ctor = Name("Nat", "zero"))
    assertEquals(result, Left(KernelError.TypeMismatch(zero, Fixture.one, nat)))

  test("an extra index cannot make the rule check a partial application"):
    // R One.mk has the type of rhs. The evaluator would reduce R One.mk One.mk to rhs.
    val sig = arrow(Fixture.one, arrow(Fixture.one, nat))
    val rhs = Lam(Name("x"), Fixture.one, zero)
    val rule = RecursorRule(Name("One", "mk"), numFields = 0, rhs)
    val result = checkRule(Fixture.env, Name("One"), sig, numIndices = 1, rule)
    assertEquals(result, invalidRecursor("its major premise has the wrong indices"))

  test("the major premise must use the recursor's index variables"):
    // R : (n : Nat) → Same Nat 0 n → Same Nat 0 n. Fixing the premise's index at 0
    // would let R 1 refl reduce to a proof of 0 = 0 where 0 = 1 is expected.
    val env = Fixture.inductive(Fixture.env, sameDecl)
    val n = local("n", nat)
    def same(i: Expr) = Expr.const(Name("Same"), Level(1)).applyTo(List(nat, zero, i))
    val ctor = Name("Same", "refl")
    val refl = Expr.const(ctor, Level(1)).applyTo(List(nat, zero))
    def at(i: Expr) =
      val sig = Expr.pis(Vector(n), arrow(same(i), same(n)))
      val rule = RecursorRule(ctor, numFields = 0, refl)
      checkRule(env, Name("Same"), sig, numIndices = 1, rule)
    assertEquals(at(n), Right(()))
    assertEquals(at(zero), invalidRecursor("its major premise has the wrong indices"))
end InductiveSuite
