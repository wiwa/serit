package serit.kernel

import scala.annotation.tailrec

import Expr.*
import Fixture.{arrow, local, tpe}

class NestedSuite extends munit.FunSuite:
  private val box = Expr.const(Name("Box"))
  private val tree = Expr.const(Name("Tree"))

  /** `Box : Type → Type` with `Box.mk : (α : Type) → α → Box α`. */
  private val boxDecl =
    val alpha = local("α", tpe)
    val value = local("value", alpha)
    val mk = Expr.pis(Vector(alpha, value), App(box, alpha))
    val family = InductiveType(Name("Box"), arrow(tpe, tpe), List(Name("Box", "mk") -> mk))
    InductiveDecl(Nil, 1, List(family))

  /** `Neg : Type → Type` with `Neg.mk : (α : Type) → (α → α) → Neg α`, which uses its parameter to
    * the left of an arrow.
    */
  private val negDecl =
    val alpha = local("α", tpe)
    val mk =
      Expr.pis(Vector(alpha), arrow(arrow(alpha, alpha), App(Expr.const(Name("Neg")), alpha)))
    val family = InductiveType(Name("Neg"), arrow(tpe, tpe), List(Name("Neg", "mk") -> mk))
    InductiveDecl(Nil, 1, List(family))

  /** `Tree : Type` with `Tree.node : node`. */
  private def treeOf(node: Expr) =
    InductiveDecl(
      Nil,
      0,
      List(InductiveType(Name("Tree"), tpe, List(Name("Tree", "node") -> node)))
    )

  /** `Tree.node : field → Tree`. Choosing `Box Tree` as the field introduces nesting. */
  private def treeDecl(field: Expr = App(box, tree)) = treeOf(arrow(field, tree))

  private def generated(
      env: Stated,
      decl: InductiveDecl
  ): Check[List[Constant]] =
    Checker.run(env, decl.levelParams)(Inductive.constants(decl))

  /** Apply `stated` to the generated constants to simulate an edited export. */
  private def declared(decl: InductiveDecl, stated: Constant => Constant = identity): Stated =
    generated(Fixture.empty.stated, decl)
      .map(_.map(stated))
      .flatMap(Fixture.empty.stated.declare) match
      case Right(env)  => env
      case Left(error) => fail(s"${decl.types.map(_.name)} is not valid: $error")

  private def withBox(stated: Constant => Constant = identity): Stated = declared(boxDecl, stated)

  /** The last binder in the recursor type binds the major premise. */
  private def majorPremise(rec: Constant): Expr =
    @tailrec def last(e: Expr): Expr = e match
      case Pi(_, _, body @ Pi(_, _, _)) => last(body)
      case Pi(_, domain, _)             => domain
      case other                        => other
    last(rec.sig.tpe)

  private def mentionsReserved(c: Constant): Boolean =
    def reserved(e: Expr) = e.exists:
      case Const(Name.Str(Name.Str(Name.Anonymous, "_nested"), _), _) => true
      case _                                                          => false
    c match
      case rec: Constant.Recursor => reserved(rec.sig.tpe) || rec.rules.exists(r => reserved(r.rhs))
      case other                  => reserved(other.sig.tpe)

  test("the auxiliary for Box Tree keeps projections, loses eta and uses Tree's elimination rule"):
    val boxFlags = InductiveFlags(hasProjections = true, hasEta = true, hasLargeElim = true)
    val env = Fixture.inductive(Fixture.current, Fixture.withFlags(boxDecl, boxFlags))
    val nested = Fixture.withFlags(treeDecl(), InductiveFlags())
    val auxiliary = Checker.run(env.stated, Nil):
      Nested.flatten(nested).map(_.decl.types.last.flags)
    assertEquals(auxiliary, Right(Some(InductiveFlags(hasProjections = true))))

  test("recursive Tree can have projections but cannot have eta"):
    val flags = InductiveFlags(hasProjections = true, hasEta = true, hasLargeElim = true)
    val env = Fixture.inductive(Fixture.current, Fixture.withFlags(boxDecl, flags))
    val nested = Fixture.withFlags(treeDecl(), flags.copy(hasEta = false))
    assert(Fixture.inductive(env, nested).contains(Name("Tree", "rec_1")))
    assert(generated(env.stated, Fixture.withFlags(treeDecl(), flags)).isLeft)

  test("Tree.rec_1 can use its rule only if Box permits large elimination"):
    val large = InductiveFlags(hasLargeElim = true)
    val boxTree = App(box, tree)
    val major = Expr.const(Name("Box", "mk")).applyTo(List(tree, local("t", tree)))

    // Use Nat for both motives. Both minor premises return zero.
    def motive(domain: Expr) = Lam(Name("x"), domain, Fixture.nat)
    def minor(domain: Expr) = Lam(Name("x"), domain, Lam(Name("ih"), Fixture.nat, Fixture.zero))
    val rec = Expr.const(Name("Tree", "rec_1"), Level(1))
    val term = rec.applyTo(List(motive(tree), motive(boxTree), minor(boxTree), minor(tree), major))

    def reduce(boxFlags: InductiveFlags) =
      val base = Fixture.inductive(Fixture.current, Fixture.withFlags(boxDecl, boxFlags))
      val env = Fixture.inductive(base, Fixture.withFlags(treeDecl(), large))
      Checker.run(env.stated, Nil)(Fixture.reduced(term))

    assertEquals(reduce(large), Right(Fixture.zero))
    assertEquals(reduce(InductiveFlags()), Right(term))

  test("a dropped parameter of a nested application cannot mention a constructor being checked"):
    // Phantom Tree Tree.base becomes an auxiliary type with no parameters.
    val phantom = Expr.const(Name("Phantom"))
    val alpha = local("α", tpe)
    val value = local("x", alpha)
    val binders = Vector(alpha, value)
    val mk = Expr.pis(binders, phantom.applyTo(binders))
    val family =
      InductiveType(Name("Phantom"), Expr.pis(binders, tpe), List(Name("Phantom", "mk") -> mk))
    val declared = InductiveDecl(Nil, 2, List(family))
    val base = Name("Tree", "base")
    val nested = phantom.applyTo(List(tree, Expr.const(base)))
    val ctors = List(base -> tree, Name("Tree", "node") -> arrow(nested, tree))
    val block = InductiveDecl(Nil, 0, List(InductiveType(Name("Tree"), tpe, ctors)))
    for rules <- Rules.values do
      def inVersion(d: InductiveDecl) = rules match
        case Rules.Lean438 => Fixture.withFlags(d, InductiveFlags(hasLargeElim = true))
        case Rules.Lean436 => d
      val env = Fixture.inductive(Env.empty(rules), inVersion(declared))
      assertEquals(generated(env.stated, inVersion(block)), Left(KernelError.UnknownConstant(base)))

  test("a constructor cannot take the temporary name of an auxiliary recursor"):
    val name = Name("_nested", "Box_1", "rec")
    val node = arrow(App(box, tree), tree)
    val family = InductiveType(Name("Tree"), tpe, List(name -> node))
    val decl = InductiveDecl(Nil, 0, List(family))
    assertEquals(generated(withBox(), decl), Left(KernelError.AlreadyDeclared(name)))

  test("a nested type gets a recursor for each occurrence, and no auxiliary type remains"):
    generated(withBox(), treeDecl()) match
      case Right(constants) =>
        val names =
          List(Name("Tree"), Name("Tree", "node"), Name("Tree", "rec"), Name("Tree", "rec_1"))
        assertEquals(constants.map(_.name), names)
        assert(!constants.exists(mentionsReserved))
        val numNested = constants.collect { case tpe: Constant.Inductive => tpe.numNested }
        assertEquals(numNested, List(1))
      case Left(error) => fail(s"Tree is not valid: $error")

  test("Tree.rec_1 takes no parameter but its major premise supplies Tree to Box.mk"):
    val env = Fixture.inductive(Fixture.inductive(Fixture.empty, boxDecl), treeDecl())
    assert(env.contains(Name("Tree", "rec_1")))

  test("an occurrence is numbered in the order Lean finds it, and equal occurrences share one"):
    // Tree.node : Box (Box Tree) → Box Tree → Tree. The second field and the first auxiliary
    // constructor both need the same copy of Box Tree.
    val boxTree = App(box, tree)
    generated(withBox(), treeOf(arrow(App(box, boxTree), arrow(boxTree, tree)))) match
      case Right(constants) =>
        val majors = constants.collect { case rec: Constant.Recursor =>
          rec.name -> majorPremise(rec)
        }
        val expected = List(
          Name("Tree", "rec") -> tree,
          Name("Tree", "rec_1") -> App(box, boxTree),
          Name("Tree", "rec_2") -> boxTree
        )
        assertEquals(majors, expected)
      case Left(error) => fail(s"Tree is not valid: $error")

  test("the parameters of a nested occurrence may not depend on bound variables"):
    // `Tree.node : (β : Prop) → Box (β → Tree) → Tree`.
    val beta = local("β", Prop)
    val node = Expr.pis(Vector(beta), arrow(App(box, arrow(beta, tree)), tree))
    generated(withBox(), treeOf(node)) match
      case Left(KernelError.InvalidInductive(name, _)) => assertEquals(name, Name("Box"))
      case other                                       => fail(s"unexpected: $other")

  test("a type nested in another occurs only positively in that type's constructors"):
    // In Tree.node : Neg Tree → Tree, the specialised Neg.mk takes a Tree → Tree.
    val nested = generated(declared(negDecl), treeDecl(App(Expr.const(Name("Neg")), tree)))
    assertEquals(
      nested,
      Left(
        KernelError.InvalidInductive(
          Name("_nested", "Neg_1", "mk"),
          "a type being declared occurs to the left of an arrow in a field"
        )
      )
    )

  test("the type nested in must be among the types declared with it"):
    val alone = withBox:
      case tpe: Constant.Inductive => tpe.copy(all = Nil)
      case other                   => other
    generated(alone, treeDecl()) match
      case Left(KernelError.InvalidInductive(name, _)) => assertEquals(name, Name("Box"))
      case other                                       => fail(s"unexpected: $other")

  test("the type nested in is used at as many universe levels as it has parameters"):
    val atOneLevel = App(Const(Name("Box"), List(Level.Zero)), tree)
    assertEquals(
      generated(withBox(), treeDecl(atOneLevel)),
      Left(KernelError.WrongLevelCount(Name("Box"), 0, 1))
    )

  test("a declaration may not mention a name kept for auxiliary types"):
    val reserved = Expr.const(Name("_nested", "Box_1"))
    generated(withBox(), treeDecl(reserved)) match
      case Left(KernelError.InvalidInductive(name, _)) => assertEquals(name, Name("Tree"))
      case other                                       => fail(s"unexpected: $other")
end NestedSuite
