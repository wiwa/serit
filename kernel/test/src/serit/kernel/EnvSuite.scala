package serit.kernel

class EnvSuite extends EnvChecks(Rules.Lean438)
class LegacyEnvSuite extends EnvChecks(Rules.Lean436)

abstract class EnvChecks(rules: Rules) extends munit.FunSuite:
  private val initial = Env.empty(rules)
  private type Input = Either[String, Decl]

  private def axiom(name: String, tpe: Expr): Input =
    Right(Decl.Plain(Constant.Axiom(Signature(Name(name), Nil, tpe))))

  private def const(name: String): Expr = Expr.Const(Name(name), Nil)

  private def failure(threads: Int)(declarations: Input*): Option[String | KernelError] =
    initial.add(declarations.iterator, threads).left.toOption

  private val p = axiom("p", Expr.Prop)
  private val unknownX = KernelError.UnknownConstant(Name("x"))

  for threads <- List(1, 4) do
    test(s"a declaration may use the ones before it, on $threads threads"):
      val added = initial.add(Iterator(p, axiom("h", const("p"))), threads)
      assert(added.exists(env => env.contains(Name("p")) && env.contains(Name("h"))))

    // Lean can reorder these declarations to check x before h.
    test(s"a declaration that uses one stated later is declined, on $threads threads"):
      val forwardRef = Some(KernelError.ForwardRef(Name("x")))
      assertEquals(
        failure(threads)(axiom("h", const("x")), axiom("x", Expr.Prop)),
        forwardRef
      )
      // If the reader has yet to reach x, the error path must scan the remaining declarations.
      val between = List.tabulate(200)(i => axiom(s"a$i", const("p")))
      val far = (p +: axiom("h", const("x")) +: between) :+ axiom("x", Expr.Prop)
      assertEquals(failure(threads)(far*), forwardRef)

    // A worker can report the missing x before or after the caller refuses the block.
    test(s"a declaration that cannot be entered still states its names, on $threads threads"):
      def stated(name: String): Constant = Constant.Axiom(Signature(Name(name), Nil, Expr.Prop))
      val x = InductiveDecl(Nil, 0, List(InductiveType(Name("x"), Expr.Prop, Nil)))
      // The block supplies x but duplicates h.
      val refused: Input = Right(Decl.Inductive(x, List(stated("x"), stated("h"))))
      val forwardRef = Some(KernelError.ForwardRef(Name("x")))
      assertEquals(failure(threads)(axiom("h", const("x")), refused), forwardRef)
      val between = List.tabulate(200)(i => axiom(s"a$i", const("p")))
      val far = (p +: axiom("h", const("x")) +: between) :+ refused
      assertEquals(failure(threads)(far*), forwardRef)

    test(s"a declaration that uses one stated nowhere is not valid, on $threads threads"):
      assertEquals(failure(threads)(axiom("h", const("x")), p), Some(unknownX))

    test(s"nothing counts as stated after an unreadable input, on $threads threads"):
      val after = List(axiom("h", const("x")), Left("unread"), axiom("x", Expr.Prop))
      assertEquals(failure(threads)(after*), Some(unknownX))

    test(s"the first declaration that is not valid decides, on $threads threads"):
      val invalid = List(axiom("a", const("x")), axiom("b", const("y")), Left("unread"))
      assertEquals(failure(threads)(p +: invalid*), Some(unknownX))

    test(s"an unreadable input decides if what comes before it is valid, on $threads threads"):
      assertEquals(failure(threads)(p, Left("unread"), axiom("a", const("x"))), Some("unread"))

    test(s"a name is declared once, on $threads threads"):
      assertEquals(failure(threads)(p, p), Some(KernelError.AlreadyDeclared(Name("p"))))

    test(s"a declaration may not use itself, on $threads threads"):
      val f = Name("f")
      val itself: Constant.Plain =
        Constant.Definition(Signature(f, Nil, Expr.Prop), Expr.Const(f, Nil), Hints.Opaque)
      assertEquals(
        failure(threads)(Right(Decl.Plain(itself))),
        Some(KernelError.UnknownConstant(f))
      )

    test(s"every one of many declarations is checked, on $threads threads"):
      val valid = p +: List.tabulate(2000)(i => axiom(s"h$i", const("p")))
      assertEquals(failure(threads)(valid*), None)
      val oneInvalid = valid.patch(1000, List(axiom("a", const("x"))), 0)
      assertEquals(failure(threads)(oneInvalid*), Some(unknownX))

    test(s"an inductive declaration states what the kernel generates, on $threads threads"):
      val e = Name("E")
      val flags = Option.when(rules == Rules.Lean438)(InductiveFlags())
      val empty = InductiveDecl(Nil, 0, List(InductiveType(e, Expr.Prop, Nil, flags)))
      val extra = Constant.Axiom(Signature(Name("x"), Nil, Expr.Prop))
      assertEquals(
        failure(threads)(Right(Decl.Inductive(empty, Nil))),
        Some(KernelError.NotAsGenerated(e))
      )
      assertEquals(
        failure(threads)(Right(Decl.Inductive(empty, List(extra)))),
        Some(KernelError.NotAsGenerated(extra.name))
      )
  end for
end EnvChecks
