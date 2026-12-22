package serit.cli

import serit.kernel.*
import serit.reader.ExportError

class VerdictSuite extends munit.FunSuite:
  test("exit codes follow the arena's protocol"):
    assertEquals(Verdict.Accept.exitCode, 0)
    assertEquals(Verdict.Reject("why").exitCode, 1)
    assertEquals(Verdict.Decline("why").exitCode, 2)

  test("a file is accepted only when all of it was added"):
    assertEquals(Verdict.of(Right(Env.empty(Rules.Lean438))), Verdict.Accept)
    assertEquals(
      Verdict.of(Left(KernelError.UnknownConstant(Name("x")))),
      Verdict.Reject("the constant x is not declared")
    )
    assertEquals(
      Verdict.of(Left(ExportError.Malformed(3, "expected a string"))),
      Verdict.Reject("line 3: expected a string")
    )

  test("a file is declined for what serit does not support or cannot decide"):
    assertEquals(Verdict.of(Left(KernelError.TooDeep)).exitCode, 2)
    assertEquals(Verdict.of(Left(ExportError.Unsupported(1, "this"))).exitCode, 2)

  test("a failure in a mutual block need not be in the first type"):
    val first = InductiveType(Name("A"), Expr.Prop, Nil)
    val second = InductiveType(Name("B"), Expr.const(Name("missing")), Nil)
    val block = Decl.Inductive(InductiveDecl(Nil, 0, List(first, second)), Nil)
    assertEquals(
      Verdict.fromContext(
        Env.empty(Rules.Lean438).addWithContext(Iterator(Right(block)), threads = 1)
      ),
      Verdict.Reject("in the inductive block starting with A, the constant missing is not declared")
    )

  test("a long declaration name leaves room for the reason"):
    val sig = Signature(Name("x" * 2100), Nil, Expr.const(Name("missing")))
    val owner = Decl.Plain(Constant.Axiom(sig))
    val added = Env.empty(Rules.Lean438).addWithContext(Iterator(Right(owner)), threads = 1)
    val reason = Verdict.fromContext(added).reason.getOrElse(fail("missing diagnostic"))
    assert(reason.endsWith("the constant missing is not declared"))
    assert(reason.length <= 2000)

  test("abbreviating a repeated name preserves Unicode and the reason"):
    val name = Name("𝔸" * 1100)
    val verdict = Verdict.of(Left(KernelError.AlreadyDeclared(name)))
    val reason = verdict.reason.getOrElse(fail("missing diagnostic"))
    assert(reason.endsWith("𝔸 is declared twice"))
    assert(java.nio.charset.StandardCharsets.UTF_8.newEncoder().canEncode(reason))
    assert(reason.length <= 2000)

  test("a long record tag leaves room for the line number and the reason"):
    val verdict = Verdict.of(Left(ExportError.Unsupported(17, "x" * 2500)))
    val reason = verdict.reason.getOrElse(fail("missing diagnostic"))
    assert(reason.startsWith("line 17: "))
    assert(reason.endsWith(" is not supported"))
    assert(reason.length <= 2000)
end VerdictSuite
