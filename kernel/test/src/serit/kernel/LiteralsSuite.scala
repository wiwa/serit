package serit.kernel

import Expr.*

class LiteralsSuite extends ArithmeticChecks(Rules.Lean438)
class LegacyLiteralsSuite extends ArithmeticChecks(Rules.Lean436)

abstract class ArithmeticChecks(rules: Rules) extends munit.FunSuite:
  private val numbersAndOperations = LiteralPrelude.operations(rules)

  private def lit(n: BigInt): Expr = Lit(Literal.Nat(n))
  private def bool(b: Boolean): Expr = Expr.const(Name("Bool", b.toString))
  private def nat(operation: String): Expr = Expr.const(Name("Nat", operation))

  private def reduced(e: Expr): Check[Option[Expr]] =
    Checker.run(numbersAndOperations, Nil)(Fixture.checked(e).flatMap(Literals.reduce))

  private def computed(operation: String, a: BigInt, b: BigInt): Check[Option[Expr]] =
    reduced(nat(operation).applyTo(List(lit(a), lit(b))))

  private def is(n: BigInt): Check[Option[Expr]] = Right(Some(lit(n)))
  private def isBool(b: Boolean): Check[Option[Expr]] = Right(Some(bool(b)))

  private val two = BigInt(2)
  private val numbers: List[BigInt] =
    List(0, 1, 2, 3, 7, 64, 255, 256, 1000003, two.pow(64) - 1, two.pow(64), BigInt(10).pow(40) + 7)
  private val pairs = for a <- numbers; b <- numbers yield (a, b)

  /** Exceeds the 32-bit bound for powers and left shifts of nonzero values. */
  private val huge = two.pow(40)

  test("addition, multiplication and truncated subtraction"):
    for (a, b) <- pairs do
      assertEquals(computed("add", a, b), is(a + b))
      assertEquals(computed("mul", a, b), is(a * b))
      assertEquals(computed("sub", a, b), is((a - b).max(0)))

  test("comparisons give Bool.true or Bool.false"):
    for (a, b) <- pairs do
      assertEquals(computed("beq", a, b), isBool(a == b))
      assertEquals(computed("ble", a, b), isBool(a <= b))

  test("division and remainder: a = (a / b) * b + a % b, with a % b < b"):
    for (a, b) <- pairs if b > 0 do
      val quotient = a / b
      val remainder = a - quotient * b
      assert(remainder >= 0 && remainder < b)
      assertEquals(computed("div", a, b), is(quotient))
      assertEquals(computed("mod", a, b), is(remainder))

  test("division by zero is zero, and the remainder is the dividend, as Lean defines them"):
    for a <- numbers do
      assertEquals(computed("div", a, 0), is(0))
      assertEquals(computed("mod", a, 0), is(a))

  test("the greatest common divisor divides both, and gcd a 0 = gcd 0 a = a"):
    for (a, b) <- pairs do
      val Right(Some(Lit(Literal.Nat(d)))) = computed("gcd", a, b): @unchecked
      assertEquals(computed("gcd", b, a), is(d))
      if a == 0 || b == 0 then assertEquals(d, a + b)
      else
        assert(a % d == 0 && b % d == 0)
        assertEquals((a / d).gcd(b / d), BigInt(1))

  test("bitwise operations"):
    for (a, b) <- pairs do
      assertEquals(computed("land", a, b), is(a & b))
      assertEquals(computed("lor", a, b), is(a | b))
      assertEquals(computed("xor", a, b), is(a ^ b))
      assertEquals((a & b) + (a | b), a + b)
    for a <- numbers do assertEquals(computed("xor", a, a), is(0))

  test("shifts multiply and divide by powers of two"):
    for a <- numbers; count <- List(0, 1, 7, 8, 63, 64, 65, 200) do
      assertEquals(computed("shiftLeft", a, count), is(a * two.pow(count)))
      assertEquals(computed("shiftRight", a, count), is(a / two.pow(count)))
      assertEquals(computed("shiftRight", a * two.pow(count), count), is(a))

  test("a shift by a huge count is answered where the answer is zero, and refused otherwise"):
    for a <- numbers do assertEquals(computed("shiftRight", a, huge), is(0))
    assertEquals(computed("shiftLeft", 0, huge), is(0))
    assertEquals(computed("shiftLeft", 1, huge), Left(KernelError.TooLarge("Nat.shiftLeft")))

  test("powers"):
    for a <- numbers; exponent <- List(0, 1, 2, 3, 17) do
      assertEquals(computed("pow", a, exponent), is(a.pow(exponent)))
    assertEquals(computed("pow", 0, 0), is(1))
    assertEquals(computed("pow", 2, 1000), is(two.pow(1000)))

  test("a power too large to hold is refused"):
    assertEquals(computed("pow", 2, huge), Left(KernelError.TooLarge("Nat.pow")))
    assertEquals(computed("pow", 2, two.pow(31)), Left(KernelError.TooLarge("Nat.pow")))

  test("the successor of a number, and Nat.zero as the number zero"):
    assertEquals(reduced(App(nat("succ"), lit(4))), is(5))
    assertEquals(reduced(App(nat("succ"), nat("zero"))), is(1))
    assertEquals(reduced(nat("add").applyTo(List(nat("zero"), lit(3)))), is(3))

  test("only the known operations are computed, and only on numbers"):
    val x: Expr = FVar(1, Name("x"), Expr.const(Name("Nat")))
    assertEquals(reduced(nat("add").applyTo(List(lit(1), x))), Right(None))
    assertEquals(reduced(nat("add").applyTo(List(x, lit(1)))), Right(None))
    assertEquals(reduced(App(nat("succ"), x)), Right(None))
    assertEquals(reduced(nat("unknown").applyTo(List(lit(1), lit(2)))), Right(None))
    assertEquals(reduced(App(nat("add"), lit(1))), Right(None))

  test("a number shows its outermost constructor on request"):
    def written(n: BigInt): Check[Expr] =
      Checker.run(numbersAndOperations, Nil)(Literals.natConstructor(n))
    assertEquals(written(0), Right(nat("zero")))
    assertEquals(written(5), Right(App(nat("succ"), lit(4))))

end ArithmeticChecks

class LiteralPreludeSuite extends munit.FunSuite:
  import LiteralPrelude.*

  private def lit(n: BigInt): Expr = Lit(Literal.Nat(n))
  private def nat(operation: String): Expr = Expr.const(Name("Nat", operation))

  test("a string is the list of its characters, one for each code point"):
    def written(s: String): Check[Expr] =
      Checker.run(asInLean, Nil)(Literals.stringConstructor(s))
    def char(codePoint: Int) = ofNat(lit(codePoint))
    assertEquals(written(""), Right(ofList(nil)))
    assertEquals(written("ab"), Right(ofList(cons(char(97), cons(char(98), nil)))))
    // A UTF-16 surrogate pair contributes one character to the Lean list.
    assertEquals(written("😀"), Right(ofList(cons(char(0x1f600), nil))))

  private def foreign(name: String*) = Left(KernelError.ForeignPrelude(Name(name*)))
  private def missing(name: String*) = Left(KernelError.UnknownConstant(Name(name*)))

  test("a literal is not written out with constants that are not declared as in Lean's prelude"):
    val charsFromProofs = prelude(charOfNatTakes = prop)
    assertEquals(
      Checker.run[Expr](charsFromProofs, Nil)(Literals.stringConstructor("a")),
      foreign("Char", "ofNat")
    )
    assertEquals(
      Checker.run[Expr](charsFromProofs, Nil)(Literals.natConstructor(1)),
      Right(App(nat("succ"), lit(0)))
    )
    assertEquals(
      Checker.run[Expr](Fixture.empty.stated, Nil)(Literals.natConstructor(1)),
      missing("Nat")
    )

  test("a number literal has a type only where Nat is the type of numbers"):
    assertEquals(Checker.run(asInLean, Nil)(Fixture.checkedType(lit(3))), Right(natType))
    assertEquals(
      Checker.run(Fixture.empty.stated, Nil)(Fixture.checkedType(lit(3))),
      missing("Nat")
    )
    assertEquals(Checker.run(succDefined, Nil)(Fixture.checkedType(lit(3))), foreign("Nat"))

  // If String has no constructors, accepting a literal would inhabit an empty type.
  // String.rec could then eliminate that literal into False.
  test("a string literal has a type only where it can be written out"):
    val text = Lit(Literal.Str("a"))
    assertEquals(Checker.run(asInLean, Nil)(Fixture.checkedType(text)), Right(stringType))
    def empty(name: String, sort: Expr) =
      InductiveDecl(Nil, 0, List(InductiveType(Name(name), sort, Nil)))
    val noStrings = List(empty("String", Sort(Level(1))), empty("False", Prop))
      .foldLeft(Fixture.empty)(Fixture.inductive)
    assertEquals(Checker.run(noStrings.stated, Nil)(Fixture.checkedType(text)), missing("Nat"))
    val absurd = Expr.const(Name("False"))
    val proof = Expr
      .const(Name("String", "rec"), Level.Zero)
      .applyTo(List(Lam(Name("s"), stringType, absurd), text))
    val theorem = Decl.Plain(Constant.Theorem(Signature(Name("bad"), Nil, absurd), proof))
    assert(noStrings.add(Iterator(Right(theorem)), threads = 1).isLeft)

  // In succDefined, Nat.succ 4 unfolds to 0. The literal rule would give 5.
  test("Nat.succ is the successor only where it is a constructor of Nat"):
    val succOfFour = App(nat("succ"), lit(4))
    assertEquals(Checker.run(succDefined, Nil)(Fixture.equal(succOfFour, lit(5))), foreign("Nat"))
    assertEquals(
      Checker.run(succDefined, Nil)(Fixture.checked(succOfFour).flatMap(Literals.reduce)),
      foreign("Nat")
    )
    assertEquals(Checker.run(asInLean, Nil)(Fixture.equal(succOfFour, lit(5))), Right(true))

  // Here Nat.succ : T → T is an arbitrary function. Its name alone cannot justify injectivity.
  test("a rule that goes by a name declines where the constant is missing"):
    val t = Expr.const(Name("T"))
    val names = List("a", "b").foldLeft(withAxiom(Fixture.empty.stated, Sort(Level(1)), "T")):
      (env, name) => withAxiom(env, t, name)
    val noNat = withAxiom(names, function(t)(t), "Nat", "succ")
    val (a, b) = (App(nat("succ"), Expr.const(Name("a"))), App(nat("succ"), Expr.const(Name("b"))))
    assertEquals(Checker.run(noNat, Nil)(Fixture.equal(a, b)), foreign("Nat"))

  test("an operation on numbers is computed only where the constant has the operation's type"):
    val sum = nat("add").applyTo(List(lit(2), lit(3)))
    val addGivesBool =
      withAxiom(natAndBool(Rules.Lean436), function(natType, natType)(boolType), "Nat", "add")
    assertEquals(
      Checker.run(addGivesBool, Nil)(Fixture.checked(sum).flatMap(Literals.reduce)),
      foreign("Nat", "add")
    )
    // Computing a comparison also needs the Bool constructors.
    val test = nat("beq").applyTo(List(lit(2), lit(3)))
    val noBool = withAxiom(
      Fixture.inductive(Fixture.empty, Fixture.natDecl).stated,
      function(natType, natType)(boolType),
      "Nat",
      "beq"
    )
    assertEquals(
      Checker.run(noBool, Nil)(Fixture.checked(test).flatMap(Literals.reduce)),
      foreign("Bool")
    )

  // With Char.ofNat : P → Char, expansion would put 97 in a proof position. DefEq could then
  // skip the comparison of 97 with h and equate the literal with the string below.
  test("a string is not compared with one built from constants unlike Lean's"):
    val charsFromProofs = prelude(charOfNatTakes = prop)
    val built = ofList(cons(ofNat(Expr.const(Name("h"))), nil))
    assertEquals(
      Checker.run(charsFromProofs, Nil)(Fixture.equal(Lit(Literal.Str("a")), built)),
      foreign("Char", "ofNat")
    )
    assertEquals(Checker.run(charsFromProofs, Nil)(Fixture.checkedType(built)), Right(stringType))
end LiteralPreludeSuite

private object LiteralPrelude:
  val (natType, boolType, charType, stringType) =
    (
      Expr.const(Name("Nat")),
      Expr.const(Name("Bool")),
      Expr.const(Name("Char")),
      Expr.const(Name("String"))
    )
  val prop = Expr.const(Name("P"))
  val nil = App(Expr.const(Name("List", "nil"), Level.Zero), charType)
  def ofNat(argument: Expr) = App(Expr.const(Name("Char", "ofNat")), argument)
  def cons(head: Expr, tail: Expr) =
    Expr.const(Name("List", "cons"), Level.Zero).applyTo(List(charType, head, tail))
  def ofList(chars: Expr) = App(Expr.const(Name("String", "ofList")), chars)
  def function(domains: Expr*)(result: Expr): Expr = domains.foldRight(result)(Pi(Name("x"), _, _))

  private def axiom(tpe: Expr, levelParams: List[Name], name: String*): Constant =
    Constant.Axiom(Signature(Name(name*), levelParams, tpe))

  /** Insert unchecked signatures directly. A duplicate name indicates a broken fixture. */
  private def declared(env: Stated, constants: List[Constant]): Stated =
    env.declare(constants) match
      case Right(larger) => larger
      case Left(error)   => throw AssertionError(s"the prelude is not valid: $error") // scalafix:ok

  def withAxiom(env: Stated, tpe: Expr, name: String*): Stated =
    declared(env, List(axiom(tpe, Nil, name*)))

  private val boolDecl =
    val ctors = List(Name("Bool", "false") -> boolType, Name("Bool", "true") -> boolType)
    InductiveDecl(Nil, 0, List(InductiveType(Name("Bool"), Sort(Level(1)), ctors)))

  /** `Nat` and `Bool` as Lean declares them, without the operations on numbers. */
  def natAndBool(rules: Rules): Stated =
    val types = List(Fixture.natDecl, boolDecl)
    val declarations = rules match
      case Rules.Lean438 => types.map(Fixture.withFlags(_, InductiveFlags(hasLargeElim = true)))
      case Rules.Lean436 => types
    declarations.foldLeft(Env.empty(rules))(Fixture.inductive).stated

  private val arithmetic = List(
    "add",
    "sub",
    "mul",
    "div",
    "mod",
    "gcd",
    "land",
    "lor",
    "xor",
    "shiftLeft",
    "shiftRight",
    "pow",
    // Same signature as Nat.add, with no built-in reduction rule.
    "unknown"
  )

  /** Declaring operations as axioms isolates literal reduction from unfolding. */
  def operations(rules: Rules): Stated =
    val onNumbers = arithmetic.map(axiom(function(natType, natType)(natType), Nil, "Nat", _))
    val onTruth = List("beq", "ble").map(axiom(function(natType, natType)(boolType), Nil, "Nat", _))
    declared(natAndBool(rules), onNumbers ++ onTruth)

  /** Vary the domain of `Char.ofNat` while keeping the other string signatures fixed. */
  def prelude(charOfNatTakes: Expr): Stated =
    val u = Level.Param(Name("u"))
    def list(element: Expr) = App(Expr.const(Name("List"), u), element)
    val universe = Sort(Level.Succ(u))
    val chars = App(Expr.const(Name("List"), Level.Zero), charType)
    val constants = List(
      axiom(Prop, Nil, "P"),
      axiom(prop, Nil, "h"),
      axiom(Sort(Level(1)), Nil, "Char"),
      axiom(function(charOfNatTakes)(charType), Nil, "Char", "ofNat"),
      axiom(function(universe)(universe), List(Name("u")), "List"),
      axiom(Pi(Name("α"), universe, list(BVar(0))), List(Name("u")), "List", "nil"),
      axiom(
        Pi(Name("α"), universe, function(BVar(0), list(BVar(1)))(list(BVar(2)))),
        List(Name("u")),
        "List",
        "cons"
      ),
      axiom(Sort(Level(1)), Nil, "String"),
      axiom(function(chars)(stringType), Nil, "String", "ofList")
    )
    declared(operations(Rules.Lean436), constants)
  end prelude

  val asInLean: Stated = prelude(charOfNatTakes = natType)

  /** `Nat.next` is the successor constructor. The definition `Nat.succ` always returns zero. */
  val succDefined: Stated =
    val ctors =
      List(Name("Nat", "zero") -> natType, Name("Nat", "next") -> function(natType)(natType))
    val nat = InductiveDecl(Nil, 0, List(InductiveType(Name("Nat"), Sort(Level(1)), ctors)))
    val succ = Constant.Definition(
      Signature(Name("Nat", "succ"), Nil, function(natType)(natType)),
      Lam(Name("n"), natType, Expr.const(Name("Nat", "zero"))),
      Hints.Regular(1)
    )
    declared(Fixture.inductive(Fixture.empty, nat).stated, List(succ))
end LiteralPrelude
