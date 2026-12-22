package serit.kernel

import scala.collection.immutable.ArraySeq

import Expr.*
import Fixture.{added, arrow, checkedType, equal, inductive, lit, local, nat, reduced, tpe, u}

class ByteArraySuite extends munit.FunSuite:
  private val bytes = Expr.const(Name("ByteArray"))
  private val uint8 = Expr.const(Name("UInt8"))
  private val string = Expr.const(Name("String"))
  private val valid = Expr.const(Name("ByteArray", "IsValidUTF8"))
  private val size = Name("ByteArray", "size")
  private val get = Expr.const(Name("ByteArray", "getAsNat!"))

  private def axiom(name: Name, domain: Expr, levels: Name*): Decl =
    Decl.Plain(Constant.Axiom(Signature(name, levels.toList, domain)))

  private def structure(name: Name, ctor: Name, signature: Expr): InductiveDecl =
    val flags = InductiveFlags(hasProjections = true, hasEta = true, hasLargeElim = true)
    InductiveDecl(Nil, 0, List(InductiveType(name, tpe, List(ctor -> signature), Some(flags))))

  /** Declare the supporting operations as axioms to isolate the literal rules from unfolding. */
  private val prelude =
    val level = Name("u")
    val universe = Sort(Level.Succ(u))
    val alpha = local("α", universe)
    val list = App(Expr.const(Name("List"), u), alpha)
    val array = App(Expr.const(Name("Array"), u), alpha)
    def poly(name: Name, body: Expr) = axiom(name, Expr.pis(Vector(alpha), body), level)
    val support = List(
      axiom(Name("UInt8"), tpe),
      axiom(Name("UInt8", "ofNat"), arrow(nat, uint8)),
      poly(Name("List"), universe),
      poly(Name("List", "nil"), list),
      poly(Name("List", "cons"), arrow(alpha, arrow(list, list))),
      poly(Name("Array"), universe),
      poly(Name("Array", "mk"), arrow(list, array))
    ).foldLeft(Fixture.current)(added)
    val buffer = App(Expr.const(Name("Array"), Level.Zero), uint8)
    val data = structure(Name("ByteArray"), Name("ByteArray", "mk"), arrow(buffer, bytes))
    val ops = List(
      axiom(Name("ByteArray", "IsValidUTF8"), arrow(bytes, Prop)),
      axiom(Name("ByteArray", "getAsNat!"), arrow(bytes, arrow(nat, nat)))
    ).foldLeft(inductive(support, data))(added)
    val b = local("b", bytes)
    val ctor = Expr.pis(Vector(b), arrow(App(valid, b), string))
    inductive(ops, structure(Name("String"), Name("String", "ofByteArray"), ctor))
  end prelude

  private val env = added(prelude, axiom(size, arrow(bytes, nat)))
  private def run[A](body: Checker ?=> Check[A]): Check[A] = Checker.run(env.stated, Nil)(body)
  private def data(values: Byte*): Expr = Lit(Literal.Bytes(ArraySeq.from(values)))

  test("byte indexing yields unsigned numbers and out-of-range indices yield zero"):
    val value = data(0, -128, -1)
    def at(i: Expr) = run(reduced(get.applyTo(List(value, i))))
    assertEquals(run(reduced(App(Expr.const(size), value))), Right(lit(3)))
    assertEquals(at(lit(1)), Right(lit(128)))
    assertEquals(at(lit(2)), Right(lit(255)))
    assertEquals(at(lit(3)), Right(lit(0)))
    assertEquals(at(Lit(Literal.Nat((BigInt(1) << 64) + 1))), Right(lit(0)))
    assertEquals(run(equal(value, data(0, -128, -1))), Right(true))
    assertEquals(run(equal(value, data(0, -128, 0))), Right(false))

  test("the string projection uses UTF-8 and the proof projection stays stuck"):
    val text = Lit(Literal.Str("Aé😀"))
    val utf8 = data(65, -61, -87, -16, -97, -104, -128)
    val first = Proj(Name("String"), 0, text)
    val proof = Proj(Name("String"), 1, text)
    assertEquals(run(reduced(first)), Right(utf8))
    assertEquals(run(reduced(proof)), Right(proof))
    assertEquals(run(equal(App(valid, first), App(valid, utf8))), Right(true))

  test("the byte array projection produces an Array of UInt8"):
    def of(name: Name) = App(Expr.const(name, Level.Zero), uint8)
    val byte = App(Expr.const(Name("UInt8", "ofNat")), lit(255))
    val list = of(Name("List", "cons")).applyTo(List(byte, of(Name("List", "nil"))))
    val array = App(of(Name("Array", "mk")), list)
    assertEquals(run(reduced(Proj(Name("ByteArray"), 0, data(-1)))), Right(array))

  test("the checker declines a size shortcut with the wrong result type"):
    val wrong = added(prelude, axiom(size, arrow(bytes, bytes)))
    val result = Checker.run(wrong.stated, Nil)(reduced(App(Expr.const(size), data())))
    assertEquals(result, Left(KernelError.ForeignPrelude(size)))

  test("host terms cannot introduce lone surrogates or bypass the format for byte arrays"):
    val invalid = Lit(Literal.Str(0xd800.toChar.toString))
    assert(run(checkedType(invalid)).left.exists(_.isInstanceOf[KernelError.InvalidDeclaration]))
    assertEquals(
      Checker.run(Fixture.env.stated, Nil)(checkedType(data(1))),
      Left(
        KernelError.InvalidDeclaration(Name("ByteArray"), "byte array literals require Lean 4.38")
      )
    )
end ByteArraySuite
