package serit.reader

import Json.*

class JsonSuite extends munit.FunSuite:
  test("values of every kind parse"):
    assertEquals(Json.parse("null"), Right(Null))
    assertEquals(Json.parse("true"), Right(Bool(true)))
    assertEquals(Json.parse("-12"), Right(Num(-12)))
    assertEquals(Json.parse(""""ab""""), Right(Str("ab")))
    assertEquals(Json.parse("[]"), Right(Arr(Nil)))
    assertEquals(Json.parse("{}"), Right(Obj(Map.empty)))

  test("objects and arrays nest, and spaces between tokens are skipped"):
    val text = """ { "in" : 3 , "app" : { "fn" : 1 , "arg" : [ 2 , false ] } } """
    val expected = Obj(
      Map(
        "in" -> Num(3),
        "app" -> Obj(Map("fn" -> Num(1), "arg" -> Arr(List(Num(2), Bool(false)))))
      )
    )
    assertEquals(Json.parse(text), Right(expected))

  test("keys must be distinct after decoding escapes, even in a nested record"):
    val alias = "\\u0076alue"
    for key <- List("value", alias) do
      val text = s"""{"def":{"value":0,"$key":1}}"""
      assertEquals(Json.parse(text), Left(Failure.Malformed("duplicate key in a JSON object")))

  test("only JSON whitespace separates tokens"):
    assertEquals(Json.parse("[\t0,\r 1]"), Right(Arr(List(Num(0), Num(1)))))
    assert(Json.parse("[0,\u20031]").isLeft)

  test("escapes in strings are decoded"):
    assertEquals(Json.parse(""""a\"b\\c\/d\n\té""""), Right(Str("a\"b\\c/d\n\té")))

  test("a four-digit escape names a character by its code"):
    assertEquals(Json.parse("\"\\u0041\\u00e9\""), Right(Str("A" + 0xe9.toChar)))

  test("the current format rejects unpaired surrogates but accepts U+FFFD and valid pairs"):
    for text <- List("\"\\ud83d\"", "\"\\ude00x\"", "\"\\ud83d\\u0041\"") do
      assert(Json.parse(text).isLeft)
    assertEquals(Json.parse("\"\\ud83d\\ude00\""), Right(Str("😀")))
    assertEquals(Json.parse("\"\\ufffd\""), Right(Str("�")))

  test("the old parser replaces a lone surrogate and leaves the next escape intact"):
    assertEquals(Json.parse("\"\\ud83d\"", replaceUnpaired = true), Right(Str("�")))
    assertEquals(Json.parse("\"\\ude00x\"", replaceUnpaired = true), Right(Str("�x")))
    assertEquals(Json.parse("\"\\ud83d\\u0041\"", replaceUnpaired = true), Right(Str("�A")))

  test("the digits of an escape are ASCII hex digits"):
    // Java accepts Arabic-Indic digits in hex input.
    assert(Json.parse("\"\\u٠٠٤١\"").isLeft)

  test("text that is not one JSON value is refused"):
    val broken = List(
      "",
      "{",
      "[1,]",
      """{"a" 1}""",
      """"open""",
      "nul",
      "1 2",
      """"\x"""",
      """"\u12"""",
      "1.5",
      "99999999999999999999",
      // Lean rejects leading zeros and unescaped control characters.
      "01",
      "[-01]",
      "\"a\tb\"",
      "\"\\na\u0001\""
    )
    for text <- broken do assert(Json.parse(text).isLeft, s"accepted: $text")
end JsonSuite
