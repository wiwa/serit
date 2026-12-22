package serit.reader

import serit.kernel.*

class ExportReaderSuite extends munit.FunSuite:
  private val header = """{"meta":{"format":{"version":"3.1.0"}}}"""

  private val current = header.replace("3.1.0", "3.2.0")

  private def records(
      lines: Iterator[String],
      ahead: Option[Ahead] = None
  ): List[Either[ExportError, Decl]] =
    ExportReader.read(lines, ahead) match
      case Left(error) => List(Left(error))
      case Right(file) => file.declarations.toList

  private def read(lines: String*): List[Either[ExportError, Decl]] =
    records((header +: lines).iterator)

  // Term 0 is Prop. Name 1 is p.
  private val prop = """{"ie":0,"sort":0}"""
  private val p = """{"in":1,"str":{"pre":0,"str":"p"}}"""

  private val axiom = """{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"""

  test("an axiom is read with its name and type"):
    val expected: Constant.Plain = Constant.Axiom(Signature(Name("p"), Nil, Expr.Prop))
    assertEquals(read(prop, p, axiom), List(Right(Decl.Plain(expected))))

  test("a file must start with a header"):
    assertEquals(
      records(Iterator(prop)),
      List(Left(ExportError.Malformed(1, "the file does not start with a \"meta\" record")))
    )
    assertEquals(
      records(Iterator.empty),
      List(Left(ExportError.Malformed(1, "the file is empty")))
    )

  test("a header cannot double as a declaration"):
    for extra <- List("thm", "") do
      val both = s"""{"meta":{"format":{"version":"3.1.0"}},"$extra":{}}"""
      assertEquals(
        records(Iterator(both)),
        List(Left(ExportError.Malformed(1, "expected a record of exactly one kind")))
      )

  test("a supported format has a numeric patch version"):
    def withVersion(version: String) =
      val meta = s"""{"meta":{"format":{"version":"$version"}}}"""
      records(Iterator(meta))
    assertEquals(withVersion("3.1.12"), Nil)
    assertEquals(withVersion("3.2.0"), Nil)
    for v <- List("2.0.0", "3.1.", "3.1.nonsense", "3.1.0.1", "3.10.0", "3.2.", "3.2.beta", "3.3.0")
    do
      assertEquals(
        withVersion(v),
        List(Left(ExportError.Unsupported(1, s"export format version $v")))
      )

  test("the format alone selects the rules"):
    def selected(format: String) =
      val meta = s"""{"meta":{"exporter":{"version":"3.1.0"},"format":{"version":"$format"}}}"""
      ExportReader.read(Iterator(meta)).map(_.rules)
    assertEquals(selected("3.2.0"), Right(Rules.Lean438))
    assertEquals(selected("3.1.4"), Right(Rules.Lean436))
    assertEquals(selected("3.0.1"), Left(ExportError.Unsupported(1, "export format version 3.0.1")))

  test("a blank line is a malformed record, including before the header"):
    for lines <- List(List("", current), List(current, " \t", prop)) do
      val line = lines.indexWhere(_.isBlank) + 1
      assertEquals(
        records(lines.iterator),
        List(Left(ExportError.Malformed(line, "unexpected end of line")))
      )

  test("the parser handles a lone surrogate according to the header, including with read-ahead"):
    val high = "\\ud800"
    val unpaired = s"""{"in":1,"str":{"pre":0,"str":"$high"}}"""
    scala.util.Using.resource(Ahead(threads = 2)): ahead =>
      def parse(version: String) =
        records(Iterator(header.replace("3.1.0", version), prop, unpaired), Some(ahead))
      assertEquals(parse("3.1.0"), Nil)
      assert(parse("3.2.0").exists(_.left.exists {
        case ExportError.Malformed(3, why) => why.contains("unpaired surrogate")
        case _                             => false
      }))

  test("byte arrays use pairs of lowercase hex digits after JSON decoding"):
    def readBytes(hex: String, version: String = "3.2.0") =
      val bytes = s"""{"ie":0,"byteArrayVal":"$hex"}"""
      val theorem = """{"thm":{"name":1,"levelParams":[],"type":1,"value":0,"all":[1]}}"""
      val sort = """{"ie":1,"sort":0}"""
      records(Iterator(header.replace("3.1.0", version), p, bytes, sort, theorem))
    def expected(bytes: Byte*) =
      val value = Literal.Bytes(scala.collection.immutable.ArraySeq.from(bytes))
      val sig = Signature(Name("p"), Nil, Expr.Prop)
      List(Right(Decl.Plain(Constant.Theorem(sig, Expr.Lit(value)))))
    assertEquals(readBytes(""), expected())
    assertEquals(readBytes("0080f\\u0066"), expected(0, -128, -1))
    for invalid <- List("0", "ff0", "AA", "00gg", "１２", "00 01") do
      assert(
        readBytes(invalid).exists(_.left.exists {
          case ExportError.Malformed(3, _) => true
          case _                           => false
        }),
        invalid
      )
    assertEquals(
      readBytes("ff", "3.1.0"),
      List(Left(ExportError.Malformed(3, "unknown kind of term: byteArrayVal")))
    )

  test("reading stops at the first line that cannot be read"):
    val read2 = read(prop, """{"ie":1,"app":{"fn":0,"arg":7}}""", p)
    assertEquals(read2, List(Left(ExportError.Malformed(3, "term 7 is used before it is defined"))))

  test("a line nested too deeply to read is not supported, and one that is not text is malformed"):
    val deep = "[" * 10_000_000
    assertEquals(
      read(prop, deep, p),
      List(Left(ExportError.Unsupported(3, "a record nested this deeply")))
    )
    val cause = java.nio.charset.MalformedInputException(1)
    // BufferedReader.lines wraps a decoding failure in UncheckedIOException.
    def undecodable: String = throw java.io.UncheckedIOException(cause) // scalafix:ok
    val lines = Iterator(header, prop) ++ Iterator.continually(undecodable)
    assertEquals(
      records(lines),
      List(Left(ExportError.Malformed(3, "the line is not text in UTF-8")))
    )

  test("lines parsed ahead on other threads are read as they are otherwise"):
    // The line number must survive several batches of table entries.
    val valid = List(current, prop, p, axiom) ++ (1 to 5000).map(i => s"""{"ie":$i,"sort":0}""")
    val lines = valid ++ List("{", axiom)
    val expected = records(lines.iterator)
    assertEquals(
      expected.last,
      Left(ExportError.Malformed(valid.length + 1, "unexpected end of line"))
    )
    scala.util.Using.resource(Ahead(threads = 3)): ahead =>
      assertEquals(records(lines.iterator, Some(ahead)), expected)

  test("an index is defined once"):
    assertEquals(read(prop, prop), List(Left(ExportError.Malformed(3, "term 0 is defined twice"))))

  test("format 3.2 requires each index to be the next one in its table"):
    val skipped = List(
      """{"in":2,"str":{"pre":0,"str":"gap"}}""",
      """{"il":2,"succ":0}""",
      """{"ie":1,"sort":0}"""
    )
    for record <- skipped do
      val result = records(Iterator(current, record))
      assert(result.exists(_.left.exists {
        case ExportError.Malformed(2, why) => why.contains("out of order")
        case _                             => false
      }))

  test("the format 3.1 reader also accepts sparse and out-of-order indices"):
    val far = 1_000_000_000_000L
    def propAt(index: Long) = s"""{"ie":$index,"sort":0}"""
    def axiomOfType(index: Long) =
      s"""{"axiom":{"name":1,"levelParams":[],"type":$index,"isUnsafe":false}}"""
    val expected: Constant.Plain = Constant.Axiom(Signature(Name("p"), Nil, Expr.Prop))
    for index <- List(far, 5L) do
      assertEquals(
        read(p, propAt(index), propAt(1), axiomOfType(index)),
        List(Right(Decl.Plain(expected)))
      )
      assertEquals(
        read(propAt(index), propAt(index)),
        List(Left(ExportError.Malformed(3, s"term $index is defined twice")))
      )
    assertEquals(
      read(propAt(far), propAt(far - 1), """{"ie":0,"app":{"fn":1,"arg":1}}"""),
      List(Left(ExportError.Malformed(4, "term 1 is used before it is defined")))
    )

  test("every number in the format is a natural number"):
    assertEquals(
      read("""{"ie":-1,"sort":0}"""),
      List(Left(ExportError.Malformed(2, "a negative number: -1")))
    )
    assertEquals(
      read("""{"in":1,"num":{"pre":0,"i":-3}}"""),
      List(Left(ExportError.Malformed(2, "a negative number: -3")))
    )

  test("a record is of exactly one kind"):
    val both = """{"ie":1,"sort":0,"bvar":0}"""
    assertEquals(
      read(both),
      List(Left(ExportError.Malformed(2, "expected a record of exactly one kind")))
    )

  test("a skipped declaration reserves its name, even at a different name index"):
    val alias = """{"in":2,"str":{"pre":0,"str":"p"}}"""
    val skipped = List(
      """{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":true}}""",
      """{"opaque":{"name":2,"levelParams":[],"type":0,"value":0,"isUnsafe":true,"all":[2]}}""",
      """{"def":{"name":2,"levelParams":[],"type":0,"value":0,"hints":"opaque","safety":"unsafe","all":[2]}}""",
      """{"def":{"name":2,"levelParams":[],"type":0,"value":0,"hints":"opaque","safety":"partial","all":[2]}}"""
    )
    for version <- List(current, header); decl <- skipped do
      val prefix = List(version, prop, p, alias)
      assertEquals(records((prefix :+ decl).iterator), Nil)
      for pair <- List(List(decl, axiom), List(axiom, decl), List(decl, decl)) do
        val result = records((prefix ++ pair).iterator)
        assertEquals(result.last, Left(ExportError.Malformed(6, "p is declared twice")))

  test("skipping a definition still requires all its fields and valid indices"):
    val badValue =
      """{"def":{"name":1,"levelParams":[],"type":0,"value":9,"hints":"opaque","safety":"unsafe","all":[1]}}"""
    val badNames =
      """{"def":{"name":1,"levelParams":[],"type":0,"value":0,"hints":"opaque","safety":"partial","all":[9]}}"""
    for version <- List(current, header) do
      def check(decl: String, reason: String) =
        assertEquals(
          records(Iterator(version, prop, p, decl)),
          List(Left(ExportError.Malformed(4, reason)))
        )
      check("""{"def":{"safety":"unsafe"}}""", "missing field \"name\"")
      check(badValue, "term 9 is used before it is defined")
      check(badNames, "name 9 is used before it is defined")

  test("3.2 checks the fields of each record, including hints the kernel discards"):
    val invalid = List(
      """{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false,"extra":0}}""",
      """{"ie":1,"app":{"fn":0,"arg":0,"extra":0}}""",
      """{"ie":1,"lam":{"name":0,"type":0,"body":0,"binderInfo":"unknown"}}""",
      """{"ie":1,"letE":{"name":0,"type":0,"value":0,"body":0,"nondep":1}}""",
      """{"def":{"name":1,"levelParams":[],"type":0,"value":0,"hints":{"regular":1,"extra":0},"safety":"safe","all":[1]}}"""
    )
    for entry <- invalid do
      val result = records(Iterator(current, prop, p, entry))
      assert(result.exists(_.left.exists(_.isInstanceOf[ExportError.Malformed])), entry)

  test("a theorem is read whatever it is marked: Lean has no unsafe theorems"):
    val theorem =
      """{"thm":{"name":1,"levelParams":[],"type":0,"value":9,"all":[1],"isUnsafe":true}}"""
    // The bogus safety flag must not hide a missing proof.
    assertEquals(
      read(prop, p, theorem),
      List(Left(ExportError.Malformed(4, "term 9 is used before it is defined")))
    )

  test("a number beyond 64 bits is not supported"):
    assertEquals(
      read("""{"in":1,"num":{"pre":0,"i":99999999999999999999}}"""),
      List(Left(ExportError.Unsupported(2, "a number beyond 64 bits")))
    )

  test("a file with metadata is declined, wherever the metadata is"):
    assertEquals(
      read(prop, """{"ie":1,"mdata":{"data":{},"expr":0}}"""),
      List(Left(ExportError.Unsupported(3, "metadata")))
    )

  test("an unsafe inductive must still supply its fields"):
    val incomplete = """{"inductive":{"types":[{"isUnsafe":true}],"ctors":[],"recs":[]}}"""
    for version <- List(current, header) do
      assertEquals(
        records(Iterator(version, incomplete)),
        List(Left(ExportError.Malformed(2, "missing field \"name\"")))
      )

  test("a 3.1 block with a safe type still submits its unsafe constructor to the kernel"):
    val ctor = """{"in":2,"str":{"pre":1,"str":"mk"}}"""
    val family =
      """{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1],"ctors":[2],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}"""
    val member =
      """{"name":2,"levelParams":[],"type":1,"induct":1,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":true}"""
    val block = s"""{"inductive":{"types":[$family],"ctors":[$member],"recs":[]}}"""
    def decode(line: String) = read(p, ctor, prop, """{"ie":1,"const":{"name":1,"us":[]}}""", line)
    assertEquals(decode(block).map(_.map(_.names)), List(Right(List(Name("p"), Name("p", "mk")))))
    assertEquals(decode(block.replace("\"isUnsafe\":false", "\"isUnsafe\":true")), Nil)
    val reversed = block
      .replace("\"isUnsafe\":true", "\"isUnsafe\":false")
      .replaceFirst("\"isUnsafe\":false", "\"isUnsafe\":true")
    assert(decode(reversed).exists(_.left.exists(_.isInstanceOf[ExportError.Malformed])))

  test("a record of an unknown kind is not supported, whatever it is marked"):
    for marked <- List("true", "false") do
      assertEquals(
        read(s"""{"structure":{"name":1,"isUnsafe":$marked}}"""),
        List(Left(ExportError.Unsupported(2, "a record of kind \"structure\"")))
      )
end ExportReaderSuite
