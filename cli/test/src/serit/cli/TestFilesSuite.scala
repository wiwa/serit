package serit.cli

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}
import java.util.concurrent.ExecutionException

import scala.jdk.CollectionConverters.*
import scala.jdk.OptionConverters.*
import scala.util.Using

/** Mill sets `SERIT_TESTS` to the directory of bundled exports. */
class TestFilesSuite extends munit.FunSuite:
  private val root = sys.env.get("SERIT_TESTS").map(Path.of(_))
  private val header = """{"meta":{"format":{"version":"3.1.0"}}}"""

  private def files(group: String): List[Path] =
    root.toList.flatMap: dir =>
      Using.resource(Files.list(dir.resolve(group))): listed =>
        listed.iterator.asScala.filter(_.toString.endsWith(".ndjson")).toList.sorted

  test("the build says where the test files are, and there are some"):
    assert(root.isDefined, "SERIT_TESTS is not set")
    assert(files("good").nonEmpty && files("bad").nonEmpty)

  test("a missing file or a directory gives an input error without a verdict"):
    val dir = root.getOrElse(fail("SERIT_TESTS is not set"))
    for path <- List(dir, dir.resolve("missing.ndjson")) do
      assertEquals(Main.check(path, threads = 1), Left(s"cannot read the file $path"))

  private def checkBytes(bytes: Array[Byte]): Either[String, Verdict] =
    val file = Files.createTempFile("serit", ".ndjson")
    try Main.check(Files.write(file, bytes), threads = 1)
    finally Files.delete(file)

  test("a UTF-8 error before the header is reported at its own line"):
    assertEquals(
      checkBytes(Array(0xff.toByte)),
      Right(Verdict.Reject("line 1: the line is not text in UTF-8"))
    )

  test("a UTF-8 error belongs to its own line, including an incomplete last character"):
    val prefix = header + "\r\n" + """{"ie":0,"sort":0}""" + "\n"
    val incomplete = Array(0xe2.toByte, 0x82.toByte)
    for suffix <- List(incomplete, Array(0xff.toByte, 10.toByte)) do
      assertEquals(
        checkBytes(prefix.getBytes(UTF_8) ++ suffix),
        Right(Verdict.Reject("line 3: the line is not text in UTF-8"))
      )

  test("valid UTF-8 names survive line splitting, including a literal replacement character"):
    val name = """{"in":1,"str":{"pre":0,"str":"α𝔸�"}}"""
    val sort = """{"ie":0,"sort":0}"""
    val axiom = """{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"""
    val bytes = List(header, name, sort, axiom, axiom).mkString("\r\n").getBytes(UTF_8)
    assertEquals(
      checkBytes(bytes),
      Right(Verdict.Reject("line 5: α𝔸� is declared twice"))
    )

  test("a carriage return counts as whitespace within a record"):
    val sort = """{"ie":0,"sort":0}"""
    assertEquals(checkBytes(s"$header\r\n\r$sort".getBytes(UTF_8)), Right(Verdict.Accept))
    val joined = checkBytes(s"$header\r$sort".getBytes(UTF_8))
    assertEquals(joined.map(_.label), Right("reject"))

  test("a split UTF-8 character and an unterminated final line survive buffering"):
    val size = 64 * 1024
    val text = " " * (size - 1) + "𝔸" + " " * size
    val bytes = (text + "\n" + text).getBytes(UTF_8)
    val input = java.io.ByteArrayInputStream(bytes)
    assertEquals(ExportLines(input).toList, List(text, text))

  test("running out of memory in the reader or a worker declines, other failures propagate"):
    // Simulate worker failures without exhausting the test JVM.
    def failWith(error: Throwable): Verdict = throw error // scalafix:ok
    val expected = Verdict.Decline("ran out of memory")
    assertEquals(Main.reportLimits(failWith(OutOfMemoryError())), expected)
    assertEquals(Main.reportLimits(failWith(ExecutionException(OutOfMemoryError()))), expected)
    intercept[ExecutionException]:
      Main.reportLimits(failWith(ExecutionException(IllegalStateException())))

  test("a later decoding failure cannot hide an earlier unsupported record"):
    val term = """{"ie":0,"sort":0}"""
    val metadata = """{"ie":1,"mdata":{"data":{},"expr":0}}"""
    for padding <- List(0, 16384) do
      val prefix = s"$header\n$term\n$metadata\n" + " " * padding
      assertEquals(
        checkBytes(prefix.getBytes(UTF_8) :+ 0xff.toByte),
        Right(Verdict.Decline("line 3: metadata is not supported"))
      )

  test("a skipped block reserves every name and must resolve its indices"):
    val dir = root.getOrElse(fail("SERIT_TESTS is not set"))
    val text = Files.readString(dir.resolve("good/small-elimination.ndjson"))
    val unsafe = text.stripTrailing().replace("\"isUnsafe\":false", "\"isUnsafe\":true")
    assertEquals(checkBytes(unsafe.getBytes(UTF_8)), Right(Verdict.Accept))
    for name <- List(1, 2, 3) do
      val repeated = s"""{"axiom":{"name":$name,"levelParams":[],"type":0,"isUnsafe":false}}"""
      val result = checkBytes((unsafe + "\n" + repeated).getBytes(UTF_8))
      assert(result.exists(_.reason.exists(_.endsWith("is declared twice"))))
    val broken = unsafe.replace("\"type\":11", "\"type\":99")
    assert(checkBytes(broken.getBytes(UTF_8)).exists(_.reason.exists(_.contains("term 99"))))

  test("a safe 3.2 block requires safe constructors"):
    val dir = root.getOrElse(fail("SERIT_TESTS is not set"))
    val text = Files.readString(dir.resolve("good/small-elimination.ndjson"))
    val mixed = text.replaceFirst("\"isUnsafe\":false", "\"isUnsafe\":true")
    val result = checkBytes(mixed.getBytes(UTF_8))
    assert(result.exists(_.reason.exists(_.contains("unsafe type or constructor"))))

  test("an unsafe flag on a recursor cannot hide a rule that disagrees with the kernel"):
    val dir = root.getOrElse(fail("SERIT_TESTS is not set"))
    def flagged(path: String) =
      val text = Files.readString(dir.resolve(path))
      val start = text.indexOf("\"recs\":")
      assert(start >= 0)
      val marked =
        text.take(start) + text.drop(start).replaceFirst("\"isUnsafe\":false", "\"isUnsafe\":true")
      assertNotEquals(marked, text)
      checkBytes(marked.getBytes(UTF_8))
    assertEquals(flagged("good/small-elimination.ndjson"), Right(Verdict.Accept))
    assertEquals(flagged("bad/small-elimination-rule.ndjson").map(_.label), Right("reject"))

  test("simultaneous checks use their own header and rule set"):
    val dir = root.getOrElse(fail("SERIT_TESTS is not set"))
    val paths = List("good/small-elimination.ndjson", "good/quot-mk-first.ndjson")
    val checks = paths.map: path =>
      java.util.concurrent.CompletableFuture.supplyAsync(() =>
        Main.check(dir.resolve(path), threads = 2)
      )
    checks.foreach(check => assertEquals(check.join(), Right(Verdict.Accept)))

  test("the diagnostic names the declaration whose proof failed"):
    val dir = root.getOrElse(fail("SERIT_TESTS is not set"))
    val file = dir.resolve("bad/proof-arguments-differ-with-another.ndjson")
    for threads <- List(1, 4) do
      assertEquals(
        Main.check(file, threads),
        Right(Verdict.Reject("in t, i has type (I (g a h1)), where (I (g b h2)) is expected"))
      )

  test("the CLI distinguishes a missing argument from an unreadable input"):
    val java = ProcessHandle.current.info.command.toScala.getOrElse("java")
    val cli = List(java, "-cp", System.getProperty("java.class.path"), "serit.cli.Main")
    def exitCode(args: String*): Int =
      val command = ProcessBuilder((cli ++ args)*)
      command.redirectError(ProcessBuilder.Redirect.DISCARD).start().waitFor()

    val dir = sys.env("SERIT_TESTS")
    assertEquals(exitCode(), 64)
    assertEquals(exitCode("-j"), 64)
    assertEquals(exitCode("-j", "0", dir), 64)
    assertEquals(exitCode(dir), 66)
    assertEquals(exitCode(Path.of(dir, "missing.ndjson").toString), 66)

  for
    (group, expected) <- List("good" -> Verdict.Accept.label, "bad" -> Verdict.Reject("").label)
    file <- files(group)
  do
    test(s"$group/${file.getFileName}: $expected"):
      assertEquals(Main.check(file, threads = 2).map(_.label), Right(expected))
end TestFilesSuite
