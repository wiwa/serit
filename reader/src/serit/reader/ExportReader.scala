package serit.reader

import java.io.UncheckedIOException
import java.nio.charset.CharacterCodingException
import java.util.HexFormat

import scala.annotation.tailrec
import scala.collection.immutable.ArraySeq
import scala.collection.mutable.{ArrayBuffer, HashSet, LongMap}

import serit.kernel.*

enum ExportError derives CanEqual:
  case Malformed(line: Int, reason: String)

  /** The line may be valid, but uses something this reader does not handle. */
  case Unsupported(line: Int, what: String)

/** The header selects the rules before any declarations enter the environment. */
final case class Export(rules: Rules, declarations: Iterator[Either[ExportError, Decl]])

object ExportReader:
  /** Parsing ahead starts after the header. Index references, declarations and input errors are
    * always resolved in file order.
    */
  def read(
      lines: Iterator[String],
      ahead: Option[Ahead] = None
  ): Either[ExportError, Export] =
    val input = Input()
    input
      .next(lines.nextOption().map(parse(_)))
      .flatMap:
        case None       => Left(ExportError.Malformed(input.number, "the file is empty"))
        case Some(json) =>
          header(json)(using Line(input.number)).map: format =>
            val parsed = ahead match
              case Some(threads) => threads.map(lines)(format.record)
              case None          => lines.map(format.record)
            val declarations = ExportReader(format).declarations(input, parsed)
            Export(format.rules, declarations)
  end read

  /** Report a decoding failure at the line where it occurred, even if a worker parsed ahead. */
  private final class Input:
    var number = 0

    def next(parsed: => Option[Parsed]): Read[Option[Json]] =
      number += 1
      def invalid = Left(ExportError.Malformed(number, "the line is not text in UTF-8"))
      try
        parsed match
          case None              => Right(None)
          case Some(Left(error)) => Left(error(number))
          case Some(Right(json)) => Right(Some(json))
      catch
        case _: CharacterCodingException                                                  => invalid
        case e: UncheckedIOException if e.getCause.isInstanceOf[CharacterCodingException] =>
          invalid
  end Input

  private def header(json: Json)(using Line): Read[Format] =
    if !json.has("meta") then malformed("the file does not start with a \"meta\" record")
    else
      for
        (_, meta) <- json.kind()
        version <- meta.read("format")(_.read("version")(_.string))
        format <- version match
          case v32() => Right(Format.V32)
          case v31() => Right(Format.V31)
          case _     => unsupported(s"export format version $version")
      yield format

  private val v32 = """3\.2\.[0-9]+""".r
  private val v31 = """3\.1\.[0-9]+""".r

  /** The kernel receives the selected rules and never has to interpret the wire format. */
  private enum Format(val rules: Rules) derives CanEqual:
    case V32 extends Format(Rules.Lean438)
    case V31 extends Format(Rules.Lean436)

    def record(text: String): Parsed = parse(text, replaceUnpaired = this == V31)
    def orderedIndices: Boolean = this == V32

    /** Lean 4.38 drops unsafe constants before replay. Every type and constructor in a safe block
      * must remain available. We check even a flagged recursor against the generated one because
      * later workers will see its stated copy.
      */
    def skipBlock(types: List[Boolean], ctors: List[Boolean], recs: List[Boolean])(using
        Line
    ): Read[Boolean] =
      if types.isEmpty then malformed("an inductive declaration without types")
      else if types.forall(identity) then
        if ctors.forall(identity) && recs.forall(identity) then Right(true)
        else malformed("a constructor or recursor not marked unsafe, of types that are")
      else if this == V32 && (types.contains(true) || ctors.contains(true)) then
        malformed("an unsafe type or constructor in a safe inductive block")
      else Right(false)

    def inductiveInfo(t: Fields)(using Line): Read[InductiveInfo] = this match
      case V32 =>
        for
          isImpredicative <- t.read("isImpredicative")(_.bool)
          isK <- t.read("isK")(_.bool)
          hasProjections <- t.read("hasProjections")(_.bool)
          hasEta <- t.read("hasEta")(_.bool)
          hasLargeElim <- t.read("hasLargeElim")(_.bool)
        yield InductiveInfo.Explicit(
          InductiveFlags(
            isImpredicative = isImpredicative,
            isK = isK,
            hasProjections = hasProjections,
            hasEta = hasEta,
            hasLargeElim = hasLargeElim
          )
        )
      case V31 => t.read("isReflexive")(_.bool).map(InductiveInfo.Legacy(_))
  end Format

  /** The consumer supplies the line number after parallel parsing. */
  private type Parsed = Either[Int => ExportError, Json]

  private def parse(line: String, replaceUnpaired: Boolean = false): Parsed =
    try
      Json.parse(line, replaceUnpaired) match
        case Left(Json.Failure.Malformed(reason)) => Left(ExportError.Malformed(_, reason))
        case Left(Json.Failure.Unsupported(what)) => Left(ExportError.Unsupported(_, what))
        case Right(json)                          => Right(json)
    // Lean exports subterms by index, so deep terms usually have shallow JSON records.
    // Lean 4.36 and serit both read a test record nested a million levels deep.
    // TODO(disagreement): revisit recursive parsing if a Lean export exhausts the stack.
    catch
      case _: StackOverflowError =>
        Left(ExportError.Unsupported(_, "a record nested this deeply"))

  /** Lean stores definition heights as unsigned 32-bit integers. */
  private val maxHeight = 0xffffffffL

  private final class Line(val number: Int)

  private type Read[+A] = Either[ExportError, A]

  private def malformed(reason: String)(using line: Line): Left[ExportError, Nothing] =
    Left(ExportError.Malformed(line.number, reason))

  private def unsupported(what: String)(using line: Line): Left[ExportError, Nothing] =
    Left(ExportError.Unsupported(line.number, what))

  private def readAll[A, B](items: List[A])(decode: A => Read[B]): Read[List[B]] =
    val decoded = List.newBuilder[B]
    @tailrec def go(remaining: List[A]): Read[List[B]] = remaining match
      case Nil          => Right(decoded.result())
      case item :: rest =>
        decode(item) match
          case Right(value) =>
            decoded += value
            go(rest)
          case Left(error) => Left(error)
    go(items)

  /** An indexed record has one tag in addition to its index, for example `app` beside `ie`. */
  private type Kind = (tag: String, body: Json)

  extension (json: Json)
    private def has(key: String): Boolean = json match
      case Json.Obj(fields) => fields.contains(key)
      case _                => false

  extension (json: Json)(using Line)
    private def field(key: String): Read[Json] = json match
      case Json.Obj(fields) =>
        fields.get(key) match
          case Some(value) => Right(value)
          case None        => malformed(s"missing field \"$key\"")
      case _ => malformed(s"expected an object with field \"$key\"")

    private def read[A](key: String)(decode: Json => Read[A]): Read[A] =
      json.field(key).flatMap(decode)

    private def kind(index: Option[String] = None): Read[Kind] = json match
      case Json.Obj(fields) =>
        val tags = index.fold(fields)(fields.removed)
        tags.toList match
          case List((tag, body)) => Right((tag, body))
          case _                 => malformed("expected a record of exactly one kind")
      case _ => malformed("expected an object")

    /** Lean exports numeric fields from `Nat`. */
    private def natural: Read[Long] = json match
      case Json.Num(n) if n >= 0 => Right(n)
      case Json.Num(n)           => malformed(s"a negative number: $n")
      case _                     => malformed("expected a number")
    private def int: Read[Int] =
      json.natural.flatMap: n =>
        if n.isValidInt then Right(n.toInt) else malformed(s"number out of range: $n")
    private def string: Read[String] = json match
      case Json.Str(s) => Right(s)
      case _           => malformed("expected a string")
    private def bool: Read[Boolean] = json match
      case Json.Bool(b) => Right(b)
      case _            => malformed("expected true or false")
    private def list: Read[List[Json]] = json match
      case Json.Arr(items) => Right(items)
      case _               => malformed("expected an array")

  end extension

  /** One decoder consumes the fields of an object. In 3.2 any field left over is an error. */
  private final class Fields(private var remaining: Map[String, Json])(using Line):
    def read[A](key: String)(decode: Json => Read[A]): Read[A] =
      remaining.get(key) match
        case None        => malformed(s"missing field \"$key\"")
        case Some(value) =>
          remaining = remaining.removed(key)
          decode(value)

    def readList[A](key: String)(decode: Json => Read[A]): Read[List[A]] =
      read(key)(_.list).flatMap(readAll(_)(decode))

    def finish[A](value: A, format: Format): Read[A] =
      if format == Format.V32 && remaining.nonEmpty then
        malformed(s"unknown field \"${remaining.head._1}\"")
      else Right(value)
  end Fields
end ExportReader

/** Index tables for a single export. */
private final class ExportReader private (format: ExportReader.Format):
  import ExportReader.*

  /** Names and levels reserve index 0. Lean 4.38 requires each table to grow in order. The 3.1
    * reader also accepts sparse indices, which go in the map.
    */
  private final class Table[A](kind: String, zero: Option[A]):
    private val inOrder = ArrayBuffer.from(zero)
    private val others = LongMap.empty[A]

    def define(index: Long, value: A)(using Line): Read[Unit] =
      if find(index).isDefined then malformed(s"$kind $index is defined twice")
      else if index == inOrder.length then
        inOrder += value
        Right(())
      else if format.orderedIndices then
        malformed(s"$kind index $index out of order, expected ${inOrder.length}")
      else
        others(index) = value
        Right(())

    def apply(index: Long)(using Line): Read[A] = find(index) match
      case Some(value) => Right(value)
      case None        => malformed(s"$kind $index is used before it is defined")

    private def find(index: Long): Option[A] =
      if 0 <= index && index < inOrder.length then Some(inOrder(index.toInt))
      else others.get(index)
  end Table

  private val names = Table[Name]("name", Some(Name.Anonymous))
  private val levels = Table[Level]("level", Some(Level.Zero))
  private val exprs = Table[Expr]("term", None)

  // A skipped declaration reserves its name in the file but never enters the kernel environment.
  private val declaredNames = HashSet.empty[Name]

  private def record[A](json: Json)(decode: Fields => Read[A])(using Line): Read[A] = json match
    case Json.Obj(fields) =>
      val input = Fields(fields)
      decode(input).flatMap(input.finish(_, format))
    case _ => malformed("expected an object")

  private def declarations(input: Input, parsed: Iterator[Parsed]): Iterator[Read[Decl]] =
    def step(more: Boolean): Option[(Read[Decl], Boolean)] =
      def stop(error: ExportError): Option[(Read[Decl], Boolean)] = Some((Left(error), false))
      @tailrec def next(): Option[(Read[Decl], Boolean)] =
        input.next(parsed.nextOption()) match
          case Left(error)       => stop(error)
          case Right(None)       => None
          case Right(Some(json)) =>
            entry(json)(using Line(input.number)) match
              case Left(error)       => stop(error)
              case Right(None)       => next()
              case Right(Some(decl)) => Some((Right(decl), true))
      if more then next() else None
    Iterator.unfold(true)(step)

  private def entry(json: Json)(using Line): Read[Option[Decl]] =
    if json.has("in") then define(json, "in", names)(name)
    else if json.has("il") then define(json, "il", levels)(level)
    else if json.has("ie") then define(json, "ie", exprs)(expr)
    else json.kind().flatMap(declaration)

  private def define[A](json: Json, key: String, table: Table[A])(decode: Kind => Read[A])(using
      Line
  ): Read[Option[Decl]] =
    for
      index <- json.read(key)(_.natural)
      kind <- json.kind(Some(key))
      value <- decode(kind)
      _ <- table.define(index, value)
    yield None

  private def nameAt(index: Json)(using Line): Read[Name] = index.natural.flatMap(names(_))
  private def levelAt(index: Json)(using Line): Read[Level] = index.natural.flatMap(levels(_))
  private def exprAt(index: Json)(using Line): Read[Expr] = index.natural.flatMap(exprs(_))

  private def name(kind: Kind)(using Line): Read[Name] = kind match
    case ("str", json) =>
      record(json): part =>
        for
          prefix <- part.read("pre")(nameAt)
          suffix <- part.read("str")(_.string)
        yield Name.Str(prefix, suffix)
    case ("num", json) =>
      record(json): part =>
        for
          prefix <- part.read("pre")(nameAt)
          suffix <- part.read("i")(_.natural)
        yield Name.Num(prefix, suffix)
    case (other, _) => malformed(s"unknown kind of name: $other")

  private def level(kind: Kind)(using Line): Read[Level] =
    def pair(of: Json, mk: (Level, Level) => Level): Read[Level] =
      of.list.flatMap:
        case List(a, b) => levelAt(a).flatMap(left => levelAt(b).map(mk(left, _)))
        case _          => malformed(s"\"${kind.tag}\" needs two levels")
    kind match
      case ("succ", of)  => levelAt(of).map(Level.Succ(_))
      case ("max", of)   => pair(of, Level.Max(_, _))
      case ("imax", of)  => pair(of, Level.IMax(_, _))
      case ("param", of) => nameAt(of).map(Level.Param(_))
      case (other, _)    => malformed(s"unknown kind of level: $other")

  private def expr(kind: Kind)(using Line): Read[Expr] =
    // Binder names appear in diagnostics. Implicitness matters only during elaboration.
    def binder(json: Json, mk: (Name, Expr, Expr) => Expr): Read[Expr] = record(json): b =>
      for
        name <- b.read("name")(nameAt)
        tpe <- b.read("type")(exprAt)
        body <- b.read("body")(exprAt)
        _ <- b
          .read("binderInfo")(_.string)
          .flatMap:
            case "default" | "implicit" | "strictImplicit" | "instImplicit" => Right(())
            case other => malformed(s"unknown binder information: $other")
      yield mk(name, tpe, body)
    kind match
      case ("bvar", index) =>
        index.int.flatMap: n =>
          if n > Expr.MaxBVarIndex then malformed(s"bound variable index out of range: $n")
          else Right(Expr.BVar(n))
      case ("sort", of)    => levelAt(of).map(Expr.Sort(_))
      case ("const", json) =>
        record(json): c =>
          for
            name <- c.read("name")(nameAt)
            levels <- c.readList("us")(levelAt)
          yield Expr.Const(name, levels)
      case ("app", json) =>
        record(json): app =>
          for
            fn <- app.read("fn")(exprAt)
            arg <- app.read("arg")(exprAt)
          yield Expr.App(fn, arg)
      case ("lam", b)     => binder(b, Expr.Lam(_, _, _))
      case ("forallE", b) => binder(b, Expr.Pi(_, _, _))
      // Typing ignores the nondep hint. Lean 4.36 compares it in generated recursors and rejects
      // tests/good/let-marks-differ.ndjson. serit, con-leche and nanoda accept that file.
      // TODO(disagreement): revisit if the hint affects typing.
      case ("letE", json) =>
        record(json): let =>
          for
            name <- let.read("name")(nameAt)
            tpe <- let.read("type")(exprAt)
            value <- let.read("value")(exprAt)
            body <- let.read("body")(exprAt)
            _ <- let.read("nondep")(_.bool)
          yield Expr.Let(name, tpe, value, body)
      case ("proj", json) =>
        record(json): proj =>
          for
            name <- proj.read("typeName")(nameAt)
            index <- proj.read("idx")(_.int)
            struct <- proj.read("struct")(exprAt)
          yield Expr.Proj(name, index, struct)
      case ("natVal", number) =>
        number.string.flatMap: digits =>
          val written = digits.nonEmpty && digits.forall(c => c >= '0' && c <= '9')
          val literal = Option.when(written)(BigInt(digits)).flatMap(Literal.nat)
          literal match
            case Some(value) => Right(Expr.Lit(value))
            case None        => malformed(s"not a natural number: $digits")
      case ("byteArrayVal", data) if format == Format.V32 =>
        data.string.flatMap: hex =>
          def digit(c: Char) = (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')
          if hex.length % 2 != 0 || !hex.forall(digit) then
            malformed("a byte array must use pairs of lowercase hexadecimal digits")
          else
            val bytes = ArraySeq.unsafeWrapArray(HexFormat.of().parseHex(hex))
            Right(Expr.Lit(Literal.Bytes(bytes)))
      case ("strVal", text) => text.string.map(value => Expr.Lit(Literal.Str(value)))
      // Lean looks through metadata during type inference and compares it in generated
      // constants, so erasing it can change the verdict. con-leche stops with an error.
      // TODO(disagreement): match Lean's handling if exports with `--export-mdata` matter.
      case ("mdata", _) => unsupported("metadata")
      case (other, _)   => malformed(s"unknown kind of term: $other")
    end match
  end expr

  /** Resolve all indices and reserve every name, even for declarations omitted from replay. */
  private def declaration(kind: Kind)(using Line): Read[Option[Decl]] = kind match
    case ("axiom", json) =>
      record(json): body =>
        for
          sig <- signature(body)
          unsafe <- body.read("isUnsafe")(_.bool)
        yield Option.unless(unsafe)(Decl.Plain(Constant.Axiom(sig)))
    case ("def", json) =>
      record(json): body =>
        for
          sig <- signature(body)
          value <- body.read("value")(exprAt)
          info <- body.read("hints")(hints)
          safe <- body
            .read("safety")(_.string)
            .flatMap:
              case "safe"               => Right(true)
              case "unsafe" | "partial" => Right(false)
              case other                => malformed(s"unknown safety: $other")
          _ <- body.readList("all")(nameAt)
        yield Option.when(safe)(Decl.Plain(Constant.Definition(sig, value, info)))
    case ("thm", json) =>
      record(json): body =>
        for
          sig <- signature(body)
          proof <- body.read("value")(exprAt)
          _ <- body.readList("all")(nameAt)
        yield Some(Decl.Plain(Constant.Theorem(sig, proof)))
    case ("opaque", json) =>
      record(json): body =>
        for
          sig <- signature(body)
          value <- body.read("value")(exprAt)
          unsafe <- body.read("isUnsafe")(_.bool)
          _ <- body.readList("all")(nameAt)
        yield Option.unless(unsafe)(Decl.Plain(Constant.Opaque(sig, value)))
    case ("quot", json) =>
      record(json): body =>
        for
          sig <- signature(body)
          q <- body.read("kind")(quotKind)
        yield Some(Decl.Quot(Constant.Quot(sig, q)))
    case ("inductive", json) => record(json)(inductive)
    case ("meta", _)         => malformed("the header must be the first record")
    // An unknown record could introduce constants we would miss by skipping it.
    // TODO(disagreement): support new kinds when Lean's exporter writes them.
    case (other, _) => unsupported(s"a record of kind \"$other\"")
  end declaration

  private def signature(fields: Fields)(using Line): Read[Signature] =
    for
      name <- fields.read("name")(nameAt)
      params <- fields.readList("levelParams")(nameAt)
      tpe <- fields.read("type")(exprAt)
      _ <- if declaredNames.add(name) then Right(()) else malformed(s"$name is declared twice")
    yield Signature(name, params, tpe)

  private def hints(json: Json)(using Line): Read[Hints] = json match
    case Json.Str("opaque")       => Right(Hints.Opaque)
    case Json.Str("abbrev")       => Right(Hints.Abbrev)
    case _ if json.has("regular") =>
      record(json): fields =>
        fields
          .read("regular")(_.natural)
          .flatMap: height =>
            if height > maxHeight then malformed(s"height out of range: $height")
            else Right(Hints.Regular(height))
    case _ => malformed("unknown reducibility hints")

  private def quotKind(json: Json)(using Line): Read[QuotKind] =
    json.string.flatMap:
      case "type" => Right(QuotKind.Type)
      case "ctor" => Right(QuotKind.Ctor)
      case "lift" => Right(QuotKind.Lift)
      case "ind"  => Right(QuotKind.Ind)
      case other  => malformed(s"unknown kind of quotient constant: $other")

  private def inductiveType(t: Fields)(using Line): Read[Constant.Inductive] =
    for
      sig <- signature(t)
      numParams <- t.read("numParams")(_.int)
      numIndices <- t.read("numIndices")(_.int)
      all <- t.readList("all")(nameAt)
      ctors <- t.readList("ctors")(nameAt)
      numNested <- t.read("numNested")(_.int)
      isRec <- t.read("isRec")(_.bool)
      info <- format.inductiveInfo(t)
    yield Constant.Inductive(sig, numParams, numIndices, all, ctors, numNested, isRec, info)

  private def constructor(c: Fields)(using Line): Read[Constant.Constructor] =
    for
      sig <- signature(c)
      induct <- c.read("induct")(nameAt)
      index <- c.read("cidx")(_.int)
      numParams <- c.read("numParams")(_.int)
      numFields <- c.read("numFields")(_.int)
    yield Constant.Constructor(sig, induct, index, numParams, numFields)

  private def recursor(r: Fields)(using Line): Read[Constant.Recursor] =
    def rule(input: Json): Read[RecursorRule] = record(input): json =>
      for
        ctor <- json.read("ctor")(nameAt)
        numFields <- json.read("nfields")(_.int)
        rhs <- json.read("rhs")(exprAt)
      yield RecursorRule(ctor, numFields, rhs)

    for
      rules <- r.readList("rules")(rule)
      sig <- signature(r)
      all <- r.readList("all")(nameAt)
      numParams <- r.read("numParams")(_.int)
      numIndices <- r.read("numIndices")(_.int)
      numMotives <- r.read("numMotives")(_.int)
      numMinors <- r.read("numMinors")(_.int)
      k <- r.read("k")(_.bool)
    yield Constant.Recursor(sig, all, numParams, numIndices, numMotives, numMinors, rules, k)
  end recursor

  private def inductive(json: Fields)(using Line): Read[Option[Decl]] =
    def members[A](key: String)(decode: Fields => Read[A]): Read[(List[A], List[Boolean])] =
      def member(input: Json): Read[(A, Boolean)] =
        record(input): fields =>
          for
            value <- decode(fields)
            unsafe <- fields.read("isUnsafe")(_.bool)
          yield (value, unsafe)
      json.readList(key)(member).map(_.unzip)

    def families(types: List[Constant.Inductive], ctors: List[Constant.Constructor]) =
      val ctorTypes = ctors.map(c => c.name -> c.sig.tpe).toMap
      readAll(types): t =>
        readAll(t.ctors): name =>
          ctorTypes.get(name) match
            case Some(tpe) => Right(name -> tpe)
            case None      => malformed(s"constructor $name of ${t.name} is missing")
        .map(InductiveType(t.name, t.sig.tpe, _, t.info.flags))

    for
      (types, unsafeTypes) <- members("types")(inductiveType)
      (ctors, unsafeCtors) <- members("ctors")(constructor)
      (recs, unsafeRecs) <- members("recs")(recursor)
      skip <- format.skipBlock(unsafeTypes, unsafeCtors, unsafeRecs)
      result <-
        if skip then Right(None)
        else
          val first = types.head
          families(types, ctors).map: declaredTypes =>
            val block = InductiveDecl(first.sig.levelParams, first.numParams, declaredTypes)
            Some(Decl.Inductive(block, types ++ ctors ++ recs))
    yield result
  end inductive
end ExportReader
