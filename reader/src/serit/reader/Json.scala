package serit.reader

import scala.annotation.tailrec

/** JSON values in Lean's export format. Numeric fields contain integers. */
enum Json derives CanEqual:
  case Null
  case Bool(value: Boolean)
  case Num(value: Long)
  case Str(value: String)
  case Arr(items: List[Json])
  case Obj(fields: Map[String, Json])

object Json:
  /** Malformed input causes a rejection. An unsupported value causes a decline. */
  enum Failure derives CanEqual:
    case Malformed(reason: String)
    case Unsupported(what: String)

  def parse(text: String, replaceUnpaired: Boolean = false): Either[Failure, Json] =
    val parser = Parser(text, replaceUnpaired)
    parser
      .value()
      .flatMap: value =>
        if parser.atEnd then Right(value)
        else Left(Failure.Malformed(s"unexpected text at column ${parser.column}"))

  /** A cursor over one line of JSON. */
  private final class Parser(text: String, replaceUnpaired: Boolean):
    private var pos = 0

    private def malformed(reason: String): Left[Failure, Nothing] = Left(Failure.Malformed(reason))

    private def unexpectedEnd: Left[Failure, Nothing] = malformed("unexpected end of line")

    def column: Int = pos + 1

    def atEnd: Boolean =
      skipSpace()
      pos == text.length

    private def skipSpace(): Unit =
      def space(c: Char) = c == ' ' || c == '\t' || c == '\r' || c == '\n'
      while pos < text.length && space(text(pos)) do pos += 1

    private def expect(c: Char): Either[Failure, Unit] =
      if pos == text.length then unexpectedEnd
      else if text(pos) != c then malformed(s"expected '$c' at column $column")
      else
        pos += 1
        Right(())

    private def word(spelling: String, value: Json): Either[Failure, Json] =
      if !text.startsWith(spelling, pos) then malformed(s"unexpected text at column $column")
      else
        pos += spelling.length
        Right(value)

    def value(): Either[Failure, Json] =
      skipSpace()
      if pos == text.length then unexpectedEnd
      else
        text(pos) match
          case '{' =>
            sequence('}')(field).flatMap: fields =>
              val record = fields.toMap
              if record.size == fields.length then Right(Obj(record))
              else malformed("duplicate key in a JSON object")
          case '[' => sequence(']')(value).map(Arr(_))
          case '"' => string().map(Str(_))
          case 't' => word("true", Bool(true))
          case 'f' => word("false", Bool(false))
          case 'n' => word("null", Null)
          case _   => number()
    end value

    private def number(): Either[Failure, Json] =
      val start = pos
      if text(pos) == '-' then pos += 1
      val digits = pos
      while pos < text.length && text(pos) >= '0' && text(pos) <= '9' do pos += 1
      // Long.parseLong accepts leading zeros that Lean's JSON parser rejects.
      if pos - digits > 1 && text(digits) == '0' then
        malformed(s"a number with a leading zero at column ${start + 1}")
      // Parse indices directly from the line to avoid allocating a substring for each one.
      else
        try Right(Num(java.lang.Long.parseLong(text, start, pos, 10)))
        catch
          case _: NumberFormatException =>
            // Lean and con-leche accept larger JSON integers. Lean exports arbitrary-precision
            // natural number literals as strings, so this limit does not apply to natVal.
            // TODO(disagreement): add a slower path if a real export needs a larger number.
            if pos > digits then Left(Failure.Unsupported("a number beyond 64 bits"))
            else malformed(s"expected a value at column ${start + 1}")
    end number

    private def string(): Either[Failure, String] = expect('"').flatMap(_ => stringContents())

    private def stringContents(): Either[Failure, String] =
      val start = pos
      while pos < text.length && text(pos) != '"' && text(pos) != '\\' && text(pos) >= ' ' do
        pos += 1
      // Strings without escapes need no StringBuilder.
      if pos == text.length then unexpectedEnd
      else if text(pos) == '"' then
        val result = text.substring(start, pos)
        pos += 1
        Right(result)
      else escapedString(StringBuilder(text.substring(start, pos)))

    @tailrec private def escapedString(out: StringBuilder): Either[Failure, String] =
      if pos == text.length then unexpectedEnd
      else
        val c = text(pos)
        pos += 1
        c match
          case '"'  => Right(out.toString)
          case '\\' =>
            escape() match
              case Right(value) =>
                out ++= value
                escapedString(out)
              case Left(error) => Left(error)
          case c if c < ' ' => malformed(s"a control character in a string at column $pos")
          case c            =>
            out += c
            escapedString(out)

    /** Each `\u` escape encodes one UTF-16 unit. */
    private def escape(): Either[Failure, String] =
      if pos == text.length then unexpectedEnd
      else
        val c = text(pos)
        pos += 1
        c match
          case c @ ('"' | '\\' | '/') => Right(c.toString)
          case 'b'                    => Right("\b")
          case 'f'                    => Right("\f")
          case 'n'                    => Right("\n")
          case 'r'                    => Right("\r")
          case 't'                    => Right("\t")
          case 'u'                    =>
            unitAt(pos) match
              case Some(unit) => readSurrogates(unit)
              case None       => malformed(s"bad \\u escape at column $column")
          case c => malformed(s"bad escape '\\$c' at column $pos")

    private def readSurrogates(unit: Char): Either[Failure, String] =
      pos += 4
      val second =
        if unit.isHighSurrogate && text.startsWith("\\u", pos) then
          unitAt(pos + 2).filter(_.isLowSurrogate)
        else None
      second match
        case Some(low) =>
          pos += 6
          Right(s"$unit$low")
        case None if !unit.isSurrogate => Right(unit.toString)
        case None if replaceUnpaired   => Right("\ufffd")
        case None                      => malformed(s"unpaired surrogate at column ${column - 6}")

    /** Lean requires four ASCII hex digits. Java's `Character.digit` accepts other scripts too. */
    private def unitAt(at: Int): Option[Char] =
      val hex = text.slice(at, at + 4)
      def isHex(c: Char) = c < 128 && Character.digit(c, 16) >= 0
      Option.when(hex.length == 4 && hex.forall(isHex))(Integer.parseInt(hex, 16).toChar)

    private def field(): Either[Failure, (String, Json)] =
      skipSpace()
      string().flatMap: key =>
        skipSpace()
        expect(':').flatMap(_ => value()).map(key -> _)

    private def sequence[A](close: Char)(item: () => Either[Failure, A]): Either[Failure, List[A]] =
      pos += 1
      skipSpace()
      if pos < text.length && text(pos) == close then
        pos += 1
        Right(Nil)
      else
        val items = List.newBuilder[A]
        @tailrec def go(): Either[Failure, List[A]] =
          item() match
            case Left(error)  => Left(error)
            case Right(value) =>
              items += value
              skipSpace()
              if pos < text.length && text(pos) == ',' then
                pos += 1
                go()
              else expect(close).map(_ => items.result())
        go()
      end if
    end sequence
  end Parser
end Json
