package serit.cli

import java.io.{ByteArrayOutputStream, InputStream}
import java.nio.ByteBuffer
import java.nio.charset.StandardCharsets.UTF_8

import scala.annotation.tailrec

/** Split on LF alone. CR is JSON whitespace, so two records separated by a bare CR share a line.
  * Decode one complete line at a time so a bad byte cannot hide an earlier record.
  */
private[cli] final class ExportLines(input: InputStream) extends Iterator[String]:
  private val decoder = UTF_8.newDecoder()
  private val bufferSize = 64 * 1024
  private val bytes = new Array[Byte](bufferSize)
  private val partial = ByteArrayOutputStream()
  private var pos = 0
  private var end = 0

  def hasNext: Boolean =
    if pos == end then
      pos = 0
      end = input.read(bytes)
    pos < end

  def next(): String =
    if !hasNext then Iterator.empty.next()
    else decoder.decode(line()).toString

  /** Save an unfinished record across reads, including the last read at EOF. */
  @tailrec private def line(): ByteBuffer =
    val start = pos
    while pos < end && bytes(pos) != '\n' do pos += 1
    val size = pos - start
    val complete = pos < end
    if complete then pos += 1
    if complete && partial.size() == 0 then ByteBuffer.wrap(bytes, start, size)
    else
      partial.write(bytes, start, size)
      if !complete && hasNext then line()
      else
        val result = ByteBuffer.wrap(partial.toByteArray)
        partial.reset()
        result
end ExportLines
