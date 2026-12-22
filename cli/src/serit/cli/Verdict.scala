package serit.cli

import serit.kernel.{Decl, Env, KernelError}
import serit.reader.ExportError

/** The Lean Kernel Arena assigns these exit codes to verdicts on a single export file. */
enum Verdict(val exitCode: Int, val label: String, val reason: Option[String]) derives CanEqual:
  case Accept extends Verdict(0, "accept", None)

  case Reject(why: String) extends Verdict(1, "reject", Some(why))

  /** An unsupported feature or a resource limit left the validity of the file undecided. */
  case Decline(why: String) extends Verdict(2, "decline", Some(why))

object Verdict:
  def of(added: Either[ExportError | KernelError, Env]): Verdict =
    fromContext(added.left.map((_, None)))

  private[cli] def fromContext(
      added: Either[Env.Failure[ExportError | KernelError], Env]
  ): Verdict =
    added match
      case Right(_)                                       => Accept
      case Left((ExportError.Malformed(line, reason), _)) => Reject(shorten(s"line $line: $reason"))
      case Left((ExportError.Unsupported(line, what), _)) =>
        Decline(shorten(s"line $line: $what is not supported"))
      case Left((error: KernelError, owner)) =>
        val reason = shorten(describe(error, owner))
        if error.isInvalid then Reject(reason) else Decline(reason)

  /** Keep the reason at the end even if a name or literal fills the whole diagnostic. */
  private val maxMessageLength = 2000

  private def shorten(text: String, limit: Int = maxMessageLength): String =
    if text.length <= limit then text
    else
      // Keep UTF-16 surrogate pairs together.
      def cut(i: Int) = if Character.isLowSurrogate(text.charAt(i)) then i - 1 else i
      val half = limit / 2 - 1
      text.take(cut(half)) + "…" + text.drop(cut(text.length - half))

  /** A failure can be anywhere in a mutual block. */
  private def location(decl: Decl): String = decl match
    case Decl.Plain(c)            => c.name.toString
    case Decl.Quot(c)             => c.name.toString
    case Decl.Inductive(block, _) =>
      block.types match
        case first :: _ => s"the inductive block starting with ${first.name}"
        case Nil        => "an empty inductive block"

  private def describe(error: KernelError, owner: Option[Decl]): String =
    import KernelError.*
    val sentence = error match
      case AlreadyDeclared(name)    => s"$name is declared twice"
      case NotAsGenerated(name)     => s"$name is not what the kernel generates under that name"
      case UnknownConstant(name)    => s"the constant $name is not declared"
      case LooseBoundVariable(term) => s"a bound variable is used outside its binder: $term"
      case NotASort(term, tpe)      => s"$term is not a type: its type is $tpe"
      case NotAFunction(arg, tpe)   =>
        s"$arg is given as an argument to a term of type $tpe, which is not a function type"
      case TypeMismatch(term, expected, actual) =>
        s"$term has type $actual, where $expected is expected"
      case WrongLevelCount(constant, expected, actual) =>
        s"$constant takes $expected universe levels and is given $actual"
      case UndeclaredLevelParam(level) =>
        s"the universe level $level has a parameter that the declaration does not"
      case InvalidProjection(term, reason)  => s"the projection $term is not valid: $reason"
      case InvalidDeclaration(name, reason) => s"$name is not valid: $reason"
      case InvalidInductive(name, reason)   => s"$name is not valid: $reason"
      case TooLarge(what)                   => s"$what is too large to compute"
      case TooDeep                          => "a term is nested too deeply"
      case ForeignPrelude(name)             =>
        s"a rule for literals needs $name, which is not declared as in Lean's prelude"
      case ForwardRef(name) => s"$name is used before the declaration that states it"
    error match
      case AlreadyDeclared(_) | NotAsGenerated(_) | InvalidDeclaration(_, _) |
          InvalidInductive(_, _) =>
        sentence
      case _ =>
        owner match
          case Some(decl) => s"in ${shorten(location(decl), maxMessageLength / 2)}, $sentence"
          case None       => sentence
  end describe
end Verdict
