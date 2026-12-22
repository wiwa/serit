package serit.kernel

/** Why a declaration was not added to the environment. */
enum KernelError derives CanEqual:
  case AlreadyDeclared(name: Name)

  /** The export and the kernel disagree on the presence or contents of `name`. */
  case NotAsGenerated(name: Name)
  case UnknownConstant(name: Name)
  case LooseBoundVariable(term: Expr)
  case NotASort(term: Expr, tpe: Expr)
  case NotAFunction(term: Expr, tpe: Expr)
  case TypeMismatch(term: Expr, expected: Expr, actual: Expr)
  case WrongLevelCount(constant: Name, expected: Int, actual: Int)
  case UndeclaredLevelParam(level: Level)
  case InvalidProjection(term: Expr, reason: String)
  case InvalidDeclaration(name: Name, reason: String)
  case InvalidInductive(name: Name, reason: String)

  /** Exceeding the size limit causes a rejection, as in Lean and con-leche. Even a valid equality
    * can exceed the limit. TODO(disagreement): decide whether this should be a decline.
    */
  case TooLarge(what: String)

  /** Stack exhaustion leaves the verdict undecided. See the depth comparison in `design.md`.
    * TODO(disagreement): revisit if a real export reaches this limit.
    */
  case TooDeep

  /** A literal rule needs a prelude declaration that is missing or has an unexpected shape. See
    * `Prelude.require` for the distinction between a missing dependency and a failed shortcut.
    */
  case ForeignPrelude(name: Name)

  /** A later declaration in the file states the constant. See [[Env.add]]. */
  case ForwardRef(name: Name)

  /** Distinguishes rejections from declines for the CLI verdict. */
  def isInvalid: Boolean = this match
    case TooDeep | ForeignPrelude(_) | ForwardRef(_) => false
    case AlreadyDeclared(_) | NotAsGenerated(_) | UnknownConstant(_) | LooseBoundVariable(_) |
        NotASort(_, _) | NotAFunction(_, _) | TypeMismatch(_, _, _) | WrongLevelCount(_, _, _) |
        UndeclaredLevelParam(_) | InvalidProjection(_, _) | InvalidDeclaration(_, _) |
        InvalidInductive(_, _) | TooLarge(_) =>
      true
end KernelError
