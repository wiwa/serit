package serit.kernel

/** One set of kernel rules for an environment and all its extensions. */
enum Rules derives CanEqual:
  case Lean438, Lean436

  private[kernel] def quotientLevel(u: Level): Level = this match
    case Lean438 => Level.Max(Level(1), u)
    case Lean436 => u
