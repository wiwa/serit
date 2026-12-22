package serit.kernel

import scala.annotation.tailrec
import scala.collection.mutable

import Expr.*

/** In a field of type `List Tree`, the new type `Tree` occurs in a parameter of `List`. Replace
  * `List Tree` with an auxiliary type whose constructors are those of `List` specialised to `Tree`.
  * This gives a mutual block that [[Inductive]] can check. [[Flat.restore]] translates the
  * generated recursors back to the original types.
  */
private[kernel] object Nested:
  private val reserved = Name("_nested")

  /** A copy of `ind` at `levels` specialised to `args`. The arguments use the shared parameter
    * variables of the flattened block. `ctors` maps each copy back to the original constructor.
    */
  private final case class Aux(
      name: Name,
      ind: Name,
      levels: List[Level],
      args: List[Expr],
      ctors: Map[Name, Name]
  )

  def flatten(decl: InductiveDecl)(using Checker): Check[Flat] =
    for
      _ <- requireUnreserved(decl)
      opened <- openParams(decl, decl.types.head.tpe)
      flat <- Flattening(decl, opened.fvars).result
    yield flat

  /** Scan newly added auxiliary types too, since their constructors can contain further nested
    * occurrences.
    */
  private final class Flattening(decl: InductiveDecl, params: Vector[FVar]):
    private val declLevels = decl.levelParams.map(Level.Param(_))
    private val types = mutable.ArrayBuffer.from(decl.types)
    private val aux = mutable.ArrayBuffer.empty[Aux]
    private var lastNumber = 0

    def result(using Checker): Check[Flat] =
      @tailrec def go(position: Int): Check[Flat] =
        if position == types.length then
          val flat = InductiveDecl(decl.levelParams, decl.numParams, types.toList)
          Right(Flat(flat, written = decl, params, aux.toVector))
        else
          val tpe = types(position)
          val ctors =
            Check.traverse(tpe.ctors)((name, ctorType) => translate(ctorType).map(name -> _))
          ctors match
            case Right(translated) =>
              types(position) = tpe.copy(ctors = translated)
              go(position + 1)
            case Left(error) => Left(error)
      go(0)
    end result

    private def mentionsDecl(e: Expr): Boolean = e.exists:
      case Const(name, _) => types.exists(_.name == name)
      case _              => false

    /** Skip occupied type names such as `_nested.List_1`. A constructor or recursor name can still
      * collide with an earlier declaration. In the two `nested-aux-*` fixtures Lean replays `Tree`
      * before the conflicting axiom. con-leche declines at the axiom. See `design.md` for the order
      * comparison. TODO(disagreement): check whether freshening the whole block would preserve the
      * exported recursor names.
      */
    @tailrec private def auxName(copied: Name)(using Checker): Name =
      lastNumber += 1
      val name = (reserved ++ copied).appendAfter(s"_$lastNumber")
      if stated.contains(name) then auxName(copied) else name

    /** Each distinct specialisation needs one copy of the entire mutual block containing `ind`. */
    private def auxiliary(
        ind: Constant.Inductive,
        levels: List[Level],
        args: List[Expr]
    )(using Checker): Check[Name] =
      aux.find(a => a.ind == ind.name && a.levels == levels && a.args == args) match
        case Some(known) => Right(known.name)
        case None        =>
          Check
            .traverse(ind.all)(other => addAuxiliary(other, levels, args).map(other -> _))
            .flatMap: made =>
              made.toMap
                .get(ind.name)
                .toRight(
                  KernelError
                    .InvalidInductive(ind.name, "it is not among the types declared with it")
                )

    private def addAuxiliary(other: Name, levels: List[Level], args: List[Expr])(using
        Checker
    ): Check[Name] =
      find[Constant.Inductive](other)
        .toRight(KernelError.UnknownConstant(other))
        .flatMap: copied =>
          val name = auxName(other)
          def specialised(c: Constant) = applied(c.typeAt(levels), args).map(Expr.pis(params, _))
          val ctors = copied.ctors.map(ctor => ctor.replacePrefix(other, name) -> ctor)
          for
            ctorTypes <- Check.traverse(ctors): (copy, ctor) =>
              constant(ctor).flatMap(specialised).map(copy -> _)
            tpe <- specialised(copied)
          yield
            // The auxiliary family joins the new block, whose constructors can make it recursive.
            // Elimination.check requires flags on every auxiliary family in Lean 4.38.
            val flags = for
              block <- decl.types.head.flags
              original <- copied.info.flags
            yield block.copy(
              isK = original.isK,
              hasProjections = original.hasProjections,
              hasEta = false
            )
            types += InductiveType(name, tpe, ctorTypes, flags)
            aux += Aux(name, other, levels, args, ctors.toMap)
            name
          end for

    /** A nested occurrence mentions a new family in a parameter of an existing inductive type. */
    private def nestedOccurrence(e: Expr)(using
        Checker
    ): Option[
      (ind: Constant.Inductive, levels: List[Level], args: List[Expr], rest: List[Expr])
    ] =
      e.head match
        case Const(name, levels) =>
          find[Constant.Inductive](name) match
            case Some(ind) if ind.numParams <= e.args.length =>
              val (args, rest) = e.args.splitAt(ind.numParams)
              Option.when(args.exists(mentionsDecl))((ind, levels, args, rest))
            case _ => None
        case _ => None

    private def translate(ctorType: Expr)(using Checker): Check[Expr] =
      // Translate each constructor's parameter variables to the shared ones before looking up
      // a specialisation. Different constructors can then reuse the same auxiliary type.
      openParams(decl, ctorType).flatMap: (ctorParams, body) =>
        val translated = body.replaceChecked: e =>
          nestedOccurrence(e) match
            case None         => Right(None)
            case Some(nested) =>
              val ind = nested.ind
              val expected = ind.sig.levelParams.length
              if nested.args.exists(!_.isClosed) then
                invalid(
                  ind.name,
                  "a declared type is nested in its parameters, which depend on bound variables"
                )
              else if nested.levels.length != expected then
                Left(KernelError.WrongLevelCount(ind.name, expected, nested.levels.length))
              else
                val inParams = nested.args.map(_.abstractOver(ctorParams).instantiate(params))
                auxiliary(ind, nested.levels, inParams).map: standIn =>
                  Some(Const(standIn, declLevels).applyTo(ctorParams).applyTo(nested.rest))
        translated.map(Expr.pis(ctorParams, _))
    end translate
  end Flattening

  /** Open the parameter binders as written. Type checking happens on the flattened block. */
  private def openParams(
      decl: InductiveDecl,
      tpe: Expr
  )(using Checker): Check[(fvars: Vector[FVar], rest: Expr)] =
    @tailrec def go(tpe: Expr, fvars: Vector[FVar]): (fvars: Vector[FVar], rest: Expr) = tpe match
      case Pi(name, domain, body) if fvars.length < decl.numParams =>
        val fvar = placeholder(name, domain)
        go(body.instantiate(fvar), fvars :+ fvar)
      case rest => (fvars, rest)
    val opened = go(tpe, Vector.empty)
    if opened.fvars.length < decl.numParams then
      invalid(
        decl.types.head.name,
        "a type has fewer arguments than there are parameters"
      )
    else Right(opened)
  end openParams

  /** Specialisation requires a visible Pi binder for each argument. */
  private def applied(tpe: Expr, args: List[Expr]): Check[Expr] = (tpe, args) match
    case (_, Nil)                      => Right(tpe)
    case (Pi(_, _, body), arg :: rest) => applied(body.instantiate(arg), rest)
    case (other, arg :: _)             => Left(KernelError.NotAFunction(arg, other))

  /** A reference under `_nested` could accidentally resolve to a temporary auxiliary constant. */
  private def requireUnreserved(decl: InductiveDecl): Check[Unit] =
    @tailrec def isReserved(name: Name): Boolean = name match
      case Name.Anonymous      => false
      case `reserved`          => true
      case Name.Str(prefix, _) => isReserved(prefix)
      case Name.Num(prefix, _) => isReserved(prefix)
    Check.each(decl.types): tpe =>
      val expressions = Iterator.single(tpe.tpe) ++ tpe.ctors.iterator.map(_._2)
      val mentions = expressions.exists(_.exists:
        case Const(name, _)   => isReserved(name)
        case Proj(name, _, _) => isReserved(name)
        case _                => false)
      if mentions then invalid(tpe.name, s"it uses the reserved prefix $reserved") else Check.ok

  final class Flat private[Nested] (
      val decl: InductiveDecl,
      written: InductiveDecl,
      params: Vector[FVar],
      aux: Vector[Aux]
  ):
    def numNested: Int = aux.length

    private val auxCtors: Map[Name, (Aux, Name)] =
      aux.flatMap(a => a.ctors.map((copy, ctor) => copy -> (a, ctor))).toMap

    /** Auxiliary recursors survive the translation. Their types and rules must refer to the
      * original types and constructors before they enter the environment.
      */
    def restore(generated: List[Constant])(using Checker): Check[List[Constant]] =
      if aux.isEmpty then Right(generated)
      else
        val writtenCtors = written.types.flatMap(_.ctors).toMap
        // The translation dropped the arguments of each nested application. They must type
        // check before the block's constructors and recursors become available.
        val types = generated.collect:
          case tpe: Constant.Inductive if !aux.exists(_.name == tpe.name) => tpe
        val checked = extending(types):
          Check.each(aux): a =>
            val nested = Const(a.ind, a.levels).applyTo(a.args)
            Infer.check(Expr.lams(params, nested)).map(_ => ())
        checked.flatMap(_ => restored(generated, writtenCtors))

    private def restored(
        generated: List[Constant],
        writtenCtors: Map[Name, Expr]
    )(using Checker): Check[List[Constant]] =
      Check
        .traverse(generated):
          case tpe: Constant.Inductive =>
            Right(Option.unless(aux.exists(_.name == tpe.name))(tpe))
          case ctor: Constant.Constructor =>
            Right(
              writtenCtors.get(ctor.name).map(tpe => ctor.copy(sig = ctor.sig.copy(tpe = tpe)))
            )
          case rec: Constant.Recursor =>
            for
              rules <- Check.traverse(rec.rules): rule =>
                val ctor = auxCtors.get(rule.ctor) match
                  case Some((_, copied)) => copied
                  case None              => rule.ctor
                back(rule.rhs).map(RecursorRule(ctor, rule.numFields, _))
              tpe <- back(rec.sig.tpe)
            yield Some(rec.copy(sig = rec.sig.copy(tpe = tpe), rules = rules))
          case other => Right(Some(other))
        .map(_.flatten)

    /** Both recursor types and rule bodies start with one binder for each parameter. */
    private def back(e: Expr)(using Checker): Check[Expr] =
      def go(e: Expr, opened: Vector[FVar]): Check[Expr] =
        if opened.length == params.length then
          Right(e.instantiate(opened).replace(original(opened)).abstractOver(opened))
        else
          e match
            case Pi(name, domain, body) =>
              go(body, opened :+ placeholder(name, domain.instantiate(opened)))
                .map(Pi(name, domain, _))
            case Lam(name, domain, body) =>
              go(body, opened :+ placeholder(name, domain.instantiate(opened)))
                .map(Lam(name, domain, _))
            case _ =>
              invalid(written.types.head.name, "a generated term lacks a parameter")
      go(e, Vector.empty)
    end back

    /** Restore the original application using the parameter variables in scope at this occurrence.
      */
    private def original(opened: Vector[FVar])(e: Expr): Option[Expr] =
      def argsOf(a: Aux): List[Expr] = a.args.map(_.abstractOver(params).instantiate(opened))
      e.head match
        case Const(name, _) if e.args.length >= params.length =>
          val rest = e.args.drop(params.length)
          aux.find(_.name == name) match
            case Some(a) => Some(Const(a.ind, a.levels).applyTo(argsOf(a)).applyTo(rest))
            case None    =>
              auxCtors
                .get(name)
                .map((a, ctor) => Const(ctor, a.levels).applyTo(argsOf(a)).applyTo(rest))
        case _ => None
  end Flat

  private def invalid(name: Name, reason: String): Check[Nothing] =
    Left(KernelError.InvalidInductive(name, reason))
end Nested
