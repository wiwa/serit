# Reading serit

The [README example](README.md#check-a-lean-theorem) exports the theorem
`seritExample (p : Prop) : p → p := fun hp => hp`.
The last line of `SeritExample.ndjson` refers to earlier terms by index.

```json
{"thm":{"all":[1],"levelParams":[],"name":1,"type":4,"value":6}}
```

Look for the record with `"ie":4` to find the declared type `∀ p : Prop, p → p`.
The record with `"ie":6` gives the proof `fun p hp => hp`.

## Follow the proof

1. [ExportReader.read](reader/src/serit/reader/ExportReader.scala) reads `meta.format.version` from the first line.
   Here `Format.V32` selects `Rules.Lean438`. The reader returns those rules and an iterator of declarations.
   [Main.check](cli/src/serit/cli/Main.scala) creates an empty environment with those rules and passes it the iterator.
   In `ExportReader.declaration`, the `"thm"` case looks up terms 4 and 6 and builds a `Constant.Theorem` inside a `Decl.Plain`.
2. [Env.addWithContext](kernel/src/serit/kernel/Env.scala) calls [Decls.prepare](kernel/src/serit/kernel/Decls.scala).
   In the `Plain` case, the worker gets the constants available *before* this theorem.
   `requirePlain` checks that the declared type is a proposition and calls `requireValue` on the proof.
3. [Infer.requireType](kernel/src/serit/kernel/Infer.scala) checks the proof and compares its inferred type with the declared type.
   [DefEq.isDefEq](kernel/src/serit/kernel/DefEq.scala) starts with `quick`.
   Here [Expr.equals](kernel/src/serit/kernel/Expr.scala) succeeds because the two types differ only in binder names.
   Harder comparisons can require reduction with [Reduce.whnf](kernel/src/serit/kernel/Reduce.scala).
4. [Verdict.fromContext](cli/src/serit/cli/Verdict.scala) chooses the exit code.
   To trace a failure in a 3.1 export such as [`in t, i has type …`](tests/bad/proof-arguments-differ-with-another.ndjson),
   look up `t` (name 10) in the last record and find the `TypeMismatch` case in `Verdict.describe`.
   Here `Infer.requireType` found that the inferred and declared types differ.

## Where to start an audit

For a 3.2 audit, follow `Format.V32`, `Rules.Lean438` and `InductiveInfo.Explicit`.
You can skip `Elimination.infer`, `Eta.legacy` and the expansion of strings through `String.ofList`.

- Can a later declaration rely on an unchecked constant?
  Compare [Stated](kernel/src/serit/kernel/Stated.scala) with `Env` and follow the [argument for parallel checking](design.md#parallel-checking).
- Can an ill-typed term reach reduction?
  Read the preconditions in [Checked](kernel/src/serit/kernel/Checked.scala) and check the callers.
  [Checker](kernel/src/serit/kernel/Checker.scala) defines the separate result type `Check[A]`.
- Which facts does the kernel derive from an inductive declaration?
  Follow [Inductive.constants](kernel/src/serit/kernel/Inductive.scala) through [Nested.flatten](kernel/src/serit/kernel/Nested.scala)
  to `Inductive.mutual` and [Elimination.check](kernel/src/serit/kernel/Elimination.scala), then back to `Decls.generatedAsStated`.
  In [this 3.2 example](tests/good/small-elimination.ndjson), `hasLargeElim` is false.
  `Inductive` generates a recursor without computation rules.
  `Decls.generatedAsStated` rejects [the same type with an extra rule](tests/bad/small-elimination-rule.ndjson)
  because the exported recursor differs from the generated one.
  [Generated.checkRule](kernel/src/serit/kernel/Generated.scala) checks the types of the rules the kernel generates.
  [Reduce.reduceRecursor](kernel/src/serit/kernel/Reduce.scala) shows when those rules apply.
- Why can a file start its quotient declarations with `Quot.mk`?
  Follow `Decls.prepare` to `Stated.addQuot` and [Quot.declare](kernel/src/serit/kernel/Quot.scala).
- Which prelude definitions does the checker trust?
  Compare the signatures in [Prelude.asks](kernel/src/serit/kernel/Prelude.scala)
  with the [reductions](kernel/src/serit/kernel/Literals.scala) and their [trust assumptions](design.md#trust-assumptions).

The [build](build.mill) keeps the kernel independent of the reader and CLI.
The [conformance runner](conformance/src/serit/conformance/Main.scala) exercises the CLI in separate processes on [export files](tests/).
Each module has Scala tests under `test/src`.
See the [test commands](README.md#build-and-test) and [Scala conventions](style.md).
