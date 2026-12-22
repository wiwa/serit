# How serit checks an export

`Env.add` checks a stream of declarations and returns an extended environment or the first error in input order.
A verdict on a file also depends on the reader decoding the declarations faithfully and the CLI reporting the result correctly.
The [repository guide](GUIDE.md) traces one theorem through all three modules.

## Trust assumptions

An axiom introduces a constant with a type and no proof.
The kernel checks that the type is well formed.
It imposes no restriction on which axioms an export can declare.
For instance, an export can declare `sorryAx` and use it to prove a theorem.

Arithmetic introduces a separate assumption.
For operations such as `Nat.add`, [Prelude](kernel/src/serit/kernel/Prelude.scala) checks the signature
and [Literals](kernel/src/serit/kernel/Literals.scala) computes on literals using Scala's `BigInt`.
The kernel assumes the operation's body agrees with this computation.

Consider an export that defines `Nat.add : Nat → Nat → Nat` to return zero.
Unfolding the definition justifies `addIsZero (x y : Nat) : Nat.add x y = 0` by reflexivity.
At `addIsZero 2 3`, literal evaluation gives `Nat.add 2 3 ≡ 5`.
The checker therefore accepts `addIsZero 2 3` as an argument to a theorem of type `5 = 0 → False`.
The file proves `False` without declaring an axiom.

[Lean 4.36](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/type_checker.cpp) also recognises these operations by name.
Both checkers accepted this example and rejected it with the same function named `Nat.testAdd`.
Checking the exact bodies across releases would require tracking changes to the prelude definitions.
For example, [con-leche](https://github.com/leanprover/con-leche/blob/ac26ce1b1888592fb5677145bd033836deb19835/README.md) embeds definitions from several Lean releases for this comparison.

Format 3.2 also relies on the standard definitions of `ByteArray.size`, `ByteArray.getAsNat!` and the prelude used to represent UTF-8 strings.
In particular, every string literal has a second field proving that its bytes satisfy `ByteArray.IsValidUTF8`.
The kernel checks that the predicate has type `ByteArray → Prop`.
If an export defines it as `fun _ => False`, projecting this field from the empty string gives a proof of `False`.
Checking the types of the byte operations and conversions such as `UInt8.ofNat` likewise leaves their meanings on trust.

## Export versions

[ExportReader.read](reader/src/serit/reader/ExportReader.scala) reads `meta.format.version` before starting parallel parsing.
An export's `meta.exporter.version` can differ from its format.
A successful read returns the [rules](kernel/src/serit/kernel/Rules.scala) and an iterator over the rest of the file.
With `lines: Iterator[String]`, a caller can check the whole export as follows.

```scala
import serit.kernel.Env
import serit.reader.ExportReader

ExportReader.read(lines).flatMap: file =>
  Env.empty(file.rules).add(file.declarations, threads = 4)
```

Each snapshot and temporary extension keeps the same rules.
Two exports can therefore use different formats in the same process.

| Format | Reference | Inductive declarations | Universe of `Quot.{u}` applied to a relation |
|---|---|---|---|
| `3.2.x` | [Lean 4.38.0-rc1](https://github.com/leanprover/lean4/tree/v4.38.0-rc1/src/kernel) | Check five explicit flags per type | `Sort (max 1 u)` |
| `3.1.x` | [Lean 4.36.0](https://github.com/leanprover/lean4/tree/v4.36.0/src/kernel) | Infer the features and check `isReflexive` | `Sort u` |

The sections below describe format 3.2.
For 3.1, the kernel infers impredicativity, projections and eta from the declaration.
`Elimination.infer` derives the motive universe and K. Even small recursors can compute.
`Reduce.asConstructor` reduces a proof used as a major premise and excludes proofs from structure eta expansion.
`Eta.legacy` recognises fieldless units and compares strings through `String.ofList`.
Byte array literals and the extra eta rules for partial applications are disabled.

The `kernel` module depends only on the Scala and Java standard libraries.
Its public API exposes the data types, `KernelError`, and the operations on `Env`.
The CLI uses the same check through `Env.addWithContext`, which also returns the failing declaration when there is one.
The implementation relies on Scala visibility to limit accidental misuse.
Any Scala source can declare `package serit.kernel` and access definitions marked `private[kernel]`.

## Reading an export

[ExportLines](cli/src/serit/cli/ExportLines.scala) splits the input at LF before decoding each line as UTF-8.
Otherwise a decoder can encounter a bad byte on a later line before delivering an earlier record in the same buffer.
Each line must contain exactly one JSON record. CR counts as whitespace, so CRLF works and a bare CR cannot separate records.
[Json](reader/src/serit/reader/Json.scala) rejects duplicate keys after decoding escapes.
For example, two [different values for the same definition](tests/bad/duplicate-value.ndjson) make the file ambiguous.
The first record must have `meta` as its only top-level key.
The patch number must contain one or more decimal digits.
The header and all 3.2 records reject unpaired surrogate escapes.
After a 3.1 header the parser replaces an unpaired surrogate escape with U+FFFD.
A record can refer to names (`Name`), universe levels (`Level`) and terms (`Expr`) by indices defined earlier in the file.
In format 3.2 each table grows in order, starting at 1 for names and levels and 0 for terms.
For compatibility, the 3.1 reader also accepts gaps in the indices.
In the CLI, two threads parse lines ahead of the thread that resolves indices and emits declarations.
The reader puts a malformed or unsupported line into the stream as an error at that position.
This lets the kernel report an earlier invalid declaration even if the reader discovers the bad line first.

The reader rejects unknown fields in a 3.2 record body and ignores them in 3.1.
Both formats allow extra metadata in the header.
The reader checks binder annotations such as implicitness before discarding them and keeps binder names for diagnostics.
The kernel compares terms up to binder names.
It also ignores the `nondep` hint on `let` expressions.
Expression metadata (`mdata`) is harder to discard.
Lean looks through it when inferring a type, yet a constructor whose result type is wrapped in metadata can fail an inductive check.
serit declines files containing `mdata` records.
[Lean's exporter](https://github.com/leanprover/lean4/blob/v4.38.0-rc1/src/LeanExport/Basic.lean) strips metadata and clears `nondep` by default.
With `--export-mdata`, both can affect [structural comparison](https://github.com/leanprover/lean4/blob/v4.38.0-rc1/src/kernel/expr_eq_fn.cpp).

[ExportReader.signature](reader/src/serit/reader/ExportReader.scala) reserves every declared name in the file.
The reader resolves all the indices in a record even when [replay](https://github.com/leanprover/lean4/blob/v4.38.0-rc1/src/Lean/Replay.lean)
will skip the declaration. For example, an [unsafe definition followed by an axiom of the same name](tests/bad/duplicate-after-unsafe.ndjson)
is a duplicate, even though the kernel never sees the definition.
The reader skips unsafe and partial definitions, unsafe axioms and unsafe opaque constants.
Theorems and quotient records have no safety flag.
A wholly unsafe inductive block is skipped. A block with only unsafe types and a safe constructor or recursor is malformed.
If any type is safe, format 3.2 requires all the types and constructors to be safe.
In both formats serit checks every supplied recursor of a safe block, even one marked unsafe.
Lean 4.38 can omit an unsafe recursor during replay. serit compares it with the generated one because workers can see the supplied copy.
A skipped constant is unavailable to subsequent checks.

## Parallel checking

Suppose the file declares `P : Prop` and then `h : P`.
A worker can check `h` while another is still checking `P`.
The worker checking `h` sees `P` exactly as the file declares it.
The worker checking `P` sees neither declaration.

[Stated](kernel/src/serit/kernel/Stated.scala) holds these immutable snapshots.
`Stated.declare` rejects duplicate names.
[Decls.prepare](kernel/src/serit/kernel/Decls.scala) returns the next snapshot and any check that still needs to run.
For an ordinary declaration or an inductive block, that check captures the snapshot **before** the declaration was added.
A definition therefore cannot assume itself.
For a quotient record, `Stated.addQuot` completes the check on the calling thread.
[Env.addWithContext](kernel/src/serit/kernel/Env.scala) owns the queue and decides when it can return an `Env`.

For a successful run, the justification is by induction on the file order.
The first declaration passed in the starting environment.
Suppose the first *n* declarations form a valid extension.
The next check used exactly that extension, so its success justifies adding one more declaration.
This argument requires every constant in a worker's snapshot to match the constant that the earlier check justifies.

The caller examines results in input order.
If a declaration fails, work already running on later declarations may have used invalid assumptions.
Those results are discarded.
After the last declaration, the caller waits for all outstanding checks and calls `Stated.complete` before it can return an environment.

### Forward references

When a check reports a missing constant, `explained` in `Env.addWithContext` looks for a later declaration that supplies it.
Finding one changes a rejection into a decline.
For example, a later `Quot` supplies `Quot.lift` even if the file has no separate `Quot.lift` record.
The same rule applies when [the first quotient record needs `Eq`](kernel/test/src/serit/kernel/QuotSuite.scala).
An absent `Eq` or an earlier `Eq` of the wrong shape causes a rejection. An `Eq` declared later causes a decline.

The caller may already have added that declaration to its snapshot.
If the name is missing there, the caller uses [Decl.supplies](kernel/src/serit/kernel/Decl.scala) to search the remaining declarations up to the first input error.
A [direct caller of the kernel](kernel/test/src/serit/kernel/EnvSuite.scala) can supply a block that defines the missing `x` but repeats another name.
The search includes that block even if it failed to enter the snapshot.
Otherwise the verdict could depend on how far the caller had read when the worker finished.
The file reader stops at the duplicate before passing such a block to the kernel.

### Generated constants

An inductive record includes types, constructors, recursors, counts and flags.
[Inductive.constants](kernel/src/serit/kernel/Inductive.scala) checks the type and constructor signatures and generates the recursors and derived fields.
[Decls.generatedAsStated](kernel/src/serit/kernel/Decls.scala) compares the two sets of constants by name.
A missing, extra or different constant fails the check.
The comparison is structural, so the generated terms must even simplify universe expressions the way Lean does.

The export chooses which features to enable.
[Elimination.check](kernel/src/serit/kernel/Elimination.scala) checks their preconditions after opening the constructors.
All families in a mutual block must agree on `isImpredicative` and `hasLargeElim`.
A type with `hasEta` must also have projections and be nonrecursive.
K requires a single proposition with one fieldless constructor.
Large elimination requires a predicative family.
If the family can live in `Prop`, it must also be nonmutual and either have no constructors or support K or eta.
None of these cases can distinguish proofs by inspecting data. In particular, the universe bound on a predicative constructor's fields
forces them to be proofs whenever the family lives in `Prop`.
Even a type in `Type` can opt out of large elimination.
Then the motive must land in `Prop` and the recursor has [no computation rules](tests/good/small-elimination.ndjson).

For a nested occurrence such as a field `List Tree` in `Tree`, [Nested](kernel/src/serit/kernel/Nested.scala) makes an auxiliary copy of `List` specialised to `Tree`.
The two types can then be checked as a mutual inductive declaration.
The copy takes the block's shared flags and loses eta because the new block can be recursive.
In both formats, the kernel checks the original nested arguments before introducing constructors.
For example, a parameter of a field `Phantom Tree Tree.base` must not use `Tree.base` from the very block being checked,
even if the parameter disappears during translation.
To prevent accidental references to temporary constants, the kernel rejects references under `_nested` in type and constructor signatures.
It skips existing type names when choosing an auxiliary name such as `_nested.List_1`.
An existing constructor or recursor name can still cause a collision.
The translation back removes the auxiliary types and constructors, and expresses the auxiliary recursors in terms of the original types.

With the restored block in scope, [Generated.check](kernel/src/serit/kernel/Generated.scala) checks each constructor and recursor signature under its own universe parameters.
For each computation rule it checks the two sides of the step that [Reduce.reduceRecursor](kernel/src/serit/kernel/Reduce.scala) implements.

```text
rec shared indices (C params fields)  ↦  rhs shared fields
```

`shared` contains the recursor's parameters, motives and minor premises.
The major premise must use the recursor's index variables in order, since the reduct discards them.
The checker gets `params` from the major premise's type, opens the constructor fields and reads the indices from the constructor's result.
It checks the field and index counts, infers the type of the left side and checks the immediate right side against that type.
Simply reducing the left side could [leave the application stuck or discard an ill-typed argument](kernel/test/src/serit/kernel/InductiveSuite.scala).
The generator remains responsible for covering the constructors and recursing on smaller terms.

Quotients have a different input format.
The first quotient record triggers [Quot.declare](kernel/src/serit/kernel/Quot.scala) on the calling thread.
It checks the shape of `Eq`, generates `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind`, and checks their types.
Each supplied record must match its generated constant.
`Stated` keeps a separate set of names seen in quotient records so it can [reject duplicates](tests/bad/quot-duplicate.ndjson).
The [first quotient record can be `Quot.mk`](tests/good/quot-mk-first.ndjson).
By the end of the file, [`Quot` itself must have appeared](tests/bad/quot-without-quot.ndjson).
Only constants with the corresponding `QuotKind` have quotient reduction rules.

## Terms and universes

Lean terms share subterms. If each node of a chain uses its child twice, printing the entire tree doubles the output at every step.
[Expr](kernel/src/serit/kernel/Expr.scala) uses object identity to recognise repeated subterms during traversal.
Substitution also accounts for binder depth, since the same de Bruijn index can refer to different binders at different depths.
Structural comparison remembers pairs of nodes so that even two independently built copies of a shared graph can be compared efficiently.
For small terms, substitution and comparison can finish before allocating a table.

Each `Expr` packs a hash, a binder count and two flags into one `Long`.
The count is the number of enclosing binders needed to bind all loose variables.
The flags indicate free variables and universe parameters.
These summaries let substitution skip entire subterms.
A matching summary is only a reason to compare the terms structurally.

To check `fun x : A => b`, the kernel opens the body by replacing the bound variable with a fresh `FVar`.
The variable stores its own type `A` and an identifier unique within the check.
Substituting terms with no loose bound variables avoids shifting indices inside them.
A `let` substitutes its value immediately.
Multiple uses share the same term, though the checker can visit that value more than once.

A universe level denotes a function from assignments of its parameters to natural numbers.
[Level](kernel/src/serit/kernel/Level.scala) decides `a ≤ b` for all assignments.
The expression `imax u v` is zero if `v = 0`, and `max u v` otherwise.
When a parameter prevents that decision, the algorithm splits into the cases where it is zero and where it is positive.
Each branch eventually compares maxima of constants and terms of the form `parameter + offset`.
The worst case is exponential in the number of parameters that require a split.

## Type checking and reduction

[Infer](kernel/src/serit/kernel/Infer.scala), [Reduce](kernel/src/serit/kernel/Reduce.scala) and [DefEq](kernel/src/serit/kernel/DefEq.scala) are mutually recursive.
For example, checking an application may require reducing the function's type to expose a binder.
The checker then compares the argument's type with the binder's domain by definitional equality.
That comparison may itself require type inference to recognise proofs.

`Reduce.whnf` reduces a term to weak head normal form.
For example, it stops at a lambda without reducing the body.
During equality checking, `DefEq` can leave a definition folded to compare applications of the same function.
If `a` and `b` are equal, then `f a` and `f b` are equal.
If the arguments differ, unfolding `f` may still settle the comparison.
For `f := fun _ : Nat => 0`, both applications reduce to zero.
For unary calls with identical heads, serit's `DefEq.ignoresArgument` follows decreasing definition heights to see whether the argument is discarded.
If so, it tries unfolding first.
It compares the substituted bodies before evaluating them, since the common result may itself be expensive.

Proofs of the same proposition are equal even if evaluating one would never finish.
The checker compares their types before reducing either proof.
A recursor can also use K or structure eta to expose the constructor of a proof without evaluating it.

[Eta](kernel/src/serit/kernel/Eta.scala) compares a structure constructor with a value by comparing their fields.
For a partially applied constructor it supplies fresh variables for the missing arguments on both sides.
A partial recursor can similarly expand through its major premise if doing so lets a computation rule fire.
Two values of a unit-like type are equal.
Examples include functions returning `Unit` and structures with eta whose fields are all proofs or themselves unit-like.

### `Check` and `Checked`

`Check[A]` is an alias for `Either[KernelError, A]`.
A `Left` stops the check.
In a `Check[Option[A]]`, `Right(None)` lets the caller try another rule.
For example, a recursor may have too few arguments to reduce.

`Checked` is an opaque subtype of `Expr`.
It represents a term that is well typed in the current environment under its free-variable hypotheses and has no loose bound variables.
`whnf`, `isDefEq` and `typeOf` require this guarantee.
[Checked.scala](kernel/src/serit/kernel/Checked.scala) lists the ways a term can acquire it.
For example, Scala checks that each argument passed to `Checked.applied` is a `Checked` term.
The caller still has to establish that each argument fits the corresponding domain of the function.

`Infer.check` trusts the stored type of each free variable.
`fresh` introduces a hypothesis with a checked type.
`placeholder` lets the generator build terms before it knows their types are valid.
The generator must bind those variables and check the resulting term before using it.
`Expr.isClosed` tests for loose bound variables, so a free variable alone passes that test.
Declaration checks use `info.hasFVars` to exclude free variables.

Here “well typed” refers to Lean's type theory.
Subject reduction gives a reduct the type of the original term.
A particular checking algorithm can nevertheless fail to check the reduct afresh because its equality test is incomplete.
In [The Type Theory of Lean](https://github.com/digama0/lean-type-theory/blob/v1.0/typesys.tex),
Carneiro discusses non-transitivity of algorithmic equality in §3.1.1 and relates reduction, algorithmic equality and typed equality in Lemma 3.4.

### Proof arguments

Consider `dep : (p : Prop) → p → A`.
To establish `dep P h₁ ≡ dep Q h₂` by congruence, the checker must compare `P` with `Q`.
If they are equal, both proofs establish the same proposition because both applications are well typed.
Proof irrelevance then gives `h₁ ≡ h₂` without inspecting either proof.

`Infer.proofPlaces` identifies binders whose domain is a proposition for every assignment of the universe parameters.
`DefEq.sameArgsOf` skips those positions when the heads agree.
The justification proceeds in binder order.
If all the other comparisons succeed, equality of the preceding arguments makes the two domains at each skipped position equal.
This reasoning also covers the shortcut that compares the remaining arguments in reverse order.

The typing precondition matters even for terms built inside the kernel.
One [format 3.1 literal test](kernel/test/src/serit/kernel/LiteralsSuite.scala) compares `"a"` with `String.ofList [Char.ofNat h]`.
In this test `h : P` proves a proposition and `Char.ofNat` has type `P → Char`.
Expanding the literal would introduce the ill-typed term `Char.ofNat 97`.
The [proof argument shortcut](kernel/test/src/serit/kernel/ProofArgsSuite.scala) could then skip the comparison of `97` with `h`.
The kernel checks the signature of `Char.ofNat` before expansion and declines in this case.

### Names with special rules

[Prelude.asks](kernel/src/serit/kernel/Prelude.scala) specifies the declarations required for each literal rule.

- `Nat` must be an inductive type in `Type` with constructors `Nat.zero : Nat` and `Nat.succ : Nat → Nat`.
  Without this check, a function named `Nat.succ` that always returns zero would make `Nat.succ 4` reduce to both `5` and `0`.
- An arithmetic operation must have the expected type.
  Comparisons also require `Bool` with constructors `Bool.false` and `Bool.true`.
  The operations' bodies are [trusted](#trust-assumptions).
- `byteArrayVal` contains two lowercase hexadecimal digits per byte.
  `ByteArray.size` counts bytes and `ByteArray.getAsNat!` returns an unsigned byte or zero outside the array.
  Projecting the data builds an `Array UInt8` from the bytes.
  The first projection of a string literal gives its UTF-8 bytes. The proof field stays unreduced.
- In format 3.1 a string literal expands to `String.ofList` applied to a list of characters.
  The kernel checks the declarations for numbers and the signatures of `String`, `Char`, `Char.ofNat`, `List`, `List.nil`, `List.cons` and `String.ofList`.
  Checking only `String : Type` would allow a literal to inhabit a type declared with no constructors.

When an argument has the form `eagerReduce _ _`, `Infer` enables arithmetic on terms with free variables during the type comparison.
When generating recursors, `Inductive.local` removes wrappers such as `optParam`, `autoParam`, `outParam` and `semiOutParam`
only if the wrapped type is definitionally equal to its contents.
A [regression file](tests/bad/recursor-through-optparam.ndjson) gives `optParam` a different meaning.

### Caches

Each call to [Checker.run](kernel/src/serit/kernel/Checker.scala) allocates a free-variable counter and a `Memo` for the judgements.
The workers share immutable terms, constants and snapshots.
An extension shares the counter because variables from the outer scope remain in use.
It gets a fresh memo so a [cached type cannot outlive a temporary declaration](kernel/test/src/serit/kernel/InferSuite.scala).

`Infer` has separate caches for checking a term and inferring the type of a term already known to be well typed.
Reusing the latter result during checking could bypass validation.
`DefEq` records successful comparisons as pairs.
Inferring `a ≡ c` from cached pairs `a ≡ b` and `b ≡ c` would assume transitivity of the algorithm.
`Reduce.whnfCore` leaves individual recursor and quotient steps out of its cache.
Keeping an entry for every constructor encountered during evaluation costs too much memory.

## Differences from Lean

Use `leanchecker --from-export` from the matching toolchain.

### Format 3.2 comparison

The [Arena renovation tests](https://github.com/leanprover/lean-kernel-arena/tree/54aba9629398390e38c9e35a5214bae7d502a1c0/renovation)
exercise the rules introduced in Lean 4.38.0-rc1.

- [Lean's reader](https://github.com/leanprover/lean4/blob/v4.38.0-rc1/src/LeanExport/Parse.lean) reads a header without choosing a kernel by version.
  serit requires a supported `meta.format.version`.
  It declines unknown declaration kinds, expression metadata and JSON integers beyond the signed 64-bit range.
  It checks the `nondep` field of a `let` but discards it even in generated constants.
- Lean can visit dependencies first. serit checks in file order and [declines forward references](#forward-references).
  It also [compares every recursor of a safe block](#reading-an-export), including one marked unsafe.
- After the shortcut for comparisons with `Bool.true`, both try proof irrelevance before `whnfCore`.
  serit also [skips known proof positions](#proof-arguments) and uses `ignoresArgument` to decide when to unfold first.
  Neither shortcut makes a failed argument comparison evidence of inequality.
- serit checks [prelude signatures](#names-with-special-rules) before using built-in reductions.
  Its [size limits](#resource-limits) count bytes and can differ from Lean's word-based estimates.

### Format 3.1 comparison

The examples below use Lean 4.36.0.
The table summarises source inspection and tests on small exports, with [con-leche at `ac26ce1`](https://github.com/leanprover/con-leche/tree/ac26ce1b1888592fb5677145bd033836deb19835) as a second reference.
Each row isolates one rule.
Other checks can decide a file first.
For instance, con-leche normally ignores the declaration of `sorryAx` but rejects proofs that use it.

| Input | Lean 4.36 | con-leche | serit |
|---|---|---|---|
| Unsupported format such as `3.0.0` | Skips the header | Skips the version | Declines |
| Unknown declaration tag | Rejects | Stops with an error | Declines |
| JSON integer outside the signed 64-bit range | Reads it | Reads it | Declines |
| Expression metadata | Can affect the verdict | Stops with an error | Declines |
| [Different `nondep` flags in a recursor and constructor](tests/good/let-marks-differ.ndjson) | Rejects | Accepts | Accepts |
| Reference to a valid later declaration | Checks dependencies first | Rejects | Declines |
| Earlier axiom named `_nested.List_1.cons` or `_nested.List_1.rec` in the two `Tree` tests | Accepts both | Declines at the axiom | Rejects both |
| `Sort (max u (imax u v))` checked against `Type (max u v)` | Rejects | Accepts | Accepts |
| A literal lacks a required declaration | Assigns the literal its type | Supplies `Nat` and declines strings with missing constants | Rejects |
| A literal rule encounters an unexpected prelude signature | Reduces by name | Rejects a redefined `Nat` and declines unfamiliar string signatures | Declines |
| An arithmetic operation has the right signature and a different body | Trusts the operation | Checks the body and may decline | Trusts the operation |
| Evaluating `Nat.pow 1 4294967296` | Rejects | Rejects | Rejects |
| `Nat.pow 2 16777217 = Nat.shiftLeft 1 16777217` by reflexivity at default limits | Rejects on 64-bit systems | Rejects | Accepts |

The integer limit applies to JSON numbers such as table indices.
Lean exports a natural number literal as a decimal string in `natVal`, which the reader converts to `BigInt`.

The two `Tree` tests declare an axiom with the name of a temporary
[constructor](tests/bad/nested-aux-ctor-name-taken.ndjson) or [recursor](tests/bad/nested-aux-rec-name-taken.ndjson).
serit sees the axiom first and rejects the duplicate name while checking `Tree`.
[Lean's replay](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Replay.lean#L176-L189) visits `Tree.node` first in both files, so it checks the dependency `Tree` before the axiom.
The temporary names are gone by the time Lean adds the axiom.
Replaying the axiom first makes Lean reject both files.
Moving it to the end of the file makes serit accept both.

The universe example follows from `max u (imax u v) = max u v`.
For `v = 0` both sides equal `u`.
For positive `v`, the inner `imax` is already `max u v`.
[Lean compares normal forms](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/level.cpp), which can miss this equality.

### How to classify a new case

Follow Lean when the two references disagree, subject to the exceptions below.
Treat an unexplained difference as a bug.

Reject an invalid declaration or malformed input.
A missing constant used by a term counts as an error, including a constant needed to expand a literal.
If a later declaration supplies the name, serit [declines the forward reference](#forward-references).

Decline an unsupported format or construct, an unmet prelude requirement for a shortcut, or a check that exhausts the stack or heap.
For exports made with the default settings and Lean's standard prelude in a supported version, only resource exhaustion should prevent a verdict.
An internal checker failure has its own exit code.

A different acceptance or rejection needs a justification in the type theory, as in the universe example.
Three cases need further work.
Trusting prelude definitions can admit a false proof.
Temporary name collisions and arithmetic size limits can cause a rejection even when the declaration is valid.

Record each difference here and mark the decision in the source with `TODO(disagreement)`.
Give the reason for the difference and say what would prompt another look.
Link to this section for the reference results.
Flag potential upstream bugs with a reproducing example when possible.

## Resource limits

The kernel rejects number literals larger than 128 MiB in binary and checks arithmetic results against the same limit.
[Literals](kernel/src/serit/kernel/Literals.scala) also bounds exponents and left shifts of nonzero numbers by `2³² − 1`.
Exceeding a bound gives `KernelError.TooLarge`.

Before computing `2^n`, all three checkers estimate the space needed by multiplying the size of the base by `n`.
On a 64-bit machine, [Lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/runtime/object.cpp#L1671-L1675)
and [con-leche](https://github.com/leanprover/con-leche/blob/ac26ce1b1888592fb5677145bd033836deb19835/ConLeche/Cached/StateC.lean#L145-L155) count eight bytes for `2`.
serit counts one byte.
At `n = 16,777,217`, the eight-byte estimate exceeds 128 MiB, although the result takes just over 2 MiB.
This accounts for the last row of the table.

The reader retains indexed terms for the duration of the file.
Peak memory also depends on the largest proofs under active checking and their caches.
The CLI requests a 1 GiB stack for each parser, each checking worker and the thread that calls `Env.addWithContext`.
The caller may need it for quotient checks.

The CLI reports a decline for an `OutOfMemoryError` during a check, including one delivered by a worker.
That report requires enough memory for the JVM to finish handling the error.
Stack exhaustion during recursive checking or parsing produces a decline.
The depth at which that happens varies as the JVM compiles methods.
Input order fixes which failure takes precedence, but a term near the stack limit can finish on one run and exceed the limit on another.
In a test with a term nested a million levels deep, serit accepted, con-leche stopped with an internal error, and Lean was still running after 120 seconds.
That experiment established no exact depth limit.

### Measurements behind the design

These measurements compare individual changes to the original implementation.
They come from separate experiments.

- On `navier-stokes-euler`, substitution accounted for about 40% of checking thread time.
  Beta reduction accounted for 10% of the total, instantiating constants at universe levels for 12%, and computing application types for 8%.
  Delaying substitution during beta reduction would address only the first of those costs.
- Comparing proof arguments accounted for about 44 of 115 seconds of checking time on that export.
  With four threads, skipping proof positions reduced elapsed time from 32 to 22 seconds on `navier-stokes-euler` and from 156 to 97 seconds on Mathlib.
  The change had little effect on `init` or `std`.
- On Arena's [discarded-argument chain](https://github.com/leanprover/lean-kernel-arena/blob/96ff7e274fc78b1f2c6947fc8475daf36b5915d4/tests/perf/discarded-argument-chain.yaml),
  checking only whether the outermost definition discards its argument gave no verdict in 40 seconds.
  Following decreasing definition heights through the chain gave an acceptance in 0.34 seconds.
  These were single runs including JVM startup with other jobs active.
- Sharing closed-term equalities between declarations allowed a worker to avoid deep recursion only if another worker had already cached the answer.
  Removing that cache increased the four-thread time on `navier-stokes-euler` from 22.2 to 25.7 seconds, with similar relative costs on `init` and `std`.
  Removing a second shared cache for universe instantiations brought the time to 28.7 seconds.
  Timings on Mathlib and `reachability` stayed within 2%.
- Introducing the opaque `Checked` type changed timings by less than the observed 3% run-to-run variation on those five exports.
- With roughly eight or more checking threads, resolving records in order limited throughput on `init` and `std`.
  Those checks took 3.4 and 4.8 seconds respectively.
