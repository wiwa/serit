# serit

serit is an experimental Lean 4 kernel written in Scala 3.
It checks declarations in Lean's newline-delimited JSON exports.
The file header selects [the kernel rules](design.md#export-versions) for format `3.2.x` (Lean 4.38.0-rc1) or `3.1.x` (Lean 4.36.0).

Claude and Codex wrote almost all of the code and documentation.

## What acceptance means

serit checks proofs against the axioms in the export.
It checks the type of each axiom and takes the axiom itself on trust.
If the export declares `sorryAx`, a proof containing `sorry` can pass.

The kernel assumes Lean's standard prelude for natural number arithmetic and, in format 3.2, byte arrays and strings.
For example, it can compute `Nat.add 2 3` as `5` after checking the type of `Nat.add`.
An export that redefines addition or the predicate for valid UTF-8 can prove `False` even without axioms.
Use serit only with a trusted prelude.

The reader checks record structure, indices and duplicate names even for declarations it omits from the kernel.
It omits unsafe and partial definitions, unsafe axioms and opaque constants marked unsafe.
It also omits wholly unsafe inductive blocks and [checks mixed blocks](design.md#reading-an-export) according to the export format.
A checked declaration that depends on a skipped constant will fail because the constant is missing.
See the [trust assumptions](design.md#trust-assumptions) and [differences from Lean](design.md#differences-from-lean).

## Check a Lean theorem

Start in the repository root with JDK 21 or later and Elan installed.
Mill downloads the build dependencies.
The example uses `leanexport` from Lean 4.38.0-rc1.

```sh
./mill cli.assembly
elan toolchain install leanprover/lean4:v4.38.0-rc1

cat > SeritExample.lean <<'EOF'
theorem seritExample (p : Prop) : p → p := fun hp => hp
EOF

elan run leanprover/lean4:v4.38.0-rc1 lean -o SeritExample.olean SeritExample.lean
LEAN_PATH="$PWD" elan run leanprover/lean4:v4.38.0-rc1 leanexport \
  SeritExample -- seritExample > SeritExample.ndjson
out/cli/assembly.dest/out.jar SeritExample.ndjson
```

The last command exits with status 0 and prints nothing.
The [repository guide](GUIDE.md) follows this theorem from its JSON record to the kernel's type check.

## Command line

Run the assembled jar from a Unix shell with JDK 21 or later.

```text
out/cli/assembly.dest/out.jar [-j <threads>] <export-file>
```

| Exit code | Meaning |
|---|---|
| 0 | Accept. All declarations submitted to the kernel passed. |
| 1 | Reject. The reader found malformed input or the kernel found an invalid declaration. |
| 2 | Decline. The checker encountered an unsupported feature or exhausted a resource. |
| 64 | Invalid command line. |
| 66 | The input file is missing, unreadable or a directory. |
| 70 | The checking thread failed without a verdict. |

For a rejection or decline, serit prints the reason to standard error.
Reader errors identify the line. Kernel errors usually name the declaration or inductive block being checked.
Only codes 0, 1 and 2 from serit carry a verdict.
The JVM can also exit with code 1 before serit starts, for example if it cannot parse `JAVA_OPTS`.
In that case it prints a startup error without the `serit: reject:` prefix.

`-j` sets the number of workers checking declarations and must be positive.
It defaults to the number of processors available to the JVM.
Two more threads parse JSON while a third resolves references in file order.

The launcher sets `-XX:MaxRAMPercentage=75`.
Set `JAVA_OPTS=-Xmx8g` to cap the heap at 8 GiB.
Large exports and proofs checked in parallel need more heap.
If the reader or a worker runs out of memory, serit tries to report a decline.
The JVM can still fail before printing a verdict, and the operating system can kill the process.

## Build and test

```sh
./mill __.compile
./mill __.test
./mill __.lintCheck
./mill conformance.run --strict "$PWD/tests"
```

`./mill __.lint` applies the linter's fixes and formats the sources.
See [style.md](style.md) for the Scala conventions and build settings.

The conformance runner starts a fresh checker process for each `.ndjson` file under `good/` or `bad/`.
It expects acceptance under `good/` and rejection under `bad/`.
Use `--strict` for the bundled regressions and in CI.
In strict mode, at least one file must match and every selected file must produce the expected verdict.
The runner asks serit to print its verdict and checks it against the exit code.
The runner reports `NoVerdict` if the JVM exits before serit finishes the check.

[Three of the format 3.1 regressions](design.md#differences-from-lean) give a different verdict in Lean 4.36.

### Lean Kernel Arena

On the [21 December 2026 snapshot](https://github.com/leanprover/lean-kernel-arena/tree/54aba9629398390e38c9e35a5214bae7d502a1c0)
serit accepted all 248 positive examples in the small bundle.
It rejected all 192 negative examples outside `bad-prelude/`.
These results include the 168 [kernel renovation cases](https://github.com/leanprover/lean-kernel-arena/tree/54aba9629398390e38c9e35a5214bae7d502a1c0/renovation)
with a required verdict. The bundle omits cases where Arena allows either verdict.
Run directly on the 26 altered preludes in `bad-prelude/`, serit rejected 11 and declined 4.
It wrongly accepted the 11 that redefine a `Nat` operation whose [meaning it trusts](design.md#trust-assumptions).
Consequently, the unfiltered run on this bundle exits with status 1.

serit also accepted the snapshot's `Init`, `Std`, CSLib and Mathlib exports with four checking threads and an 8 GiB heap.
On the earlier [December release](https://github.com/leanprover/lean-kernel-arena/releases/tag/round-2026-12)
it accepted all 140 positive examples and rejected all 98 negative examples in the format 3.1 bundle.

Unpack the [current small bundle](https://arena.lean-lang.org/lean-arena-tests.tar.gz) into an empty directory.
This command runs just the renovation cases, assuming the tests are under `arena/good/` and `arena/bad/`.

```sh
./mill conformance.run --strict "$PWD/arena" renovation/
```

The optional filter matches a substring of the relative path.
By default the runner divides the available processors among the concurrent checks.

```text
./mill conformance.run [--strict] <tests-dir> [path-filter]
```

In default mode, a completed run fails only for an incorrect acceptance or rejection.
The runner reports declines, crashes, timeouts and empty selections even when it exits successfully.

| Variable | Meaning | Default |
|---|---|---|
| `SERIT_TEST_TIMEOUT` | Seconds per file | 120 |
| `SERIT_TEST_WORKERS` | Files checked at once | 2 |
| `SERIT_JAVA_OPTS` | JVM options per process | `-XX:+UseParallelGC -XX:MaxRAMPercentage=40` |
| `SERIT_OPTS` | Extra checker options, such as `-j 4` | None |

## What's the name about?

*serit* is a shorter, simpler form of the Japanese word 成立 (*seiritsu*).
In mathematics, 定理が成立する (*teiri ga seiritsu suru*) means “the theorem holds.”
We took our cue from [nanoda](https://github.com/ammkrn/nanoda_lib), another Lean kernel with a Japanese-sounding name.

Of course, the most Japanese thing is that this section was written by AI.

## License

[Apache License 2.0](LICENSE)
