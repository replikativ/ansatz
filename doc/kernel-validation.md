# Kernel Validation

This document records the validation workflow for the Ansatz kernel. The goal is
to keep four checks separate:

1. Unit and integration tests for local regressions.
2. Trace comparison against the instrumented `../lean4` kernel for reduction
   order and definitional-equality behavior.
3. Full imported-store verification for semantic coverage over Mathlib.
4. Re-checking what Ansatz admitted in Lean 4's own kernel.

## Standard Checks

Run these before opening a kernel PR:

```bash
clojure -T:build javac
clojure -M:test
```

The standard suite includes targeted checks for:

- `TypeChecker.checkConstant` on ordinary declarations.
- `TypeChecker.checkInductiveBundle` as the only inductive admission path.
- Staged imported-store visibility through `prepare-verify`.
- FlatStore verification through `prepare-verify-flat`.
- Quotient enablement in FlatStore-backed verification.
- Trace and phased-trace declaration checking entry points.
- Kernel trace comparison and curation utilities.

## Reusing Local Verification

```clojure
(a/load-init! :verify? true :verification-cache "/path/to/local-cache")
(a/load-export! "library.ndjson" :verification-cache "/path/to/local-cache")
```

The cache records successful kernel replays under the input SHA-256, the
admission rules, the kernel's numeral size limit, and the shipped primitive
reference digest. Use a directory whose contents you trust. The export loader
confirms the parsed bytes match the cached identity before activating the environment.
A missing entry triggers verification. A cache that cannot be written leaves
the verified result usable for the current call. Default Init startup uses the
shipped bundle without needing a cache directory.

For checked imports, the kernel enables native reductions only when the
declarations they depend on match the shipped primitive reference. Other
definitions use ordinary kernel reduction. When updating the bundled Lean
prelude, regenerate the reference after installing the new bundle.

```bash
clojure -T:build javac
clojure -M scripts/export-kernel-primitives.clj resources/ansatz/kernel-primitives.ndjson.gz
```

The Lean 4.33.1 reference was generated from the Init bundle at `fa751eda`
for imports from that release, including the older Mathlib tier.

## Full Mathlib Verification

Use the PSS-backed imported store for the authoritative full-corpus check. The
runner verifies the store with one JVM per slice and is resumable:

```bash
./scripts/verify-mathlib.sh            # ~/.local/share/ansatz/stores/mathlib, 4 workers x 3 GB
./scripts/verify-mathlib.sh retry      # re-check what the run recorded as failures
```

Slice `i` of `WORKERS` runs `verify-corpus! :slice i` in its own process. A
slice admits the declarations before its start the way `skip-to!` does, so every
declaration is checked by exactly one worker against declarations that are
themselves checked; completing all slices gives the sequential run's guarantee.
Each slice checkpoints to `<store>/verify-<branch>-s<i>.edn` every 500
declarations, so a killed run continues where each slice stopped. A failed
declaration is recorded and then admitted for what follows (one failure instead
of a cascade of "unknown constant"), and a declaration that exhausts its heap
costs only its own worker. `reverify-errors!` (the `retry` mode) re-checks the
recorded entries one at a time at 10x fuel with a 10-minute CPU-time budget —
constructors and recursors through their inductive's bundle — and rewrites the
checkpoints to what still fails, logging each verdict to
`verify-<branch>-retry.log`.

The per-declaration timeout is CPU time (a paused or swapped process does not
time out), and the corpus default fuel is 100M per declaration: Lean 4 has no
fuel limit, and full Mathlib has legitimate declarations above the interactive
20M budget (`Polynomial.taylorLinearEquiv_symm` used about 25.4M).

A "timeout" or fuel exhaustion in this run is a kernel-completeness symptom
first and a performance one second: on the v4.33.1 store every root failure of
the first pass came from one deviation from the reference kernel (theorems were
not delta-unfolded, see `kernel_soundness_test`). Diagnose with
`verify-by-name!` and `TypeChecker` tracing before raising fuel.

Current full-corpus coverage — Mathlib `v4.36.0` on Lean `v4.36.0`, branch
`mathlib`, store format 3 (`mathlib-v4.36.0-f3`), run of 2026-11-28 on `main`
26da7016: **all 739,167 declarations verify.** The first pass with three 3 GB
workers verified 739,165 in 2 h 20 min and recorded two —
`AlgebraicGeometry.Proj.awayι_comp_map` (the 5 min budget) and
`CategoryTheory.instIsIsoIndCoimageImageComparison` (out of heap at 3 GB) — and
the retry pass verified both at 8 GB (28 s and 23 s). `localCohomology.diagramComp`,
the heaviest declaration of v4.33.1, passes the first pass at 3 GB.

The earlier full-corpus coverage — Mathlib `v4.33.1`, branch `mathlib`, store
format 1 — was:

```clojure
{:total 707508          ; verified 707508, recorded 0
 :axiom 7
 :def 176986
 :thm 504824
 :opaque 2587
 :quot 4
 :induct 6753
 :ctor 9482
 :recursor 6865}
```

Run of 2026-09-15 on `main` after #104 (Lean's caches, equality and hashing): the
first pass with four 3 GB workers verified 707,506 declarations in about 80
minutes and recorded two — `AlgebraicGeometry.Proj.awayι_comp_map` and
`localCohomology.diagramComp`, both out of heap at 3 GB — and the retry pass
verified both (17 s and 48 s at 8 GB). **Every declaration of Mathlib v4.33.1
verifies.** The two need 5–6 GB of live heap: the kernel search on
`diagramComp` is 5.47 M `is_def_eq` events, the same search Lean's kernel
performs (traces match event for event; Lean's own caches end that check with
the same millions of entries and the same 2.5–4.6× structurally duplicated
terms, measured with a cache report patched into its `type_checker`), and Lean
peaks at 3.5 GB RSS on it — the difference is object size on the JVM, not the
algorithm. The earlier run (before #104) needed several hours, recorded 2,128,
and could not check `diagramComp` in any heap.

## FlatStore Status

FlatStore is a performance-oriented mmap store path intended to reduce imported
kernel lookup and materialization overhead. It is not a second kernel: FlatStore
verification builds the same staged `Env` shape and calls the same
`verify-one!`, `TypeChecker.checkConstantFuel`, and
`TypeChecker.checkInductiveBundle` admission paths as PSS-backed verification.

Current FlatStore coverage is targeted:

- Import and verify the `Nat.add_succ` fixture through `prepare-verify-flat`.
- Check staged visibility before and after FlatStore admission.
- Check quotient enablement with a minimal FlatStore `Quot` fixture.

Full Mathlib-scale FlatStore verification is not yet part of the normal
validation gate. Until that is run and kept stable, the PSS-backed full Mathlib
verification remains the authoritative full-corpus kernel check.

## Re-checking in Lean 4's Kernel

Imports go from Lean to Ansatz. The other direction is
`ansatz.export.writer/write-closure!`. It writes a set of constants, and everything
they depend on, as a lean4export NDJSON file (format 3.1.0). Lean 4's kernel can
then replay the file:

```clojure
(require '[ansatz.export.writer :as w])
(w/write-closure! (ansatz.core/env) ["my-theorem" "my-fn"] "out.ndjson")
;; => {:constants 1635 :axioms ["propext" "Quot.sound" "Classical.choice"] :non-safe [] ...}
```

```bash
cd tools/lean-replay && lake build          # Lean v4.33.1 + lean4export, once
.lake/build/bin/lean-replay out.ndjson      # "Accepted N declarations.", exit 0
```

`tools/lean-replay` is the Lean Kernel Arena's official checker, using Lean
core's `Lean.Environment.replay`. It sends every declaration to Lean's kernel in
dependency order. For each inductive, it requires the constructors and
recursors in the file to equal the ones Lean's kernel generates. It stops at
the first rejection and names the declaration.

What the export holds:

- Each inductive's whole mutual group, written as one record, including nested
  auxiliary recursors.
- The quotient package, written after `Eq`.
- `Nat` and `String.ofList` whenever literals occur.

The file is a fixed point of our parser: reading it back and writing it again
gives the same bytes (`ansatz.export.writer-test`).

Limits of the check:

- Lean's replay skips unsafe and partial constants. The writer lists them in
  `:non-safe`, and Lean does not check them.
- `^:partial` functions are admitted as axioms, so they appear in `:axioms`.
- `let` is written with `nondep: false`; it does not affect checking. (Binder names are
  Lean `Name`s in the kernel — a binder spelled as a string is stored as the one-component
  name — so they are written as they are.)

Results on 2026-11-09:

| Export | Declarations | Lean's verdict |
|---|---|---|
| The bundled Init tier, as `load-init!` holds it | 6,322 | accepted, in 4.4 s |
| A sample of Ansatz-generated declarations | 1,632 | accepted |

The Ansatz-generated sample covered an `a/inductive` with recursors regenerated
by Lean, a structure, matchers, structural, well-founded and lexicographic
recursion, `loop`/`recur`, and proofs by `rfl`, `omega` and `simp`.

Like Lean's kernel, ours accelerates only the `Nat` operations on literals; `Int`
reduces through its definitions (there is no native `Int` arithmetic since #470).
Decisions on `Nat` (`Nat.decEq`, `instDecidableEqNat`) reduce through the
accelerated `Nat.beq`, as in Lean.

## Trace Comparison

Trace comparison is the best tool when a declaration times out, exhausts fuel,
or looks suspiciously slower than Lean. It compares the Ansatz kernel trace with
the patched Lean 4 trace in `../lean4`.

Small Lean/init probe set:

```bash
clojure -M -m ansatz.tools.kernel-trace trace-batch-summary \
  ~/.local/share/ansatz/stores/mathlib mathlib ../lean4 \
  resources/kernel-trace-lean4-init.tsv \
  /tmp/ansatz-kernel-trace-init \
  100000000
```

Mathlib smoke and expanded probe sets:

```bash
clojure -M -m ansatz.tools.kernel-trace trace-batch-summary \
  ~/.local/share/ansatz/stores/mathlib mathlib ../mathlib4 \
  resources/kernel-trace-mathlib-smoke.tsv \
  /tmp/ansatz-kernel-trace-smoke \
  100000000 lake

clojure -M -m ansatz.tools.kernel-trace trace-batch-summary \
  ~/.local/share/ansatz/stores/mathlib mathlib ../mathlib4 \
  resources/kernel-trace-mathlib-expanded.tsv \
  /tmp/ansatz-kernel-trace-expanded \
  100000000 lake
```

Use `curate-batch` or `curate-batch-grouped` before promoting new trace targets.
Ambiguous Lean traces and metadata-only mismatches should be quarantined instead
of being treated as kernel semantic matches.

## Interpreting Failures

- A kernel `:error` is a semantic failure until proven otherwise; compare with
  `../lean4` and inspect the declaration.
- `:fuel-exceeded` can be a real divergence, but first measure the declaration
  with `TypeChecker/checkConstantFuel`. If it succeeds just above the current
  budget, raise the verifier fuel for that run and record the outlier.
- Large trace-length differences are not automatically unsound, but they make
  regressions harder to inspect. Prefer reducing semantic mismatches first,
  then tightening trace length/order where it does not distort the kernel.
- Full Mathlib verification is the final gate; trace probes are a cheaper way
  to catch reduction-order regressions before paying for that run.
