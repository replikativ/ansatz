# Ansatz — Verified Clojure via Lean 4 Mathlib

## Build

Java kernel (required after changing `.java` files):
```bash
clj -T:build javac
```

## Quick Tests

- Bundled Init tier — `resources/ansatz/init-medium.ndjson.gz` (Lean 4.36.0, 7,257 declarations),
  loaded by `(a/load-init!)` / `(a/init!)` in ~3 s; `ansatz.test-env/bundled-init-env` in tests.
  Fast smoke test, always on the classpath.
- Full Init — optional, not committed: `test-data/init-store` (PSS, branch `init`) or
  `test-data/init.ndjson`; tests that need it skip when absent (`ansatz.test-env/init-full-env`).

Run tests:
```bash
clj -M:test
```

## Startup and packaging

The jar AOT-compiles `ansatz.*` only (`:filter-nses`, see `build.clj`) — no dependency classes
ship. Two rules that follow, both learned the hard way:

- **Never AOT a namespace that requires an OPTIONAL dependency** (`ansatz.malli`) or that
  implements a **dependency's protocol/deftype**. The second fails at runtime with
  `NoClassDefFoundError`: an AOT'd class loaded by the application classloader cannot see a
  protocol interface a source-loaded namespace generates dynamically.
- **Test the jar, not just the source**: `clj -T:build jar-stable && clj -M:jar-test -e :wip`
  runs the suite with `src` off the classpath. `clj -M:test` exercises source and cannot catch
  an AOT-only fault.

`clj -T:build uber` builds an application uberjar with the whole stack compiled (ansatz,
konserve, datahike, core.async): first session 49-51 s -> 12.5-13.5 s, `init!` 16.5 s -> 4 s.
Safe for an application, not for the library jar.

## Setup Mathlib Store

Run the setup script (clones lean4export + mathlib4, exports, imports):
```bash
./scripts/setup-mathlib.sh
```

Or manually:
```bash
./scripts/setup-mathlib.sh /path/to/a/durable/dir/mathlib   # never /tmp or /var/tmp (systemd-tmpfiles erodes them)
```

### Persisted simp index compatibility

Simp key encoding is versioned separately from the store's ConstantInfo format. New
`:simp-trie` roots and `:simp-keys` artifacts record `:key-encoding 2`. Unversioned
artifacts are encoding 1; the loader retains their original query encoding, including
constructor numeral keys, so existing candidates remain reachable. Unknown encodings
fail explicitly. This compatibility path reads the existing trie without hydrating or
re-keying the inherited theorem corpus.

Existing stores remain readable without re-import. Re-import is recommended to obtain
encoding 2's nested Nat offset/numeral indexing for inherited rules. Local and explicit
equation rules use the current eager index regardless of the stored artifact version.
`ansatz.simp-index/readable-key-encodings` and `write-key-encoding` follow the same reader/
writer separation as `ansatz.store/readable-formats` and `write-format`; changing CI
serialization is not required for a simp key encoding change.

## REPL Workflow (Mathlib)

The full Mathlib store lives in the durable store root (`~/.local/share/ansatz/stores/mathlib`,
739,167 declarations — Mathlib `v4.36.0` on Lean `v4.36.0`, the release `MATHLIB_TAG` pins in
`scripts/setup-mathlib.sh`); `(a/init! "mathlib")` resolves it there (`$ANSATZ_STORE_DIR`
overrides the root — see ansatz.store). The store's branch is `"mathlib"`, not `"main"` —
`rebuild-catalogue!`/`rebuild-instances!` need `:branch "mathlib"`. A store is versioned by its `manifest.edn` (`:store/format`); `init!`
reads the formats in `ansatz.store/readable-formats`; new imports use
`ansatz.store/write-format`. Existing readable stores need no migration. Unsupported formats
require an updated reader or re-import with `./scripts/setup-mathlib.sh`. Node blobs
are content-addressed, so the same export always yields the same store.

### Setup
```clojure
(require '[ansatz.core :as a] :reload)
(a/init! "mathlib")
```

### Proving theorems
```clojure
;; Define a verified function — arithmetic takes the operands' type
(a/defn ^{:- Real} gd-step [^{:- Real} x ^{:- Real} grad ^{:- Real} eta]
  (- x (* eta grad)))

;; Prove convergence — comparisons in a statement are propositions at the operands' type
;; (Lean's binrel%); write the type, e.g. (<= Real 0 1), only when every operand is a numeral
(a/theorem gd-rate [κ :- Real, ε₀ :- Real, n :- Nat,
                     hκ₀ :- (<= 0 κ), hκ₁ :- (<= κ 1), hε₀ :- (<= 0 ε₀)]
  (<= (* (pow κ n) ε₀) ε₀)
  (apply mul_le_of_le_one_left) (assumption)
  (apply pow_le_one₀) (all_goals (assumption)))
```

### Navigation — skip is instant (for verification debugging)
PSS external lookup loads declarations on demand, so skipping doesn't reprocess anything:
```clojure
(require '[ansatz.export.storage :as s] '[ansatz.store :as store])
(def sm (s/open-store (store/resolve-existing "mathlib")))
(def ctx (s/prepare-verify sm "mathlib"))   ;; the store's branch is "mathlib"

(s/skip! ctx 300000)        ;; advance by 300k
(s/skip-to! ctx 313165)     ;; jump directly to index
(s/find-decl ctx "sizeOf")  ;; find indices by name substring
```

### Targeted verification
```clojure
(s/verify-one! ctx)                              ;; verify next declaration
(s/verify-one! ctx :fuel 50000000)               ;; with custom fuel (store-verifier default 100M)
(s/verify-by-name! ctx "Nat.add_comm")           ;; find + verify by exact name
(s/verify-batch! ctx 100 :verbose? true)         ;; verify next 100
(s/verify-batch! ctx 100 :stop-on-error? false)  ;; don't stop on errors
```

### Inspecting results
`verify-one!` returns a map with `:status`, `:name`, `:fuel-used`, `:elapsed-ms`, `:stats`, `:trace`, `:error`.

### Tracing (for debugging isDefEq / whnf)
```clojure
;; Enable tracing on the TypeChecker before verify-one!
(let [tc (ansatz.kernel.TypeChecker. (:env ctx))]
  (set! (.tracing tc) true)
  (set! (.traceLimit tc) 500))
```

## Lean 4 Kernel Tracing

The lean4 repo at `../lean4` has kernel tracing — this was added by us (commit `55f80e10`, not in upstream Lean 4). Enable it with:
```bash
LEAN_KERNEL_TRACE=/tmp/lean-trace.ndjson lean4 ...
```
This outputs NDJSON lines with `{s, d, l, r, res, by}` (sequence, depth, lhs fingerprint, rhs fingerprint, result, resolved_by). Our Java TypeChecker emits the same format via `checkConstantTraced` / `setTraceWriter`. Use this to diff traces between Lean and our checker when debugging isDefEq divergences.

To trace a specific declaration in our checker:
```clojure
;; Use checkConstantTraced directly with a FileWriter
(import '[ansatz.kernel TypeChecker])
(let [w (java.io.FileWriter. "/tmp/ansatz-trace.ndjson")]
  (TypeChecker/checkConstantTraced (:env ctx) ci fuel w)
  (.close w))
```

## Lean 4 Reference

The Lean 4 source at `../lean4` is our reference implementation. When porting infrastructure (simp, tactics, type checking), always study the Lean 4 source first and implement faithfully. Key files:

- `src/Lean/Meta/Tactic/Simp/Main.lean` — simp core (simpLoop, simpStep)
- `src/Lean/Meta/Tactic/Simp/Rewrite.lean` — rewrite, discharge, dischargeDefault?
- `src/Lean/Meta/Tactic/Simp/SimpAll.lean` — simp_all loop
- `src/Lean/Meta/Tactic/Simp/Types.lean` — CongrArgKind, tryAutoCongrTheorem?
- `src/Lean/Meta/CongrTheorems.lean` — getCongrSimpKinds, fixKindsForDependencies
- `src/Lean/Meta/Tactic/Apply.lean` — apply tactic with isDefEq matching
- `src/Lean/Meta/FunInfo.lean` — FunInfo, hasFwdDeps, backDeps

### Ported infrastructure (validated)
- CongrArgKind system (get-fun-info, get-congr-simp-kinds)
- dsimp-expr (separate traversal, structural reductions only)
- Bool.rec simpMatch with constant-motive override
- Rewrite candidate priority sort (rewriteUsingIndex?)
- Disc tree star-skip for nested arity (consume/getStarResult)
- Bool.rec→Bool.and context-sensitive fold
- Prop guards (extract-from-conclusion, try-simp-using-decide)
- simp_all Phase 1+2 with Eq.mp transport
- Discharger with rfl case, omega fallback, fresh cache
- Comprehensive hypothesis preprocessing (And-split, implications)

### RESOLVED: apply tactic def-eq matching
Fixed via WHNF extraction + isDefEq for indexed family constructors.
The grind tactic's IH application strategy also handles this case.

### RESOLVED: Env is now immutable
Env uses Clojure's IPersistentMap for locals (structural sharing).
addConstant() returns a NEW Env. fork() is a no-op. Thread-safe
for concurrent reads via ConcurrentHashMap sharedCache.

**Known issue:** The global `ansatz-env` atom uses `reset!` in
`defn`/`theorem`, which captures env early in a `let` and resets
later. Concurrent `defn` calls can lose additions (stale env race).
Single-threaded REPL use is safe. Fix: use `swap!` with
`env/add-constant` or add a mutex around definition boundaries.

## Development Guidelines

- **Take time to get things right.** Carefully validate each change against
  the Lean 4 source and the full test suite. Don't rush fixes that might
  introduce regressions.
- **Study `../lean4` before implementing.** The Lean 4 source is the
  authoritative reference. When unsure about behavior, read the actual code.
- **Run full test suite** (`clj -M:test -e :wip`) after every change.
  All non-WIP tests must pass. CI runs the suite as four disjoint namespace groups
  (`bin/run-unittests 0` … `3`) plus `bin/run-unittests contracts`; a single namespace runs
  with `clj -M:test -n <ns>`. A namespace's group is stable (`bin/test-groups.json`, else the
  hash of its name), so a new test namespace is fine — no need to fold tests into an existing
  one. Each CI group log has a `NS-STATS` line per namespace (time, heap, live declarations).
- **Use `*simp-trace*`** for debugging simp rewrite issues. Bind to an atom
  to collect trace entries showing where corruption or unexpected rewrites occur.
- **Test isolation**: Tests use `:once` fixture with shared env. Definitions
  accumulate across tests. Use `env/fork` + try/finally for tests that need
  clean state (see `test-isort-preservation` as the model).

## Key Design Decisions

- **Caches are Lean's** (`type_checker::state`): one `ExprMap` per role (infer ×2, whnfCore, whnf, unfold) and flat `ExprPairSet`s for is_def_eq success/failure, keyed under Lean's `is_equal` by the hash stored in the node (binder- and payload-insensitive, like `Expr.mkData`). No hash-consing during checking — Lean's kernel has none; `shareCommon()` on the declaration is the only pointer-sharing pass. Measure a kernel change with `ansatz.tools.kernel-bench` (`run` / `golden` / `compare`).
- **Default fuel**: 20M steps for interactive kernel/tactic calls (`ansatz.config/*default-fuel*`);
  the store verifier defaults to 100M per declaration, since full Mathlib has legitimate
  declarations above 20M (`Polynomial.taylorLinearEquiv_symm` ~25.4M).
- **PSS storage**: Persistent sorted sets with LMDB backend. Branching is O(1).

## Important Workflow Rules

- **Never reprocess all 739k declarations to test a fix.** Jump to the failing declaration directly with `skip-to!` or `verify-by-name!`.
- **Full verification only as final validation** after individual fixes are confirmed.
- Use `:reload` when requiring namespaces to pick up code changes.

Persisted search keys must follow `ansatz.discr-key-encoding`: tag new artifacts,
interpret absent tags as legacy encoding 1, and generate queries using the actual
artifact's encoding. This applies to recall, simp, catalogue datoms and catalogue
secondary roots. Never decode a key-entry envelope as a row sequence or strip its
version before rebuilding an index. Instance registry keys have their separate
`:dt-version` reader/recompute policy. See the persisted-key inventory in doc/development.md.
