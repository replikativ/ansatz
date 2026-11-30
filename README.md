# Ansatz

**Write Clojure. Prove it correct. Run as ordinary JVM code.**

[![Clojars Project](https://img.shields.io/clojars/v/org.replikativ/ansatz.svg)](https://clojars.org/org.replikativ/ansatz)
[![CircleCI](https://circleci.com/gh/replikativ/ansatz.svg?style=shield)](https://circleci.com/gh/replikativ/ansatz)
[![Last Commit](https://img.shields.io/github/last-commit/replikativ/ansatz/main.svg)](https://github.com/replikativ/ansatz/commits/main)

Ansatz is a verified programming library for Clojure built on the [Calculus of Inductive Constructions](https://en.wikipedia.org/wiki/Calculus_of_inductive_constructions) (CIC) — the same type theory that powers [Lean 4](https://lean-lang.org/). It implements Lean 4's kernel in Java, type-checks proofs against [Mathlib](https://leanprover-community.github.io/mathlib4_docs/) (500k+ theorems, 739k declarations) and [CSLib](https://github.com/leanprover/cslib) (verified algorithms), and compiles verified functions to ordinary Clojure/JVM code.

If you already write [malli](https://github.com/metosin/malli)-instrumented Clojure, Ansatz is the gradual next step: your `m/=>` schemas become kernel type signatures, your functions become machine-checked, and they still run as ordinary Clojure.

**Same kernel, different surface.** Ansatz shares Lean 4's CIC kernel — a proof verified in Ansatz is valid in Lean 4 and vice versa. Declarations, with their proofs, can be [exported in Lean's export format and re-checked by Lean 4's own kernel](doc/kernel-validation.md#re-checking-in-lean-4s-kernel). The difference is the surface language: Lean 4 uses its own syntax; Ansatz uses Clojure s-expressions and runs on the JVM. See **[Lean 4 for Clojurians](doc/lean4-for-clojurians.md)** for the full comparison, translation guide, and learning path.

```clojure
(require '[ansatz.core :as a] '[malli.core :as m])
(a/load-init!)   ;; zero-config: the Lean Init environment bundled in the jar

;; The gradual on-ramp: keep your malli schema, change defn → a/defn.
;; The schema becomes the kernel type; the function is machine-checked and
;; still compiles to an ordinary Clojure fn.
(m/=> add2 [:=> [:cat nat-int? nat-int?] nat-int?])
(a/defn add2 [x y]
  (match x zero y (succ k) (+ 1 (add2 k y))))
(add2 20 22) ;; => 42

;; :int is a Clojure long, negative values included, so it is Int (nat-int? is Nat)
(m/=> diff [:=> [:cat :int :int] :int])
(a/defn diff [x y] (- x y))
(diff 3 5) ;; => -2

;; [:map …] schemas become named-field records: keyword access is kernel-verified,
;; runtime values stay plain Clojure maps
(m/=> dot [:=> [:cat [:map [:x :int] [:y :int]]] :int])
(a/defn dot [p] (+ (:x p) (:y p)))
(dot {:x 2 :y 3}) ;; => 5

;; refinements: an [:int {:min 1}] param carries its bound as a Prop in the kernel
;; type (a Subtype) — and is still used directly as a number in the body
(m/=> pred [:=> [:cat [:int {:min 1}]] :int])
(a/defn pred [n] (- n 1))

;; the differential check: compiled runtime ≡ kernel evaluation on schema-generated
;; inputs — catches elaboration bugs that are well-typed but unfaithful to the source
(require '[ansatz.malli :as am])
(am/check-verified! 'my.ns 'add2 :runs 25) ;; => {:runs 25 :ok 25}
```

Beyond schemas, full CIC types — here is verified merge, where the kernel *proves
termination* (a lexicographic `sizeOf` measure, guessed automatically and embedded
in the kernel term):

```clojure
(a/defn merge [xs :- (List Nat), ys :- (List Nat)] (List Nat)
  (match xs
    nil ys
    (cons x xs')
     (match ys
       nil (cons x xs')
       (cons y ys') (if (<= x y)
                       (cons x (merge xs' (cons y ys')))
                       (cons y (merge (cons x xs') ys'))))))
;; explicit spellings also work:
;;   :termination-by (+ (sizeOf xs) (sizeOf ys))   or   [(sizeOf xs) (sizeOf ys)]

;; Run it — it's a normal Clojure function
(merge '(1 3 5) '(2 4 6)) ;; => (1 2 3 4 5 6)

;; Structures compile to Clojure defrecord
(a/structure Point [] (x Nat) (y Nat))
(->Point 3 4)  ;; => #user.Point{:x 3, :y 4}
(:x (->Point 3 4))  ;; => 3
```

Dotted Lean names keep their spelling in verified bodies. Clojure runtime names
escape `.` as `$dot$` and `$` as `$dollar$`: `(a/defn Reach.mem …)` defines
`Reach$dot$mem`, and `(a/structure Gap.Pair …)` defines the record `Gap$dot$Pair`
with constructor `->Gap$dot$Pair`. Qualified dotted function vars (such as
`my.ns/Reach.mem`) remain available as compatibility aliases. Projections and constructors can be passed as
function values in verified bodies.

**Verified data structures** — define types, implement with pattern matching, prove properties:

```clojure
;; Define your own types (like Clojure records, but type-checked)
(a/inductive RBColor [] (red) (black))
(a/inductive RBTree [α Type]
  (leaf)
  (node [color RBColor] [left (RBTree α)] [key α] [right (RBTree α)]))

;; Pattern matching with recursion — the kernel checks termination.
;; The types are inferred: the tree's from `t`, the result's from the signature.
(a/defn rb-size [t :- (RBTree Nat)] Nat
  (match t
    leaf 0
    (node color left key right) (+ 1 (+ (rb-size left) (rb-size right)))))

;; BST lookup — recursion into a subtree is an ordinary call
(a/defn rb-member [t :- (RBTree Nat), k :- Nat] Bool
  (match t
    leaf false
    (node color left key right)
     (if (< k key)
       (rb-member left k)                 ;; recurse into left subtree
       (if (== k key)
         true                             ;; found it
         (rb-member right k)))))         ;; recurse into right subtree

;; A verified constant (constructors are ordinary constants in term position)
(a/defn tree [] (RBTree Nat)
  (RBTree.node Nat RBColor.black
    (RBTree.node Nat RBColor.red (RBTree.leaf Nat) 2 (RBTree.leaf Nat))
    4
    (RBTree.node Nat RBColor.red (RBTree.leaf Nat) 6 (RBTree.leaf Nat))))

;; All verified functions compile to ordinary Clojure and run on the JVM
(rb-size tree)           ;; => 3
(rb-member tree 4)       ;; => true
(rb-member tree 42)      ;; => false
```

**Prove properties** — from simple definitional equality to automated reasoning:

```clojure
;; Simplest proof: rb-size(leaf) computes to 0 by definition.
;; (rfl) = "reflexivity" — both sides reduce to the same thing.
(a/theorem leaf-size-zero []
  (= (rb-size (RBTree.leaf Nat)) 0)
  (rfl))

;; (omega) solves linear arithmetic over natural numbers automatically.
;; It sees: goal is (rb-size l) ≤ 1 + (rb-size l) + (rb-size r)
;; and closes it because x ≤ 1 + x + y for all naturals.
(a/theorem left-le-size [c :- RBColor, l :- (RBTree Nat), k :- Nat, r :- (RBTree Nat)]
  (<= (rb-size l) (+ 1 (+ (rb-size l) (rb-size r))))
  (omega))

;; The following proofs use definitions from examples/ (llen, lmap, Sorted,
;; insertSorted, balance1s, ValidRB — see verified_list.clj, sorting.clj, rbtree.clj).

;; Induction + grind: the standard pattern for list properties.
;; (induction l) splits into two goals:
;;   1. Base case:  llen (lmap f []) = llen []        — both sides are 0
;;   2. Inductive:  llen (lmap f (x::xs)) = llen (x::xs)
;;      with IH:    llen (lmap f xs) = llen xs
;; (grind "lmap" "llen") tells grind to use the equation theorems
;; for lmap and llen (e.g. llen.eq_2: llen(x::xs) = 1 + llen xs).
;; It unfolds one step, sees 1 + llen(lmap f xs) = 1 + llen xs,
;; and closes via congruence from the IH.
(a/theorem map-preserves-len [f :- (arrow Nat Nat), l :- (List Nat)]
  (= (llen (lmap f l)) (llen l))
  (induction l) (all_goals (grind "lmap" "llen")))

;; Sorted is an indexed inductive: Sorted [] | Sorted [a] | Sorted (a::b::tl) when a≤b.
;; (induction h) on h : Sorted l gives 3 goals (one per constructor).
;; (grind "insertSorted") uses insertSorted's equation theorems to unfold it,
;; case-splits on ≤ comparisons, applies constructors, uses omega
;; for arithmetic, and the IH for the recursive case.
(a/theorem insert-preserves
  [x :- Nat, l :- (List Nat), h :- (Sorted l)]
  (Sorted (insertSorted x l))
  (induction h) (grind "insertSorted"))

;; balance1s (rbtree.clj) is Okasaki's balance restricted to the left-left rotation:
;; 5 branches, from nested pattern matching on color + subtree shape.
;; (cases hl) splits ValidRB(l) into leaf/node.
;; (simp [balance1s]) uses balance1s's equation theorems to unfold it for each branch.
;; (grind) then applies ValidRB constructors and matches sub-proofs from context.
;; The fields cases generates are inaccessible, as in Lean, so (rename_i …) names them
;; before the next split. The middle lines split further on color, subtree shape and
;; inner color to expose the left-left rotation case (the one that restructures the tree).
(a/theorem balance1s-preserves-valid
  [l :- (RBTree Nat), v :- Nat, r :- (RBTree Nat),
   hl :- (ValidRB l), hr :- (ValidRB r)]
  (ValidRB (balance1s l v r))
  (cases hl)                           ;; leaf or node?
  (all_goals (try (simp [balance1s]))) ;; unfold via equation theorems
  (all_goals (try (grind)))            ;; close the easy cases
  (rename_i c l k r_l hl hr_l)         ;; name the node case's fields
  (all_goals (try (cases c)))          ;; red or black?
  (all_goals (try (cases l)))          ;; left subtree shape
  (all_goals (try (rename_i color left key right)))
  (all_goals (try (cases color)))      ;; inner node color (detects LL rotation)
  (all_goals (try (cases hl)))         ;; decompose inner ValidRB proof
  (all_goals (try (simp [balance1s]))) ;; unfold the rotation case
  (all_goals (try (grind))))           ;; close all remaining goals
```

See [examples/](examples/) for complete working examples:
- **[verified_list.clj](examples/verified_list.clj)** — verified list library (map, filter, append, length) with 10+ proved properties + insertion sort correctness
- **[sorting.clj](examples/sorting.clj)** — verified merge sort, structures, factorial (CSLib-inspired)
- **[rbtree.clj](examples/rbtree.clj)** — verified red-black tree with balance invariant proof (grind + manual versions)
- **[gradient_descent.clj](examples/gradient_descent.clj)** — verified GD convergence rate proofs
- **[metaprogramming.clj](examples/metaprogramming.clj)** — custom tactics, elaborators, simprocs

**New to verified programming?** Start with the **[Tutorial](doc/tutorial.md)** — a hands-on guide that teaches you to define functions, write proofs, and use `grind`, with no prior theorem proving experience needed.

Already know Lean 4? See **[Lean 4 for Clojurians](doc/lean4-for-clojurians.md)** for the syntax translation guide.

### How it works (for Clojure developers)

Ansatz adds these primitives to Clojure:

1. **`a/defn`** — like `defn`, but type-checked. The kernel verifies that your function matches its type signature. Supports well-founded recursion via `:termination-by` for non-structural patterns (merge sort, factorial). The compiled output is a normal Clojure `fn`.

2. **`a/theorem`** — states a property and proves it using *tactics*. Tactics are commands that build a proof step by step. The `(grind "defn-name")` tactic automates most proofs via E-graph congruence closure and case splitting. For manual control: `(apply lemma)`, `(induction x)`, `(cases h)`, `(omega)`, `(simp [lemma])`. The kernel verifies the final proof term.

3. **`a/inductive`** — defines algebraic data types with exhaustive pattern matching. The kernel generates a recursor that ensures termination.

4. **`a/structure`** — defines record types that compile to Clojure `defrecord`. Fields are accessible via keywords: `(:x point)`. Kernel-verified projections are auto-generated.

5. **`a/foreign ^:model`** and **`a/defmodel`** — bring plain Clojure in. The function's source is translated into a kernel model of clojure.core, so it becomes a definition you can prove things about instead of a trusted axiom; `(a/conforms f)` proves it answers on every input of its declared types, and `(a/port f g)` replaces it by a DSL function `g` proved equal. See [Clojure semantics in Ansatz](doc/clojure-semantics.md).

`a/defn` bodies are Clojure syntax with Lean's meaning: every accepted Clojure spelling computes what clojure.core computes, and a spelling whose Lean reading would differ (Nat subtraction, truthiness, `nil` at a non-list type) is refused with a hint — the [contract](doc/clojure-contract.md) lists each form, checked against clojure.core.

The key idea: Lean 4's Mathlib library has 500,000+ proved theorems about math (algebra, analysis, topology). Ansatz lets you USE those theorems in your Clojure proofs. When you write `(apply mul_le_of_le_one_left)`, you're applying a theorem that was proved in Mathlib and verified by the kernel. Proofs are portable — Lean 4 proofs are imported into Ansatz, and Ansatz declarations can be [exported and re-checked by Lean 4's kernel](doc/kernel-validation.md#re-checking-in-lean-4s-kernel).

## Features

- **Verified functions** — define functions with CIC types, prove properties, run at JVM speed
- **Malli schemas as signatures (optional)** — the gradual-typing on-ramp: keep your `(m/=> f [:=> [:cat :int :int] :int])` declarations and change `defn` to `a/defn`; the schema becomes the kernel signature. `:int`→`Int` (a Clojure long can be negative), `nat-int?` and `[:int {:min k}]` with k ≥ 0→`Nat`; collections→`List`; `[:maybe T]`→`Option T`, which a caller passes as Clojure does (`nil` or the value itself); `[:map [:x :int] …]`→a synthesized named-field record (keyword access `(:x p)` elaborates to kernel projections, runtime values stay plain Clojure maps); `[:int {:min k}]`→`Subtype` refinements whose params are still usable directly as numbers (references auto-coerce to `.val`, the refinement stays in the binder for proofs). `ansatz.malli/check-verified!` adds a generative differential check — schema-generated inputs run through both the compiled runtime and the kernel evaluator and must agree, guarding the well-typed-but-unfaithful elaboration bug class the kernel can't see. malli loads lazily; core has no hard dependency
- **Grind tactic** — automated reasoning via persistent E-graph with congruence closure, propositional propagators (And/Or/Not/Eq/ite), E-matching for lemma instantiation, constructor injection/discrimination, and theory solver integration
- **Kernel-enforced termination** — every recursive definition carries its termination proof in the kernel term: structural recursion, `:termination-by` measures (scalar, **lexicographic** `[m n]` — Ackermann verifies, `(sizeOf xs)` over data structures), automatic measure guessing, and `loop`/`recur`; non-terminating definitions are rejected with actionable errors (`^:partial` is the explicit trusted escape)
- **One lean4-shaped elaborator** — fvar/metavar elaboration with implicit + universe inference for bodies, signatures, measures, theorem statements, and tactic arguments; Clojure macros (`->`, `when`, `and`/`or`, yours) expand by default and compose
- **Plain Clojure, modelled** — `a/foreign ^:model` / `a/defmodel` translate ordinary Clojure (maps, keywords, destructuring, sequences, higher-order functions, recursion) into a kernel model of clojure.core that answers only what clojure.core returns; conformance is tested, then proved (`a/conforms`), then ported to the DSL (`a/port`); `a/trust-report` shows what a theorem rests on ([Clojure semantics](doc/clojure-semantics.md), [model contract](doc/clojure-model-contract.md))
- **Structures** — `a/structure` compiles to `defrecord` with keyword access and pretty-printing
- **Generic types** — implicit type parameter inference via auto-elaborate (polymorphic constructors work without explicit type annotations)
- **Lean 4 Mathlib + CSLib** — 739k Mathlib v4.36.0 declarations (all kernel-verified) + CSLib verified algorithms
- **Tactic proofs** — `apply`, `simp`, `omega`, `ring`, `grind`, `assumption`, `induction`, `cases`, and more
- **Instance synthesis** — automatic typeclass resolution with tabled backtracking
- **Compiled output** — verified `defn` compiles to ordinary Clojure `fn` with arity-aware flat calls
- **Extensible** — `register-elaborator!` is lean4 `macro_rules`-shaped (your fn maps argument forms to a replacement surface form, the elaborator does the rest); plus custom tactics and simprocs with full kernel access
- **Immutable proof state** — free backtracking via Clojure persistent data structures

## Quick Start

### Prerequisites

- Java 21+ (for Foreign Function API / memory mapping)
- [Clojure CLI](https://clojure.org/guides/install_clojure) 1.12+

That is all: the Mathlib store is downloaded on first use. Lean 4 (elan) is needed only to
*build* a store yourself — a version we have not published, or a library of your own.

### Installation

Add to `deps.edn`:

```clojure
{:deps {org.replikativ/ansatz {:mvn/version "0.2.683"}}}  ; latest release: see the Clojars badge
```

### Startup time

Ansatz's own namespaces are AOT-compiled into the published jar (filtered to `ansatz.*`, so no
dependency classes ship), which is why `(require 'ansatz.core)` is ~1 s rather than ~8 s. The
zero-config tier is then ready in about **3 s** from a cold JVM.

A store-backed session costs more, and almost all of it is konserve and datahike *compiling
from source* at every start — not ansatz, and not the store. If that matters, build an
application uberjar, which AOT-compiles the whole stack:

```bash
clj -T:build uber          # target/ansatz-standalone.jar
```

Measured on one machine, warm page cache, full Mathlib store:

| | library jar | uberjar (50 MB) |
|---|---|---|
| `(require 'ansatz.core)` | 1.2–1.4 s | **0.8 s** |
| `(init! "mathlib")` | 14.0–15.1 s | **3.8–3.9 s** |
| first catalogue recall (loads datahike) | 28.9–29.6 s | **5.1–6.2 s** |
| total first session | 47.4–49.1 s | **12.5–13.5 s** |

Compiling dependencies is safe in an *application* — it pins its own versions, so nothing can
shadow what another project resolved — and is deliberately not done in the library jar.
Everything after startup is warm: a repeat theorem lookup is ~3 µs, `simp` 50–100 ms, a recall
query ~1 ms.

### Mathlib, without building it

Ansatz needs a store of Lean 4 Mathlib declarations. You do not have to build one:

```clojure
(require '[ansatz.core :as a])
(a/init! "mathlib")   ;; downloads the published store once (~1.4 GiB), then starts
```

The store a build can read is published per **import** — `mathlib-v4.36.0-f3`, the library tag
and the store format — as a release of
[replikativ/ansatz-stores](https://github.com/replikativ/ansatz-stores). `init!` looks the
name up in that repository's index, downloads the parts (resuming if interrupted), checks each
against its SHA-256 and installs the store under the durable store root
(`$ANSATZ_STORE_DIR` → `$XDG_DATA_HOME/ansatz/stores` → `~/.local/share/ansatz/stores`). It
unpacks to about 5 GB and is used from then on; nothing is downloaded again. Because the index
is read at fetch time, a new compatible import reaches you without a new ansatz release — on a
machine that has no store yet: an existing store at `<store root>/mathlib` is always used as it
is, so to move to a newer import, rename or remove that directory (or point
`ANSATZ_STORE_DIR` elsewhere) and `init!` fetches the current one.
New imports write format 3 (lossless names, complete expressions); this build also reads
format-1 and format-2 stores. A build that reads only format 1 is served the earlier
`mathlib-v4.33.1-f1` import.
See [store compatibility and verification](doc/stores.md#reader-compatibility-and-verification)
for the distinction between readable artifacts and checked declarations.

| variable | effect |
|---|---|
| `ANSATZ_STORE_DIR` | where stores live |
| `ANSATZ_OFFLINE=1` | never download; a missing store is an error |
| `ANSATZ_STORE_INDEX` | another index (a path or a URL) |
| `ANSATZ_STORE_BASE` | another artifact host (a mirror) |

Or build the store yourself — for a Mathlib version that is not published, a private library,
or to be independent of us:

**Automated setup**

```bash
# Requires: Lean 4 (elan), Java 21+, Clojure CLI
./scripts/setup-mathlib.sh
```

This clones `lean4export` and `mathlib4` (if not present), checks out the pinned release tags
(`MATHLIB_TAG`, default `v4.36.0`; `LEAN4EXPORT_TAG`), fetches Mathlib's olean cache, exports
Mathlib to NDJSON with `mdata` preserved, dumps the instance registry, the
`@[simp]`/`@[csimp]`/`@[extern]` attributes and the module/docstring table from the same
toolchain, and runs the importer (`ansatz.import`), which produces a
**complete** store in one pass — the declaration trees, the attributes, the instance index,
the matcher corpus, the recall keys, the `@[simp]` index and the catalogue — under the durable
store root (`$ANSATZ_STORE_DIR` → `$XDG_DATA_HOME/ansatz/stores` → `~/.local/share/ansatz/stores`;
pass an explicit directory as the first argument to override). The export takes ~5 minutes, the
import about half an hour on 8 cores (the keying passes use every core).
Avoid `/tmp`/`/var/tmp` for stores — `systemd-tmpfiles` erodes them.

A store is versioned by its `manifest.edn` (`:store/format`, provenance — Lean toolchain,
library and `lean4export` revisions — and an inventory of what it holds). `init!` refuses a store
of another format and says so; there is no migration step, ever: re-run the setup script. Node
blobs are content-addressed, so re-importing the same export yields the same store.

To re-check an imported store through the kernel:

```bash
clj -M -e '
(require (quote [ansatz.export.storage :as s]))
(let [store (s/open-store ((requiring-resolve (quote ansatz.store/resolve-existing)) "mathlib"))]
  (try
    (prn (s/verify-from-store! store "mathlib"
                               :verbose? true
                               :timeout-ms 300000))
    (finally
      (s/close-store store))))
'
```

This checks the declarations one after another in one JVM. The authoritative full-corpus
check, `./scripts/verify-mathlib.sh` (one JVM per slice, resumable from versioned
checkpoints), uses the same PSS-backed store; see [doc/kernel-validation.md](doc/kernel-validation.md).
The imported-store verifier uses a higher fuel default than interactive tactic calls because full
Mathlib contains legitimate declarations above 20M kernel steps. For trace-level
comparison against a patched Lean 4 build, see
[doc/kernel-validation.md](doc/kernel-validation.md).

**Manual setup**

If you prefer step-by-step:

```bash
# 0. Pin ONE Mathlib release and run every Lean step on its toolchain
#    (the tags scripts/setup-mathlib.sh pins: MATHLIB_TAG, LEAN4EXPORT_TAG)
git clone https://github.com/leanprover-community/mathlib4.git ../mathlib4
git -C ../mathlib4 checkout v4.36.0
export ELAN_TOOLCHAIN="$(cat ../mathlib4/lean-toolchain)"
(cd ../mathlib4 && lake exe cache get)

# 1. Clone and build lean4export (https://github.com/leanprover/lean4export) at the matching tag
git clone https://github.com/leanprover/lean4export.git ../lean4export
git -C ../lean4export checkout v4.36.0-rc1
cd ../lean4export && lake build

# 2. Export Mathlib to NDJSON (~5 min, ~5GB)
# Preserve mdata so imported declarations stay closer to Lean kernel trace space.
cd ../mathlib4
lake env ../lean4export/.lake/build/bin/lean4export --export-mdata Mathlib > ../ansatz/test-data/mathlib.ndjson.partial
mv ../ansatz/test-data/mathlib.ndjson.partial ../ansatz/test-data/mathlib.ndjson

# 3. Dump Lean's @[instance] registry (~2 min) — module order and real priorities, both
#    load-bearing for synthesis (see scripts/dump_instances.lean)
#    (write to a temporary file and move it only when the dump succeeds)
lake env lean --run ../ansatz/scripts/dump_instances.lean Mathlib > ../ansatz/test-data/mathlib-instances.tsv.partial
mv ../ansatz/test-data/mathlib-instances.tsv.partial ../ansatz/test-data/mathlib-instances.tsv

# 4. Dump the attributes (co-generated with the export)
lake env lean --run ../ansatz/scripts/dump_attrs.lean Mathlib | gzip -c > ../ansatz/test-data/mathlib-attrs.ndjson.gz

# 5. Dump modules + docstrings (the catalogue's :decl/module and :decl/doc)
lake env lean --run ../ansatz/scripts/dump_modules.lean Mathlib | gzip -c > ../ansatz/test-data/mathlib-modules.ndjson.gz

# 6. Import — one command, complete store (keying runs on every core)
#    ansatz.import <store> <ndjson> [branch] [attrs] [instances] [modules] [key=value …]
#    (`-` for an absent optional file)
cd ../ansatz
clj -J-Xmx8g -M:datahike -m ansatz.import "$(clj -M -e '(print ((requiring-resolve (quote ansatz.store/store-dir)) "mathlib"))')" \
    test-data/mathlib.ndjson mathlib test-data/mathlib-attrs.ndjson.gz test-data/mathlib-instances.tsv \
    test-data/mathlib-modules.ndjson.gz \
    "lean/toolchain=$ELAN_TOOLCHAIN" "library/tag=v4.36.0" "library/rev=$(git -C ../mathlib4 rev-parse HEAD)" \
    "lean4export/rev=$(git -C ../lean4export rev-parse HEAD)"
```

### Setup CSLib Store (Verified Algorithms)

[CSLib](https://github.com/leanprover/cslib) is the official Computer Science library for Lean 4 — verified sorting, automata, lambda calculus, and more.

```bash
./scripts/setup-cslib.sh
```

This imports CSLib (including its Mathlib dependency) into a store named `cslib` under the
durable store root (see above).

**Using bundled Init for quick testing (no Lean needed)**

The jar includes a coordinated Lean 4.36.0 Init bundle with List, Option, and Nat
APIs and recursive equation lemmas. No Lean installation or Mathlib store is
needed to use it.

This medium tier is the dependency closure of `scripts/bundle-init-roots.txt`,
not the complete public Init API. It includes basic Bool inequalities and
Option/List constructor and map lemmas. For full Init coverage, import a full
Init export with `a/load-export!` instead.

```clojure
(require '[ansatz.core :as a])
(a/load-init!)                ;; integrity-checked bytes, TRUST replay for fast startup
(a/load-init! :verify? true)  ;; full kernel recheck; stop on the first error
```

Repeated `load-init!` calls with the same full bundled manifest retain the current
environment, user declarations, metadata, store handle, and tactic caches.
Zero-argument `init!` (and `init! :medium`) use the same semantics. Identity comes
from the manifest retained on the immutable environment, including its cohort
and producer; finding an Init declaration by name is insufficient.

`:verify? true` always kernel-checks the bundled declarations in isolation,
including after a TRUST load. A failed check leaves the session unchanged. A
successful check preserves an existing session and its original admission
profile; it does not recheck user additions or promote their verification status.
A different bundle replaces the session. Explicit store-backed `init!` and
`load-export!` also replace it; loading bundled Init after a store replaces that
store session. This API does not add arbitrary modules to an existing environment.

To regenerate, use the pinned toolchain and exporter source specified in
`scripts/generate-bundle.py`:

```bash
python3 scripts/generate-bundle.py --exporter-source /path/to/lean4export \
  --lean-root /path/to/lean-4.36.0 --output target/bundle-candidate
```

Generation realizes Lean's equation lemmas and closes compiler replacement
references, then validates all six artifacts in staging. Review `validation.edn`,
run the runtime/kernel inventory and lazy well-founded prelude activation against
the candidate resources, and only then copy all six resources and `bundle.edn`
from the candidate's `resources/ansatz/` into `resources/ansatz/` together. The
manifest records the captured producer, checker inputs, roots, and checksums.

### Initialize and Prove

```clojure
(require '[ansatz.core :as a])

;; Load the Mathlib environment by store name — resolved from the durable store root,
;; downloaded once when it is not there (see "Mathlib, without building it").
;; (An explicit path still works: (a/init! "/path/to/store" "mathlib").)
(a/init! "mathlib")

;; Define and prove
(a/defn ^Nat double [^Nat n] (+ n n))

(a/theorem add-zero [n :- Nat]
  (= (+ n 0) n)
  (simp [Nat.add_zero]))

(double 21) ;; => 42
```

Redefinition of a verified name in the REPL is rejected (kernel environments are append-only); use a new name.

## Syntax Reference

### Types

```clojure
Nat                          ;; natural numbers
Int                          ;; integers
Real                         ;; real numbers
Bool                         ;; booleans
Prop                         ;; propositions
Type                         ;; types
(List Nat)                   ;; lists
```

### Operators

Arithmetic is **type-directed**, the way Lean's `binop%`/`OfNat` elaboration is: the operator
takes the type of its operands and a bare numeral takes the type its position expects. You do
not spell the carrier out, and `Nat`, `Int` and `Real` all work the same way.

```clojure
(+ a b) (- a b) (* a b)      ;; at the operands' type — Nat, Int, Real, any carrier
(+ x 1)                      ;; the numeral takes x's type (Lean's OfNat)
(pow x n)                    ;; x^n at x's type; the exponent is a Nat (Lean's x ^ n)
(quot a b) (rem a b)         ;; integer division and remainder (NOT `/` — see below)
```

Comparisons follow Lean's `binrel%`. In a theorem statement, a hypothesis type, or any
other place where a proposition is expected, `(<= a b)` is the proposition `a ≤ b` at the
operands' type; in code it is the decidable Bool comparison:

```clojure
(a/theorem kappa-nonneg [η :- Real, L :- Real, hη :- (<= 0 η), hb :- (<= (* η L) 1)]
  (<= 0 (- 1 (* η L)))                          ;; propositions over Real, no type written
  (apply sub_nonneg_of_le) (assumption))

(a/defn small? [n :- Nat] Bool (< n 3))         ;; a Bool comparison in code
(= a b) (< a b) (<= a b) (> a b) (>= a b)       ;; Prop in statements, Bool in code
```

Give the type explicitly only when no operand carries it — all numerals, as Lean's
`(0 : ℝ) ≤ 1` does:

```clojure
(<= Real 0 1)                ;; ≤ at Real (Prop); also (le Real a b), (= Real a b)
(add Real a b) (mul Real a b) (sub Real a b) (pow Real k n)
(div Real a b)               ;; division (there is no `/` operator: Clojure's `/` on integers
                             ;;   is Ratio division, which is not what `Nat.div` means)
```

Implications and function types are written `=>` (or `→`, or `arrow`), n-ary and
right-nested, as Lean's `→`. `->` is always Clojure's threading macro, never an arrow:

```clojure
(=> (= (memq x op) true) (= (Nat.beq x sc) false) (= (memq x (drop-nat sc op)) true))
;; = memq x op = true → Nat.beq x sc = false → memq x (dropNat sc op) = true
(=> Nat Nat)                 ;; the function type Nat → Nat
```

### Definitions

```clojure
;; Binder syntax: ONE grammar, three spellings. parse-params reads the vector as
;; name/type pairs; `:-` separators are optional sugar over the pairs; metadata
;; types are the third skin and keep the vector a plain Clojure binding vector
;; (this is what the malli on-ramp generates). Pick one and stay consistent —
;; this README uses the `:-` spelling with the return type after the vector.
(a/defn add [x :- Nat, y :- Nat] Nat body)   ;; recommended (matches a/theorem binders)
(a/defn add [x Nat, y Nat] Nat body)         ;; bare pairs — same grammar, no separators
(a/defn ^Nat add [^Nat x ^Nat y] body)       ;; metadata types, return type on the name

;; Well-founded recursion — the decrease proof is kernel-checked, not trusted
(a/defn ^Nat fact [^Nat n]
  :termination-by n
  (if (== n 0) 1 (* n (fact (- n 1)))))

;; Lexicographic measures (vector) — Ackermann verifies; the measure is also auto-guessed
(a/defn ^Nat ack [^Nat m ^Nat n]
  :termination-by [m n]
  (match m
    zero (+ n 1)
    (succ k) (match n zero (ack k 1) (succ j) (ack k (ack (Nat.succ k) j)))))

;; Recursion over data structures — sizeOf measures (auto-guessed for List/custom inductives)
(a/defn ^Nat pairs [^{:- (List Nat)} xs]                ; recurses on rest-of-rest
  (match xs nil 0 (cons h t) (match t nil 0 (cons h2 t2) (+ 1 (pairs t2)))))

;; Malli schemas as signatures (optional dep): defn → a/defn, schema unchanged
(m/=> add2 [:=> [:cat nat-int? nat-int?] nat-int?])   ; :int is Int, nat-int? is Nat
(a/defn add2 [x y]
  (match x zero y (succ k) (+ 1 (add2 k y))))
;; [:map …] schemas become named-field records: keyword access verifies, runtime = plain maps
(m/=> dot [:=> [:cat [:map [:x :int] [:y :int]]] :int])
(a/defn dot [p] (+ (:x p) (:y p)))                       ; (dot {:x 2 :y 3}) => 5
;; refined params are used directly as their carrier ([:int {:min 1}] → Subtype, auto-.val)
;; differential check: compiled runtime ≡ kernel evaluation on generated inputs
(ansatz.malli/check-verified! 'my.ns 'add2 :runs 25)     ; => {:runs 25 :ok 25}

;; loop/recur — hoisted to a verified helper, termination auto-proved
(a/defn ^Nat sum-to [^Nat n]
  (loop [acc 0 i n] (if (== i 0) acc (recur (+ acc i) (- i 1)))))

;; Typeclass params
(a/defn ^{:- (List α)} sort [^{:- Type} α ^:inst ^{:- (Ord α)} inst ^{:- (List α)} xs] ...)

;; Theorem
(a/theorem name [param :- Type, hyp :- (<= 0 x), ...]
  proposition
  (tactic1 arg1 arg2)
  (tactic2)
  ...)

;; Structure (compiles to defrecord)
(a/structure Point [] (x Nat) (y Nat))
;; Creates: (->Point 3 4) => #user.Point{:x 3, :y 4}
;; Access: (:x p), (:y p)

;; Structure inheritance (Lean's `extends`): the parent is the packed field toPoint,
;; and the inherited accessors Point3.x, Point3.y are generated
(a/structure Point3 [] :extends (Point) (z Nat))
;; (->Point3 (->Point 1 2) 3) => #user.Point3{:toPoint #user.Point{:x 1, :y 2}, :z 3}

;; Inductive type
(a/inductive Color [] (red) (green) (blue))
(a/inductive MyList [α Type] (nil) (cons [head α] [tail (MyList α)]))

;; deriving, as Lean's `deriving DecidableEq` (DecidableEq is the derivable class)
(a/inductive Suit [] (hearts) (spades) :deriving [DecidableEq])
(a/theorem hearts-ne-spades [] (Not (= Suit.hearts Suit.spades)) (decide))

;; Indexed inductive family (length-indexed vector)
(a/inductive Vec [α Type] :indices [n Nat]
  (nil :where [0])
  (cons [a α] [m Nat] [tail (Vec α m)] :where [(+ m 1)]))

;; Nested inductive type + mutual structural recursion (Lean's `mutual … end`)
(a/inductive Rose [] (node [kids (List Rose)]))
(a/mutual
  (a/defn rose-size [r :- Rose] Nat
    (match r (node kids) (+ (forest-size kids) 1)))
  (a/defn forest-size [rs :- (List Rose)] Nat
    (match rs nil 0 (cons r rs) (+ (rose-size r) (forest-size rs)))))

;; Mutual inductive block: a/inductive and a/structure members are ONE declaration (Lean's
;; `mutual inductive … structure … end`); each member gets what a single one gets
(a/mutual
  (a/inductive Expr [] (lit [n Nat]) (call [c Call]))
  (a/structure Call [] (fn Nat) (args (List Expr))))
```

Verified structural and well-founded definitions execute their predefinition bodies,
with direct recursive calls and `recur` for tail calls, following Lean's
`_unsafe_rec` compilation. A code generation failure is reported instead of
executing the kernel recursion encoding. This also applies to hoisted `loop` helpers.
Native recursor elimination requires recursive minors to expose literal lambda
binders through every induction hypothesis (IH). It substitutes recursive expressions
at their uses and shares repeated uses lazily; an unused IH or unchosen branch does
not force recursion. Passing an IH onward to an ordinary function is a strict use.
Named or runtime-supplied recursive minors, including lambda prefixes ending before
the IH binders, are rejected with a named codegen error. Nonrecursive minors may be
ordinary function values. This is an extension to Lean's code generator, whose
`ToImpure.lowerLet` rejects remaining recursors. Bare recursor values and partial
applications before all motives, minors, and indices are supplied retain an executable
compiler replacement when available (such as Lean's strict `Nat.recCompiled`). Once
those arguments are supplied, native lowering either supports the minor shape or
reports an error; it does not fall back to a kernel recursion encoding.

Runtime representations follow Lean's compiler. A one-constructor, non-recursive type with
exactly one computationally relevant field is represented by that field
(`hasTrivialStructure?`): `Fin`, `BitVec`, `Char`, `Subtype`, instances of one-method
classes such as `Inhabited`, and user types such as `(a/inductive Meters [] (mk [m Nat]))`
run as the bare value; proof fields never occupy a slot. Records whose representation was
chosen explicitly (`a/structure`, malli `[:map …]`) stay records, and constructors with a
codegen-registry lowering keep it. Lean's runtime builtin types have native
representations: `String` is a `java.lang.String` read as a sequence of code points,
`UInt8`…`UInt64`/`USize` are their Nat value (wrapping modulo 2^w), `Array` is a persistent
vector and `ByteArray` a vector of byte values, so `Char` is its code point. Generic code
never reads such a value as a structure: constructors, projections and recursor fields go
through one conversion each (`String` ↔ its UTF-8 bytes, `Array` ↔ its list; the rest are
identities), `ansatz.codegen.native`.

Lean's `@[extern]` primitives run as in Lean's runtime. The externs over these types have
native implementations (`ansatz.codegen.lean-runtime`, after Lean's `lean.h` and
runtime sources: code-point string order, MurmurHash64A string hashes, panics that report
and return the default). An extern without one compiles from its Lean definition, which is
its specification. An extern with neither (implemented in C only) or whose definition does
not compile stays unexecutable: running it raises an error naming the extern and the reason. `test/lean/extern_runtime.lean` holds
the values Lean computes natively, `test/ansatz/extern_runtime_test.clj` checks the same
values, checks each native implementation against the extern's compiled Lean definition,
and requires every extern of the bundled Init to be native, compiled or listed with a reason.

### Pattern Matching

Write one pattern and one result per arm, in order. Each is a single reader form.
To migrate an inferred match, remove the brackets around each arm. Keep vectors
that belong to the pattern itself. For example, `(match [a b] [0 0] true [_ _] false)`
matches two numbers. The first matching arm wins, and its pattern variables are
in scope in its result. To migrate the explicit form, change its head to
`match-as` and keep its constructor clauses. It also lets you supply a result
type when a branch such as an empty list needs an expected element type.

```clojure
;; The scrutinee supplies the inductive type. The surrounding expression or
;; the results of the arms can determine the result type.
(match expr
  ctor1 body1                          ;; constructor without fields
  (ctor2 field1 field2 ...) body2)     ;; constructor with field bindings

;; Recursion is an ordinary call on a field; the kernel checks it is structural
;; (or finds a terminating measure)
(a/defn size [t :- (MyList Nat)] Nat
  (match t
    nil 0
    (cons head tail) (+ 1 (size tail))))

;; The explicit form, with both types spelled out and induction hypotheses
;; named after the recursive fields, uses match-as:
;;   (match-as t (MyList Nat) Nat (nil 0) (cons [head tail] (+ 1 ih_tail)))
```

### Tactics

| Tactic | Description |
|--------|-------------|
| `(apply lemma_name)` | Apply a lemma, generating subgoals for arguments |
| `(assumption)` | Close goal from local context |
| `(simp [lemma1 lemma2])` | Simplify using rewrite lemmas; a recursive definition's name unfolds it by its equation lemmas |
| `(simp_all [lemmas])` | Simplify the goal and every hypothesis against each other until nothing changes; accepts no `at` location (Lean's `simp_all`) |
| `(rfl)` | Close `a = a` goals |
| `(intro h)` / `(intros h1 h2)` | Introduce forall binders / implication premises under the given names |
| `(intro)` / `(intros)` | Introduce one / all binders with inaccessible names (`a✝…`); supply names when later tactics refer to them |
| `(induction n)` | Structural induction; hypotheses that depend on `n` are reverted and re-introduced in each case, so the IH covers them (Lean's `induction`). Cases come in constructor order; their fields carry the constructor's field names (`head`, `tail`, IH `ih_tail`) but, as in Lean, are inaccessible until named with `rename_i`, `next`, `case` or `:with` |
| `(induction n generalizing acc)` | Also generalize `acc` and its dependent hypotheses |
| `(cases h)` | Case analysis, substituting constructors in dependent hypotheses as well as the goal |
| `(induction xs :with [nil (rfl)] [(cons h t ih) (simp [ih])])` | Constructor alternatives with user-named fields and induction hypotheses; `cases` accepts the same `:with` syntax |
| `(case (cons h t ih) (tactic) …)` / `(case nil (tactic) …)` | Select a constructor tag, optionally rename its locals, and close the branch |
| `(case' tag (tactic) …)` | Focus a tagged branch and keep residual goals; a single residual keeps the selected tag |
| `(trace_state)` | Print all unsolved goals and their locals without changing the proof state |
| `(sorry)` / `(admit)` / term `sorry` | Close the goal with Lean's `sorryAx` (each `sorry` unique, as in Lean) and warn "declaration uses `sorry`"; the Lean re-check lists `sorryAx` among the axioms, and running a definition that reaches it fails with "executed 'sorry'" |
| `(next [h t ih] (tactic) …)` / `(next (tactic) …)` | Close the next branch, optionally naming its locals |
| `(rename_i h1 h2)` | Name the most recent inaccessible or shadowed locals; `_` skips a local |
| `(cases h e)` | Lean's `cases h : e`: generalize an inductive discriminant and split in constructor order, retaining `h : e = constructor …` |
| `(rcases h [a b])` | Recursive constructor patterns: vectors for tuples, `(or p q)` for alternatives, nested freely; names bind fields, `_` keeps an anonymous field, `rfl` substitutes an equality. Optional `with` is accepted |
| `(obtain [a b] := e)` | Destructure a term with an inferred type; `(obtain [a b] :- T := e)` supplies the expected type |
| `(trivial)` | Try conjunction introduction recursively, `True.intro`, `decide`, contradiction, reflexivity, and assumption |
| `(simp +arith)` | Recognized configuration; currently reports an unsupported arithmetic normalization error (known gap) |
| `(decide)` | Close a closed decidable proposition by evaluation |
| `(grind [defs])` | Automation; bounded by `*grind-splits*` case splits per branch and `*grind-timeout-ms*` |
| `(omega)` | Linear arithmetic on Nat/Int |
| `(ring)` | Polynomial identity |
| `(linarith)` | Linear arithmetic over ordered fields |
| `(norm_num)` | Numeric normalization |
| `(positivity)` | Prove `0 ≤ expr` goals |
| `(gcongr)` | Generalized congruence |
| `(solve_by_elim)` | Backward chaining from context |
| `(constructor)` | Apply the goal's constructor |
| `(exfalso)` | Prove by contradiction (change goal to False) |
| `(left)` / `(right)` | Choose disjunction branch |
| `(have name type)` | Introduce intermediate lemma |
| `(rewrite h)` / `(rw [h])` | Rewrite the goal, including inside projections; fail if the pattern is absent. `rw` also attempts reflexivity |
| `(rewrite {:occs {:pos [2]}} [h])` | Rewrite only the second matching occurrence (`:neg` excludes selected occurrences); supports `at h`. Only `:occs` is supported in this configuration map |
| `(rw [h] at hx)` / `(rw [h] at h1 h2 ⊢)` / `(rw [h] at *)` | Rewrite selected hypotheses, optionally the target, or every matching location |
| `(split)` | Split a conditional or matcher in the target and reduce the conditional in each branch |
| `(split_ifs)` | Split all Boolean and propositional conditionals throughout the target and simplify each branch |
| `(try (tactic))` | Try tactic, ignore failure |
| `(all_goals (tactic))` | Apply to each open goal; fail if any application fails |
| `(any_goals (tactic))` | Apply to each open goal, retaining failed goals; fail if none succeeds |
| `(first (tac1) (tac2))` | Try tactics in order |
| `(and_then (tac1) (tac2))` | Lean's `tac1 <;> tac2`: run `tac2` on every goal `tac1` produces; nest for `a <;> b <;> c` |

`rw` and `rewrite` match the pattern at reducible transparency, Lean's `Rewrite.Config`
default: an ordinary definition does not unfold inside a matching argument. As in Lean,
this is rejected ("Did not find an occurrence of the pattern"):

```clojure
(a/defn hidden-id [n :- Nat] Nat n)
(a/theorem hidden_match
  [f :- (=> Nat Nat), n :- Nat, h :- (= (f (hidden-id n)) 7)]
  (= (f n) 7)
  (rw [h]))
```

Lean needs `rw (transparency := .default) [h]` here. The rewrite configuration supports
only `:occs`; `:transparency` and `:instances` settings are rejected until their semantics
can be honored. Implicit instance arguments of rewrite lemmas are still synthesized
automatically.

A Lean script translates line by line. Lean's

```lean
induction op with
| nil => simp [memq]
| cons h t ih =>
  intro hm hne
  cases hh : Nat.beq h sc <;> cases hx : Nat.beq x h <;> simp_all [memq, dropNat, Nat.beq_eq]
```

is

```clojure
(induction op)
(simp [memq])                                   ;; nil
(rename_i head tail ih_tail)                    ;; cons: name its fields (Lean's `| cons h t ih`)
(intro hm) (intro hne)
(and_then (and_then (cases hh (Nat.beq head sc)) (cases hx (Nat.beq x head)))
          (simp_all [memq drop-nat Nat.beq_eq]))
```

### Writing proofs that stay stable

Ansatz elaborates pattern matches through Lean-style matcher declarations. Structural
recursion is checked separately. Proofs can use the source definition even when
reordering its patterns changes the generated declarations.

- **Refer to definitions by name.** Write `(simp [f])` or `(grind [f])`, not the generated
  equation lemmas (`f.eq_2s1`, `f._match_1.eq_2`), whose names and number will change.
- **Use Lean's lemma names** (`Nat.beq_eq`, `List.foldl_cons`, …), not lemmas that only exist
  because of the current encoding.
- **Case-split on a Bool term in the source.** Use `(cases h (Nat.beq x y))` where your code
  calls `Nat.beq`. For comparisons such as `(< x y)`, state the comparison as a proposition
  and let `simp`, `omega` or `grind` bridge it.
- **Never mention compiled forms** (`Bool.rec`, `X.rec` applications, `_match_` auxiliaries) in
  statements or tactic arguments.
- **Keep scripts close to the Lean script you would write.** The conformance suites pair
  Ansatz proofs with their Lean counterparts in `test/lean/*.lean`, and the
  [Lean parity corpus](test/lean-parity/README.md) pins what Lean v4.36.0 itself does for the
  simp, kernel and DSL behaviour the tests assert (`test/lean-parity/run.sh`).

## Configuration

All limits are configurable via dynamic vars in `ansatz.config`:

```clojure
(require '[ansatz.config :as config])

;; Increase fuel for complex proofs
(binding [config/*high-fuel* 100000000]
  (a/theorem ...))

;; Enable grind debugging
(binding [config/*grind-debug* true]
  (a/theorem ... (grind)))

;; Register custom simplification procedure
(binding [config/*simprocs* [(fn [st expr] ...)]]
  (a/theorem ... (simp)))
```

| Var | Default | Description |
|-----|---------|-------------|
| `*default-fuel*` | 20M | Interactive tactic/typechecker fuel per operation |
| `*high-fuel*` | 50M | Fuel for deep instance chains |
| `*max-whnf-depth*` | 512 | Maximum WHNF reduction depth |
| `*synth-max-result-size*` | 128 | Instances in one synthesized answer (Lean's `synthInstance.maxSize`) |
| `*synth-max-steps*` | 10000 | Tabled-resolution steps per synthesis problem; exceeding it is an error |
| `*max-simp-steps*` | 100k | Maximum simp rewrite steps |
| `*grind-debug*` | false | Log grind tactic exceptions |
| `*grind-splits*` | 9 | Case splits per grind proof branch (Lean's `splits`) |
| `*grind-timeout-ms*` | 20000 | Wall-clock budget per `grind` call; nil disables |
| `*simprocs*` | [] | User-registered simplification procedures |
| `*clj-surface*` | true | `a/defn` bodies keep `clojure.core`'s meaning or are refused (see [doc/clojure-contract.md](doc/clojure-contract.md)); `^:lean` on a name or `:ansatz/lean` on the namespace selects Lean style |

`ansatz.core/*verbose*` (default true) prints each definition and proof result.

## Extending Ansatz

Ansatz provides three extension points, following Lean 4's metaprogramming model. Extensions have full access to the CIC kernel (`tc/infer-type`, `tc/cached-whnf`, `tc/is-def-eq`) and proof state.

### Custom Tactics (Lean 4's `@[tactic]`)

```clojure
;; Register a tactic that tries rfl, then assumption, then omega
(a/register-tactic! 'auto
  (fn [ps args]
    (or (try (basic/rfl ps) (catch Exception _ nil))
        (try (basic/assumption ps) (catch Exception _ nil))
        (try (omega/omega ps) (catch Exception _ nil)))))

;; Use it in proofs:
(a/theorem foo [n :- Nat] (<= 0 n) (auto))
```

### Custom Elaboration Forms (Lean 4's `elab_rules`)

```clojure
;; lean4 macro_rules-shaped: the registered fn maps the argument FORMS to a
;; replacement surface form; the elaborator then elaborates the result — so
;; extensions compose with every other surface feature (types, matches, macros).
(a/register-elaborator! 'double
  (fn [args] (list '+ (first args) (first args))))

;; Use in definitions:
(a/defn ^Nat f [^Nat n] (double n))   ;; (f 5) => 10
```

### Custom Simprocs (Lean 4's `@[simproc]`)

```clojure
;; Register a simplification procedure (always active during simp)
(a/register-simproc! 'my-domain/simplify
  (fn [st expr]
    ;; Return {:expr simplified :proof eq-proof} or nil
    nil))
```

See [examples/metaprogramming.clj](examples/metaprogramming.clj) for working examples.

## Optional Lean execution SDK for Java

The separate [`org.replikativ/ansatz-lean-jvm`](modules/lean-jvm/README.md)
artifact provides an experimental Java API for executing checked Lean code on
the JVM. It supports packaged artifacts without a native toolchain, and trusted
source loading with an explicitly configured Lean installation and producer
bundle. The initial source profile covers Init and local acyclic imports;
it does not cover arbitrary Lake projects, Std, Lean or Mathlib imports.

The [multi-file tutorial example](modules/lean-jvm/examples/README.md) loads
unchanged Functional Programming in Lean sources and calls their main twice
through one reusable Java Project. The SDK has ordinary Maven dependencies and
requires JDK 17. It is optional and does not change core Ansatz startup or store
loading. Executing Lean IR does not itself import definitions or theorems into
the Ansatz DSL/kernel environment.

## Development

```bash
# Compile Java kernel (required after changing .java files)
clj -T:build javac

# Run tests
clj -M:test

# Check formatting
clj -M:format

# Fix formatting
clj -M:ffix

# Lint
clj -M:lint

# Start REPL
clj -M:repl
```

See [CLAUDE.md](CLAUDE.md) for detailed developer workflow, REPL navigation, tracing, and verification commands.

## Architecture

```
Lean 4 Mathlib + CSLib  →  lean4export  →  Ansatz PSS store
                                                  ↓
                                          ansatz.core/init!
                                                  ↓
                                          Env (immutable, on-demand loading)
                                                  ↓
                    ┌────────────┬────────────────┴────────────────┐
                    ↓            ↓                                 ↓
             a/defn        a/structure                      a/theorem
             (+ :termination-by)  (→ defrecord)            (prove with tactics)
                    ↓            ↓                                 ↓
             Native JVM fn  Clojure record             Java TypeChecker verifies
```

### Kernel (Java)

The CIC kernel is implemented in Java for performance:
- `TypeChecker` — type inference and definitional equality
- `Reducer` — WHNF reduction (beta, delta, iota, zeta, projection)
- `AddInductive` — Lean's `add_inductive` over an `InductiveDecl`: generates and checks every constant of an inductive block (types, constructors, recursors, nested auxiliary recursors)
- `InductiveImport` — admits an exported block by generating it and comparing every exported record with the generated one
- `Env` — immutable declaration environment with staged external lookup for imported-store verification

The Clojure [`ansatz.kernel.cases-on`](doc/cases-on.md) API constructs complete
`casesOn` abbreviation definitions from an existing inductive and recursor.
Construction is bounded and separate from kernel admission or guest runtime integration.

For a deeper architectural walkthrough of the kernel, see [doc/kernel.md](doc/kernel.md).

### Tactic Layer (Clojure)

Tactics are pure functions `(proof-state → proof-state)` on immutable Clojure maps. Backtracking is free via persistent data structures (no save/restore needed).

- `basic.clj` — apply, intro, assumption, cases, induction, rewrite
- `simp.clj` — simplification by rewriting (Lean 4's simp architecture)
- `omega.clj` — linear arithmetic for Nat/Int (ground + non-ground goals)
- `instance.clj` — typeclass synthesis with tabled resolution
- `extract.clj` — proof term extraction and verification

### Surface Layer (Clojure)

- `core.clj` — public API (`defn`, `theorem`, `inductive`, `init!`)
- `config.clj` — centralized configuration (fuel, depth, limits)
- S-expression compiler translates Clojure forms to CIC kernel expressions

## Building from Source

```bash
git clone https://github.com/replikativ/ansatz.git
cd ansatz

# Compile Java kernel
clj -T:build javac

# Run tests (bundled Init; optional full Init / Mathlib suites skip if absent)
clj -M:test

# Start REPL
clj -M:repl
```

## Lean 4 Attribution

Ansatz implements the Calculus of Inductive Constructions following [Lean 4](https://github.com/leanprover/lean4) (Apache 2.0). The kernel type checker, reducer, and tactic infrastructure are independent implementations in Java/Clojure, informed by Lean 4's algorithms but without copying source code. Mathlib and CSLib declarations are imported via [lean4export](https://github.com/leanprover/lean4export). [CSLib](https://github.com/leanprover/cslib) (Apache 2.0) provides the verified algorithms library.

## License

Apache License 2.0 — same as Lean 4. See [LICENSE](LICENSE).

Copyright 2026 Christian Weilbach

The optional module [`modules/clj-core`](modules/clj-core) (CljCore, artifact
`org.replikativ/ansatz-clj-core`) contains material derived from Clojure and is licensed under
the Eclipse Public License 1.0 (see its [LICENSE](modules/clj-core/LICENSE) and
[NOTICE](modules/clj-core/NOTICE)). It depends on Ansatz; Ansatz does not depend on it, and the
`org.replikativ/ansatz` jar contains none of it.

### CI test groups

`bin/run-unittests 0` through `bin/run-unittests 3` run disjoint groups of all
`test/**/*_test.clj` namespaces, excluding `:wip` tests. Discovery includes new
namespaces automatically. The group of a namespace is stable: `bin/test-groups.json`
records the group of every namespace measured so far (balanced by CI time), and a
namespace not listed there goes to the group given by the SHA-256 of its name, so
adding or removing a namespace never moves another one. `python3 bin/test-namespaces
--rebalance <logs>` rewrites the file from CI logs when the groups' times drift apart.
Each group runs in one JVM, one namespace at a time (`bin/run-test-group.clj`), which
prints `NS-STATS <ns> ms=… peak-after-gc-mb=… live-after-mb=… live-decls=…` after each
namespace: its wall time, the most heap in use after any GC while it ran, the full GCs
heap pressure forced meanwhile, and the heap and kernel declarations still live after a
full GC (measured once 2 s of tests have run since the last measurement). `live-after-mb` should stay flat along a group: a value
that keeps rising means something retains every namespace's state, and the group's heap
then depends on which namespaces share it. Discovery reads each file with the Clojure reader,
checks its namespace against its path, rejects duplicate/ambiguous declarations,
and verifies the four groups cover every eligible namespace exactly once. The
runner compares its selected list with every `Testing <ns>` line and fails on
missing, duplicate or unexpected namespaces. `python3 bin/test-namespaces --self-test`
checks reader/coverage behavior, including an intentionally failing fixture outside
the regular test tree; group 0 runs this check in CI.
`python3 bin/test-namespaces --inventory` lists every
namespace and its fixture requirements; the commented exclusion map in that script
contains only namespaces needing full Init exports/stores or the Mathlib store.
The shared test helper reads the bundled Init resource, with separate checked and
TRUST replay environments. Tests that previously checked replay still check it.
Importer tests materialize the resource into a temporary file and derive expected
declaration counts from that export.
Committed `test-data/arena`, kernel reference files and `Nat.add_succ.ndjson` run
in CI. The reducer namespace prints a skip for its optional small export while running
all its other assertions. Optional fixture namespaces also print a reason when
run directly without their exports.

CircleCI runs four independent `medium` containers (2 vCPU, 4 GiB), each with a
1 GiB test heap and 8 MiB thread stacks. A separate `test-contracts` job runs the existing package and
experimental contracts via `bin/run-unittests contracts`. Both jobs gate deployment.
Running `bin/run-unittests` locally runs all four groups and then the contracts.
Use `ANSATZ_STORE_DIR` pointing at an empty directory to reproduce store-free CI.

### Persisted discrimination keys

All users of the shared discrimination-key encoder follow one wire policy:
`ansatz.discr-key-encoding/write-version` is 2 and `readable-versions` is
`#{1 2}`. Missing metadata means the pre-offset encoding 1. Unknown versions
fail explicitly. Readers query the encoding recorded by the actual artifact;
loading or rebuilding a catalogue never relabels old paths as new ones.

The importer versions both `:recall-keys` and `:simp-keys` entry collections;
materialized simp/recall trie roots carry `:key-encoding`. Catalogue key datoms
are versioned paths and each durable secondary-index root records its encoding.
Old unversioned catalogue roots and datoms remain encoding 1. An index rejects
mixed encodings once it contains keys. For expression queries use
`recall/recall-names`, `catalogue/recall-expr-names`,
`catalogue/simp-expr-names`, or `index.discr/query-key` with its index argument;
these select the stored encoding. Generated query envelopes carry the version
so an incompatible precomputed query fails instead of silently losing results.

Existing stores and catalogues need no re-import for compatibility. Re-import
is recommended to obtain encoding 2's offset/numeral indexing for inherited
rules; rebuild the catalogue from the newly imported artifacts too. Rebuilding
only a catalogue from old artifacts deliberately retains encoding 1.

Instance keys use a separate encoder and the existing `:dt-version` registry
field (currently 2). Stale instance entries are recomputed from their declaration
before use, and the bundle's instance TSV contains names/priorities, not keys.
Grind/ematch indices and proof-session caches are built in memory; no shared
DiscrTree key paths are present in their store or bundle inputs. ConstantInfo,
expression/name/level PSS keys and bundle digests have their own store/bundle
formats and do not use this search-key encoder.
