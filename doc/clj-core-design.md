# CljCore: a formal core of Clojure, and λK on top of it (M1 design)

**Status: design proposal for review. Nothing here is implemented.** This note fixes the M1
design of CljCore, an executable small-step semantics of a core of Clojure defined in Ansatz,
and of how Klara's λK is rebuilt on top of it. It builds on the formalization report (layers
L0–L6, the `Host` record, the Klara deltas) and on the M0 host matrix in `tools/clj-hosts/`.

Sources, as read on 2026-11-29:

- **Ansatz** `origin/main` @ `204607be` (this worktree). Paths without a repository prefix are
  relative to it.
- **Klara** `~/Development/klara-lk`, branch `lk` @ `58eec1a`, *plus* the uncommitted working
  tree that moves the pin to ansatz 0.2.686 (flat match arms; `deps.edn`, 33 files). Line numbers
  for klara-lk refer to that working tree. Paths: `formal/src/klara/lk/X.clj` is written
  `lk/X.clj`; `src/klara/runtime/X.clj` is written `runtime/X.clj`.
- **Clojure** source `~/Development/clojure` @ `2cea6925` (1.13 master), for JVM facts.
- The report `~/.cache/ansatz-clj-formal/clojure-formalization.md` ("the report") and the M0
  results `tools/clj-hosts/README.md`, `tools/clj-hosts/results/summary.md` ("M0").

Claims about code cite `file:line`. **(unverified)** marks what I did not check against code or
a running host. No JVM was run for this note.

---

## 0. Summary

**What CljCore is.** A deep embedding of a core of Clojure in Ansatz, in λK's style: de Bruijn
terms, a total `step : Config → Option Config` computed from a one-step outcome `ev`, a budgeted
`run`, and results *value / thrown / no claim / exhausted*. It is parameterized by a `Host`
record. "No claim" is where Clojure leaves behaviour unspecified, where hosts differ and the
profile does not decide, or where the model does not reach. Ansatz compiles it to Clojure, so it
is also a reference interpreter that joins the M0 harness as a "host".

**How λK relates.** λK = CljCore's shared core fragment, run under a Klara host profile `K`, plus
Klara's extensions (effects, staging, jobs, sources/`reference`, executables), observed through
Klara's coarser relation. Dependency is one-way: CljCore names no Klara concept, and everything
Klara-specific (canonical order, the `K` profile, the delta register, the bridge theorems) lives
in klara-lk.

**Two theorems carry Klara's guarantees to plain Clojure:**

- **Theorem A (embedding, in klara-lk).** On λK's core fragment, λK's `run` *is* CljCore's
  `run` under `K` (up to closure identity stamps and world sources).
- **Theorem B (host refinement, generic part in Ansatz).** One evaluator under two hosts runs in
  lock step, so `K` relates to every conforming host `H` through per-primitive obligations: on a
  program whose `K`-run passes the delta monitor, `K`'s result is within `H`'s claim modulo
  Klara's observation `ObsK`.

Composed with Klara's admission (`Admit`, `lk/obs.clj:495`) and the leave theorems
(`lk/leave.clj:964`, `:1163`), an installed executable then agrees, on unmodified Clojure in the
monitored fragment, with what every conforming host claims. Real hosts conform to their `Host`
instances by test (the harness), not by proof.

**Delta register.** λK's constructs against Clojure: of 26 `Tm` constructors 14 are shared core and
12 are Klara extensions; of 12 `Datum` constructors all 12 have a Clojure counterpart; of 41
primitives 39 are shared (with deltas on some arguments) and 2 are extensions. The deltas collapse
into 25 rows (§2.6): **4 host-profile choices, 4 coarser-observation, 9 real differences in
value, 7 restrictions (Klara errs or rejects where Clojure answers), 1 Klara accepts more.**

**Key design decisions** (each argued below; the open ones are in §8):

1. Values are terms (one inductive `CljCore.Tm`, collections as constructors over chains), so
   closures can live in data. First-order data is a predicate. λK's `Datum` and `CljM.V` embed
   into it.
2. Closures have identity by *activation stamps*, assigned when a body is instantiated, at no
   extra move. JVM Clojure creates a new fn object per evaluation of `fn*`
   (`Compiler.java:5607-5631`), and `(= f f)` / `(= (fn [] 1) (fn [] 1))` give `[true false]` on
   all five hosts (M0 `:eq/fn-identity`).
3. Every state change is an outcome that propagates to its handler as λK's publication does
   (`lk/core.clj:390`): `def`, `set!`, atom writes and allocation, output. Dynamic bindings are
   installed frames in the term, like λK's `handling`, so they compose with λK's multi-shot
   continuations.
4. `loop*`/`recur` desugar to `fix` exactly as λK's expander does; `letfn*` is a native mutual
   group; `fn*` is multi-arity and variadic.
5. The library is a per-host primitive table (CljM's first-order ops for the JVM-1.12 profile)
   plus a prelude written in Clojure, as in Clojure's own `core.clj`. The v1 prelude is eager
   under a `quiet` frame: a realization that throws or has an effect gives *no claim*.
6. λK keeps its own `Tm`. The bridge is a fragment predicate on λK terms, a translation into
   CljCore, and a simulation theorem. A parameterized `Tm` that λK would extend is deferred,
   because it means re-proving 25.6k lines and 1,565 theorems of klara-lk.

**First two build steps** (§7): S1, the L0 types, `Tm`, substitution and `Host`/`Config`; S2,
the evaluator for the pure special forms with the front end, checked against M0's
special-form probes.

---

## 1. Scope of CljCore v1

### 1.1 Input

- **v1: host-macroexpanded forms.** A top-level form is expanded by the JVM 1.12 host's
  `macroexpand-1` loop, which respects special forms and `quote`, as `translate.clj:885` does.
  The front end then resolves symbols, desugars and checks, and produces a closed `Tm`. Following
  `Compiler.eval`, a top-level `do` is split into separate top-level forms
  (`Compiler.java:7747-7748`, cited by the report).
- **Intercepted before host expansion.** Some macros expand into host-specific code or interop,
  so the front end handles them itself, as `translate.clj` already does for `let`/`fn`/`loop`/`case`:
  - `let`, `fn`, `loop` with destructuring: the 1.11+ map destructuring calls
    `PersistentArrayMap/createAsIfByAssoc` **(recalled, unverified)**. Reuse CljM's
    `destructure-bindings` (`translate.clj:395`).
  - `case`: `case*` is a hash dispatch. Desugar it to tests with a hashed-key equality primitive,
    as `CljM.caseIn` does (`colls.clj:534`).
  - `binding`: the JVM version expands to `push-thread-bindings` + `try`/`finally`; cljs uses
    `set!` and restore.
  - `doseq` and `for`: their chunked-seq expansions call `.nth` on chunks **(recalled)**.
  - `defn`/`def` metadata: dropped, except `:dynamic`.

  Any interop left after expansion is rejected by the model (no claim). It is never guessed.
- **M3: macroexpansion as evaluation.** clojure.core's macros run in the model over forms as
  data, with syntax-quote specified (report §8). Out of scope here.
- **The reader (L1)** is not modelled. Corpus forms are read by the host reader.

### 1.2 Special forms in scope

| Form | v1 meaning (summary) |
|---|---|
| `quote` | a datum literal: atoms, lists, vectors, maps, sets, symbols |
| `if` | Clojure truthiness: `nil` and `false` are false (λK `truthy`, `lk/term.clj:168-171`). The JVM tests by identity against `Boolean.FALSE`, which differs only for interop booleans |
| `do` | desugared to `let_` with an unused binder (λK's expander also treats `do` as surface, `runtime/expand.clj` ns doc; that it uses `let` is **unverified**) |
| `let*` | nested single-binding `let_`, left to right |
| `fn*` | multi-arity, at most one variadic arity, optional self name; a variadic rest arrives as a seq, or `nil` when empty (M0 `:eval/fn-variadic-rest-seq`, `:eval/fn-variadic-empty-rest`) |
| `loop*` / `recur` | desugared to `fix`: a `recur` becomes a direct call of the enclosing loop's or arity's own function, passing a variadic rest as one argument (M0 `:eval/fn-recur-variadic`). Tail position and arity are checked statically, otherwise *rejected* |
| `letfn*` | a mutually recursive group (`letfn_`) |
| `throw` | throws a value. With `Host.throwAny` false (JVM), a non-exception value throws a type error instead (M0 `:ex/throw-non-throwable`) |
| `try` / `catch` / `finally` | catch clauses in order, by selector (§3.6). `finally` runs after the body or the handler and keeps their outcome; a throw in `finally` replaces it |
| `def` | interned at analysis (as the compiler does), root published with a fresh stamp when run. Its value is `#'g` (JVM, bb, nbb) or the value (cljs) per `Host.defValue` (M0 `:eval/def-returns-var`) |
| `var` | `#'g`, a var value; calling it calls the var's current value (M0 `:eval/var-call`) |
| `set!` | on dynamic vars only: sets the innermost thread binding. Outside a binding: throws (JVM) or sets the root (cljs), per `Host.setRoot` (M0 `:dyn/set-bang-root`) |
| `binding` (intercepted macro) | installs a thread-binding frame. On a non-dynamic var it throws (JVM) or binds (cljs) per Host (M0 `:dyn/binding-non-dynamic`) |
| `case*` (via `case`) | hashed-key equality on constant tests; no match throws `IllegalArgument` |

Not in scope: `new`, `.`, `deftype*`, `reify*`, `import*`, `monitor-enter`/`-exit`, `js*`, `ns`,
`in-ns` (one namespace `user` plus `clojure.core`).

### 1.3 Data universe

| In v1 | Notes |
|---|---|
| `nil`, booleans | |
| longs | JVM tower: 64-bit, `+ - * inc dec` throw on overflow. JS tower: exact only below 2^53 |
| BigInts | an atom distinct from longs for printing and class. `(= 1 1N)` is true (JVM category rule). Arithmetic on them is no claim in v1 |
| doubles | IEEE binary64 (Lean `Float`, as CljM). Mixed long/double arithmetic and division by zero are no claim, because the JVM result depends on the compiler path (M0 `:div0/*`) |
| chars | JVM. On cljs `Host.charIsStr` (`\a` is `"a"`) |
| strings | UTF-16 code units: `count`/`subs` agree on all five hosts (M0 `:str/count-non-bmp`) |
| keywords, symbols | namespace and name kept apart (`name`/`namespace`, M0 `:name/basic`) |
| lists, vectors, realized seqs, maps, sets, map entries | maps: array map (insertion order) or hash map per `Host.arrayMap`; sets are always hashed; a seq carries an "ordered" flag, as CljM's `vlseq` does (`clj_model.clj:49`) |
| closures | with identity (§3.3) |
| vars `#'g` | by qualified name |
| atoms, volatiles | heap cells with identity (L5, single-threaded) |
| exception objects | `ex-info` (message, data, cause) and built-in error kinds |

Excluded from v1: ratios and BigDecimals (no claim; JVM only), sorted collections (M2), records
and types, regexes, transients, unrealized lazy seqs (§1.4), metadata beyond var `:dynamic`, Java
and JS objects, arrays.

### 1.4 Library: primitives and prelude

- **Primitives.** A closed table, `PrimOp`, of the operations that are Java/JS code in the hosts:
  numbers, `=`, `compare`, type tests, `count nth get assoc dissoc conj contains? seq first rest
  next cons`, the collection constructors, `str`/`subs`/`name`/`namespace`/`keyword`/`symbol`,
  `hash` (later), atom/volatile/var operations, `ex-info`/`ex-data`/`ex-message`/`ex-cause`.
  Each has a fixed arity, as in λK (`lk/term.clj:40-46`). Its meaning is per host:
  `Host.prims : PrimOp → Tm → PrimRes`, with `PrimRes = ok v | fail kind msg | noClaim`.
  - For the JVM-1.12 profile the table is CljM's first-order ops, transported through `ιM`
    (§3.4, §5). A few are *control primitives* that step to a term (`apply`, `swap!`,
    `alter-var-root`), handled in `ev` like λK's `reference`.
- **Prelude.** The rest of clojure.core in scope is Clojure source loaded by the front end, as
  λK's prelude is λK source (`prelude.lk`) and as Clojure's `core.clj` defines `+` over a binary
  `Numbers.add`. This covers variadic arithmetic and comparison, `map`, `filter`, `reduce`,
  `into`, `update`, `merge`, `partial`, `comp`, and so on. The front end turns a call of a core
  function with JVM `:inline` metadata, at an inlined arity, into the primitive, as the JVM
  compiler does. Redefining a core var is no claim (SCI does not inline).
- **Laziness in v1: eager under `quiet`.** Lazy library functions realize eagerly inside a
  runtime frame `quiet`. A throw, a state change or output inside the frame becomes **no
  claim**. So a pure, terminating realization gives the lazy result, and anything whose meaning
  depends on *when* realization happens gets no claim:
  - which `try` catches the error (M0 `:lazyex/*`);
  - chunked effect counts (M0 `:chunk/*`);
  - infinite seqs, which run out of budget.

  Real laziness (thunks, chunk size from `Host`) is M2.

### 1.5 State (single-threaded)

- **Vars.** A world maps qualified names to cells `{root?, stamp, dynamic}`:
  - `def` publishes a root with a fresh stamp (λK `publish`, `lk/world.clj:61-66`);
  - the front end interns every name a top-level form `def`s before the form runs (JVM
    semantics), so forward references *inside* a form resolve;
  - a symbol that resolves to no local, var or primitive is *rejected*;
  - deref of an unbound var is no claim: the JVM returns a `Var$Unbound` object and cljs `nil`
    (M0 `:dyn/unbound-var`).

  Stamps are not observable to Clojure programs. They are in CljCore because Klara's premises
  attach to them (§4).
- **Dynamic binding**: installed frames in the term (§3.5). `with-redefs` goes through
  `alter-var-root` (a publication).
- **Atoms and volatiles**: a heap of cells with fresh ids.
  - `compare-and-set!` compares by identity: no claim when the values are `=` but not provably the
    same object (M0 `:ident/atom-cas-equal-value` differs between JVM and cljs).
  - Validators and watches are M1-late (M0 `:state/atom-validator`, `:state/atom-watch` are common).
- **Output** (`println`, `pr`): an append-only trace, observed like M0's `:out`. This is an
  M1 stretch goal. Until then printing is no claim.
- **Budget**: as λK. One move per reduction (beta, a let of a value, an `if` on a value, a
  primitive, resolving a global, catching, a publication, a binding install or exit, a write);
  observing the final value costs one move; variables, literals and pushing frames are free. A
  run out of budget is `exhausted`, which the harness treats as no claim.

### 1.6 Excluded, and why

| Excluded | Why | When |
|---|---|---|
| Interop beyond the primitive table | the hosts' object models (no maintained JVM model covers `invokedynamic`; see the JVM survey), and the source of most H rows | L6, as oracle calls with facts (klara-b2 `host.spec` shape) |
| Concurrency: refs, agents, futures, promises | interleavings need the relational semantics (report §7.3); not in cljs at all (M0 `:state/ref`, `:state/future`) | M5. Klara's jobs remain Klara's (§4) |
| Protocols, multimethods, records, `deftype`/`reify` | **Decision: excluded from v1.** They are dispatch over type tags, which a core with an open class set cannot state without L6; records differ even between JVM evaluators (M0 `:rec/dissoc-field`: bb keeps the record type); SCI re-implements them as a library over vars and maps, which is how they will enter (M4); and neither CljM nor λK has them, so nothing in M1 depends on them | M4 |
| Real laziness | thunks in a heap plus chunking; v1's `quiet` keeps v1 sound without them | M2 |
| `eval`, in-model macros, `ns`, loading | M3 | M3 |
| Ratios, BigDecimals, sorted collections, metadata, regexes, transients | library breadth, not evaluator structure | M2–M4 |

---

## 2. Alignment: λK, Clojure, CljM

Legend for the status column:

- **S**: shared core. The construct exists in Clojure with the same meaning on λK's domain.
- **E**: Klara extension.
- **Δn**: a delta row of §2.6.

Delta kinds:

- **P**: host-profile choice. Clojure leaves it unspecified or the hosts differ, and `K` picks
  one.
- **O**: coarser observation. Equal under Clojure's `=`, different only through
  `conj`/`peek`, type predicates or printing.
- **R**: real difference in value.
- **r**: restriction. Klara errs or rejects where Clojure answers.
- **A**: Klara accepts more. Clojure rejects the program.

The CljM column names the `CljM.V` constructor or op (`clj_model.clj`, `clj_model/colls.clj`), or
"—".

### 2.1 Terms (`Tm`, `lk/term.clj:78-104`)

| λK | Clojure | CljM | CljCore | Status |
|---|---|---|---|---|
| `var i` | local symbol | translated to a Lean bound variable | `var i` | S |
| `lit d` | literal, `quote` of data | `V` literal | `lit`/`coll` | S (λK quotes no symbols or lists: Δ24) |
| `lam a b` | `(fn* [x…] b)`, one fixed arity | inlined fn literal, second sort | `fnv` with one `ar` | S. Arity mismatch is `:arity` vs `ArityException`; cljs pads or ignores (M0 `:arity/too-few`): Δ1 |
| `fix a b` | `(fn* f [x…] b)`; λK's `loop` expansion | `CljM.fix<k>` (`clj_model.clj:365`) | `fnv` with self | S |
| `app f as` | invocation, function position first, then arguments left to right (M0 `:order/fn-position-first`, common) | `Option.bind` chains | `app` | S. Data is not callable except `#'g`: Δ19 |
| `tnil`, `tcons` | argument lists | — | `tnil`, `tcons` | S (internal) |
| `let_ e b` | `let*`, one binding | ANF `let` | `let_` | S |
| `if_ c t e` | `if` | `CljM.truthy` | `if_` | S |
| `glob g` | a var resolved at compile time and dereferenced at the call (no direct linking) | callee model or axiom | `glob` | S. Unbound: `{:error :unbound}` vs a `Var$Unbound` object (Δ1); an unresolvable name is rejected by Clojure: Δ25 |
| `prim op as` | a clojure.core call with an inlined arity | op call | `prim` | S (per-op rows in §2.3) |
| `raise e` | `throw` | → `none` | `throw_` | S with `Host.throwAny` (Δ3); errors are data (Δ1) |
| `try_ b h` | `(try b (catch Throwable e h))`, `:default` on cljs | refused (`:try-catch`) | `try_` with one `catch_ all` | S. Catches every error: Δ2. No `finally`, one clause: Δ24 |
| `perform`, `handle`, `handling` | — | — | — (λK only) | E |
| `def_ g e` | `def` | refused (`:side-effect`) | `def_` | S. Its value is `nil`: Δ14. The loader's source (decision D) is E |
| `code`, `esc`, `run_`, `gvar`, `nlam`, `nfix`, `nlet`, `ntry`, `nhandle` | — | — | — | E (staging) |

Clojure forms that λK lacks (all in Δ23/Δ24): multi-arity and variadic `fn*`, mutual `letfn*`,
`finally` and several catch clauses, `quote` of symbols and lists, `set!`, `binding`, dynamic
vars, `@#'g`, `ex-info`.

### 2.2 Values (`Datum`, `lk/data.clj:41-53`, plus closures and code)

| λK | Clojure | CljM | Status |
|---|---|---|---|
| `nil`, `bool` | `nil`, booleans | `vnil`, `vbool` | S |
| `int` (checked 64-bit, `:overflow`) | `long`; JVM `+ - * inc dec` throw (`Numbers.java` `addExact`, report §3.3) | `vlong` (any `Int`; out of range = BigInt) | S. Error representation: Δ1. `(quot Long/MIN_VALUE -1)`: Δ22 |
| `str` (code points) | `String`, UTF-16 units on every host | `vstr` (Lean `String`, claims only on BMP) | Δ11 |
| `kw` (code points of the whole name) | keyword with namespace and name | `vkw` (`"ns/name"`) | S unqualified; Δ12 qualified |
| `vnil`, `vcons` | vectors | `vvec` | S |
| `mnil`, `mcons` (canonical order) | array map (insertion order, up to the threshold) / hash map | `vmap` (insertion order; 9+ entries tracked as unordered) | S content; order: Δ4 (hash) and Δ9 (array) |
| `snil`, `scons` (canonical order) | hash sets (hash order always) | `vset` | S content; order Δ4 |
| `gref g` (`#'g`) | var | — (refused `:dynamic-var`) | S. Printing: Δ15. `@#'g`: Δ24. Comparison: Δ13 |
| closures (not data, `spec/lk.md:49-71`) | fn objects with identity, allowed in collections | second sort, refused when escaping | Δ18 |
| code values | — | — | E |
| — | lists and seqs | `vlist`, `vlseq` | λK returns vectors where Clojure returns seqs: Δ5–Δ8 |
| — | doubles, chars, symbols, BigInt, Ratio | `vdouble`, `vchar`, `vsym` (Ratio absent) | rejected by λK's expander (`src/README.md:116`): Δ24 |

### 2.3 Primitives (`PrimOp`, `lk/term.clj:22-37`; meaning `lk/prim.clj:225-252`)

| λK op | Clojure | CljM | Status |
|---|---|---|---|
| `add sub mul` | `+ - *` at two arguments | `CljM.add`/`sub`/`mul` | S on ints. Overflow is Δ1. `(+ nil)` is `nil` on all hosts (M0 `:bad/unary-plus-nil`), but λK's `(+ x)` expands to `(+ 0 x)` (`src/README.md:112`): Δ23 |
| `quot rem` | `quot rem` | — | S. Division by zero is Δ1. `quot` of `MIN`/`-1`: Δ22 |
| `lt le gt ge` | `< <= > >=` at two arguments | `CljM.lt`/`le`/`gt`/`ge` | S on ints. Variadic forms: Δ23 |
| `eq` | `=` | `CljM.eq` | S on data; closures Δ18; arities other than 2: Δ23 |
| `compare` | `compare` | `CljM.cmpLt` (sort only) | S for the sign on same-kind scalars; otherwise Δ13 |
| `isNil isBool isInt isStr isKw isVec isMap isSet isFn isVar` | `nil? boolean? int? string? keyword? vector? map? set? fn? var?` | `CljM.nilQ`, `stringQ`, … | S. `vector?` on λK's vector results: Δ5–Δ8 |
| `count` | `count` | `CljM.count` | S (strings: Δ11) |
| `nth` | `nth` | `CljM.nth` | S on vectors. `(nth nil i)` is `nil` on all hosts (M0 `:err/nth-nil`; `RT.java:894-896`) but `:index` in λK (`lk/prim.clj:96-101`): Δ20. Strings and lists: Δ21 |
| `get` | `get` | `CljM.get` | S on nil, maps, vectors, sets. Strings and non-collections: Δ21 |
| `assoc dissoc` | `assoc dissoc` | `CljM.assoc`/`dissoc` | S (where the new key sits: Δ4/Δ9) |
| `conj` | `conj` | `CljM.conj1` (`colls.clj:243`: `(conj nil x)` is a list) | S on vectors, sets and maps with a `[k v]`. `(conj nil x)` is `[x]` (`lk/prim.clj:141-147`): Δ6. `(conj m m2)`: Δ21 |
| `contains` | `contains?` | `CljM.containsQ` | S. Strings: Δ21 |
| `keys vals` | `keys vals` (`RT.java:616-621`, `APersistentMap.java:150-156`) | `CljM.keys` (`colls.clj:197-200`: `nil` for empty) | non-empty: Δ7. `{}` and `nil` give `[]` (`lk/data.clj:194-197`) where Clojure gives `nil`: Δ10 |
| `first` | `first` | `CljM.first` | S on vectors and nil. Maps, sets, strings: Δ21 |
| `rest` | `rest` | `CljM.rest` | returns a vector, `(rest nil)` = `[]` (`lk/prim.clj:173-174`): Δ5 |
| `isEmpty` | `empty?` | `CljM.emptyQ` | S |
| `str` (2-ary; n-ary in the surface) | `str` | `CljM.str` | S on scalars. Collections print map order (Δ4/Δ9), vectors for seqs (Δ5–Δ8), `#'g` without namespace (Δ15) |
| `subs` | `subs` | `CljM.subs3` | S on BMP strings. Bounds: Δ1 (cljs clamps: H). Non-BMP: Δ11 |
| `keyword` | `keyword` | `CljM.keyword` | S on strings and keywords. `(keyword nil)` is `nil` in Clojure **(recalled)**, `:type` in λK: Δ21 |
| `name` | `name` | `CljM.name` | S unqualified. Qualified: Δ12 (M0 `:name/basic` gives `(name :a/b)` = `"b"`) |
| `vec` | `vec` | `CljM.vec` | S on vectors and nil. Order of map entries and set elements: Δ4/Δ9 |
| `not_` | `not` | `CljM.not` | S |
| `reference`, `codeOf` | — | — | E |

### 2.4 Surface and prelude (λK's expander and `prelude.lk`; matter for unmodified Clojure)

| λK | Clojure | Status |
|---|---|---|
| n-ary `+ - * str` folds, `(+)` = 0 (`src/README.md:112`) | variadic, defined in `core.clj` | S, except `(+ nil)` (Δ23) |
| `map filter remove keep mapcat concat range take drop …` build vectors eagerly (`prelude.lk:48-80`) | lazy seqs | Δ8 (O); eagerness Δ16 |
| `reduce` needs an init; `max`/`min`/`merge`/`update` have fixed arity (`src/README.md:118`; `prelude.lk:37`, `:120`, `:122`) | multi-arity | Δ23 |
| `(merge nil nil)` is `{}` (`prelude.lk:122`) | `nil` | Δ17 |
| `case` without a default raises `{:error :case}` (`src/README.md:114`) | `IllegalArgumentException` | Δ1 |
| `defn` calls the global, not its own name (`src/README.md:107`) | `defn` expands to `(def f (fn …))` with an *unnamed* fn ("todo - restore propagation of fn name", `clojure/core.clj:332-336`), so self-calls go through the var | S: both are late-bound (without direct linking) |
| destructuring, `loop`/`recur`, `when`, `cond`, `->`, … | the same macros | S |
| `(:k m)` and `(get m k d)` as surface | keyword invocation | S for a literal keyword head; other callable data Δ19 |
| single-function `letfn` (`lk/term.clj:14`) | mutual `letfn*` | Δ24 |

### 2.5 Outcomes, configurations, worlds

| λK | Clojure / CljCore | Status |
|---|---|---|
| `Result.val` (`lk/core.clj:375`) | a returned value | S |
| `Result.err d` | a thrown exception; λK's data `{:error :k}` against exception objects | S via `abs_K` (Δ1) |
| `Result.eff op v k` | — | E |
| `Result.exhausted` | a model artifact (no host outcome): no claim | S |
| — | no claim (CljCore) | CljCore only. λK always claims; Theorem B relates λK claims to Clojure claims |
| — | *rejected* (static error) | CljCore front end only. λK's static errors are host exceptions at expansion (`src/README.md:116`) |
| `Config.mk w s n t` (`lk/core.clj:29-30`) | world, last stamp, counter, term | CljCore adds the heap, an allocation counter and the output trace (§3.5) |
| `World.bind g gen v src rest` (`lk/world.clj:37-39`) | var cell: root, stamp, dynamic flag | S for root and stamp; `src` is E (decision D) |
| `Out.call` (`lk/core.clj:54`) | a call of a var on argument values | S: the dispatch point is the Clojure var call; installed executables are E |

### 2.6 The delta register

Each row gives the witness, the kind, and a recommendation (`change` in Klara, `record`, or
`keep` for P/O rows, which Theorem B covers).

| # | Delta | Witness (λK vs Clojure) | Kind | Recommendation |
|---|---|---|---|---|
| Δ1 | Built-in errors are data `{:error :k}` (`lk/data.clj:307-308`); the classes are `ArithmeticException`, `ClassCastException`, `ArityException`, `IndexOutOfBounds`, … | `(try (+ Long/MAX_VALUE 1) (catch e e))` | P | keep; `abs_K : ErrKind → Datum` |
| Δ2 | `try` catches every error | `(try (assert false) (catch Exception _ 0))`: the JVM does not catch (M0 `:ex/assert-caught-by-exception`) | P | keep (it is `catch Throwable`) |
| Δ3 | `raise` of any datum throws that datum | `(throw 1)`: JVM `ClassCastException`, cljs throws `1` (M0 `:ex/throw-non-throwable`) | P | keep (`Host.throwAny`, as cljs) |
| Δ4 | Order of hash maps and all sets is canonical | `(vec #{:b :a})` | P (refines unspecified order) | keep |
| Δ5 | `rest` of vectors and nil gives vectors | `(conj (rest [1 2]) 0)`: `[2 0]` vs `(0 2)` | O | keep |
| Δ6 | `(conj nil x)` is `[x]` | `(conj (conj nil 1) 2)`: `[1 2]` vs `(2 1)` | O | keep |
| Δ7 | `keys`/`vals` of non-empty maps are vectors | `(list? (keys {:a 1}))` | O | keep |
| Δ8 | seq-returning prelude functions build vectors | `(conj (map inc [1]) 0)` | O | keep |
| Δ9 | Small maps iterate canonically, not in insertion order (≤ 8 entries; 1.13: keyword keys ≤ 64) | `(keys {:b 1 :a 2})`: `[:a :b]` vs `(:b :a)` | R | **open (Q2)**; the price of congruence of `=` |
| Δ10 | `keys`/`vals` of `{}` or `nil` give `[]` | `(if (keys {}) 1 2)`: `1` vs `2` (M0 `:seqty/keys-vals-empty`) | R (truthiness) | **change** (cheap: `nil`) |
| Δ11 | Strings are counted, indexed and compared in code points | `(count "😀")`: `1` vs `2` on all five hosts | R | **open (Q3)** |
| Δ12 | Qualified keywords: `name` returns `"a/b"`; ordered by the full name | `(name :a/b)`: `"a/b"` vs `"b"`; `(compare :b :a/c)` | R | **change** (split at the reader) |
| Δ13 | `compare` is total and lexicographic, magnitude ±1 | `(compare [2] [1 1])`: `1` vs `-1` (`APersistentVector.java:494-506`: shorter first); `(compare 1 "a")` answers vs throws everywhere (M0 `:sorted/compare-incomparable`); `(compare "a" "abc")`: `-1` vs `-2` on the JVM hosts, `-1` on cljs/nbb (M0 `:sorted/compare-magnitude`) | R | record; change vectors to length-first (cheap) |
| Δ14 | `(def g e)` evaluates to `nil` (`lk/core.clj:390`) | JVM/bb/nbb `#'user/g`, cljs the value | R | **change** to `#'g` |
| Δ15 | `#'g` prints without a namespace | `(str #'g)`: `"#'g"` vs `"#'user/g"` | R | record (λK has no namespaces) |
| Δ16 | The library is eager: an error or effect in a stage happens at the call | `(try (map f xs) (catch …))` with `f` throwing: caught vs escapes when printed (M0 `:lazyex/*`) | R | keep; outside the monitored fragment |
| Δ17 | Prelude edge values | `(merge nil nil)`: `{}` vs `nil` | R | change where cheap; the list needs an audit **(open)** |
| Δ18 | Closures are not data: `=`/`compare`/hash give `:type`, and collections cannot hold them (`spec/lk.md:49-63`) | `(= f f)`: `:type` vs `true`; `[(fn [])]` | r | record (lifting is λK's "how it lifts", `spec/lk.md:64-71`) |
| Δ19 | Only closures and `#'g` are callable | `((identity :k) {:k 1})`, `({:a 1} :a)` | r | change in the expander/`beta` (moderate) |
| Δ20 | `(nth nil i)` is `:index` | `nil` on all hosts (M0 `:err/nth-nil`) | r | **change** |
| Δ21 | `first`/`rest`/`nth`/`get`/`contains?` on strings, maps or sets; `get` on non-collections; `conj` of a map onto a map; `(keyword nil)` | `(first {:a 1})`, `(get 1 :a)` | r | change piecemeal |
| Δ22 | `(quot Long/MIN_VALUE -1)` is `:overflow` | JVM `Long/MIN_VALUE` (`Numbers.java:1987-1989`, `:553-555`: Java `/` wraps; **source-inferred, not run**) | r | record |
| Δ23 | One arity per fn, no variadics; fixed-arity prelude (`=`/`<` two arguments, `reduce` with an init, `max` two, `update` three, `merge` two); `(+ nil)`; no `apply` | `(fn ([x] 1) ([x y] 2))`; `(< 1 2 3)` | r | **open (Q8)** |
| Δ24 | Forms λK rejects: multi-clause or `finally` `try`, mutual `letfn`, `quote` of symbols and lists, dynamic vars/`binding`/`set!`, `@#'g`, `ex-info`/`ex-data`, doubles, chars, BigInt, Ratio | `(try x (finally y))` | r | record; `ex-info` as data is Q7 |
| Δ25 | Unresolvable global names run (error at run time) | `(defn a [] (b))` with no `b`: Clojure rejects at compile time | A | keep (Clojure-rejected programs are outside the theorem) |

**Counts:** P 4 (Δ1–Δ4), O 4 (Δ5–Δ8), R 9 (Δ9–Δ17), r 7 (Δ18–Δ24), A 1 (Δ25). That is 25 rows.

**How the kinds enter the theorem.**

- **P** rows are fields of the `K` host record. The relation `ObsK` absorbs them: errors through
  `abs_K`, order through `Host.hashOrder`.
- **O** rows are absorbed by `ObsK`'s `=`-level comparison of data. They are visible only through
  non-congruent operations (`conj`/`peek`/`pop` on sequentials, `list?`/`vector?`/`seq?`, printing,
  `compare`, invoking a vector), which the monitor excludes.
- **R** and **r** rows are guards of the monitor: a `K`-run that reaches one leaves the theorem's
  hypothesis.
- **A** is vacuous: Clojure claims *rejected*, and the theorem is about accepted programs.

The register lives in klara-lk as data, one row per delta with a decidable guard on primitive
arguments. The harness checks that it is complete (§6.4).

---

## 3. Shared types

The definitions below are sketches in the Ansatz DSL (`a/inductive`, `a/structure`, `a/defn`),
written as Klara writes them (`lk/term.clj`). Names live under `CljCore.`, the Clojure namespaces
under `ansatz.clj-core.*`. Like CljM (`clj_model.clj:14-16`), the forms are generated as code and
installed lazily by `install!`, outside the library jar's AOT path.

### 3.1 Where `Tm` is shared: three options

| Option | Shape | Reuse of λK's proofs | Cost and risk |
|---|---|---|---|
| (a) **Separate inductives + bridge** | `CljCore.Tm` stands alone. In klara-lk: `coreK : Tm → Bool` (λK's fragment), `ρ : Tm → CljCore.Tm` on it, and Theorem A (simulation) | λK's 1,565 theorems stay as they are. CljCore proves its own basic metatheory in the same shapes (substitution, `WS`, lifting); the bridge carries λK's results over | One simulation proof (per constructor, about `lk/lift.clj`'s size). Basic lemmas are duplicated in shape |
| (b) **Parameterized `Tm E`** | CljCore's `Tm` takes an extension type `E` with a constructor `ext e kids` and a binder table; λK instantiates `E` with effects and staging; `Out` gains a generic suspension | generic lemmas proved once | Every λK definition and proof is restated: 25.6k lines, 1,565 `a/theorem`s (`formal/src/klara/lk/*.clj`). The generic `ev` takes extension hooks, which makes every match heavier to elaborate. High risk to klara-lk's green suites |
| (c) **One inductive, CljCore as a fragment** | λK's `Tm` grows CljCore's extra constructors | maximal | Violates the layering: CljCore would contain Klara constructors |

**Recommendation: (a) for M1 and M2.** Revisit (b) at M4 if the bridge or the duplicated basic
lemmas become the maintenance bottleneck. The criterion: more than about 20 duplicated lemma
families, or Theorem A breaking on most λK changes.

Ansatz now supports mutual inductives and nested structural recursion (#469, in 0.2.677, so in
klara's 0.2.686 pin) and nested inductives (#57). The sketch still uses chains, as λK
(`lk/term.clj:8-9`) and CljM (`clj_model.clj:33-35`) do, so that proof shapes and runtime
representation carry over. I have not tested nested or mutual inductives at λK's scale.

### 3.2 L0: atoms, kinds, names

```clojure
;; A name: the code units of a qualified symbol "ns/name" (vars, keywords' printed forms)
;; Name := (List Nat)

(a/inductive CljCore.Atom []
  (nil)
  (bool [b Bool])
  (long [i Int])                                   ; JVM: [-2^63, 2^63); JS tower: a safe integer
  (big  [i Int])                                   ; 1N and promoted results (JVM only)
  (dbl  [f Float])                                 ; IEEE binary64
  (char [c Nat])                                   ; a UTF-16 unit (Host.charIsStr: cljs reads \a as "a")
  (str  [u (List Nat)])                            ; UTF-16 code units, as all five hosts count them
  (kw   [ns (Option (List Nat))] [name (List Nat)])
  (sym  [ns (Option (List Nat))] [name (List Nat)]))

;; Iteration order of a collection: insertion (lists, vectors, seqs, array maps) or the host's
;; hash order, which Host.hashOrder gives or leaves unknown (no claim)
(a/inductive CljCore.Ord [] (ins) (hashed))
(a/inductive CljCore.Kind [] (list) (vec) (seq [o Ord]) (map [o Ord]) (set))

(a/inductive CljCore.ErrKind []
  (info) (arith) (type) (arity) (index) (illegalArg) (illegalState) (assertion) (unsupported))

;; catch selectors (§3.6): Throwable/:default, Exception (not Error kinds), ExceptionInfo,
;; one built-in kind (host-dependent: claims only where Host.catches is decided)
(a/inductive CljCore.Sel [] (all) (exception) (exInfo) (kind [k ErrKind]))
```

### 3.3 Terms (values are terms)

```clojure
(a/inductive CljCore.Tm []
  ;; values
  (lit   [a Atom])                       ; scalar datum
  (coll  [k Kind] [items Tm])            ; collection over a tnil/tcons chain (maps: of `ent`)
  (ent   [k Tm] [v Tm])                  ; map entry: a 2-vector (vector?, nth, key, val)
  (fnv   [id Nat] [self Bool] [ars Tm])  ; fn*: a chain of `ar`; id = identity stamp, 0 = unstamped
  (ar    [n Nat] [rest Bool] [b Tm])     ; one arity: b binds self? + n + rest?
  (grp   [id Nat] [fs Tm] [i Nat])       ; member i of a letfn* group fs (a value)
  (vref  [g (List Nat)])                 ; #'g
  (cell  [id Nat])                       ; an atom or volatile (heap reference)
  (exn   [k ErrKind] [msg Tm] [data Tm] [cause Tm])  ; a thrown object (ex-info: k = info)
  (tnil) (tcons [h Tm] [t Tm])           ; tuples and chains
  ;; control
  (var   [i Nat])
  (app   [f Tm] [as Tm])
  (let_  [e Tm] [b Tm])                  ; b binds 1
  (if_   [c Tm] [t Tm] [e Tm])
  (letfn_ [fs Tm] [b Tm])                ; k members, each arity chain binds the k members; b binds k
  (glob  [g (List Nat)])                 ; a var, dereferenced when evaluated (late binding)
  (prim  [op PrimOp] [as Tm])
  (throw_ [e Tm])
  (try_  [b Tm] [cs Tm] [fin Tm] [hasFin Bool])  ; cs: chain of catch_
  (catch_ [sel Sel] [h Tm])              ; h binds 1
  (def_  [g (List Nat)] [init Bool] [e Tm])
  (setv  [g (List Nat)] [e Tm])          ; (set! g e)
  (binding_ [ps Tm] [b Tm])              ; (binding [g e ..] b): ps a chain of `ent (vref g) e`
  ;; runtime forms
  (bound [fr Tm] [b Tm])                 ; installed thread-binding frame: chain of `ent (vref g) v`
  (quiet [b Tm]))                        ; eager realization of a lazy library result (§1.4)
```

**Binding structure** (de Bruijn; the last parameter is index 0, as in λK `lk/term.clj:66-77`):

| Constructor | Binds |
|---|---|
| `ar n rest b` inside `fnv _ self ars` | `b` binds `n + (rest ? 1 : 0)` parameters, and above them the function itself when `self` |
| `letfn_ fs b` | k members in every arity body of `fs` and in `b` |
| `let_ e b` | 1 in `b` |
| `catch_ sel h` | 1 in `h` |

**Values.** `isVal t` holds for:

- `lit`, `fnv`, `grp`, `vref`, `cell`;
- `coll`, `ent`, `exn` and `tcons` chains whose parts are values.

As in λK, valuehood of collections is recursive (`lk/term.clj:109-112`).

**Data.** `isData t` holds for values built from `lit`, `coll`, `ent` and `vref` only. CljM's
`V` and λK's `Datum` embed into data (§3.4).

**Closure identity by activation stamps.** In λK a `lam` is a value and a step never allocates.
CljCore keeps that, and adds identity without extra moves:

- A `fnv 0 …` or `grp 0 …` node is stamped with a fresh id when the body containing it is
  *instantiated*: in the beta move (`inst` takes and returns the allocation counter), and by the
  loader for a top-level form. Nodes inside nested fn bodies are stamped later, when those bodies
  are instantiated.
- Within one activation a `fn*` node is evaluated at most once, because loops are `fix`
  applications, so each beta re-instantiates.

So "one object per evaluation of `fn*`" holds. This matches `ObjExpr.emit`
(`Compiler.java:5607-5631`, which runs `new` on every evaluation) and M0 `:eq/fn-identity` and
`:ident/fn` (common on all five hosts).

- `=` and `identical?` on closures compare ids.
- `hash` on closures is no claim.
- Theorem A compares terms up to erasure of ids (`erase : Tm → Tm` sets them to 0).

Whether cljs ever reuses a function object for a closure-free `fn*` is a probe to add (§6.3).
The fallback is no claim for distinct ids.

### 3.4 Embeddings of the existing universes

```clojure
(a/defn ofCljM [v :- CljM.V] CljCore.Tm ...)   ; total on well-formed V (Ansatz, ansatz.clj-core.cljm)
(a/defn toCljM [t :- CljCore.Tm] (Option CljM.V) ...)  ; partial: data, BMP strings, no BigInt/long split
```

- **`ιM = ofCljM`** maps the CljM constructors as follows:
  - `vlong i` to `long i`, or to `big i` outside the long range (CljM folds both, `clj_model.clj:40`);
  - `vlseq o items` to `coll (seq (if o ins hashed))`;
  - `vmap` to `coll (map ins)` at ≤ 8 entries and `coll (map hashed)` above;
  - `vset` to `coll set`;
  - `vstr`/`vkw`/`vsym` by encoding to UTF-16 and splitting the namespace.

  `toCljM (ofCljM v) = some v` on well-formed `v`.
- **`ιK = ofDatum`** lives in klara-lk:
  - `int` to `long`;
  - code points to UTF-16;
  - `kw` split at the first `/`;
  - `mcons` chains to `coll (map hashed)`, already in canonical order;
  - `scons` to `coll set`;
  - `gref g` to `vref` qualified in the `K` namespace.

  It is injective, with a partial inverse.

`Datum` and `CljM.V` are therefore unified as two embedded sub-universes of one value space, not
replaced. Retargeting CljM onto CljCore data, or λK's `Datum` onto it, is a later option (§4.4,
§5).

### 3.5 Configurations, worlds, outcomes, run

```clojure
(a/structure CljCore.VarCell [] (root (Option CljCore.Tm)) (stamp Nat) (dynamic Bool))
(a/inductive CljCore.World [] (empty) (bind [g (List Nat)] [c VarCell] [rest World]))
(a/inductive CljCore.Heap  [] (empty) (cell [id Nat] [vol Bool] [v Tm] [rest Heap]))

;; world, last stamp issued (λK's s), heap, allocation counter (stamps of closures and cells),
;; output trace (newest first), term
(a/inductive CljCore.Config []
  (mk [w World] [s Nat] [h Heap] [a Nat] [out (List Tm)] [t Tm]))

;; one-step outcome of a term (cf. λK Out, lk/core.clj:46-54)
(a/inductive CljCore.Out []
  (val)
  (next  [a Nat] [e Tm])                          ; a step; a = allocation counter after it
  (pub   [g (List Nat)] [v Tm] [k Tm])            ; def / alter-var-root: publish v as g's root, k[result]
  (setd  [g (List Nat)] [v Tm] [k Tm])            ; set!: caught by the innermost `bound` frame for g
  (store [id Nat] [v Tm] [k Tm])                  ; reset! / vreset! (swap! is a control primitive)
  (alloc [vol Bool] [v Tm] [k Tm])                ; atom / volatile!: a fresh cell
  (emit  [s Tm] [k Tm])                           ; output (M1 stretch)
  (thrown [x Tm])                                 ; an exception object propagating
  (noClaim)
  (wrong)                                         ; a free variable: excluded by well-scopedness
  (call  [g (List Nat)] [v Tm] [as Tm] [F (=> Tm Tm)]))  ; a call of var g on values (λK's dispatch point)

(a/inductive CljCore.Result [] (val [v Tm]) (thrown [x Tm]) (noClaim) (exhausted))
(a/inductive CljCore.Move   [] (go [c Config]) (halt [r Result]))

(a/defn ev   [H :- Host, w :- World, h :- Heap, dyn :- Tm, a :- Nat, t :- Tm] Out ...)
(a/defn move [H :- Host, c :- Config] Move ...)              ; settle as λK's (lk/core.clj:385-397)
(a/defn step [H :- Host, c :- Config] (Option Config) ...)
(a/defn run  [H :- Host, fuel :- Nat, c :- Config] Result ...) ; structural on fuel, as lk/core.clj:408-411
```

- **`ev`** re-traverses from the root, as λK's does (`lk/core.clj:323-369`). It threads
  downward:
  - the dynamic environment `dyn`, extended at each `bound` frame (as λK threads the stage level
    `l`);
  - read access to `w` (globals) and `h` (derefs).
- **Dynamic vars.** `glob g` with `g` dynamic reads the innermost binding in `dyn`, else the
  root. A closure created inside `binding` and called outside sees the root (M0
  `:dyn/binding-not-captured`), because the frame is in the term, not in the closure.
- **State changes** are outcomes with a continuation `k`. They pass frames through the frame
  function, as `pub` does in λK (`lk/core.clj:62-71`):
  - `bound` frames intercept `setd` for their vars;
  - `quiet` frames turn every state change, `thrown` and `emit` into `noClaim`;
  - `try_` passes them through;
  - `settle` applies them at the root: `pub` with stamp `s + 1`, exactly as λK
    (`lk/core.clj:390`); `setd` at the root follows `Host.setRoot`; `store`/`alloc` on the heap;
    `emit` onto `out`.
- **`noClaim` is absorbing.** It passes `try_` and `finally` untouched: nothing after it is
  claimed.
- **Moves** are counted as in §1.5, matching λK's convention ("evaluating variables, literals
  and functions and pushing frames are free", `runtime/machine.clj` ns doc). Stamping happens
  inside the beta move.
- **The loader** runs top-level forms in order. For each form it interns the names the form
  defines, stamps its `fnv` nodes, and runs it.

**Outcome of a program.** The front end gives `rejected r` (unresolved symbol, `recur` not in
tail position, `recur` arity, malformed special form, unmodelled interop), or a run gives a
`Result` plus the final `Config`. The result type has no effect outcome: λK adds `eff`.

### 3.6 Host record

```clojure
(a/structure CljCore.Host []
  (tower      Tower)                         ; jvm | js  (number semantics of the primitives)
  (charIsStr  Bool)                          ; cljs: a char literal is a 1-unit string
  (arrayMap   (=> Nat (=> Bool Bool)))       ; (entries, all keys keywords) → stays an array map
  (hashOrder  (=> Tm (Option Tm)))           ; iteration order of a hashed collection; none = no claim
  (prims      (=> PrimOp (=> Tm PrimRes)))   ; the library's first-order table
  (throwAny   Bool)                          ; throw of a non-exception value throws that value
  (catches    (=> Sel (=> ErrKind (Option Bool))))  ; does a selector catch a kind; none = no claim
  (defValue   DefVal)                        ; var | value | nil
  (setRoot    SetRoot)                       ; set! outside binding: throws | sets root
  (bindNonDyn Bool)                          ; binding a non-dynamic var: allowed (cljs) or throws
  (arityCheck Bool)                          ; JVM throws ArityException; cljs pads (no claim)
  (staticReject Bool)                        ; compiler hosts reject non-tail recur etc.; SCI does not
  (directLink Bool)                          ; false: late binding; true: redefinition is no claim
  (chunk      Nat))                          ; 32 (used from M2, with laziness)
```

| Field | jvm112 | jvm113 | bb | cljs | nbb | K (Klara, in klara-lk) |
|---|---|---|---|---|---|---|
| `tower` | jvm | jvm | jvm | js | js | jvm (checked; no double/BigInt: primitives refuse) |
| `charIsStr` | false | false | false | true | true | — (no chars) |
| `arrayMap n kw` | n ≤ 8 | n ≤ 8 ∨ (kw ∧ n ≤ 64) (M0) | n ≤ 8 | n ≤ 8 | n ≤ 8 | never (all hashed) |
| `hashOrder` | none | none | none | none | none | canonical sort (λK `cmp`, `lk/data.clj:94-112`) |
| `prims` | CljM ops (ιM) + throw refinements | jvm112 with `merge`/`select-keys` on non-maps no claim (M0 1.13 rows) | = jvm112 (0 of 3066 contract instances differ, M0) | js column (numbers, equality) | = cljs | λK `primApply` through ιK (`lk/prim.clj:225-252`) |
| `throwAny` | false | false | false | true | true | true |
| `defValue` | var | var | var | value | var | nil (Δ14) |
| `setRoot` | throws | throws | throws | sets | sets **(unverified for nbb)** | — (no dynamic vars) |
| `arityCheck` | true | true | true | false | false | true |
| `staticReject` | true | true | false | true | false | true (expander) |

- **Hashing.** The `hash` primitive belongs to `prims`. String, keyword and symbol hashes agree
  on all hosts, number hashes do not (M0 `:hash/*`). Hash *order* stays no claim on conforming
  hosts even where M0 saw it agree, because it is undocumented.
- **Conforming hosts.** These are the five `Host` instances above, each validated against its
  real host by the harness (§6). The theorems quantify over these instances. That a real host
  implements its instance is a tested claim, not a proved one.

### 3.7 Observation relations

- **Clojure's relation `ObsC` (fine).** For results of one program it is equality of *claims*,
  with `claimOf : Result × out → Claim` defined exactly as M0's normal form
  (`tools/clj-hosts/src/clj_hosts/norm.cljc`, ns doc):
  - values by kind-tagged EDN: lists, vectors and seqs are distinct; maps and sets are compared
    without order; numeric category and char-vs-string are kept;
  - closures as `[:fn]`, vars by name;
  - throws by kind (ex-info by message and data; class and message are detail);
  - plus the output trace.

  A program is a sequence of top-level forms, observed form by form (as M0's `:setup`), so the
  world is observed only through later forms. `exhausted` and `noClaim` claim nothing.
- **Klara's relation `ObsK` (coarse).** It relates a `K`-result to an `H`-result:
  - if `H` gives `noClaim` or `exhausted`: true;
  - two values: related by `≈`, which is Clojure's `=` on data (sequential kinds identified, maps
    and sets without order). On closures, `≈` is the congruence `R≈` (the same term up to `≈` on
    data leaves and erased ids). This is stronger than λK's application-based `AgreeD`
    (`lk/obs.clj:211-215`) and implies it;
  - two throws: equal kinds under `abs_K`, with ex-info data related by `≈`;
  - otherwise false.

  As in λK's `Agree` (`lk/obs.clj:201-217`, `spec/lk.md:258-262`), budgets are related existentially
  (`BSim`), and the final world, stamps and counters are not observed.
- **Lemma `ObsC ⊆ ObsK`** on results of one host: kind tags erase to `=`.
- **Visible operations.** These are the elimination forms under which `≈` is a congruence: `=`,
  `count`, `get`, `nth` on vectors and seqs, `first`/`next`/`rest` read through `seq`,
  `contains?`, `assoc`/`dissoc` on maps, arithmetic, truthiness tests (except where Δ10 applies),
  and applying closures. Not visible: `conj`, `peek`, `pop`, `into ()`, `list?`, `vector?`,
  `seq?`, `str`/`pr-str` of collections, `compare` of sequentials, invoking a vector. M0 confirms
  `(= [1] '(1))` and `hash` agree, which is why `≈` is Clojure's own `=`.

---

## 4. λK on top of CljCore

### 4.1 The layering

```
Klara (klara-lk)   λK = CljCore core fragment + Ext   ┐  Admit, checker/certificates/laws, specs,
                   (perform/handle, code/esc/run,    │  ANF + leave, jobs + accounts, sources,
                    jobs, reference/code-of)          │  canonical order, profile K, delta register,
                   ObsK = Agree                       ┘  Theorem A, K-side of Theorem B
                        │ depends on (one-way)
Ansatz             CljCore: Tm, Host, ev/step/run, front end, prelude, host instances,
                   basic metatheory, generic budgeted observation, ObsC, host-refinement theorem
                        │
                   CljM (JVM-1.12 primitive layer, translator) ── adequacy (M2)
```

### 4.2 The bridge theorems

**Theorem A (klara-lk, `klara.lk.cljcore`).**

- `coreK t` holds when `t` uses none of `perform handle handling code esc run_ gvar` or the
  n-forms, and no `reference`/`code-of` primitive.
- `ρ : Tm → CljCore.Tm` maps:
  - `lam a b` to `fnv 0 false [ar a false b']`, and `fix a b` to `fnv 0 true [ar a false b']`;
  - `lit d` to `ιK d`, `raise` to `throw_`;
  - `try_ b h` to `try_ b [catch_ all h] _ false`;
  - `def_` to `def_ g true e`;
  - every other constructor to its namesake.

Then for every configuration `c` whose term and world definitions are in `coreK`:

```
∀ k, erase (ρR (run k c)) = erase (CljCore.run K k (ρC c))
```

`ρC` drops world sources and sets the heap empty. The move counts are equal: both semantics
charge one move per beta, let, if, primitive, global, catch and publication, and stamping is
free.

- The proof is a step-by-step simulation, one case per `ev` arm. The prim case is by definition,
  because `K.prims` *is* `primApply` through `ιK`.
- If move alignment fails somewhere (§7, risk R5), the fallback is the `Agree`-level statement
  `Agree k c (ρ⁻¹ …)`, which allows different budgets.

**Theorem B (Ansatz: generic; klara-lk: the `K` obligations).**

*Host refinement*, generic in Ansatz. Let `H1` and `H2` be hosts and `R` a relation on values
that is preserved by the shared evaluator's control: truthiness, callability, arity selection
and binder instantiation. Then the runs are in lock step: same moves, same frames, `R`-related
leaves. For every `k`:

```
Mon(H1,H2,R)-run passes  →  ObsR (run H1 k c) (run H2 k c)
```

The condition is that each primitive call on `R`-related arguments either gives `R`-related
results, or `H2` answers `noClaim`, or the monitor stops.

- The monitor is a host transformer `mon H1` that answers a distinguished `outside` where a
  primitive's arguments hit a delta guard or a non-visible operation meets values on which `R`
  is not equality.
- Lock step works because CljCore has one evaluator and hosts differ only in tables.

*Klara instance* (klara-lk): `H1 = K`, `R = R≈`, `H2 ∈` the conforming instances. The
obligations are one lemma per visible primitive: `K.prims op as R≈ H.prims op as'` outside the
Δ guards. Most of them compute over chains (`count`, `get`, `=`, `+`, …).

**Composition.** For a Clojure program `p` in λK's image whose `K`-run passes the monitor:

1. Klara's evidence gives `Admit` (candidate vs reference, `lk/obs.clj:495-499`). Klara's
   installation theorems (`Compose.agree`, `lk/compose.clj:463`) and the leave theorems
   (`Leave.reach`, `lk/leave.clj:964`; `Leave.resume`, `:1163`) relate the JIT'd run to λK's
   reference run of `ι p`.
2. Theorem A makes that run `K`'s run of `p`.
3. Theorem B relates it to every conforming host's claim by `ObsK`.

Two links remain to prove: closing `ObsK` under `Agree` on the `K` side (`Agree ; ObsK ⊆ ObsK`),
and lifting the composition to whole programs with several top-level forms.

### 4.3 How λK's metatheory carries over

| λK result | Carries over as | Where it lives |
|---|---|---|
| Determinism, preservation, progress, safety, fuel monotonicity (`lk/props.clj:52`, `:712`, `:749`, `:793`, `:889`) | Re-proved for CljCore in the same shape. Determinism is free (`step` is a function); monotonicity follows the same induction | Ansatz (CljCore) |
| Context lifting `IsCtx`, `lift-step`/`lift-star` (`lk/lift.clj:183`, `:192`) | Re-proved for CljCore frames: the same proof pattern plus `bound`/`quiet` frames | Ansatz |
| Budgeted observation: `runEnd`, `BSim`, `Obs`, `AgreeD`, `Agree` and refl/symm/trans (`lk/obs.clj:44-330`); simulations `AgreeBy.of-sim` (`lk/congr.clj:336`) | **Moves into Ansatz** as a library generic over configuration, move and head types. CljCore uses it for `ObsC`/`ObsK`. λK may adopt it later by instantiation (its theorems are about the monomorphic copies; adoption is optional) | Ansatz (M1 S5 or M2) |
| `Agree`, `Admit`, `Exec`, premises, `World.transfer` (`lk/obs.clj:463-777`) | Unchanged on λK terms. Transported to plain Clojure by Theorems A and B | klara-lk |
| Congruence and frames: `Agree.lam`/`fix`/`frames` (`lk/congr.clj:500`, `:521`, `:696`); gaps `world-gap`/`code-gap`/`closure-reflect` (`:826`, `:918`, `:873`) | Unchanged. The CljCore analogue needed by Theorem B is the lock-step congruence of `R≈`, a simpler statement (same evaluator) | klara-lk; Ansatz for `R≈` |
| ANF and leave: `Anf.orig`, `Anf.subst-value` (`lk/anf.clj:579`, `:1168`); `Leave.reach`/`decode`/`resume`, `Handler.commute` (`lk/leave.clj:964`, `:1128`, `:1163`, `:1066`) | Unchanged. They apply to `ι p` directly because `ι p` is a λK term. With Theorem A, compiled code for an unmodified Clojure program preserves `K`'s meaning | klara-lk |
| Fragments `frag`/`fragT`, `Frag.pcomp`, `FragT.total` (`lk/fragment.clj:425`, `:872`) | Unchanged for law side conditions. The *pattern* (a decidable syntactic predicate implying a semantic one) is reused for a static sufficient condition for the monitor (`kvis : CljCore.Tm → Bool`) | klara-lk |
| Checked 64-bit arithmetic `inRange`/`tquot`/`trem` (`lk/data.clj:127-139`) and the integer denotations `IE.run`, `Loop.ref` (`lk/denote.clj:205`, `:402`) | **Move into Ansatz** as the JVM tower's long arithmetic and its denotations; λK imports them when it re-pins | Ansatz (M2) |
| Printing `prD`/`strOf` (`lk/data.clj:277-302`) | CljCore needs its own printer over `Tm` (chain order, namespaces); λK's stays | both |
| Canonical order `cmp` and its totality (`lk/data.clj:94-112`, `lk/order.clj:317`) | Stays: it is the `K` profile's `hashOrder` | klara-lk |
| Sources, `reference`, decision D (`lk/source.clj:120`, `:241`) | Extension; stays | klara-lk |
| Jobs and accounts (`lk/jobs.clj:203`, `:434`) | Extension; stays. `runJ-core` is the model for CljCore-level conservativity statements | klara-lk |

### 4.4 Migration order (klara-lk green at every step)

Every step leaves `clojure -M:formal:test-formal`, `clojure -M:test` and
`clojure -M:formal:differential` passing (`formal/README.md` status line; `src/README.md:14-26`).

| Step | Change | klara-lk impact |
|---|---|---|
| K0 | CljCore built and released in Ansatz (M1 S1–S5) | none: klara-lk pins 0.2.686 |
| K1 | klara-lk bumps the pin to the release with CljCore | the usual pin bump (cf. the flat-match-arms migration of 0.2.686); suites must pass before anything else lands |
| K2 | New namespace `klara.lk.cljcore` (bridge: `coreK`, `ρ`, `ιK`, profile `K`) and an *executable* Theorem A: a differential running λK `run` and `CljCore.run K` on `coreK` programs from `differential/klara/runtime/gen.clj` with the extension forms off, plus `order-program` | additive; new test alias |
| K3 | Klara pseudo-host on the M0 corpus (§6.4); the delta register as data | additive |
| K4 | Theorem A proved; Theorem B's `K` obligations for a first primitive subset | additive (new proof files, added to `proofs_test`) |
| K5 (optional, M4+) | Adopt Ansatz's generic budgeted-observation library and the shared long arithmetic; possibly retarget `Datum` onto CljCore data under a canonicity invariant | refactors under the same public names (`spec/lk.md` names); only with a measured payoff |

---

## 5. CljM and CljCore

- **Roles.** CljM stays the *specialized, proof-friendly* view: one Lean term per Clojure
  function, with `Option` claims, the `:tested → :proved → :ported` ladder and the `clj_model`
  simp set (`doc/clojure-semantics.md` §§2–4). CljCore is the *reference*: one interpreter for
  every program. The report's §6.4 plan stands.
- **CljM ops become the JVM-1.12 primitive layer.** `jvm112.prims op as` converts arguments with
  `toCljM`, applies the CljM op and converts back with `ofCljM`:
  - `some v` becomes `ok (ofCljM v)`;
  - `none` becomes `noClaim`.

  CljM's `none` conflates "throws" and "no claim" (`clj_model.clj:1-7`), so a *throw refinement*
  per op adds `fail k` where every JVM host throws (e.g. `nth` out of range, long overflow
  `+`). Until an op is refined, `try` around it gives no claim, never a wrong catch.
- **What CljM does not supply.**
  - Higher-order ops (`CljM.map`, `reduce`, …) take Lean functions (`colls.clj:16-19`), so they
    are not primitives. They become prelude definitions, and the CljM versions become adequacy
    targets.
  - Ops CljM lacks are added in CljCore: `quot`, `rem`, `compare`, `fn?`, `var?`, atoms,
    exceptions.
- **Known CljM issue for 1.13.** `CljM.merge` (`colls.clj:270`) claims `(merge [] true :c)` =
  `[true :c]`, which 1.13 throws on (M0). The jvm113 table therefore answers no claim for
  non-map `merge` arguments. Fix CljM itself the same way, or pin it to 1.12, as M0 recommends.
- **The translator's adequacy (M2).** For a function translated by `translate.clj` to `f.clj`:

  ```
  ∀ args, f.clj (enc args) = some v  →  CljCore.run jvm112 k (callForm f args) = val (ofCljM v)  for some k
  ```

  CljCore refines CljM's claim. It is proved per translation rule (ANF `let`, `if` with
  truthiness, `loop*` as `fix<k>` against CljCore's `fix`, `case` as `caseIn`), or first per
  function by kernel evaluation on test points plus `CljM.fix<k>.induct`
  (`doc/clojure-semantics.md` §4). Once proved, the translator leaves the trusted path.
- **Universe.** `CljM.V` stays as it is in M1, connected by `ιM`. Retargeting CljM onto CljCore
  data would cost CljM's simp set and proofs and buys nothing until the adequacy theorem exists.
  The decision is deferred to M2 (Q11).

---

## 6. Conformance

### 6.1 CljCore as a harness host

- **Runner** `tools/clj-hosts/src/clj_hosts/cljcore_runner.clj`. On a JVM, through the same
  `jvm-slot.sh` batch as the JVM hosts, with Ansatz on the classpath via a `:cljcore` alias using
  `:local/root "../.."`. Per probe it:
  1. reads the corpus with the 1.12 reader;
  2. runs `:setup` and `(fn [] FORM)` through the front end with the 1.12 host's macroexpander;
  3. runs `CljCore.run` with a large budget for each model profile (`model-jvm112`,
     `model-jvm113`, `model-bb`, `model-cljs`, `model-nbb`);
  4. prints `CLJHOSTS {:id … :claim …}` lines in M0's format, using `norm.cljc`'s normal form via
     a `Tm → EDN` printer.

  `noClaim` and `exhausted` print `{:no-claim true}`.
- **Classification.** Model profiles are not hosts: `classify.clj` leaves them out of the S/H/U
  classes and compares each profile with its host.

### 6.2 The claim-level comparison rule

For probe `p`, profile `M_H` and host `H`, with `m = claimOf (run M_H p)` and `h` the host's
claim (identical over runs; M0 saw no nondeterminism):

| Condition | Verdict |
|---|---|
| `m` is no claim | `no-claim` |
| `m = h` | `agree` |
| `m` is `{:rejected …}` and `¬ H.staticReject` | `no-claim` (SCI accepts what compilers reject; M0 `:eval/recur-non-tail`) |
| `(H, p)` is on the known-host-deviation list, with evidence that the sibling host agrees with the model | `host-bug`, e.g. cljs `case` on a grouped list constant (M0 `:case/list-test-vector-value`), nbb reading `-0.0` inside a fn body as `+0` (M0) |
| otherwise | **`model-bug`: fails the run** |

- **Shared claim.** `claim_common p = m` when every profile claims the same `m`, else no claim.
- **Consistency check.** A probe that M0 classes as *common* must not have two profiles making
  different claims.
- **Coverage.** The report states, per profile, the share of probes with a claim, so that
  conformance is never vacuous (risk R4).

### 6.3 Evaluator probes still needed

M0's 485 hand probes target the report's tables. CljCore's evaluator needs these as well, as new
`corpus/15-evaluator.cljc` entries:

1. Closure identity across activations:
   - `(let [g (fn [] (fn [] 1))] (identical? (g) (g)))`;
   - the same for a closure-capturing inner fn;
   - `(let [f (fn [] 1) v [f]] (identical? f (first v)))`.
2. Analysis-time interning: `(defn g [] (def h 1))` then `(var? #'h)` and `(bound? #'h)` before
   and after `(g)`.
3. A forward reference without `declare` (rejected) and a self-reference inside a `def` init
   `(def x (fn [] x))`.
4. Redefinition during a run: a function that redefines its callee and calls it again in the
   same activation (late binding within one run).
5. `binding` with `throw` through it (bindings restored), nested `binding` of the same var, and
   `set!` after the inner binding exits.
6. `with-redefs` restoration after a throw; `alter-var-root` value and return.
7. `recur` in `catch` and in `finally` (rejected?); `recur` through `letfn`; `loop` bindings that
   use earlier ones, `(loop [a 1 b a] …)`.
8. Arity selection with overlapping variadic and fixed arities; `apply` with zero, one and many
   spread arguments; a variadic arity's rest as a seq after `apply` of a vector.
9. `try`:
   - several catch clauses where the first match wins;
   - a throw inside a catch handler with `finally`;
   - `finally`'s value discarded;
   - a throw in `finally` replacing the body's value.
10. Map and set literals with duplicate *computed* keys: `{(identity :a) 1 :a 2}`,
    `#{(identity 1) 1}` (runtime `IllegalArgumentException` on the JVM **(recalled)**).
11. Locals shadowing core functions and special-form names: `(let [first 1] first)`,
    `(let [if 1] if)`.
12. Deep non-tail recursion as a resource outcome against `exhausted` (no claim either way).
13. `case` with no default on each host, and `case` on symbols and on nested vectors.
14. `ex-info` with a `nil` message, nested causes, and `ex-data` of a built-in error (`nil`).
15. Klara-specific checks of the delta register's witnesses on all hosts, so each row's Clojure
    side is observed, not recalled. This covers Δ12 `(compare :b :a/c)`, Δ13 `(compare [2] [1 1])`,
    Δ17 `(merge nil nil)`, Δ21 `(keyword nil)` and Δ22 `(quot Long/MIN_VALUE -1)`.

### 6.4 Klara's CEK machine on the same corpus

- **Where it lives.** A `klara` pseudo-host, owned by klara-lk because it needs Klara.
- **Model side.** The Ansatz runner writes each probe's front-end output (`CljCore.Tm` as term
  data) to `results/terms/`.
- **Klara side.** A klara-lk task translates every probe in λK's image with `ι = ρ⁻¹` into the
  runtime term format (`runtime/formal_bridge.clj` ns doc: one-to-one with the formal `Tm`). It
  then runs the machine (`runtime/machine.clj`) with a large fuel, reads values back
  (`runtime/readback.clj:48`, `plug` `:89`), and compares two things:
  1. **with `CljCore.run K`**: exact, up to erased ids. This is Theorem A as a test, extending
     the existing machine-vs-model differential (`differential_test.clj` ns doc);
  2. **with every host's claim**: under `ObsK`, with the monitor on. Every disagreement must be
     explained by a Δ row whose guard fired, which checks that the register is complete.
     Probes outside λK's image are counted per Δ24 reason.
- **M2 extension.** The same run with the JIT on (profiles, admission, installed executables),
  so that the claim is checked for compiled code too, not only for the reference.

---

## 7. M1 build plan

Sizes are rough (lines of Ansatz DSL plus Clojure) and assume one person; they are estimates,
not measurements.

| Step | Content | Exit criterion | Size | Time |
|---|---|---|---|---|
| **S0** | Ratify this design; answer §8 | the open questions decided | — | — |
| **S1** | L0 and types: `Atom`, `Kind`, `Ord`, `ErrKind`, `Sel`, `Tm`, `PrimOp`, `PrimRes`, `Host`, `VarCell`/`World`/`Heap`/`Config`/`Out`/`Result`; `subst`, `inst` with stamping, `isVal`, `isData`, `WS`; `ofCljM`/`toCljM`; lazy `install!` | all kernel-checked; codegen'd `subst`/`inst`/`ofCljM` round trips under unit tests; nothing AOT'd (CLAUDE.md "Startup and packaging") | 800–1,000 | 4–5 days |
| **S2** | Evaluator and front end, pure part: `ev`/`move`/`step`/`run` for `lit coll fnv grp app let_ if_ letfn_ glob prim throw_ try_ catch_ def_ vref`, a minimal primitive table, the loader with stamping; the front end (1.12 macroexpansion with intercepts, resolution, `loop*`/`recur` desugaring with the tail and arity checks, destructuring via `destructure-bindings`, `:inline` arities to primitives) | M0 "3.1 special forms core" (24 probes) and "3.1 arity errors" (5): no `model-bug` for `model-jvm112` against clj-1.12 and bb, and against cljs/nbb with the js profile; probes 3, 7, 8, 9 of §6.3 added and passing | 1,300–1,600 | 1.5–2 weeks |
| S3 | State: interning, stamps, `binding_`/`bound`/`setv`, `alter-var-root`, atoms and volatiles, `quiet`; output trace if cheap | M0 "3.1 vars and dynamic binding" (13), "3.1 argument and let evaluation order" (20), the atom/volatile rows of "3.5 atoms, volatiles, transients": no `model-bug`; §6.3 probes 2, 4, 5, 6 | 500–700 | 1 week |
| S4 | Library and profiles: jvm112 table (CljM ops through ιM, throw refinements), prelude in Clojure, jvm113/bb/cljs/nbb profiles; the harness runner and the verdicts of §6.2 | full M0 corpus (3,551 probes): no `model-bug` on any profile; coverage reported (target ≥ 60 % of contract instances, ≥ 35 % of hand probes; guesses) | 1,000–1,300 plus 300 harness | 1.5–2 weeks |
| S5 | Basic metatheory in Ansatz: run monotonicity, `WS` preservation and progress, context lifting with `bound`/`quiet`, `noClaim` absorbing; the generic budgeted-observation library; `ObsC`, `ObsK`-shape, `ObsC ⊆ ObsK`; the host-refinement theorem stated, its evaluator part proved | kernel-checked, no `sorry`, only Lean's standard axioms (a `proofs_test`-style check) | 2,000–2,500 | 2 weeks |
| S6 | Klara bridge (klara-lk, after the pin bump K1): `coreK`, `ρ`, `ιK`, profile `K`, executable Theorem A, the register as data with the monitor, the `klara` pseudo-host | 0 unexplained disagreements on ≥ 500 generated seeds and the M0 corpus; klara-lk suites green | 800–1,000 | 1–1.5 weeks |
| S7 (stretch; may slip to M2) | Theorem A proved; Theorem B obligations for `count get = + < conj-on-vectors assoc` | kernel-checked | 1,500–2,500 | 2+ weeks |

**The first two steps are S1 and S2.**

- S1 is pure type and representation work. It can start as soon as Q4 (the `Tm` option) and Q5
  (closure identity) are settled.
- S2 is the first point where CljCore meets real hosts, on the special-form and arity probes.

**Risks.**

- **R1 Elaboration and kernel time.** `Tm` has 26 constructors and large matches. λK's suite
  takes about 7 minutes (`formal/README.md` status). Mitigation: generate forms as CljM does,
  split files, install lazily.
- **R2 Harness start-up.** Every model process must load the CljCore definitions. Whether Ansatz
  can load already-checked compiled definitions without re-checking is **unverified**.
  Mitigation: one process per profile batch; check the proof cache.
- **R3 Expansion residue.** Interop inside host expansions (destructuring, `doseq`, `for`) is
  handled by the intercept list. Residue becomes no claim and is reported per macro.
- **R4 No-claim creep.** Coverage is reported per profile (§6.2).
- **R5 Move alignment for Theorem A.** Loop desugaring, `:inline` arities against λK's n-ary
  folds, and stamping inside beta must all hold. Fallback: an `Agree`-level Theorem A.
- **R6 Pin bumps in klara-lk.** These cost a migration each time (cf. 0.2.686). Mitigation: bump
  once per CljCore release, never mid-step.
- **R7 Closure identity on cljs.** If cljs or nbb reuse function objects, distinct-id equality
  becomes no claim (probe 1).
- **R8 CljM's `none`.** It conflates throws and no claim, so `try` coverage stays low until throw
  refinements land.
- **R9 String encoding.** UTF-16 in CljCore against code points in CljM (BMP only) and λK:
  `ιM`/`ιK` must convert, and non-BMP CljM strings never reach a claim.
- **R10 Clojure 1.13 alphas.** They are a moving target (merge, select-keys, bigdec, array maps).
  The jvm113 profile is versioned per alpha.

---

## 8. Open questions for the user

1. **Which deltas does Klara keep?** Recommendations:
   - change Δ10 (`keys`/`vals` of empty maps to `nil`), Δ12 (qualified keywords), Δ14 (`def`
     returns `#'g`) and Δ20 (`(nth nil i)` to `nil`): all cheap and local;
   - change Δ13 for vectors (length first);
   - record the rest.

   Do you agree?
2. **Canonical small-map order (Δ9).** Keep it (congruence of `=`, simpler rewrites for the PLDI
   story), or keep insertion order for small maps (compatibility)? The design supports both:
   insertion order is `K.arrayMap = (≤ 8)`, at the cost of `=` no longer being a congruence for
   order-observing operations.
3. **Code points or UTF-16 (Δ11)?** Every host counts UTF-16 units. Switching λK costs its string
   lemmas and `cmpName`; keeping code points means non-BMP strings stay outside the monitored
   fragment.
4. **`Tm` sharing (§3.1).** Confirm option (a) (separate inductives plus bridge) for M1 and M2.
5. **Closure identity (§3.3).** Use activation stamps (recommended; M0 shows identity is common
   to all hosts), or no claim on closure equality in v1?
6. **Laziness in v1.** Eager under `quiet`, with laziness in M2. Is that acceptable for the M0
   seq probes, which will mostly be no claim on effectful realizations?
7. **Exceptions in `K`.** Should Klara's prelude adopt `ex-info`/`ex-data`/`ex-message` as data
   (`{:message m :data d}`), so that unmodified `(catch Exception e (ex-data e))` runs on Klara?
8. **Single arity (Δ23).** Should λK adopt multi-arity and variadic `fn` (and `apply`)? It is a
   conservative extension of λK's Core but touches `beta` and every proof that cases on `lam`.
9. **Output in M1.** `println` as an `emit` outcome in M1 (cheap, unlocks M0's `:out` probes), or
   in M2?
10. **Protocols, multimethods, records.** Confirm they are excluded until M4 (§1.6).
11. **CljM's universe.** Keep `CljM.V` separate with `ιM` (recommended for M1), or start
    retargeting CljM onto CljCore data?
12. **The jvm113 profile.** In M1 S4 (recommended, cheap given M0's findings) or M2?
13. **Rejection.** Is static rejection a claim only for compiler hosts (`staticReject`), with
    SCI no claim, as proposed?
14. **Namespaces for `K`.** Klara's globals are unqualified. Should `ιK` qualify them into one
    fixed namespace (`user`), or should λK grow namespaces?
15. **Ownership of the delta register.** klara-lk, as data, checked by the `klara` pseudo-host
    (§6.4). Agreed?
