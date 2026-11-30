# CljCore: a formal core of Clojure, and λK on top of it (M1 design)

<!-- Copyright (c) 2026 Christian Weilbach. Part of the CljCore module, licensed under the Eclipse
     Public License 1.0 (see ../LICENSE and ../NOTICE). Paths in this document are relative to the
     repository root; CljCore's own files live under modules/clj-core/. -->

**Status: design proposal for review, revision 3. Step S1a (the representation spike) is done: variant M, the mutual block (§3.1, §8). S1b (types, syntax, embeddings), S2 (the evaluator, loader and front end for the pure special forms) and S3 (state and the oracle) are built, completing M1a; "S2 as built" and "S3 as built" in §8 list where they refine this note.**

This note fixes the M1 design of CljCore: an executable, host-parameterized semantics of a core of
Clojure, defined in Ansatz. It also says how Klara's λK is rebuilt on top of it. It builds on the
formalization report (layers L0–L6, the `Host` record, the Klara deltas) and on the M0 host matrix
in `tools/clj-hosts/`.

Revision 2 records the review decisions:

- Typed children in `Tm`.
- IEEE doubles as bit patterns.
- An oracle for unspecified choices, with a relational reading.
- Laziness as an explicit v1 scope limit.
- A section on semantics styles and presentation (§5).
- A section on the three universes and their embeddings (§3.4).
- An updated list of open and decided questions (§9).

Revision 3 splits M1 into M1a and M1b, moves the Klara bridge to M2 (§8), and moves the
former questions Q6–Q9 to the decided list (D8–D11).

Sources, as read on 2026-11-29:

- **Ansatz:** `origin/main` @ `204607be`. Paths without a repository prefix are relative to it.
- **Klara:** `~/Development/klara-lk`, branch `lk` @ `58eec1a`, plus the uncommitted working tree
  that moves the pin to ansatz 0.2.686 (flat match arms; `deps.edn` and 32 other files).
  - Line numbers for klara-lk refer to that working tree.
  - `lk/X.clj` stands for `formal/src/klara/lk/X.clj`.
  - `runtime/X.clj` stands for `src/klara/runtime/X.clj`.
- **Clojure:** source `~/Development/clojure` @ `2cea6925` (1.13 master), for JVM facts.
- **The report** (`~/.cache/ansatz-clj-formal/clojure-formalization.md`) and **M0**
  (`tools/clj-hosts/README.md`, `tools/clj-hosts/results/summary.md`).

Claims about code cite `file:line`. **(unverified)** marks what I did not check against code or a
running host. No JVM was run for this note.

---

## 0. Summary

**What CljCore is.**

- A deep embedding of a core of Clojure in Ansatz, in λK's style:
  - de Bruijn terms;
  - a total `step` computed from a one-step outcome `ev`;
  - a budgeted `run`;
  - results *value / thrown / no claim / exhausted*.
- It is parameterized by a `Host` record and by an **oracle** for every choice Clojure leaves
  unspecified (hash iteration order, effect order in large map literals; later, scheduling).
  - Under a fixed oracle `step` is an executable function, so Ansatz compiles it to Clojure. This
    is how it joins the M0 harness as a reference "host".
  - Quantified over all oracles it is a relational semantics: the set of allowed outcomes (R5RS
    §7.2's permute/unpermute).
- *No claim* is kept for what the model does not track at all.

**How λK relates.**

- λK is CljCore's shared core fragment, run under a Klara host profile `K` with the canonical-order
  oracle, plus Klara's extensions:
  - effects;
  - staging;
  - jobs;
  - sources and `reference`;
  - executables.

  It is observed through Klara's coarser relation.
- The dependency is one-way. CljCore names no Klara concept.

**Two theorems carry Klara's guarantees to plain Clojure.**

- **Theorem A** (embedding, in klara-lk): on λK's core fragment, λK's `run` *is* CljCore's `run`
  under `K`, up to closure identity stamps and world sources.
- **Theorem B** (host refinement, generic part in Ansatz): one evaluator under two hosts runs in
  lock step.
  - Relating `K` to every conforming host `H` therefore reduces to one obligation per primitive.
  - `K`'s canonical order is one admissible oracle, so on a program whose `K`-run passes the delta
    monitor, `K`'s result is among `H`'s allowed outcomes, modulo Klara's observation `ObsK`.

Composed with Klara's admission (`Admit`, `lk/obs.clj:495`) and the leave theorems
(`lk/leave.clj:964`, `:1163`), an installed executable agrees on unmodified Clojure in the
monitored fragment with what every conforming host may do. Real hosts conform to their `Host`
instances by test (the harness), not by proof.

**Delta register.**

| λK construct | Shared core | Klara extension | Note |
|---|---|---|---|
| 26 `Tm` constructors | 14 | 12 | |
| 12 `Datum` constructors | all 12 have a Clojure counterpart | — | |
| 41 primitives | 39 | 2 | some shared primitives have deltas on some arguments |

The deltas collapse into **25 rows** (§2.6):

- 4 host-profile choices;
- 4 coarser-observation rows;
- 9 real differences in value;
- 7 restrictions (Klara errs or rejects where Clojure answers);
- 1 row where Klara accepts more.

**Decided in review** (revisions 2 and 3; §9.1):

1. **λK keeps its own `Tm`; a bridge connects the two** (option (a), §3.1).
2. **`CljCore.Tm` has typed children.** It is a nested inductive:
   - arities, catch clauses, map entries and letfn groups are their own types;
   - argument lists and collection items are `List Tm`.

   This is subject to a 1–2 day spike at the start of S1 (§3.1, §8). Fallback: chains, with an
   Ansatz gap filed.
3. **Doubles are IEEE bit patterns** (`UInt64`), not Lean `Float`. Equality and identity are on
   bits; operations that are not yet specified are no claim (§3.2).
4. **An oracle-based relational semantics** for unspecified choices (§3.5).
5. **Laziness is eager in v1** (`quiet`). Infinite seqs are out of scope in v1 (§1.4, §1.6).
6. **Three universes with a proved embedding chain** `Value → CljM.V → Tm` (§3.4).
7. **Output** (`emit`) is not in M1; it comes in M2 (§1.5).
8. **Protocols, multimethods and records** stay excluded until M4 (§1.6).
9. **Closure identity by activation stamps** (§3.3).
10. **Static rejection is a claim only for compiling hosts** (`staticReject`, §3.6, §7.2).

**Still open:** the Klara questions (Q1–Q5, Q11), plus Q10 (own repository) and Q12 (M0 follow-up
probes) (§9.2). The Klara questions block only the bridge (M2), not M1a or M1b.

**Milestones** (§8):

| Milestone | Steps | Result |
|---|---|---|
| **M1a** (about 4 weeks) | S1a, S1b, S2, S3 | an executable reference semantics for the special forms and state, conforming on the corresponding M0 probes |
| **M1b** | S4, S5 | the library and the host profiles on the full M0 corpus, plus the metatheory, including the clocked big-step equivalence |
| **M2** | S6, S7, with the denotation and translator adequacy, the renderer and the public document | the Klara bridge (Theorems A and B), and the presentation layer |

**First two build steps** (§8):

- **S1:** the representation spike, then the L0 types, `Tm`, substitution, `Host`/`Config` and the
  embeddings.
- **S2:** the evaluator for the pure special forms and the front end, checked against M0's
  special-form probes.

---

## 1. Scope of CljCore v1

### 1.1 Input

- **v1: host-macroexpanded forms.**
  - A top-level form is expanded by the JVM 1.12 host's `macroexpand-1` loop, which respects special
    forms and `quote`, as `translate.clj:885` does.
  - The front end then resolves symbols, desugars and checks, and produces a closed `Tm`.
  - A top-level `do` is split into separate top-level forms, as `Compiler.eval` does
    (`Compiler.java:7747-7748`, cited by the report).
- **Intercepted before host expansion.** Some macros expand into host-specific code or interop. As
  `translate.clj` already does for `let`/`fn`/`loop`/`case`, the front end handles them itself:
  - `let`, `fn`, `loop` with destructuring: the 1.11+ map destructuring calls
    `PersistentArrayMap/createAsIfByAssoc` **(recalled, unverified)**. These reuse CljM's
    `destructure-bindings` (`translate.clj:395`).
  - `case`: `case*` is a hash dispatch. The plan is to desugar it to tests with a hashed-key
    equality primitive, as `CljM.caseIn` does (`colls.clj:534`); as built (S2, S3) `case` is
    unmodelled and every use is no claim.
  - `binding`: the JVM expands it to `push-thread-bindings` plus `try`/`finally`; cljs expands it to
    `set!` plus a restore. The front end translates it to `binding_` (§1.2). Likewise
    `with-redefs` (the JVM's `with-redefs-fn`: `.bindRoot` interop) and `vswap!` (`.reset`).
  - `doseq` and `for`: their chunked-seq expansions call `.nth` on chunks **(recalled)**.

  Any interop left after expansion is no claim. It is never guessed.
- **CljCore programs (the fragment).** The model's claims are about programs in this fragment;
  the front end decides membership at translation, and a form outside it is **rejected** (where
  the compiling hosts reject it: §1.2, D11) or **no claim** (everything else). It never reaches the
  evaluator. Outside the fragment:
  - primitive type hints: a `long`/`double` (or other primitive) tag on a parameter, an argument
    vector, a `fn`/`defn` name or a local. The compiling JVM coerces (`((fn [^double x] x) 1)` is
    `1.0`) or throws through the primitive interface (`Compiler.java` `FnMethod.parse`); SCI and
    cljs ignore the tags. Other tags (`^String`) are hints and ignored;
  - `^:const`: the JVM, bb and nbb inline the value at analysis, cljs rejects a redefinition. A
    `^:const` def and every later def of that var are no claim;
  - metadata whose values are not constants, on a literal, a `fn` form or a `def` name: the hosts
    evaluate it (`MetaExpr`, SCI's analyzer; cljs not for `def`). Constant metadata (`:dynamic`,
    `:doc`, `:private`, the reader's positions) is in the fragment and inert, except `:dynamic`;
  - interop, and the macros and forms §1.2 and §1.6 leave out;
  - redefining a clojure.core var (`def`, `set!`, `binding`, `with-redefs`, `alter-var-root` of
    one): the model's core vars are fixed after the prelude (§1.4).
- **M3: macroexpansion as evaluation.** clojure.core's macros run in the model over forms as data,
  with syntax-quote specified (report §8).
- **The reader (L1)** is not modelled. Corpus forms are read by the host reader.

### 1.2 Special forms in scope

| Form | v1 meaning (summary) |
|---|---|
| `quote` | a datum literal: atoms, lists, vectors, maps, sets, symbols |
| `if` | Clojure truthiness: `nil` and `false` are false (λK `truthy`, `lk/term.clj:168-171`). The JVM tests identity against `Boolean.FALSE`, which differs only for interop booleans |
| `do` | a `let_` with an unused binder. λK's expander also treats `do` as surface (`runtime/expand.clj` ns doc); that it uses `let` is **unverified** |
| `let*` | nested single-binding `let_`, left to right |
| `fn*` | multi-arity, at most one variadic arity, optional self name. A variadic rest arrives as a seq, or `nil` when empty (M0 `:eval/fn-variadic-rest-seq`, `:eval/fn-variadic-empty-rest`). Through `apply` the rest parameter is the remaining argument sequence as passed (`RestFn.applyTo`): the tail of a list argument is that list's tail, a list (`(apply (fn [& r] (list? r)) '(1 2))` is true on all five hosts); leading arguments are consed on with the host's `cons` |
| `loop*` / `recur` | desugared to a self-recursive fn. A `recur` becomes a direct call of the enclosing loop's or arity's own function, passing a variadic rest as one argument (M0 `:eval/fn-recur-variadic`). Tail position and arity are checked statically; otherwise the form is *rejected* |
| `letfn*` | a mutually recursive group (`letfn_`) |
| `throw` | throws a value. With `Host.throwAny` false (JVM), a non-exception value throws a type error instead (M0 `:ex/throw-non-throwable`), except `nil`: `(throw nil)` raises `npe` (the `checkcast` passes `null`, `athrow` throws a `NullPointerException`). Calling `nil` (a local or a computed value) raises `npe` on the JVM; a literal `(nil …)` is rejected statically |
| `try` / `catch` / `finally` | catch clauses in order, by selector (§3.2). `finally` runs after the body or the handler and keeps their outcome; a throw in `finally` replaces it |
| `def` | interned at analysis, as the compiler does; the root is published with a fresh stamp when the form runs. Its value is `#'g` (JVM, bb, nbb) or the value (cljs), per `Host.defValue` (M0 `:eval/def-returns-var`) |
| `var` | `#'g`, a var value. Calling it calls the var's current value (M0 `:eval/var-call`) |
| `set!` | on dynamic vars only: sets the innermost thread binding and gives the value. Outside a binding it throws (JVM) or sets the root (cljs), per `Host.setRoot` (M0 `:dyn/set-bang-root`) |
| `binding` (intercepted macro) | computes the values in order, then installs a thread-binding frame (a `bound` frame in the term); a var repeated in the vector takes its last value, as `hash-map` keeps the last key. On a non-dynamic var it throws (JVM, bb, nbb) or binds (cljs), per `Host.bindNonDyn` (M0 `:dyn/binding-non-dynamic`). The body is inside a `try` (no `recur` across it) |
| `case*` (via `case`) | hashed-key equality on constant tests. No match throws `IllegalArgument`. Not built yet: `case` is no claim |

Not in scope:

- `new`, `.`, `deftype*`, `reify*`, `import*`;
- `monitor-enter`/`-exit`, `js*`;
- `ns` and `in-ns`. There is one namespace, `user`, plus `clojure.core`.

### 1.3 Data universe

| In v1 | Notes |
|---|---|
| `nil`, booleans | |
| longs | JVM tower: 64-bit, `+ - * inc dec` throw on overflow. JS tower: exact only below 2^53 |
| BigInts | an atom distinct from longs for printing and class. `(= 1 1N)` is true (JVM category rule). Arithmetic on them is no claim in v1. A BigInt literal in long range is no claim (CljM folds it into a long), so `big` holds values outside the long range |
| doubles | IEEE binary64 **as bit patterns** (§3.2). `=`, `<`, `zero?`, `NaN?` and exact conversions are specified on the bits. Rounding arithmetic (`+ - * /`) and printing are no claim until an IEEE model lands, which needs no change to `Tm`. Mixed long/double operations and division by zero stay no claim: the JVM result depends on the compiler path (M0 `:div0/*`) |
| chars | JVM. On cljs `Host.charIsStr` holds (`\a` is `"a"`) |
| strings | UTF-16 code units. `count` and `subs` agree on all five hosts (M0 `:str/count-non-bmp`) |
| keywords, symbols | namespace and name kept apart (`name`/`namespace`, M0 `:name/basic`) |
| lists, vectors, realized seqs, maps, sets, map entries | Maps are array maps (insertion order) or hashed (oracle order), per `Host.arrayMap`. Sets are hashed on the JVM; cljs and nbb back a set of at most 8 elements by an array map, so no order is claimed for those. A map entry is its own value (`ent`), which iterating a map yields (§3.4). Known gap: Clojure 1.13 decides array-map-ness per operation (§3.6); until a profile models that, a 1.13 map of 9–64 entries has no order claim |
| closures | with identity (§3.3) |
| vars `#'g` | by qualified name |
| atoms, volatiles | heap cells with identity (L5, single-threaded) |
| exception objects | `ex-info` (message, data, cause) and built-in error kinds |

Excluded from v1:

- ratios and BigDecimals (no claim; JVM only);
- sorted collections (M2);
- records and types;
- regexes;
- transients;
- unrealized lazy seqs (§1.4);
- metadata beyond var `:dynamic` (constant metadata is inert; computed metadata is outside the fragment, §1.1);
- Java and JS objects, and arrays.

### 1.4 Library: primitives and prelude

**Primitives.** A closed table, `PrimOp`, holds the operations that are Java or JS code in the
hosts:

- numbers, `=`, `compare`, type tests;
- `count nth get assoc dissoc conj contains? seq first rest next cons empty`;
- map entries: `key val find map-entry?` (S4);
- the collection constructors;
- `str`, `subs`, `name`, `namespace`, `keyword`, `symbol`;
- `hash` (later);
- atom, volatile and var operations;
- `ex-info`, `ex-data`, `ex-message`, `ex-cause`.

How a primitive behaves:

- Each has a fixed arity, as in λK (`lk/term.clj:40-46`).
- Its meaning is per host: `Host.prims : PrimOp → List Tm → PrimRes`, with
  `PrimRes = ok v | fail kind msg | noClaim`.
- For the JVM-1.12 profile, the table is CljM's first-order ops, transported through the
  embedding (§3.4, §6).
- A few are *control primitives* that step to a term (`apply`, `swap!`, `alter-var-root`). They are
  handled in `ev`, as λK handles `reference`.

**Prelude.** The rest of clojure.core in scope is Clojure source loaded by the front end:
variadic arithmetic and comparison, `map`, `filter`, `reduce`, `into`, `update`, `merge`,
`partial`, `comp`, …

- This follows λK, whose prelude is λK source (`prelude.lk`), and Clojure itself, whose `core.clj`
  defines `+` over a binary `Numbers.add`.
- A call of a core function at an arity where JVM `:inline` metadata applies becomes the primitive,
  as the JVM compiler does it.
- Redefining a core var is no claim, because SCI does not inline; so the model's clojure.core
  roots are fixed after the prelude.

**Laziness in v1: eager under `quiet`, and infinite seqs out of scope.**

- Lazy library functions realize their whole result at once, inside a runtime frame `quiet`.
  - A throw, a state change or output inside the frame becomes **no claim**.
  - So does a read that a later realization could see differently: a cell's value, a thread
    binding, the root of a var outside clojure.core (a lazy seq realized after an
    `alter-var-root` sees the new root on every host).
  - A pure, terminating realization gives exactly the lazy result, a `lazy` sequence (§3.2): its
    items are known, the cells that realizing it builds are the host's (S4).
- Anything whose meaning depends on *when* realization happens gets no claim:
  - which `try` catches the error (M0 `:lazyex/*`);
  - chunked effect counts (M0 `:chunk/*`).
- Infinite seqs never finish realizing. So `(range)`, `(iterate f x)`, `(repeat x)` and `(cycle c)`
  are **out of scope in v1**, including everyday uses such as `(take 5 (range))`. Their runs end
  exhausted, which is no claim.
- Real laziness is M4/M5: a `lazy` value that is a closure-backed thunk with memoization state in
  the heap, and chunk size from `Host` (§1.6).

### 1.5 State (single-threaded)

**Vars.** A world maps qualified names to cells `{root?, stamp, dynamic}`.

- `def` publishes a root with a fresh stamp (λK `publish`, `lk/world.clj:61-66`).
- Before a top-level form runs, the front end interns every name it `def`s (JVM semantics).
- A symbol that resolves to no local, var or primitive is *rejected*.
- Deref of an unbound var is no claim: the JVM returns a `Var$Unbound` object, cljs gives `nil`
  (M0 `:dyn/unbound-var`).
- Stamps are not observable to Clojure programs. They are in CljCore because Klara's premises
  attach to them (§4).

**Dynamic binding.** Installed frames in the term (§3.5). `with-redefs` goes through
`alter-var-root`, which is a publication.

**Atoms and volatiles.** A heap of cells with fresh ids.

- `compare-and-set!` compares by identity. It is no claim when the values are `=` but not provably
  the same object (M0 `:ident/atom-cas-equal-value` differs between the JVM and cljs).
- Validators and watches come in M1b. M0 `:state/atom-validator` and `:state/atom-watch` are
  common to all hosts.

**Output** (`println`, `pr`). An append-only trace, observed like M0's `:out`. **Decided (D8): not
in M1.** It comes in M2; until then printing is no claim, and M0 probes that print get no claim.

**Budget.** As λK:

- one move per reduction: beta, a let of a value, an `if` on a value, a primitive, resolving a
  global, catching, a publication, a binding install or exit, a write;
- one move to observe the final value;
- variables, literals and pushing frames are free;
- a run out of budget is `exhausted`, which the harness treats as no claim.

### 1.6 Excluded, and why

**Coverage is partial by design.** CljCore does not try to cover every edge case of every dialect.
Behaviour that is neither specified in the model nor recorded as a host choice is **no claim**: the
model promises nothing there, and no host result can contradict it. The quirks found so far are
registered in `tools/clj-hosts/QUIRKS.md`, one row each with its probes and its treatment (Host,
Oracle, Model, No claim, Host bug, Out of scope). A quirk moves from no claim to a modelled treatment
only when a use needs it. The register grows with each new probe.

| Excluded | Why | When |
|---|---|---|
| Interop beyond the primitive table | The hosts' object models are out of reach: no maintained JVM model covers `invokedynamic` (see the JVM survey). They are also the source of most host-dependent (H) rows | L6, as oracle calls with facts (klara-b2 `host.spec` shape) |
| Concurrency: refs, agents, futures, promises | Needs scheduling oracles (§3.5). cljs has none of them (M0 `:state/ref`, `:state/future`) | M5. Klara's jobs remain Klara's (§4) |
| Protocols, multimethods, records, `deftype`/`reify` | **Excluded until M4 (decided, D9).** See the note below the table | M4 |
| **Laziness and infinite seqs** | v1 realizes lazy results eagerly under `quiet`, so `(range)`, `(iterate f x)`, `(repeat x)`, `(cycle c)` and every program that consumes a prefix of an infinite seq are outside v1. Programs that depend on realization timing get no claim | M4/M5: `lazy` values as closure-backed thunks with memoization in the heap, plus `Host.chunk` |
| `eval`, in-model macros, `ns`, loading | | M3 |
| Ratios, BigDecimals, sorted collections, metadata, regexes, transients | library breadth, not evaluator structure | M2–M4 |

Why protocols, multimethods and records wait:

- They dispatch over type tags, which a core with an open class set cannot state without L6.
- Records differ even between JVM evaluators: M0 `:rec/dissoc-field` shows bb keeping the record
  type.
- SCI re-implements them as a library over vars and maps, which is how they will enter CljCore.
- Neither CljM nor λK has them.

---

## 2. Alignment: λK, Clojure, CljM

Status column:

- **S**: shared core. The construct exists in Clojure with the same meaning on λK's domain.
- **E**: a Klara extension.
- **Δn**: a delta row of §2.6.

Delta kinds:

- **P**: host-profile choice. Clojure leaves it unspecified or hosts differ, and `K` picks one
  value or one oracle.
- **O**: coarser observation. Equal under Clojure's `=`; different only through `conj`/`peek`,
  type predicates or printing.
- **R**: real difference in value.
- **r**: restriction. Klara errs or rejects where Clojure answers.
- **A**: Klara accepts more. Clojure rejects the program.

The CljM column names the `CljM.V` constructor or op (`clj_model.clj`, `clj_model/colls.clj`), or
"—".

### 2.1 Terms (`Tm`, `lk/term.clj:78-104`)

| λK | Clojure | CljM | CljCore (§3.3) | Status |
|---|---|---|---|---|
| `var i` | local symbol | a Lean bound variable | `var i` | S |
| `lit d` | literal, `quote` of data | `V` literal | `lit`/`coll`/`hmap` | S. λK cannot quote symbols or lists: Δ24 |
| `lam a b` | `(fn* [x…] b)` with one fixed arity | an inlined fn literal (second sort) | `fnv` with one `Arity` | S. An arity mismatch is `:arity` in λK and `ArityException` on the JVM; cljs pads or ignores (M0 `:arity/too-few`): Δ1 |
| `fix a b` | `(fn* f [x…] b)`; λK's `loop` expansion | `CljM.fix<k>` (`clj_model.clj:365`) | `fnv` with self | S |
| `app f as` | invocation: function position first, then arguments left to right (M0 `:order/fn-position-first`, common) | `Option.bind` chains | `app f [as…]` | S. Data is not callable, except `#'g`: Δ19 |
| `tnil`, `tcons` | argument lists | — | `List Tm` (the bridge converts) | S, an encoding only |
| `let_ e b` | `let*` with one binding | ANF `let` | `let_` | S |
| `if_ c t e` | `if` | `CljM.truthy` | `if_` | S |
| `glob g` | a var resolved at compile time and dereferenced at the call (no direct linking) | callee model or axiom | `glob` | S. Unbound: `{:error :unbound}` in λK, a `Var$Unbound` object on the JVM (Δ1). An unresolvable name is rejected by Clojure: Δ25 |
| `prim op as` | a clojure.core call at an inlined arity | op call | `prim` | S. Per-op rows in §2.3 |
| `raise e` | `throw` | → `none` | `throw_` | S with `Host.throwAny` (Δ3). Errors are data (Δ1) |
| `try_ b h` | `(try b (catch Throwable e h))`; `:default` on cljs | refused (`:try-catch`) | `try_` with one `Catch` (`all`) and no `finally` | S. λK catches every error: Δ2. No `finally`, one clause only: Δ24 |
| `perform`, `handle`, `handling` | — | — | — (λK only) | E |
| `def_ g e` | `def` | refused (`:side-effect`) | `def_` | S. λK's `def` evaluates to `nil`: Δ14. The loader's source (decision D) is E |
| `code`, `esc`, `run_`, `gvar`, `nlam`, `nfix`, `nlet`, `ntry`, `nhandle` | — | — | — | E (staging) |

Clojure forms that λK lacks all fall under Δ23/Δ24:

- multi-arity and variadic `fn*`;
- mutual `letfn*`;
- `finally` and several catch clauses;
- `quote` of symbols and lists;
- `set!`, `binding`, dynamic vars;
- `@#'g`;
- `ex-info`.

### 2.2 Values (`Datum`, `lk/data.clj:41-53`, plus closures and code)

| λK | Clojure | CljM | Status |
|---|---|---|---|
| `nil`, `bool` | `nil`, booleans | `vnil`, `vbool` | S |
| `int` (checked 64-bit, `:overflow`) | `long`; on the JVM `+ - * inc dec` throw (`Numbers.java` `addExact`, report §3.3) | `vlong` (any `Int`; out of range means a BigInt) | S. Error representation: Δ1. `(quot Long/MIN_VALUE -1)`: Δ22 |
| `str` (code points) | `String`, UTF-16 units on every host | `vstr` (Lean `String`; claims only on BMP strings) | Δ11 |
| `kw` (code points of the whole name) | a keyword with namespace and name | `vkw` (`"ns/name"`) | S for unqualified keywords; Δ12 for qualified ones |
| `vnil`, `vcons` | vectors | `vvec` | S |
| `mnil`, `mcons` (canonical order) | array map (insertion order, up to the threshold) or hash map | `vmap` (insertion order; 9+ entries tracked as unordered) | S in content. Order: Δ4 (hashed maps) and Δ9 (array maps) |
| `snil`, `scons` (canonical order) | hash sets (always hash order) | `vset` | S in content. Order: Δ4 |
| `gref g` (`#'g`) | var | — (refused as `:dynamic-var`) | S. Printing: Δ15. `@#'g`: Δ24. Comparison: Δ13 |
| closures (not data, `spec/lk.md:49-71`) | fn objects with identity, allowed in collections | second sort, refused when they escape | Δ18 |
| code values | — | — | E |
| — | lists and seqs | `vlist`, `vlseq` | λK returns vectors where Clojure returns seqs: Δ5–Δ8 |
| — | doubles, chars, symbols, BigInt, Ratio | `vdouble` (Lean `Float`), `vchar`, `vsym`; no Ratio | rejected by λK's expander (`src/README.md:116`): Δ24 |

### 2.3 Primitives (`PrimOp`, `lk/term.clj:22-37`; meaning in `lk/prim.clj:225-252`)

| λK op | Clojure | CljM | Status |
|---|---|---|---|
| `add sub mul` | `+ - *` at two arguments | `CljM.add`/`sub`/`mul` | S on ints; overflow is Δ1. `(+ nil)` is `nil` on all hosts (M0 `:bad/unary-plus-nil`), but λK expands `(+ x)` to `(+ 0 x)` (`src/README.md:112`): Δ23 |
| `quot rem` | `quot rem` | — | S. Division by zero: Δ1. `quot` of `MIN`/`-1`: Δ22 |
| `lt le gt ge` | `< <= > >=` at two arguments | `CljM.lt`/`le`/`gt`/`ge` | S on ints. Variadic forms: Δ23 |
| `eq` | `=` | `CljM.eq` | S on data. Closures: Δ18. Other arities: Δ23 |
| `compare` | `compare` | `CljM.cmpLt` (sort only) | S for the sign on same-kind scalars; otherwise Δ13 |
| `isNil isBool isInt isStr isKw isVec isMap isSet isFn isVar` | `nil? boolean? int? string? keyword? vector? map? set? fn? var?` | `CljM.nilQ`, `stringQ`, … | S. `vector?` on λK's vector results: Δ5–Δ8 |
| `count` | `count` | `CljM.count` | S. Strings: Δ11 |
| `nth` | `nth` | `CljM.nth` | S on vectors. `(nth nil i)` is `nil` on all hosts (M0 `:err/nth-nil`; `RT.java:894-896`) but `:index` in λK (`lk/prim.clj:96-101`): Δ20. Strings and lists: Δ21 |
| `get` | `get` | `CljM.get` | S on nil, maps, vectors, sets. Strings and non-collections: Δ21 |
| `assoc dissoc` | `assoc dissoc` | `CljM.assoc`/`dissoc` | S. Where a new key lands: Δ4/Δ9 |
| `conj` | `conj` | `CljM.conj1` (`colls.clj:243`: `(conj nil x)` is a list) | S on vectors, sets, and maps with a `[k v]`. `(conj nil x)` is `[x]` in λK (`lk/prim.clj:141-147`): Δ6. `(conj m m2)`: Δ21 |
| `contains` | `contains?` | `CljM.containsQ` | S. Strings: Δ21 |
| `keys vals` | `keys vals` (`RT.java:616-621`, `APersistentMap.java:150-156`) | `CljM.keys` (`colls.clj:197-200`: `nil` for an empty map) | Non-empty maps: Δ7. `{}` and `nil` give `[]` in λK (`lk/data.clj:194-197`), `nil` in Clojure: Δ10 |
| `first` | `first` | `CljM.first` | S on vectors and nil. Maps, sets, strings: Δ21 |
| `rest` | `rest` | `CljM.rest` | λK returns a vector; `(rest nil)` is `[]` (`lk/prim.clj:173-174`): Δ5 |
| `isEmpty` | `empty?` | `CljM.emptyQ` | S |
| `str` (2-ary; n-ary in the surface) | `str` | `CljM.str` | S on scalars. Collections print with map order (Δ4/Δ9), vectors for seqs (Δ5–Δ8), and `#'g` without a namespace (Δ15) |
| `subs` | `subs` | `CljM.subs3` | S on BMP strings. Bounds: Δ1 (cljs clamps: H). Non-BMP: Δ11 |
| `keyword` | `keyword` | `CljM.keyword` | S on strings and keywords. `(keyword nil)` is `nil` in Clojure **(recalled)** and `:type` in λK: Δ21 |
| `name` | `name` | `CljM.name` | S for unqualified keywords. Qualified: Δ12 (M0 `:name/basic`: `(name :a/b)` is `"b"`) |
| `vec` | `vec` | `CljM.vec` | S on vectors and nil. Order of map entries and set elements: Δ4/Δ9 |
| `not_` | `not` | `CljM.not` | S |
| `reference`, `codeOf` | — | — | E |

### 2.4 Surface and prelude (λK's expander and `prelude.lk`; these matter for unmodified Clojure)

| λK | Clojure | Status |
|---|---|---|
| n-ary `+ - * str` folds; `(+)` is 0 (`src/README.md:112`) | variadic, defined in `core.clj` | S, except `(+ nil)` (Δ23) |
| `map filter remove keep mapcat concat range take drop …` build vectors eagerly (`prelude.lk:48-80`) | lazy seqs | Δ8 (O); eagerness is Δ16 |
| `reduce` needs an init; `max`, `min`, `merge`, `update` have one fixed arity (`src/README.md:118`; `prelude.lk:37`, `:120`, `:122`) | multi-arity | Δ23 |
| `(merge nil nil)` is `{}` (`prelude.lk:122`) | `nil` | Δ17 |
| `case` without a default raises `{:error :case}` (`src/README.md:114`) | `IllegalArgumentException` | Δ1 |
| `defn` calls the global, not its own name (`src/README.md:107`) | `defn` expands to `(def f (fn …))` with an *unnamed* fn (`clojure/core.clj:332-336`: "todo - restore propagation of fn name"), so self-calls also go through the var | S: both are late-bound without direct linking |
| destructuring, `loop`/`recur`, `when`, `cond`, `->`, … | the same macros | S |
| `(:k m)` and `(get m k d)` in the surface | keyword invocation | S for a literal keyword head; other callable data: Δ19 |
| single-function `letfn` (`lk/term.clj:14`) | mutual `letfn*` | Δ24 |

### 2.5 Outcomes, configurations, worlds

| λK | Clojure / CljCore | Status |
|---|---|---|
| `Result.val` (`lk/core.clj:375`) | a returned value | S |
| `Result.err d` | a thrown exception: λK has data `{:error :k}`, Clojure has exception objects | S via `abs_K` (Δ1) |
| `Result.eff op v k` | — | E |
| `Result.exhausted` | a model artifact with no host outcome: no claim | S |
| — | no claim (CljCore) | CljCore only. λK always claims; Theorem B relates λK's claims to Clojure's |
| — | *rejected* (static error) | CljCore front end only. λK's static errors are host exceptions at expansion (`src/README.md:116`) |
| — | an oracle argument to `step` | CljCore only. `K` is one fixed oracle |
| `Config.mk w s n t` (`lk/core.clj:29-30`) | world, last stamp, counter, term | CljCore adds the heap, an allocation counter, a choice counter and the output trace (§3.5) |
| `World.bind g gen v src rest` (`lk/world.clj:37-39`) | var cell: root, stamp, dynamic flag | S for root and stamp; `src` is E (decision D) |
| `Out.call` (`lk/core.clj:54`) | a call of a var on argument values | S. It is the dispatch point; installed executables are E |

### 2.6 The delta register

Each row gives a witness, its kind and a recommendation: **change** in Klara, **record**, or
**keep** for P/O rows, which Theorem B covers.

| # | Delta | Witness (λK vs Clojure) | Kind | Recommendation |
|---|---|---|---|---|
| Δ1 | Built-in errors are data `{:error :k}` (`lk/data.clj:307-308`); Clojure throws classes such as `ArithmeticException`, `ClassCastException`, `ArityException`, `IndexOutOfBounds`, … | `(try (+ Long/MAX_VALUE 1) (catch e e))` | P | keep; `abs_K : ErrKind → Datum` |
| Δ2 | `try` catches every error | `(try (assert false) (catch Exception _ 0))`: the JVM does not catch it (M0 `:ex/assert-caught-by-exception`) | P | keep (it is `catch Throwable`) |
| Δ3 | `raise` of any datum throws that datum | `(throw 1)`: `ClassCastException` on the JVM; cljs throws `1` (M0 `:ex/throw-non-throwable`) | P | keep (`Host.throwAny`, as cljs) |
| Δ4 | Hashed maps and all sets iterate in canonical order | `(vec #{:b :a})` | P: `K` fixes the hash-order oracle (§3.5), so its order is one of the allowed ones | keep |
| Δ5 | `rest` of vectors and of nil gives vectors | `(conj (rest [1 2]) 0)`: `[2 0]` vs `(0 2)` | O | keep |
| Δ6 | `(conj nil x)` is `[x]` | `(conj (conj nil 1) 2)`: `[1 2]` vs `(2 1)` | O | keep |
| Δ7 | `keys`/`vals` of non-empty maps are vectors | `(list? (keys {:a 1}))` | O | keep |
| Δ8 | Seq-returning prelude functions build vectors | `(conj (map inc [1]) 0)` | O | keep |
| Δ9 | Small maps iterate canonically, not in insertion order (≤ 8 entries; in 1.13 keyword keys up to 64) | `(keys {:b 1 :a 2})`: `[:a :b]` vs `(:b :a)` | R: insertion order is *specified*, not an oracle choice | **open (Q1)**; the price of `=` being a congruence |
| Δ10 | `keys`/`vals` of `{}` or `nil` give `[]` | `(if (keys {}) 1 2)`: `1` vs `2` (M0 `:seqty/keys-vals-empty`) | R (truthiness) | **change** (cheap: return `nil`) |
| Δ11 | Strings are counted, indexed and compared by code points | `(count "😀")`: `1` vs `2` on all five hosts | R | **open (Q2)** |
| Δ12 | Qualified keywords: `name` returns `"a/b"`; ordering uses the full name | `(name :a/b)`: `"a/b"` vs `"b"`; `(compare :b :a/c)` | R | **change** (split the name at the reader) |
| Δ13 | `compare` is total and lexicographic, with magnitude ±1 | `(compare [2] [1 1])`: `1` vs `-1` (`APersistentVector.java:494-506` orders the shorter vector first). `(compare 1 "a")` answers in λK and throws on every host (M0 `:sorted/compare-incomparable`). `(compare "a" "abc")`: `-1` vs `-2` on the JVM hosts, `-1` on cljs/nbb (M0 `:sorted/compare-magnitude`) | R | record; change vectors to length-first (cheap) |
| Δ14 | `(def g e)` evaluates to `nil` (`lk/core.clj:390`) | JVM, bb and nbb give `#'user/g`; cljs gives the value | R | **change** to `#'g` |
| Δ15 | `#'g` prints without a namespace | `(str #'g)`: `"#'g"` vs `"#'user/g"` | R | record (λK has no namespaces) |
| Δ16 | The library is eager: an error or effect in a stage happens at the call | `(try (map f xs) (catch …))` with `f` throwing: caught in λK; in Clojure it escapes when the result is printed (M0 `:lazyex/*`) | R | keep; outside the monitored fragment |
| Δ17 | Prelude edge values | `(merge nil nil)`: `{}` vs `nil` | R | change where cheap; the full list needs an audit **(open)** |
| Δ18 | Closures are not data: `=`, `compare` and hash give `:type`, and collections cannot hold them (`spec/lk.md:49-63`) | `(= f f)`: `:type` vs `true`; `[(fn [])]` | r | record (lifting this is λK's "how it lifts", `spec/lk.md:64-71`) |
| Δ19 | Only closures and `#'g` are callable | `((identity :k) {:k 1})`, `({:a 1} :a)` | r | change in the expander and `beta` (moderate) |
| Δ20 | `(nth nil i)` is `:index` | `nil` on all hosts (M0 `:err/nth-nil`) | r | **change** |
| Δ21 | Errors on: `first`/`rest`/`nth`/`get`/`contains?` of strings, maps or sets; `get` on non-collections; `conj` of a map onto a map; `(keyword nil)` | `(first {:a 1})`, `(get 1 :a)` | r | change piecemeal |
| Δ22 | `(quot Long/MIN_VALUE -1)` is `:overflow` | JVM gives `Long/MIN_VALUE` (`Numbers.java:1987-1989`, `:553-555`: Java `/` wraps; **source-inferred, not run**) | r | record; M0 follow-up probe (Q12) |
| Δ23 | One arity per fn and no variadics; fixed-arity prelude: `=`/`<` with two arguments, `reduce` with an init, `max` with two, `update` with three, `merge` with two; `(+ nil)`; no `apply` | `(fn ([x] 1) ([x y] 2))`; `(< 1 2 3)` | r | **open (Q5)** |
| Δ24 | Forms λK rejects: multi-clause or `finally` `try`, mutual `letfn`, `quote` of symbols and lists, dynamic vars/`binding`/`set!`, `@#'g`, `ex-info`/`ex-data`, doubles, chars, BigInt, Ratio | `(try x (finally y))` | r | record; `ex-info` as data is Q4 |
| Δ25 | Unresolvable global names run, with an error at run time | `(defn a [] (b))` with no `b`: Clojure rejects it at compile time | A | keep (programs Clojure rejects are outside the theorem) |

**Counts:** P 4 (Δ1–Δ4), O 4 (Δ5–Δ8), R 9 (Δ9–Δ17), r 7 (Δ18–Δ24), A 1 (Δ25). Total 25 rows.

How the kinds enter Theorem B:

- **P rows** are fields of the `K` host record, or `K`'s choice of oracle. `ObsK` absorbs them:
  errors through `abs_K`; order because canonical order is an admissible oracle.
- **O rows** are absorbed by `ObsK`, which compares data at the level of `=`. They show only through
  non-congruent operations, which the monitor excludes:
  - `conj`, `peek`, `pop` on sequentials;
  - `list?`, `vector?`, `seq?`;
  - printing;
  - `compare`;
  - invoking a vector.
- **R and r rows** are guards of the monitor. A `K`-run that reaches one leaves the theorem's
  hypothesis.
- **A** is vacuous: Clojure's claim is *rejected*, and the theorem is about accepted programs.

The register lives in klara-lk as data: one row per delta, each with a decidable guard on primitive
arguments. The harness checks that it is complete (§7.4).

---

## 3. Shared types

The sketches below use the Ansatz DSL (`a/inductive`, `a/structure`, `a/defn`), in Klara's style
(`lk/term.clj`).

- Names live under `CljCore.`; the Clojure namespaces are `ansatz.clj-core.*`.
- As with CljM (`clj_model.clj:14-16`), the forms are generated as code and installed lazily by
  `install!`, outside the library jar's AOT path.

### 3.1 Where `Tm` is shared, and how children are typed

**Decided: option (a), separate inductives plus a bridge.** Three options were considered.

| Option | Shape | Reuse of λK's proofs | Cost and risk |
|---|---|---|---|
| **(a) Separate inductives + bridge (chosen)** | `CljCore.Tm` stands alone. In klara-lk: `coreK : Tm → Bool` (λK's fragment), a translation `ρ : Tm → CljCore.Tm` on it, and Theorem A (a simulation) | λK's 1,565 theorems stay as they are. CljCore proves its own basic metatheory; the bridge carries λK's results over | One simulation proof |
| (b) Parameterized `Tm E` | CljCore's `Tm` with an extension type `E`; λK instantiates `E` | Generic lemmas are proved once | Restates 25.6k lines and 1,565 `a/theorem`s of klara-lk; a generic `ev` with extension hooks |
| (c) One inductive, CljCore as a fragment | λK's `Tm` grows CljCore's constructors | Maximal | Breaks the layering |

Revisit (b) only at M4, and only if the bridge becomes the maintenance bottleneck.

**Decided: typed children in CljCore's own `Tm`.** `Tm` is a nested inductive:

- arguments and collection items are `List Tm`;
- an fn's arities are `List Arity`;
- catch clauses are `List Catch`;
- `finally` is `Option Tm`;
- map items are `List Entry`;
- letfn groups are `List (List Arity)`.

Chains (`tnil`/`tcons`, as λK has them at `lk/term.clj:8-9`, and as `CljM.V` has at
`clj_model.clj:33-35`) make ill-formed terms representable. Then:

- every definition grows junk cases;
- every theorem carries well-formedness hypotheses;
- the rendered rules (§5) show the encoding instead of Clojure.

Under option (a), λK keeps its chains, and the bridge maps chains to lists.

**Feasibility, and the spike that decides it.**

- What Ansatz has:
  - nested inductives (#57);
  - nested and mutual structural recursion (#469, in 0.2.677);
  - `SizeOf` for nested types (#472).

  Tests exist for lists nested twice (`test/ansatz/sizeof_nested_test.clj:20-24`,
  `test/ansatz/nested_inductive_test.clj:26-28`).
- What Ansatz lacks:
  - Records that contain `Tm` (`Arity`, `Catch`, `Entry`) make a *mutual* block with `Tm`.
  - Ansatz defines mutual blocks through `ansatz.inductive/define-mutual-inductive`
    (`src/ansatz/inductive.clj:407`). I found no `a/inductive`-level surface for a mutual block.
    (Since added: `a/mutual` over `a/inductive`/`a/structure` members, #493, which CljCore uses.)
  - The fallback for the records is nesting under `Prod`, e.g.
    `ars : List (Prod Nat (Prod Bool Tm))`. That needs no mutual block but reads worse in rendered
    rules.
- Nothing of this has been tried at λK's scale.

So S1 starts with a **1–2 day spike** (§8):

1. Define `Tm` both ways (mutual records; `Prod` nesting), with substitution, `isVal` and a few
   lemmas (substitution of a closed value, well-scopedness preservation, one `ev` case).
2. Measure elaboration and kernel-check time and the proof effort per lemma.
3. Choose. Fall back to chains only if Ansatz struggles. Either way, file what was missing as an
   Ansatz gap (for example, an `a/inductive` surface for mutual blocks).

**Decided by the S1a spike: variant (M), the mutual block `{Tm, Arity, Entry, Catch}`, with records,
not `Prod`.** Branch `clj-core/s1a-spike`, `dev/clj_core_spike/RESULTS.md`. Key numbers (fresh JVM,
minimum of 3 runs, all 23 constructors of §3.3):

| | (M) mutual block | (P) `Prod` nesting |
|---|---:|---:|
| type(s) with recursors, `below`/`brecOn`, `SizeOf`, injectivity | 1.5 s | 1.7 s |
| one 12-function `a/mutual` traversal (`subst`) | 1.5 s | 1.2 s |
| all definitions and lemmas (`subst-id`, `ws-weaken`, `ws-subst`, `isVal-lift`, β) | 17.0 s | 16.0 s |
| of which kernel | 0.9 s | 1.0 s |
| compiled `subst` on 65,536-leaf trees | 168 ms | 178 ms |

- Cost and proof effort are the same within the noise; elaboration and tactics take about 95 %, the
  kernel about 5 %. Typed children cost about 4–5× per definition over λK's chains (λK's `Tm`
  0.34 s), which is seconds for the whole term layer.
- M wins on readability: its types, equations and rules read as Clojure records (`Arity.mk n rest
  body`, `List Arity`); P reads as tuples, and pays one extra recursor motive per `Prod` level.
- Convention kept for S1b: binder offsets are added on the left, `(+ k j)`, so `k + (j + 1)` and
  `(k + j) + 1` meet under `Nat.add_assoc` and `simp_all` uses the induction hypotheses directly.
- The Ansatz gaps it found (G1–G8) and their status are listed in §8.

### 3.2 L0: atoms, kinds, names, selectors

```clojure
;; A name: the code units of a qualified symbol "ns/name"; Name := (List Nat)

(a/inductive CljCore.Atom []
  (nil)
  (bool [b Bool])
  (long [i Int])                       ; JVM: [-2^63, 2^63); JS tower: a safe integer
  (big  [i Int])                       ; 1N and promoted results (JVM only)
  (dbl  [bits UInt64])                 ; IEEE binary64 as its bit pattern (or BitVec 64)
  (char [c Nat])                       ; a UTF-16 unit (Host.charIsStr: cljs reads \a as "a")
  (str  [u (List Nat)])                ; UTF-16 code units, as all five hosts count them
  (kw   [ns (Option (List Nat))] [name (List Nat)])
  (sym  [ns (Option (List Nat))] [name (List Nat)]))

;; Iteration order: insertion (lists, vectors, seqs, array maps) or hashed (the oracle's, §3.5)
(a/inductive CljCore.Ord [] (ins) (hashed))
(a/inductive CljCore.Kind [] (list) (vec) (seq [o Ord]) (set)       ; maps are `hmap`, below
  (lazy) (cons [t Kind]) (realized))                                ; S4: the kinds of sequences

(a/inductive CljCore.ErrKind []
  (info) (arith) (type) (arity) (index) (illegalArg) (illegalState) (assertion) (unsupported)
  (npe))   ; NullPointerException: (throw nil), calling nil (§1.2); Throwable, Exception and its own selector catch it

;; catch selectors: Throwable/:default, Exception (not Error kinds), ExceptionInfo, one built-in kind
(a/inductive CljCore.Sel [] (all) (exception) (exInfo) (kind [k ErrKind]))
```

**Sequences (S4).** A sequence that is not a list has one of four kinds, told apart by what
`rest`, `seq` and `list?` give on it. The items are flat in all of them; the kind says what the
host object is.

| Kind | Host object | `rest` | `seq`, `next` (`seq` of `rest`) | `list?` |
|---|---|---|---|---|
| `seq o` | a collection's seq (`ChunkedSeq`, `IndexedSeq`, a map's seq), a rest argument | `seq` (`()` after the last, CljM decides) | itself | false |
| `lazy` | `LazySeq` of a library function (`map`, `filter`) | `lazy` | the realized cells: `seq` on the JVM, `realized` on the js hosts | false |
| `cons t` | a `Cons` cell (`cons`, `conj` onto a seq) on a tail of kind `t` | the tail: kind `t` | itself | JVM false, js true (`IList`) |
| `realized` | the cells a lazy seq's body built on the js hosts: `Cons` (an `IList`) for an unchunked source, `ChunkedCons` for a chunked one | `realized` | itself | no claim |

Without `cons t` a `Cons` cell built on a list was a seq whose rest was a seq too; every host gives
the list (`(rest (cons 1 '(2)))`). `realized` is no claim wherever it is observed (`list?`, and as
a result value), since which cells cljs builds depends on chunking, which v1 does not model
(§1.6).

**Doubles are bit patterns.**

- Lean's `Float` is opaque: it runs, but nothing can be proved about it. A `Float` field would make
  every double claim unprovable.
- With `bits : UInt64`:
  - data equality and identity are equality of bits;
  - Clojure's `=` and `<` on doubles are specified primitives over the bits (NaN, ±0);
  - rounding arithmetic, parsing and printing are no claim until an IEEE model is added. That
    model is a library of primitives; `Tm` does not change.
- At runtime the primitives may *compute* through `Float.ofBits`/`toBits`. That is implementation,
  not specification: no claim rests on `Float`.
- CljM's `vdouble [f Float]` (`clj_model.clj:41`) and `Value.vfloat`
  (`resources/ansatz/surface/core-forms.edn:16`) follow when they merge into CljCore (§3.4).

### 3.3 Terms (values are terms; typed children)

The mutual-records variant (M), as S1b implements it (`resources/ansatz/clj_core/types.edn`).

```clojure
;; mutual block {Tm, Arity, Entry, Catch} (variant M, decided by the S1a spike, §3.1): one
;; (a/mutual (a/inductive CljCore.Tm …) (a/structure CljCore.Arity …) …), Lean's mutual … end

(a/inductive CljCore.Tm []
  ;; values
  (lit    [a Atom])                          ; scalar datum
  (coll   [k Kind] [items (List Tm)])        ; list, vector, seq, set
  (hmap   [o Ord] [es (List Entry)])         ; map: insertion-ordered (array map) or hashed
  (ent    [e Entry])                         ; a map entry as a value (CljM's vment, D15)
  (fnv    [id Nat] [self Bool] [ars (List Arity)])  ; fn*; id = identity stamp (0 = unstamped)
  (grp    [id Nat] [fs (List (List Arity))] [i Nat]) ; member i of a letfn* group (a value)
  (vref   [g (List Nat)])                    ; #'g
  (cell   [id Nat])                          ; an atom or volatile (heap reference)
  (exn    [k ErrKind] [msg Tm] [data Tm] [cause Tm]) ; a thrown object (ex-info: k = info)
  ;; control
  (var    [i Nat])
  (app    [f Tm] [as (List Tm)])
  (let_   [e Tm] [b Tm])                     ; b binds 1
  (if_    [c Tm] [t Tm] [e Tm])
  (letfn_ [fs (List (List Arity))] [b Tm])   ; b and every member body bind the k members
  (glob   [g (List Nat)])                    ; a var, dereferenced when evaluated (late binding)
  (prim   [op PrimOp] [as (List Tm)])
  (throw_ [e Tm])
  (try_   [b Tm] [cs (List Catch)] [fin (Option Tm)])
  (def_   [g (List Nat)] [e (Option Tm)])    ; (def g e) / (def g)
  (setv   [g (List Nat)] [e Tm])             ; (set! g e)
  (binding_ [ps (List (Prod (List Nat) Tm))] [b Tm])   ; (binding [g e ..] b)
  ;; runtime forms
  (bound  [fr (List (Prod (List Nat) Tm))] [b Tm])     ; installed thread-binding frame
  (quiet  [b Tm]))                           ; eager realization of a lazy library result (§1.4)

(a/structure CljCore.Arity [] (n Nat) (rest Bool) (body Tm))   ; body binds self/group + n + rest?
(a/structure CljCore.Entry [] (k Tm) (v Tm))
(a/structure CljCore.Catch [] (sel Sel) (h Tm))                 ; h binds 1
```

**Binding structure.** De Bruijn; the last parameter is index 0, as in λK
(`lk/term.clj:63-77`).

| Where | `body` binds |
|---|---|
| `Arity` in `fnv _ self ars` | `n + (rest ? 1 : 0)` parameters, and above them the function itself when `self` |
| `Arity` in a group (`grp`, `letfn_`) | the k members, then the parameters |
| `let_ e b` | 1 in `b` |
| `Catch` | 1 in `h` |

Substitution, well-scopedness and the other traversals are each **one `a/mutual` block with a
function per container type** (`Tm`, `Arity`, `Entry`, `Catch`, `List Tm`, `List Entry`,
`List Arity`, `List (List Arity)`, `List Catch`, `Option Tm`, `List (Prod (List Nat) Tm)`,
`Prod (List Nat) Tm`), or for the part of them a traversal visits. That is Lean's structural form
for nested types. Recursion "through `List.map`/`List.all`" is not structural, in Lean as in Ansatz
(gap G8, §8).

**Values.**

- `isVal t` holds for `lit`, `fnv`, `grp`, `vref` and `cell`.
- It holds for `coll`, `hmap`, `ent` and `exn` when every part is a value (`isValL`, `isValEs`:
  the block's functions for `List Tm` and `List Entry`).
  As in λK, valuehood of collections is recursive (`lk/term.clj:109-112`).
- `isData t` holds for values built only from `lit`, `coll`, `hmap`, `ent` and `vref`.
- `CljM.V` and λK's `Datum` embed into data (§3.4).

**Closure identity by activation stamps** (decided, D10).

- In λK a `lam` is a value, and a step never allocates. CljCore keeps both properties and adds
  identity at no extra move.
- When a body is *instantiated*, each `fnv 0 …` or `grp 0 …` node in it gets a fresh id:
  - in the beta move, because `inst` takes and returns the allocation counter;
  - by the loader, for a top-level form.

  Nodes inside nested fn bodies are stamped later, when those bodies are instantiated.
- Loops are self-applications, so each iteration is a new beta. Within one activation, a `fn*` node
  is therefore evaluated at most once, and "one object per evaluation of `fn*`" holds.
- This matches the hosts:
  - `ObjExpr.emit` runs `new` on every evaluation (`Compiler.java:5607-5631`);
  - M0 `:eq/fn-identity` and `:ident/fn` are common to all five hosts.
- In the model:
  - `=` and `identical?` on closures compare ids;
  - `hash` of a closure is no claim;
  - Theorem A compares terms up to `erase`, which resets ids to 0.
- Whether cljs ever reuses a function object for a closure-free `fn*` is an M0 follow-up probe
  (Q12). If it does, equality of closures with distinct ids becomes no claim.

### 3.4 Universes

Ansatz has three universes for Clojure data. They have three jobs and are deliberately **not
merged**.

| Universe | Where | Shape | Job |
|---|---|---|---|
| DSL `Value` | `src/ansatz/surface/data.clj`; constructors in `resources/ansatz/surface/core-forms.edn:6-17` | 11 constructors, cons-cell style. Maps are entry chains in which `assoc` prepends and shadows (`data.clj:13-16`). Lean `String`, unbounded `Int`, `vfloat` over `Float`. Every operation is total | A Lean type for dynamic data inside typed `a/defn` code. It keeps **Lean's** meaning. `a/defn` stays a restricted DSL that maps directly to Lean types |
| `CljM.V` | `src/ansatz/clj_model.clj:36-52` | 15 constructors, chains, `Option`-valued operations (none = no claim) | The meaning of **clojure.core operations on data**, per function, for JVM 1.12 |
| `CljCore.Tm` | this note | values are terms (§3.3) | The meaning of **whole programs** |

Four normalizations connect them:

1. **A proved embedding chain**, in one namespace, `ansatz.clj-core.embed`:

   ```
   ιV : Value → CljM.V      with  πV : CljM.V → Option Value
   ιM : CljM.V → Tm         with  πM : Tm → Option CljM.V
   round trips:  πV (ιV v) = some v   (under the conventions of item 4)
                 πM (ιM x) = some x   (x well formed: proper chains, no duplicate keys)
   ```

   - `ιV`/`πV` already exist as the boundary codecs that `a/foreign ^:model` uses for `Value`
     arguments: `CljM.ofValue` and `CljM.toValue?` (`src/ansatz/clj_model/boundary.clj:120`,
     `:145`; described at `:27-30`). Their round trips are tested, not proved; the proofs move into
     `embed`.
   - `ιM` maps CljM's constructors as follows. It is total on well-formed `V`.

     | `CljM.V` | `Tm` |
     |---|---|
     | `vlong i` | `long i` in range; `big i` outside it (CljM folds both: `clj_model.clj:40`) |
     | `vlseq o items` | `coll (seq (if o ins hashed))` |
     | `vmap` | `hmap ins` up to the host's array-map threshold, `hmap hashed` above |
     | `vset` | `coll set` |
     | chains | lists |
     | `vstr`/`vkw`/`vsym` | encoded to UTF-16 with the namespace split off |

   - **Map entries** (D15, Q14 resolved in S4). A map entry is its own value in both universes:
     `ent e` in `Tm`, `vment k v` in `CljM.V` (its 16th constructor). `ιM (vment k v)` is
     `ent (Entry.mk (ιM k) (ιM v))`, `πM (ent e)` is `vment` of the converted parts, and `wfM`
     admits `vment` in value position; the round trip `πM ∘ ιM` covers it (`piM_iotaM_all`
     gained the case). Iterating a map yields entries in both: CljCore at the term level (`seq`,
     `first`, `rest`, `next` and `cons` onto any map never go through CljM), CljM in
     `CljM.entriesC`. Every CljM operation that does not name `vment` treats it as the vector
     `[k v]` (the match generator `vm` gives it the `vvec` arm), which is what every host does:
     an entry is a 2-vector to `=`, `conj`, `assoc` (both give a vector), `nth`, `get`, `count`,
     invocation and the type tests. The operations that tell them apart are `key`, `val`,
     `map-entry?`, `find` (which gives an entry) and `empty` (nil for an entry). They are CljM
     operations (`CljM.key`, `CljM.val`, `CljM.mapEntryQ`, `CljM.findV`, `CljM.empty`) and
     CljCore primitives on terms (an entry may hold a closure), the latter tested against the
     former on closure-free inputs. At the `Value` boundary an entry is the 2-vector.

   - λK's data enters through a separate `ιK : Datum → Tm`, which belongs to the bridge in
     klara-lk (§4.2).
2. **The `a/defn` contract as a theorem schema over the chain.** Let `f` be an accepted `a/defn` at
   types `T… → R`, with the boundary codecs `enc_T`
   (`boundary.clj` G1/G2 codecs, `doc/clojure-semantics.md` §3):

   ```
   ∀ x…, CljCore.run jvm112 or k (callForm (source f) (ιM (enc_T x))…) = val v
         →  v = ιM (enc_R (f x…))            -- for every oracle `or` and budget k
   ```

   That is: wherever CljCore makes a claim about `f`'s Clojure source, the claim is the embedding of
   the Lean `f`'s result. Today the conformance table checks this square by testing
   (`doc/clojure-contract.md`). Spellings the DSL refuses mark exactly where the two meanings would
   differ; Nat subtraction (`:nat-sub-may-be-negative`, `doc/clojure-semantics.md` §1) is an
   example. The schema becomes a per-definition theorem in M2.
3. **CljM is absorbed into CljCore over time.**
   - M2: an adequacy theorem relates the two (§6).
   - M4: CljM's operations become the JVM-1.12 primitive layer, and `CljM.V` becomes data in `Tm`,
     or a thin view with the proved embedding.
4. **Conventions, stated as preconditions of the embedding theorems.**
   - **Strings.** `Value` and CljM use Lean `String`, so `count` counts code points. Every Clojure
     host counts UTF-16 units, so the two differ on non-BMP strings.
     - `Value` keeps Lean's choice. The DSL contract must refuse or handle non-BMP strings.
     - CljM's string operations claim only on BMP strings (`colls.clj:21-23`). Whether its `count`
       actually answers none on a non-BMP string is **unverified**; this is an M0 follow-up
       (contract rows with non-BMP inputs, Q12). If it claims a code-point count, CljM must answer
       none there or switch to UTF-16.
     - The round trips hold for all strings. Agreement of operations needs BMP strings.
   - **Numbers.** `Value` has unbounded `Int`. CljM and CljCore have longs that overflow; CljCore
     keeps BigInt as a separate atom. `ιV (vint i)` is a long only in range. An operation that
     overflows is no claim in CljM and throws in CljCore, while `Value` keeps computing.
   - **Map order.** `Value` maps have no iteration order.
     - `ιV` yields insertion-ordered maps only where Clojure keeps them (at or below the host's
       array-map threshold).
     - Above the threshold, `ιV` yields `hashed` maps, whose order is the oracle's.
     - The threshold is the host's (`Host.arrayMap`, §3.6). As built, the copies in `embed.edn`
       (`mapOrd`), `prims.edn` (`arrayMapOf`), the front end (`map-ord`) and CljM still hard-code
       8, which is right for the four profiles; a jvm113 profile has to take it from the Host.
     - `πV` answers none for hashed maps whose order would become visible. `CljM.toValue?` already
       does this for maps over 8 entries and sets over 1 element (`boundary.clj:29-30`).
   - **Doubles.** `Value.vfloat` and CljM's `vdouble` hold Lean `Float`; CljCore holds bits
     (§3.2). The embeddings convert with `Float.toBits`, which is executable. Its round trip cannot
     be proved, because `Float` is opaque. So the round-trip theorems exclude doubles until `Value`
     and CljM carry bits.

### 3.5 Configurations, oracle, outcomes, run

```clojure
(a/structure CljCore.VarCell [] (root (Option CljCore.Tm)) (stamp Nat) (dynamic Bool))
(a/inductive CljCore.World [] (empty) (bind [g (List Nat)] [c VarCell] [rest World]))
(a/inductive CljCore.Heap  [] (empty) (cell [id Nat] [vol Bool] [v Tm] [rest Heap]))

;; The oracle: every choice Clojure leaves unspecified; every oracle is valid by construction.
;; A hashed collection iterates in its insertion order stably sorted by its keys' positions (a
;; stable sort is a permutation); a literal's order is a permutation chosen by an index (mod n!,
;; R5RS §7.2's permute/unpermute).
(a/structure CljCore.Oracle []
  (hashOrder (=> Tm Nat))     ; a key's position in hash iteration order (a map's key, a set's element)
  (litOrder  (=> Nat Nat)))   ; evaluation order of a hash-ordered literal's parts, by choice counter
  ;; later: scheduling (M5)

;; world, last stamp issued (λK's s), heap, allocation counter (closure and cell ids),
;; choice counter, output trace (newest first), term
(a/inductive CljCore.Config []
  (mk [w World] [s Nat] [h Heap] [a Nat] [q Nat] [out (List Tm)] [t Tm]))

;; one-step outcome of a term (cf. λK's Out, lk/core.clj:46-54)
(a/inductive CljCore.Out []
  (val)
  (next  [a Nat] [q Nat] [e Tm])               ; a step, with the counters after it
  (pub   [g (List Nat)] [v Tm] [k Tm])         ; def / alter-var-root: publish v as g's root
  (setd  [g (List Nat)] [v Tm] [k Tm])         ; set!: caught by the innermost `bound` frame for g
  (store [id Nat] [v Tm] [k Tm])               ; reset! / vreset!
  (alloc [vol Bool] [v Tm] [k Tm])             ; atom / volatile!
  (emit  [s Tm] [k Tm])                        ; output (M2; until then printing is noClaim)
  (thrown [x Tm])
  (noClaim)
  (wrong)                                      ; a free variable: excluded by well-scopedness
  (call  [g (List Nat)] [v Tm] [as (List Tm)] [F (=> Tm Tm)]))  ; a var call (λK's dispatch point)

(a/inductive CljCore.Result [] (val [v Tm]) (thrown [x Tm]) (noClaim) (exhausted))
(a/inductive CljCore.Move   [] (go [c Config]) (halt [r Result]))

(a/defn ev   [H :- Host, or :- Oracle, w :- World, h :- Heap, dyn :- (List (Prod (List Nat) Tm)),
              qt :- Bool, a :- Nat, q :- Nat, t :- Tm] Out ...)   ; qt: inside `quiet`
(a/defn move [H :- Host, or :- Oracle, c :- Config] Move ...)          ; settle, as lk/core.clj:385-397
(a/defn step [H :- Host, or :- Oracle, c :- Config] (Option Config) ...)
(a/defn run  [H :- Host, or :- Oracle, fuel :- Nat, c :- Config] Result ...)  ; as lk/core.clj:408-411

;; the relational reading (a host run that hits a resource limit is outside it, §3.7)
(a/defn Allowed [H :- Host, c :- Config, r :- Result] Prop
  (Exists (fn [or :- Oracle] (Exists (fn [k :- Nat] (= Result (run H or k c) r))))))
```

**Oracles.**

- **Hash order is a function of the keys**, not a fresh choice per traversal. `hashOrder` gives
  each key (a map's key, a set's element) a position, and a hashed collection iterates in its
  insertion order (the list order of `es`) stably sorted by its keys' positions. So `(= (seq m)
  (seq m))` stays true, the same map iterates the same way every time, and equal collections
  whose keys have distinct positions iterate alike whatever their insertion history, as on every
  host (M0 `:hord/*`). Keys of equal position are a collision group and keep their insertion
  order, as `PersistentHashMap`'s collision nodes do (M0 `:hord/str-collision-20`: `"Aa"` and
  `"BB"`). A HAMT orders distinct hashes by their 5-bit chunks, a total order independent of the
  other keys, so a position per key describes every host's order.
- The order applies where a map or set is iterated: `seq`, `first`, `rest`, `next`, and `cons`
  onto one. cljs and nbb back a set of at most 8 elements by an array map (insertion order, which
  a set literal read by the JVM reader does not keep), so the js profiles claim no order for those.
- **Order of evaluating a hash-ordered literal.** Where `Host.arrayMap` says a map literal is
  hashed (9+ entries), the JVM evaluates its entries in the hash order of the read map (report
  §3.1); a set literal is always a hash set, so its elements too. The model takes that order from
  `litOrder` at the choice counter `q`.
- **What the oracle replaces.** A precise set ("some permutation of these entries") replaces the
  former blanket no claim on hash order and on large map literals.
- **What stays no claim.** Behaviour the model does not track at all: identity of data, compiler
  paths, unspecified operations on doubles.
- **Laziness.** Eager under `quiet` (§1.4).
- **Resource limits** are outside `Allowed` (§3.7).

**`ev`, frames and outcomes.**

- **`ev`** re-traverses from the root, as λK's does (`lk/core.clj:323-369`). On the way down it
  carries:
  - the dynamic environment `dyn`, extended at each `bound` frame (as λK threads the stage level
    `l`);
  - whether it is inside `quiet` (`qt`), where reads a later realization could see differently
    are no claim (§1.4);
  - read access to `w` (globals) and `h` (derefs).
- **Dynamic vars.** `glob g` with `g` dynamic reads the innermost binding in `dyn`, else the root.
  A closure created inside `binding` and called outside it sees the root
  (M0 `:dyn/binding-not-captured`): the frame lives in the term, not in the closure.
- **State changes** are outcomes with a continuation `k`. They pass frames through the frame
  function, as `pub` does in λK (`lk/core.clj:62-71`):
  - `bound` intercepts `setd` for its vars;
  - `quiet` turns every state change, `thrown` and `emit` into `noClaim`, and a value leaves it;
  - `try_` passes them through;
  - `settle` applies them at the root:
    - `pub` with stamp `s + 1`, exactly as λK (`lk/core.clj:390`);
    - `setd` at the root follows `Host.setRoot`;
    - `store` and `alloc` act on the heap;
    - `emit` appends to `out` (M2; until then no claim).
- **`noClaim` is absorbing.** It passes `try_` and `finally` untouched.
- **Moves** follow §1.5. Stamping is part of the beta move.

**Outcomes.**

- **Loader.** Runs top-level forms in order. For each form it interns the names, marks the
  `^:dynamic` ones dynamic (the compiler does both at analysis), stamps the `fnv` nodes, and runs
  the form.
- **Outcome of a program.** Either `rejected r` from the front end, or a `Result` plus the final
  `Config` from the run, for a given oracle. There is no effect outcome; λK adds `eff`.

### 3.6 Host record

```clojure
(a/structure CljCore.Host []
  (tower      Tower)                         ; jvm | js
  (charIsStr  Bool)
  (arrayMap   (=> Nat (=> Bool Bool)))       ; (entries, all keys keywords) → stays an array map
  (hashOrd    HashOrd)                       ; any (quantified by the oracle) | fixed (a profile's order)
  (prims      (=> PrimOp (=> (List Tm) PrimRes)))
  (throwAny   Bool)
  (catches    (=> Sel (=> ErrKind (Option Bool))))
  (defValue   DefVal)                        ; var | value | nil
  (setRoot    SetRoot)                       ; set! outside binding: throws | sets root
  (bindNonDyn Bool)
  (arityCheck Bool)                          ; JVM throws ArityException; cljs pads (no claim)
  (staticReject Bool)                        ; compiling hosts reject non-tail recur; SCI does not (D11)
  (directLink Bool)                          ; false: late binding; true: redefinition is no claim
  (chunk      Nat))                          ; 32 (with laziness, M4/M5)
```

**`hashOrd` becomes a constraint on the oracle.**

- A conforming host has `any`. Its claims are then the outcomes allowed by every hash-order oracle:
  its order is unspecified.
- A profile that fixes an order (Klara's `K`: canonical sort by λK's `cmp`, `lk/data.clj:94-112`)
  has `fixed f`. Its runs use only oracles with `hashOrder = f`. That set is a subset of any
  conforming host's allowed oracles, which is why Δ4 is a P row.

| Field | jvm112 | jvm113 | bb | cljs | nbb | K (Klara, in klara-lk) |
|---|---|---|---|---|---|---|
| `tower` | jvm | jvm | jvm | js | js | jvm (checked; primitives refuse doubles and BigInt) |
| `charIsStr` | false | false | false | true | true | — (no chars) |
| `arrayMap n kw` | n ≤ 8 | per operation, not a function of the final map (below); interim: n ≤ 8, and no order claim for 9–64 entries | n ≤ 8 | n ≤ 8 | n ≤ 8 | never (all maps hashed) |
| `hashOrd` | any | any | any | any | any | fixed: canonical (λK `cmp`) |
| `prims` | CljM ops through the embedding, plus throw refinements | as jvm112, but `merge`/`select-keys` on non-maps are no claim (M0's 1.13 rows) | = jvm112 (0 of 3066 contract instances differ, M0) | js column (numbers, equality) | = cljs | λK `primApply` through `ιK` (`lk/prim.clj:225-252`) |
| `throwAny` | false | false | false | true | true | true |
| `defValue` | var | var | var | value | var | nil (Δ14) |
| `setRoot` | throws | throws | throws | sets | sets | — (no dynamic vars) |
| `bindNonDyn` | false | false | false | true | false (SCI checks the flag) | — |
| `arityCheck` | true | true | true | false | false | true |
| `staticReject` | true | true | false | true | false | true (expander) |

**The array-map rule is a known gap for 1.13.** Clojure 1.13 decides per operation:
`PersistentArrayMap.assoc` stays an array map while the added key is a keyword and the array
holds fewer than 64 entries, creation (`canBePAM`) requires the keys after the 8th to be keywords,
and transients still promote at 8 (master `2cea6925`), while alpha11 keeps a 64-keyword `into`
an array map (M0 `:order/kw-map-into-64`). So `(assoc (zipmap (range 8) (range 8)) :k 8)` is a
9-entry array map with mixed keys, which no function of `(entries, all keys keywords)`
describes. Until `arrayMap` becomes a per-operation field, a jvm113 profile treats maps of 9–64
entries as hashed: no order claim, which is sound, since the oracle can produce insertion order.
The threshold comes from the Host; the copies of 8 in the code (§3.4 item 4) are right for the
four profiles built.

**Hashing.**

- The `hash` primitive is part of `prims`.
- String, keyword and symbol hashes agree on all hosts; number hashes do not (M0 `:hash/*`).
- Hash *order* stays an oracle choice on conforming hosts even where M0 saw it agree, because it is
  undocumented.

**Conforming hosts** are the five `Host` instances above, each validated against its real host by
the harness (§7). The theorems quantify over these instances.

### 3.7 Observation relations

**`ObsC`: Clojure's relation (fine).**

- For one program and one oracle, results are compared by equality of *claims*.
  `claimOf : Result × out → Claim` is M0's normal form
  (`tools/clj-hosts/src/clj_hosts/norm.cljc`, ns doc):
  - values as kind-tagged EDN: lists, vectors and seqs are distinct; numeric category and
    char-vs-string are kept;
  - closures as `[:fn]`; vars by name;
  - throws by kind; ex-info by message and data;
  - the output trace.
- Across oracles, a host outcome **conforms** when some oracle produces a result with the same claim
  (`Allowed`, §3.5).
- **Resource limits.** A host run that hits a resource limit (stack, heap), **even if the program
  catches the error**, is outside the claim. The model has no resource bound: given enough moves it
  computes the value, so `Allowed` contains outcomes that a host with a finite stack does not
  produce (every host turns deep recursion into a catchable error: `(try (deep 1000000) (catch
  Throwable _ :overflow))` is `:overflow` on all five, `17-review-resource.cljc`). The theorems
  carry "the host run hits no resource limit" as a hypothesis. The harness cannot see a caught
  resource error, so a probe that catches `Throwable` (`Error`, `:default`) around unbounded
  recursion is a blind spot.
- Maps and sets inside a value are compared without order. Order is observed only through
  operations, whose results the oracle fixes.
- A program is a sequence of top-level forms, observed form by form.
- `exhausted` and `noClaim` claim nothing.

**`ObsK`: Klara's relation (coarse).** It relates a `K`-result to an `H`-result for the same
oracle:

| `K` result | `H` result | Related when |
|---|---|---|
| any | `noClaim` or `exhausted` | always |
| a value | a value | the values are `≈`-related (below) |
| a throw | a throw | the kinds are equal under `abs_K`, and ex-info data are `≈`-related |
| otherwise | | never |

- `≈` is Clojure's `=` on data: sequential kinds are identified, and maps and sets are compared
  without order.
- On closures, `≈` is the congruence `R≈`: the same term up to `≈` on data leaves and erased ids.
  This implies λK's application-based `AgreeD` (`lk/obs.clj:211-215`).
- Budgets are related existentially (`BSim`), as in λK's `Agree` (`lk/obs.clj:201-217`,
  `spec/lk.md:258-262`).
- The final world, stamps and counters are not observed.

**Lemma: `ObsC ⊆ ObsK`** on the same host and oracle.

**Visible operations.** These are the eliminations under which `≈` is a congruence:

- `=`, `count`, `get`;
- `nth` on sequentials;
- `seq`/`first`/`next`;
- `contains?`;
- `assoc`/`dissoc` on maps;
- arithmetic;
- truthiness (except at Δ10);
- applying closures.

The non-congruent operations are listed in §2.6.

---

## 4. λK on top of CljCore

### 4.1 The layering

```
Klara (klara-lk)   λK = CljCore core fragment + Ext       ┐  Admit, checker/certificates/laws, specs,
                   (perform/handle, code/esc/run,         │  ANF + leave, jobs + accounts, sources,
                    jobs, reference/code-of)              │  canonical order, profile K, delta register,
                   ObsK = Agree                           ┘  Theorem A, K-side of Theorem B
                        │ depends on (one-way)
Ansatz             CljCore: Tm, Host, Oracle, ev/step/run, big-step, front end, prelude,
                   host instances, embeddings (Value → CljM.V → Tm), basic metatheory,
                   generic budgeted observation, ObsC, host-refinement theorem
                        │
                   CljM (JVM-1.12 primitive layer, translator) ── adequacy (M2)
```

### 4.2 The bridge theorems

**Theorem A** (klara-lk, namespace `klara.lk.cljcore`).

- `coreK t` holds when `t` uses none of `perform handle handling code esc run_ gvar` or the
  n-forms, and no `reference`/`code-of` primitive.
- `ρ : Tm → CljCore.Tm` turns λK's chains into lists:

  | λK | CljCore |
  |---|---|
  | `tcons` chains | `List Tm` |
  | `lam a b` | `fnv 0 false [⟨a, false, b'⟩]` |
  | `fix a b` | `fnv 0 true [⟨a, false, b'⟩]` |
  | `lit d` | `ιK d` |
  | `raise` | `throw_` |
  | `try_ b h` | `try_ b [⟨all, h⟩] none` |
  | `def_ g e` | `def_ g (some e)` |
  | others | their namesakes |

- Statement, for every configuration `c` in `coreK`:

  ```
  ∀ k, erase (ρR (run k c)) = erase (CljCore.run K canon k (ρC c))
  ```

  `canon` is `K`'s fixed hash-order oracle.
- **Proof.** A per-constructor simulation. The prim case holds by definition, because `K.prims` is
  `primApply` through `ιK`.
- **Move counts** should match: both semantics charge the same moves, and stamping is free. If
  alignment fails (risk R5), the fallback is an `Agree`-level statement.

**Theorem B** (host refinement).

*Generic part, in Ansatz.*

- **Setup.**
  - `H1` and `H2` are hosts; `or` is an oracle admissible for both.
  - `R` is a relation on values, preserved by the shared evaluator's control: truthiness,
    callability, arity selection and instantiation.
- **Lock step.** Then the two runs move in lock step: the same moves and frames, with `R`-related
  leaves.
- **Statement.**

  ```
  the Mon(H1,H2,R)-run passes  →  ∀ k, ObsR (run H1 or k c) (run H2 or k c)
  ```

  The premise holds when each primitive call on `R`-related arguments either gives `R`-related
  results, or `H2` answers `noClaim`, or the monitor stops.
- **The monitor** is a host transformer `mon H1`. It answers a distinguished `outside` where a
  primitive's arguments hit a delta guard, or where a non-visible operation meets values on which
  `R` is not equality.

*Klara instance, in klara-lk.*

- `H1 = K`, `or = canon`, `R = R≈`, and `H2` ranges over the conforming instances.
- `canon` is admissible for every conforming host, because they have `hashOrd = any`. So the
  `H2`-run with `canon` is one of `H2`'s allowed outcomes.
- The obligations are one lemma per visible primitive, outside the Δ guards.

**Composition.** For a Clojure program `p` in λK's image whose `K`-run passes the monitor:

1. Klara's evidence gives `Admit` (`lk/obs.clj:495-499`).
2. Installation (`Compose.agree`, `lk/compose.clj:463`) and the leave theorems (`Leave.reach`,
   `lk/leave.clj:964`; `Leave.resume`, `:1163`) relate the JIT'd run to λK's reference run of
   `ι p`.
3. Theorem A turns that run into `K`'s run of `p`.
4. Theorem B relates it by `ObsK` to an allowed outcome of every conforming host.

Still to prove: `Agree ; ObsK ⊆ ObsK` on the `K` side, and the extension from one top-level form to
whole programs.

### 4.3 How λK's metatheory carries over

| λK result | Carries over as | Where it lives |
|---|---|---|
| Determinism, preservation, progress, safety, fuel monotonicity (`lk/props.clj:52`, `:712`, `:749`, `:793`, `:889`) | Re-proved for CljCore in the same shape, per oracle. Determinism is free | Ansatz |
| Context lifting `lift-step`/`lift-star` (`lk/lift.clj:183`, `:192`) | Re-proved for CljCore frames, adding `bound` and `quiet` | Ansatz |
| Budgeted observation `runEnd`, `BSim`, `Obs`, `AgreeD`, `Agree` with refl/symm/trans (`lk/obs.clj:44-330`); simulations (`lk/congr.clj:336`) | **Move into Ansatz** as a library generic over configuration, move and head types. λK may adopt it later | Ansatz (S5 or M2) |
| `Agree`, `Admit`, `Exec`, premises, `World.transfer` (`lk/obs.clj:463-777`) | Unchanged; transported by Theorems A and B | klara-lk |
| Congruence and frames (`lk/congr.clj:500`, `:521`, `:696`); the gaps (`:826`, `:873`, `:918`) | Unchanged. Theorem B needs only `R≈`'s lock-step congruence | klara-lk; `R≈` in Ansatz |
| ANF and leave (`lk/anf.clj:579`, `:1168`; `lk/leave.clj:964`, `:1066`, `:1128`, `:1163`) | Unchanged. They apply to `ι p` | klara-lk |
| Fragments (`lk/fragment.clj:425`, `:872`) | Unchanged. The pattern is reused for a static monitor condition `kvis` | klara-lk |
| Checked long arithmetic and denotations (`lk/data.clj:127-139`; `lk/denote.clj:205`, `:402`) | **Move into Ansatz** as the JVM tower's long arithmetic; λK imports it | Ansatz (M2) |
| Printing (`lk/data.clj:277-302`) | CljCore has its own printer over `Tm`; λK keeps its own | both |
| Canonical order (`lk/data.clj:94-112`, `lk/order.clj:317`) | Stays: it is `K`'s fixed oracle | klara-lk |
| Sources and decision D (`lk/source.clj:120`, `:241`); jobs (`lk/jobs.clj:203`, `:434`) | Extensions; stay | klara-lk |

### 4.4 Migration order (klara-lk green at every step)

Every step leaves these passing: `clojure -M:formal:test-formal`, `clojure -M:test` and
`clojure -M:formal:differential` (`src/README.md:14-26`).

| Step | Change | Impact on klara-lk |
|---|---|---|
| K0 | CljCore is built and released in Ansatz (M1a and M1b: S1–S5) | none: klara-lk pins 0.2.686 |
| K1 | klara-lk bumps the pin | the usual migration cost (cf. 0.2.686) |
| K2 | `klara.lk.cljcore`: `coreK`, `ρ` (chains to lists), `ιK`, profile `K`, and an *executable* Theorem A: a differential over `gen.clj` programs with the extension forms off, plus `order-program` | additive |
| K3 | The `klara` pseudo-host on the M0 corpus; the delta register as data | additive |
| K4 | Theorem A proved; Theorem B's obligations for a first subset of primitives | additive |
| K5 (optional, M4+) | Adopt the generic observation library and the shared long arithmetic | refactors under the same public names |

---

## 5. Semantics styles and presentation

### 5.1 The styles and their roles

**Small-step `step`/`run` is the reference.**

- It is executable under a fixed oracle.
- The harness checks it against the real hosts.
- Klara's CEK machine is checked against it (through λK and Theorem A).
- The other styles are proved equivalent to it, never the other way round.

**Big-step, clocked.**

- An inductive relation `c ⇓[or] o` (a configuration evaluates to an outcome, for oracle `or`),
  and a fuel-indexed evaluator `eval n c`. This is clocked semantics in the style of Owens et al.,
  "Functional Big-Step Semantics", ESOP 2016, as CakeML uses it.
- The theorems:

  ```
  c ⇓[or] o  ↔  ∃ n, run H or n c = o            -- for o ≠ exhausted
  eval n c = o, o ≠ exhausted  →  ∀ m ≥ n, eval m c = o
  ```

- Divergence means `exhausted` at every fuel. A coinductive big-step for divergence can come later.
- The rules are written as Clojure readers expect: one rule per special form, premises for
  subterms.

**Denotational.**

- A monadic translation `⟦·⟧ : Tm → Env → M Outcome` into Lean's own type theory, in Moggi's style
  (a shallow embedding).
- `M` combines:
  - `Except` for throws;
  - state over world and heap, with allocation;
  - fuel, or a delay monad;
  - a reader for the oracle.
- Adequacy is proved against `run`:

  ```
  ⟦t⟧ ρ run with fuel n = run (subst ρ t) with matching fuel
  ```

- CljM's translator already produces such a shallow denotation, one Lean function per Clojure
  function. M2's translator adequacy (§6) is therefore the adequacy theorem between the
  per-function denotation and the evaluator. The two efforts merge.
- **Meta-logic.** CIC is total and needs strict positivity, so the reflexive domain
  `V ≅ V → M V` is not an inductive type. The options:
  - **Syntactic closures**: closure values carry their term and environment, as in Reynolds'
    definitional interpreter. This is our choice. It is executable and needs nothing beyond CIC.
    The cost is compositionality at function bodies.
  - **Mathlib's ωCPO machinery** (`Part.fix`, `Computation`): a noncomputable Scott-style model,
    as an optional later step.
  - **Step-indexed models**: Klara's `Agree k` (`lk/obs.clj:211-217`) already is one.

  Full abstraction is not a goal.
- **Direct style is enough.** Clojure has no `call/cc`, so exceptions plus state suffice.
  Continuations enter only with Klara's handlers, in λK.

### 5.2 Rendering from the mechanization

Figures are generated from the kernel definitions, not written by hand:

- each constructor of an inductive relation becomes an inference rule: Prop arguments are premises,
  the index is the conclusion;
- each arm of `⟦·⟧` becomes an equation;
- names are recovered from de Bruijn indices (by binder hints, as λK's term data names binders by
  depth, `lk/prim.clj` ns doc).

The output is LaTeX and Markdown. The figures in a paper are therefore exactly what is checked. The
approach is Ott-like, but the source is the mechanization, not a separate specification. Typed
children (§3.1) are what make the rules read as Clojure rather than as an encoding.

### 5.3 Public target: "Clojure Core Semantics"

A short document in the spirit of R5RS §7:

- core syntax;
- big-step rules;
- denotational equations;
- a table of unspecified and host-dependent behaviour, taken from M0's matrix and the `Host`
  instances.

It is backed by two things:

- the mechanization, re-checkable by Lean's kernel through Ansatz's export;
- the conformance harness.

The framing is **descriptive, not prescriptive**:

- Clojure has no standard. CljCore describes the common behaviour of conforming dialects, with one
  `Host` profile each, versioned against releases.
- It does not propose changes to what any dialect does.

Members of the Clojure community have asked for big-step and denotational semantics for Clojure,
like Scheme's formal semantics. The uses named are reasoning about Clojure programs, education, and
a foundation for programming-language research on the Clojure ecosystem; this document is meant to
serve them. Once it stands on its own, CljCore may move to its own repository that depends on
Ansatz (Q10).

### 5.4 Order of work

1. Fuel-indexed big-step and its equivalence with small-step (M1b, S5).
2. The denotation and its adequacy, merged with M2's translator adequacy.
3. The renderer and the public document (M2).
4. Optionally, the ωCPO model.

---

## 6. CljM and CljCore

**Roles.**

- CljM stays the *specialized, proof-friendly* view: a shallow denotation per function, with the
  `:tested → :proved → :ported` ladder and the `clj_model` simp set
  (`doc/clojure-semantics.md` §§2–4).
- CljCore is the reference. §3.4 states how their universes relate and how CljM is absorbed.

**CljM ops are the JVM-1.12 primitive layer.**

- `jvm112.prims op as` converts the arguments with `πM`, applies the CljM op, and converts the
  result back with `ιM`:
  - `some v` becomes `ok (ιM v)`;
  - `none` becomes `noClaim`.
- **Throw refinements.** CljM's `none` conflates "throws" and "no claim" (`clj_model.clj:1-7`). A
  throw refinement per op adds `fail k` where every JVM host throws. Until an op is refined, a `try`
  around it gives no claim.
- **Higher-order ops** (`CljM.map`, …) take Lean functions (`colls.clj:16-19`). They are not
  primitives: the prelude defines them, and they become adequacy targets.
- **Missing ops** are added in CljCore: `quot`, `rem`, `compare`, `fn?`, `var?`, atoms, exceptions.
- **Doubles.** CljM's double ops compute with `Float`, so they cannot serve as a specification
  (§3.2). In the jvm112 table they are no claim until an IEEE model exists, except the bit-level
  comparisons.

**Known issue for 1.13.** `CljM.merge` (`colls.clj:270`) claims `(merge [] true :c)` is
`[true :c]`, but 1.13 throws there (M0). The jvm113 table answers no claim for non-map arguments.
CljM itself should do the same, or be pinned to 1.12.

**Translator adequacy (M2).** For `f.clj` produced by `translate.clj`:

```
∀ args, f.clj (enc args) = some v  →  ∀ or, ∃ k, CljCore.run jvm112 or k (callForm f args) = val (ιM v)
```

- Proof routes: per translation rule, or first per function by kernel evaluation together with
  `CljM.fix<k>.induct`.
- This is the adequacy theorem between the shallow denotation and the evaluator (§5.1). Once it is
  proved, the translator leaves the trusted path.

---

## 7. Conformance

### 7.1 CljCore as a harness host

**The runner**, `tools/clj-hosts/src/clj_hosts/cljcore_runner.clj`:

- It runs on a JVM, in the same `jvm-slot.sh` batch as the JVM hosts, with Ansatz on the classpath
  through a `:cljcore` alias using `:local/root "../.."`.
- For each probe it:
  1. reads the probe with the 1.12 reader;
  2. sends `:setup` and `(fn [] FORM)` through the front end, using the 1.12 host's macroexpander;
  3. runs `CljCore.run` with a large budget, once per model profile;
  4. prints M0's `CLJHOSTS` lines through `norm.cljc`'s normal form.

**The model profiles** are `model-jvm112`, `model-jvm113`, `model-bb`, `model-cljs` and
`model-nbb`.

- **How a profile runs.** Each one runs under a default oracle (canonical order), and records every
  choice point it consults: the collection or literal and its size.
- **Classification.** Model profiles are not hosts. `classify.clj` leaves them out of the S/H/U
  classes and compares each profile with its host.

### 7.2 The claim-level comparison rule

A host outcome conforms to the model if **some oracle** produces it (`Allowed`); a host run that
hits a resource limit, even a caught one, is outside the claim (§3.7). For probe `p`, profile
`M_H` and host claim `h` (identical over runs; M0 saw no nondeterminism), the checker:

1. Runs `M_H` under the default oracle. If that oracle's claim equals `h`, the verdict is `agree`.
2. Otherwise, if the run consulted the oracle, searches for an oracle that produces `h`.
   - The run is deterministic given its choices, so the search is a tree over the recorded choice
     points.
   - At each point it enumerates permutations, guided by the order visible in `h`.
   - It stops at a bound.
   - If an oracle is found, the verdict is `agree`.
   - As built (S3, `clj-hosts.cljcore-runner/search`): exhaustive over the weak orders of at most 4
     consulted keys and the permutations of at most two literals of at most 4 parts; otherwise
     keys in the order they appear in `h`, and literal permutations repaired by the reordering
     between the model's claim and `h`; at most 400 runs.

Further verdicts:

| Condition | Verdict |
|---|---|
| the model's claim is no claim (all oracles) | `no-claim` |
| the model's claim is `{:rejected …}` and `¬ H.staticReject` | `no-claim` (SCI accepts what compilers reject; M0 `:eval/recur-non-tail`) |
| the search is cut off at the bound | `unresolved`: neither agreement nor a bug; reported |
| `(H, p)` is on the known-host-deviation list, with evidence that the sibling host agrees with the model | `host-bug`: cljs `case` on a grouped list constant (M0 `:case/list-test-vector-value`); nbb reading `-0.0` inside a fn as `+0` (M0) |
| otherwise | **`model-bug`: fails the run** |

**Checks across profiles.**

- A probe that M0 classes as *common* must have allowed-outcome sets on all profiles that share
  that outcome.
- Coverage, the share of probes with a claim, is reported per profile (risk R4).

### 7.3 Evaluator probes still needed

New entries go in `corpus/15-evaluator.cljc`. S2 added items 3, 7, 8 and 9, S3 items 2, 4, 5, 6
and 16 (sections "7.3 vars, binding and redefinition" and "7.3 hash-order consistency").

1. Closure identity across activations: `(let [g (fn [] (fn [] 1))] (identical? (g) (g)))`;
   capturing variants; `(identical? f (first [f]))`.
2. Analysis-time interning: `(defn g [] (def h 1))`, then `(bound? #'h)` before and after `(g)`.
3. A forward reference without `declare`, which is rejected; `(def x (fn [] x))`.
4. Redefining a callee and calling it again within one activation.
5. `binding` with a throw through it; nested `binding` of the same var; `set!` after the inner
   binding exits.
6. `with-redefs` restoration after a throw; `alter-var-root`.
7. `recur` in `catch` and in `finally`; `recur` through `letfn`; `(loop [a 1 b a] …)`.
8. Overlapping variadic and fixed arities; `apply` with 0, 1 and many spread arguments.
9. Several catch clauses; a throw in a handler with `finally`; `finally`'s value discarded; a throw
   in `finally` replacing the result.
10. Duplicate *computed* keys: `{(identity :a) 1 :a 2}`, `#{(identity 1) 1}` **(recalled to throw
    on the JVM)**.
11. Shadowing core functions and special-form names: `(let [first 1] first)`, `(let [if 1] if)`.
12. Deep non-tail recursion (resource) against `exhausted`.
13. `case` with no default; `case` on symbols and nested vectors.
14. `ex-info` with a `nil` message; nested causes; `ex-data` of a built-in error.
15. Each delta's Clojure witness on all hosts (§2.6), and the M0 follow-ups of Q12.
16. Hash-order consistency: `(= (vec (seq m)) (vec (seq m)))` and `(= (seq m1) (seq m2))` for
    equal maps built in different orders. These test that the oracle is a function of the value.

### 7.4 Klara's CEK machine on the same corpus

The `klara` pseudo-host, in klara-lk:

1. The Ansatz runner writes each probe's front-end output (`CljCore.Tm` as term data) to
   `results/terms/`.
2. A klara-lk task translates the probes in λK's image with `ι = ρ⁻¹`, turning lists back into
   chains, into the runtime term format (`runtime/formal_bridge.clj` ns doc).
3. It runs the machine (`runtime/machine.clj`) and reads values back (`runtime/readback.clj:48`,
   `plug` at `:89`).
4. It compares the result in two ways:
   - **with `CljCore.run K canon`**: exact, up to erased ids. This is Theorem A as a test,
     extending `differential_test.clj`;
   - **with every host's claim, under `ObsK`**, with the monitor on. Every disagreement must be
     explained by a Δ row whose guard fired.
5. It counts the probes outside λK's image, by Δ24 reason.

In M2 the same run is repeated with the JIT on.

---

## 8. Build plan: M1a, M1b, M2

Sizes are rough estimates: lines of Ansatz DSL plus Clojure, for one person.

The milestones:

- **M1a = S1a, S1b, S2, S3** (about 4 weeks). An executable reference semantics for the special
  forms and state, conforming on the corresponding M0 probes.
- **M1b = S4, S5.** The library and the host profiles on the full M0 corpus, plus the metatheory,
  including the clocked big-step equivalence.
- **M2 = S6, S7**, the Klara bridge, together with the denotation and translator adequacy (§5.1,
  §6), the renderer and the public document (§5.2, §5.3), and output (D8).

The Klara questions (Q1–Q5, Q11) block only the bridge, S6 and S7. M1a and M1b need none of them.

| Step | Content | Exit criterion | Size | Time |
|---|---|---|---|---|
| **S0** | Ratify revision 2. The Klara questions (Q1–Q5, Q11) can wait until S6 | decided | — | — |
| **S1a: spike** (**done**: variant M, §3.1; branch `clj-core/s1a-spike`) | Define `Tm` with typed children in two variants: a mutual block `{Tm, Arity, Entry, Catch}`, and `Prod` nesting. Add `subst`, `isVal` and 3–5 lemmas (closed-value substitution, `WS` preservation, one `ev` case) | Measured elaboration and kernel time and proof effort; a variant chosen; fallback to chains only if Ansatz struggles; Ansatz gaps filed. **If the mutual-block variant wins**, a Lean-faithful surface for mutual inductives (Lean's `mutual inductive … end`) is added to Ansatz: an Ansatz task, budgeted into S1a, in its own PR, and not CljCore code | 300–500 (+ the Ansatz surface if needed) | 1–2 days (+ 2–3 days for the surface, a guess) |
| **S1b** | L0 and types (`Atom` with bit doubles, `Kind`, `Ord`, `ErrKind`, `Sel`, `Tm`, `PrimOp`, `PrimRes`, `Host`, `Oracle`, `VarCell`/`World`/`Heap`/`Config`/`Out`/`Result`); `subst`, `inst` with stamping, `isVal`, `isData`, `WS`; `ansatz.clj-core.embed` with `ιV`/`πV`/`ιM`/`πM` and their round-trip theorems under the stated preconditions; lazy `install!` | Kernel-checked; codegen'd round trips under unit tests; nothing AOT'd | 900–1,200 | 4–5 days |
| **S2** | Evaluator and front end, pure part: `ev`/`move`/`step`/`run` over `lit coll hmap ent fnv grp app let_ if_ letfn_ glob prim throw_ try_ def_ vref`; a minimal primitive table; the loader with stamping; the front end (1.12 macroexpansion with intercepts, resolution, `loop*`/`recur` desugaring with tail and arity checks, `destructure-bindings`, `:inline` arities) | M0 "3.1 special forms core" (24) and "3.1 arity errors" (5): no `model-bug` for jvm112 against clj-1.12 and bb, nor for the js profile against cljs/nbb; probes 3, 7, 8, 9 of §7.3 | 1,300–1,600 | 1.5–2 weeks |
| **S3** | State: interning, stamps, `binding_`/`bound`/`setv`, `alter-var-root`, atoms, volatiles, `quiet`; oracle choice points for hashed iteration and large map literals (output is M2, D8) | M0 "3.1 vars and dynamic binding" (13), "3.1 argument and let evaluation order" (20), "3.1 map/set literal evaluation order" (6), the atom/volatile rows: no `model-bug`; §7.3 probes 2, 4, 5, 6, 16 | 600–800 | 1 week |
| S4 (M1b) | Library and profiles: the jvm112 table (CljM through the embedding, throw refinements, bit-level double comparisons); the prelude; the jvm113/bb/cljs/nbb profiles; the harness runner with the oracle search and the verdicts of §7.2 | Full M0 corpus (3,551 probes): no `model-bug` on any profile; `unresolved` and coverage reported (targets: ≥ 60 % of contract instances, ≥ 35 % of hand probes; guesses) | 1,100–1,400, plus 400 for the harness | 1.5–2 weeks |
| S5 (M1b) | Metatheory in Ansatz: run monotonicity, `WS` preservation and progress, context lifting, `noClaim` absorbing; **the clocked big-step relation and its equivalence with `run`**; the generic budgeted-observation library; `ObsC`, `ObsK`, `ObsC ⊆ ObsK`; the host-refinement theorem stated, and its evaluator part proved | Kernel-checked; no `sorry`; only Lean's standard axioms | 2,300–2,800 | 2–2.5 weeks |
| S6 (M2) | Klara bridge (after pin bump K1; needs Q1–Q5, Q11): `coreK`, `ρ`, `ιK`, profile `K`, executable Theorem A, the register with the monitor, the `klara` pseudo-host | 0 unexplained disagreements on ≥ 500 seeds and on the M0 corpus; klara-lk green | 800–1,000 | 1–1.5 weeks |
| S7 (M2) | Theorem A proved; Theorem B obligations for `count get = + < assoc` and `conj` on vectors | Kernel-checked | 1,500–2,500 | 2+ weeks |

**S2 as built** (resources `ansatz/clj_core/{eval,prims,prelude}.edn`, namespaces
`ansatz.clj-core.eval` and `ansatz.clj-core.front`; harness: `bb cljcore`, `bb cljcore-compare`,
`tools/clj-hosts/results/cljcore.md`):

- `ev H or w h dyn a q t` has one function per container type it visits (`evE`, `evL`, `evEs`,
  `evO`); the list functions take the frame that rebuilds the parent. A sub-term's outcome is
  computed only once its left siblings are values. `runC` returns the result with the final
  configuration, which the loader needs; `run = fst ∘ runC`. Monotonicity in fuel is proved
  (`runC_mono_all`, `runC_mono`, `run_mono`).
- A global in function position is resolved before the arguments are evaluated, as the JVM
  dereferences the var first; `(#'g x)` dereferences at the call (`Var.invoke`). `Out.call` is
  not produced in S2.
- Profiles `jvm112`, `bb`, `js` (cljs) and `nbb`, each compared with its own host (§7.1's
  `model-bb`, `model-nbb`): bb is jvm112 without static rejection, nbb is js with `def` giving the
  var.
- The jvm112 table is CljM through the embedding, with throw refinements (long overflow, `nth`
  out of bounds, duplicate keys in a literal). Operations that must see closures inside
  collections are defined on terms, since `CljM.V` has no closures: element-agnostic operations
  on lists, vectors and insertion-ordered seqs, lookup by a scalar key, `=` and `identical?` on
  closures and vars, the type predicates, truthiness, `ex-info`/`ex-data`/`ex-message`.
  Arithmetic and comparison with a double or BigInt operand are no claim. The js table restricts
  the JVM table: safe integers, no strings read as collections, only index and ex-info throws;
  `cons` builds a list (cljs's `Cons` is an `IList`); `identical?` on keywords is no claim.
- The front end turns an arity or loop that recurs into a self-recursive loop function, with
  `recur` calling it. Map literals of 9+ entries with computed parts, and set literals with more
  than one computed element, are no claim until S3's oracle, since their parts are evaluated in
  hash order. BigInt literals in long range are no claim, since CljM folds them into longs. On the
  js hosts a JVM-only static rejection (arity overloads, an unresolved symbol, …) is no claim,
  because cljs only warns there; the `recur`, inline-arity and `(nil …)` rejections are shared.
- A keyword or symbol called at a non-lookup arity throws on compiling hosts and is no claim on
  SCI hosts (`staticReject`), which reject it statically.

**S3 as built** (resources `ansatz/clj_core/{types,eval,prims,prelude}.edn`,
`ansatz.clj-core.front`, the harness runner's oracle search; M1a is complete with it):

- **Vars.** `def` publishes with stamp `s + 1` (S2). A `^:dynamic` def marks the var when the
  form is loaded (the compiler sets the flag when it analyzes the def): the loader takes the
  form's dynamic names besides its interned ones (`loadForm … gs ds t`, `markDynAll`). A later
  def of the var without the flag is no claim (it clears the flag on clj and nbb, not on bb and
  cljs). `binding` becomes lets for the values, then `binding_ ps b`, whose move checks each var
  and installs `bound ps b`; a repeated var keeps only its last value. `set!` is `setv`, whose
  `setd` the innermost `bound` frame for the var catches; otherwise `settle` follows
  `Host.setRoot`. `alter-var-root` applies f to the root and publishes the result (`bindRoot`, a
  publication that gives the value); cljs has none (no claim). `with-redefs` runs as the JVM's
  `with-redefs-fn` (values, old roots, roots set, the body called as a fn, the old roots
  restored in a `finally`), in the cljs expansion's order on the js profiles; a repeated var is
  no claim. `bound?` reads roots and frames.
- **Atoms and volatiles** live in the heap, a log (a write puts the cell's new value in front).
  `atom`/`volatile!` allocate (`alloc`), `reset!`/`vreset!` write (`store`), `deref` reads,
  `vswap!` is its expansion. `swap!` applies f in the model; on the JVM a write to the atom by f
  itself (the heap length changed) would make the compare-and-set retry, which is no claim; cljs
  writes f's result regardless. `compare-and-set!` compares with the host's `identical?` on the
  JVM (no claim where data identity is not modelled) and with `=` on cljs.
- **`quiet b`**: S3's prelude realizes `map` and `filter` (one collection) under it; a value
  leaves it; state changes and throws inside it, and the reads of §1.4, are no claim.
- **Oracle**, as §3.5 now states it. This refines the first design, where `hashOrder` took the
  collection with its whole insertion history: it takes a key, and a hashed collection iterates
  in its insertion order stably sorted by its keys' positions. `litPerm build th…` evaluates a
  hash-ordered literal's thunks in the permutation `litOrder` chooses.
- **`Allowed H c r`** as in §3.5, with `allowed_of_run`. `run_mono` is untouched: the new outcomes
  are applied by `settle`, and the proof uses only that `move` is a function.
- **Review fixes** (probes `corpus/16-review.cljc`, `17-review-resource.cljc`; host claims in
  `results/review-hosts.md`): the fragment of §1.1 in the front end (primitive hints, `^:const`,
  computed metadata: no claim, never reaching the evaluator); `apply`'s rest parameter as
  `RestFn.applyTo` passes it (`applyPrim` with the leading arguments and the last argument's seq
  apart); `ErrKind.npe` for `(throw nil)` and calling nil; vector indices outside the int range
  defer to CljM's guard (`intArg`); `keys`/`vals` claim only for a map or empty input; map entries
  as `ent` wherever a map is iterated (§3.4); the 1.13 array-map rule and the resource-limit
  assumption in §3.6 and §3.7.
- **Front end.** A name that a form the model made no claim on may define on the host (a
  `defrecord`'s `->R`, a `defprotocol`'s methods, a `def` inside it) is no claim when a later
  form references it, not "unable to resolve". `bound?` and `alter-var-root` are not in
  cljs.core (no claim on the js profile; nbb has them). nbb, like bb, refuses to bind a
  non-dynamic var (`Host.bindNonDyn` false).
- **Harness.** The runner searches oracles as §7.2 states. The search runs per probe, from the
  session state before it, so consecutive probes may use different oracles (each probe's claim is
  compared on its own). With the hosts re-run (`results/results.edn`, 3726 probes), the model
  corpus shows 0 `model-bug` and 0 `unresolved` on all four profiles; on S3's gated sections the
  claims cover, per profile (jvm112, bb, js, nbb): vars and dynamic binding 8/13 each; argument
  and let evaluation order 14/20 each; map/set literal evaluation order 6/6 each; §7.3 vars,
  binding and redefinition 12, 12, 9, 10 of 12; §7.3 hash-order consistency 4/4 each (2 found
  by the search). The default model corpus is `10-evaluation`, `15-evaluator` (with §7.3's
  probes 2, 4, 5, 6 and 16, added in S3), `16-review`, `20-data-equality`,
  `50-dispatch-state-errors` and `90-followups`.

**S4, stage 1 as built** (map entries and the contract corpora; resources
`ansatz/clj_core/{types,embed,eval,prims,prelude}.edn`, `ansatz.clj-core.front`, CljM in
`src/ansatz/clj_model.clj` and `clj_model/colls.clj`; probes `corpus/21-entries-seqs.cljc`):

- **Map entries** (D15, Q14). CljM has a map-entry value, `vment k v` (§3.4); `ιM`/`πM` map it to
  and from `ent`, and the round trip covers it. CljCore's prelude gains `key`, `val`, `find`,
  `map-entry?` and `empty`, primitives on terms tested against `CljM.key`, `CljM.val`,
  `CljM.findV`, `CljM.mapEntryQ` and `CljM.empty`. `find` gives the stored key's entry, on every
  host (`RT.find`, cljs `IFind`); on a set or a string it throws on the JVM and gives nil on cljs
  (no claim). `count` of an entry is 2. `keys`/`vals` read entries with `key`/`val` and give a
  seq (a `KeySeq`), not a lazy seq.
- **Sequence kinds** (§3.2): `Kind` gains `lazy`, `cons t` and `realized`. `cons` and `conj` onto
  a seq build `cons t` on both tables (the js table's `asList` is gone), `map`/`filter` give
  `lazy`, and `seq`/`next` (`seq` of `rest`) realize a lazy seq: `seq` on the JVM, `realized` on
  the js hosts. This fixes wrong claims no corpus had shown: before, `(rest (cons 1 '(2)))` was a
  seq on every profile (every host gives the list), and `(rest (cons 1 [2 3]))` a list on the js
  profiles (cljs gives an `IndexedSeq`). `decode` takes the profile (`ev/*host*`): a Cons cell
  is a list on the js hosts; a hash-ordered seq or realized cells have no claimed value.
- **Small sets on the js hosts.** cljs and nbb back a set of at most 8 elements with an array map,
  so it iterates in insertion order, and `conj` appends. The S3 model claimed the stored order of
  a literal, which is the JVM reader's (cljs agrees, nbb's reader keeps the source order). Now a
  js profile iterates a small set in the order of its items, and builds every set literal or
  constant of 2+ elements in the oracle's order (`litPerm`, front end `js-set-lit`).
- **Wrong claims on the contract corpora** (`80-contract-model`, `81-contract-dsl`), now in the
  model corpus. Before (profiles jvm112, bb, js, nbb): 24, 0, 9, 10 on the CljM corpus and 40, 0,
  5, 5 on the DSL corpus; after: 0 on all. The causes:
  - the front end took a macro that expands to nil or false (`(cond)`, `(or)`, `(and false)`)
    for no macro call, and rejected every `cond` ("Can't take value of a macro"): 64 on jvm112;
  - `(- 0)` and `(* 0 -7)` are -0, a double, on JS: no claim on the js profiles (their tower has
    no integer -0; 8 per js profile);
  - `seq`/`next` of `(map inc [0 1])` and `conj` onto it are `Cons` cells on cljs (an `IList`):
    the sequence kinds above (5 per js profile);
  - `nth` on a set throws on cljs whatever the index; the JVM gives a negative index's default:
    no claim on the js profiles for `nth` of a set, a map or a scalar (1 per js profile);
  - the small-set order (1 on nbb).
- **Coverage.** With the hosts re-run (`results/results.edn`, 3838 probes), the model corpus
  (`tools/clj-hosts/model-corpus.edn`, 3642 probes) has 0 `model-bug` and 0 `unresolved` on all
  four profiles. The contract corpora are claimed at 52 %, 52 %, 42 %, 42 % (CljM's, 2033
  instances) and 82 %, 81 %, 79 %, 79 % (the DSL's, 1033), for jvm112, bb, js, nbb; no section
  of the S2/S3 corpus lost an agreement.
- **The gate in CI.** The module test `clj-core-model-corpus-gate` runs the model corpus on the
  four profiles against the committed host claims, with the runner's oracle search, and fails
  on any `model-bug` (the verdict rule is `clj-hosts.verdict`, which `bb cljcore-compare` uses
  too).

**Every step's gate** includes the model corpus (`tools/clj-hosts/model-corpus.edn`: no
`model-bug` on any profile; since S4 the module test checks it in CI), with the review probes
(`corpus/16-review.cljc`) and the contract corpora, and every primitive `prims.edn` re-implements
on terms is tested against its CljM original on closure-free inputs, since such copies can drop
CljM's guards (as `itemAt`, `getVec`, `assocVec` and `nthTm` dropped the int-range guard).

Besides S6 and S7, M2 holds, in the order of §5.4:

- the denotation with adequacy, merged with the translator adequacy;
- the renderer and the public "Clojure Core Semantics" draft;
- output (`emit`, D8).

Laziness is not in M2: it is **M4/M5**. Until then infinite seqs stay out of scope, and M0's
  `:lazy*`/`:chunk*` probes stay mostly no claim.

**The first two steps are S1 (spike, then types) and S2 (evaluator and front end)**, both in M1a.

**Ansatz gaps found by S1a** (`dev/clj_core_spike/RESULTS.md` on `clj-core/s1a-spike`):

| # | Gap | Status |
|---|---|---|
| G1 | No `a/`-level surface for a mutual inductive block (Lean's `mutual inductive … structure … end`); only the builder `ansatz.inductive/define-mutual-inductive` | **closed** (#493). The term block is `(a/mutual (a/inductive Tm …) (a/structure Arity …) (a/structure Entry …) (a/structure Catch …))`: the structure members have their projections and run as records |
| G2 | `define-mutual-inductive` does not derive `C.inj`/`C.injEq` | **closed** (#493) |
| G3 | `induction` on a nested/mutual type fails (Lean also refuses); no `induction … using T.rec (motive_2 := …)` | workaround: `apply @T.rec` with all motives |
| G4 | `simp`/`simp_all` could not discharge a side condition matched only by unfolding an earlier hypothesis | **fixed** in #490 |
| G5 | A deep nested pattern over the 23-constructor `Tm` does not finish compiling to Clojure (codegen re-infers types per minor premise) | **in progress**. Workaround: one constructor level per `match` |
| G6 | `@T.rec` cannot be written in Clojure source (the reader makes it a `deref`) | workaround: the spelling `at!T.rec`, rewritten when the forms are read |
| G7 | `apply` with explicit motives leaves beta-redexes in the new goals | cosmetic since G4 |
| G8 | Recursion "through `List.map`/`List.all`" is not structural (as in Lean) | by design: one `a/mutual` block with a function per container type (§3.3) |


**Risks.**

- **R1: elaboration and kernel time.** A nested or mutual `Tm` with 23 constructors adds to the
  cost; λK's suite already takes about 7 minutes. The S1a spike measures it.
- **R2: harness start-up.** Loading checked definitions without re-checking is **unverified**.
- **R3: expansion residue.** The intercept list covers the known interop in expansions; whatever
  is left becomes no claim.
- **R4: no-claim creep.** Coverage and `unresolved` are reported (§7.2).
- **R5: move alignment for Theorem A.** Fallback: an `Agree`-level statement.
- **R6: pin bumps in klara-lk.** One bump per CljCore release.
- **R7: closure identity on cljs.** Stamps are decided (D10); whether cljs or nbb reuse function
  objects remains an M0 follow-up probe (Q12).
- **R8: CljM's `none`.** It conflates throws and no claim, so `try` coverage stays low until throw
  refinements land.
- **R9: strings and doubles across universes.** Preconditions in the embedding theorems (§3.4).
- **R10: Clojure 1.13 alphas.** They are a moving target; one profile per alpha.
- **R11: oracle search cost.** It is bounded, and `unresolved` is a verdict, not a failure.
- **R12: no double arithmetic in v1.** M0's double probes stay mostly no claim until an IEEE model
  exists.

---

## 9. Questions

### 9.1 Decided in review

| | Decision | Section |
|---|---|---|
| D1 | Option (a): λK keeps its `Tm`, connected by a bridge (`coreK`, `ρ`, Theorem A) | §3.1, §4 |
| D2 | Typed children: nested `Tm` with `List`/`Option`/record children, subject to the S1a spike; chains only as a fallback, with an Ansatz gap filed | §3.1, §3.3, §8 |
| D3 | Doubles as IEEE bit patterns; unspecified operations are no claim | §3.2 |
| D4 | Unspecified choices through an oracle; the relational semantics quantifies over oracles; harness conformance is "some oracle produces it" | §3.5, §3.7, §7.2 |
| D5 | Laziness is eager in v1 (`quiet`); infinite seqs are out of scope until M4/M5 | §1.4, §1.6, §8 |
| D6 | Three universes, not merged, with the proved embedding chain `Value → CljM.V → Tm` and the `a/defn` contract as a theorem schema | §3.4 |
| D7 | Small-step is the reference. Clocked big-step first, then the denotation with adequacy (merged with M2), then the renderer and the public document | §5 |
| D8 | Output (`emit`) is not in M1; it comes in M2 (was Q6) | §1.5, §3.5, §8 |
| D9 | Protocols, multimethods and records stay excluded until M4 (was Q7) | §1.6 |
| D10 | Closure identity by activation stamps. The cljs/nbb function-object reuse probe remains an M0 follow-up (Q12) (was Q8) | §3.3 |
| D11 | Static rejection is a claim only for compiling hosts (`staticReject`); for SCI hosts it is no claim (was Q9) | §3.6, §7.2 |
| D12 | CljCore programs are a fragment decided by the front end: primitive type hints, `^:const` and computed metadata are outside it (no claim); corners at the syntactic edge are excluded there, not guarded in the evaluator | §1.1 |
| D13 | Hash order is a position per key; a hashed collection iterates in its insertion order stably sorted by them (collision groups keep insertion order) | §3.5 |
| D14 | A host run that hits a resource limit, even a caught one, is outside the claim; the theorems carry it as a hypothesis | §3.7, §7.2 |
| D15 | Map entries are `ent` values wherever CljCore iterates a map, and `vment` in CljM (Q14, resolved in S4: a new `CljM.V` constructor, which every operation that does not name it treats as the vector `[k v]`); `ιM`/`πM` map one to the other | §3.4 |

### 9.2 Open

The numbering is kept stable; Q6–Q9 and Q14 moved to §9.1. The **Klara questions (Q1–Q5, Q11) block only
the bridge** (S6, S7 in M2), not M1a or M1b.

- **Q1. Small-map order (Δ9).** Keep canonical order (congruence of `=`) or insertion order
  (compatibility)?
- **Q2. Code points or UTF-16 (Δ11)?**
- **Q3. Which deltas does Klara change?** Recommended:
  - change Δ10, Δ12, Δ14 and Δ20;
  - make vector `compare` length-first (Δ13);
  - record the rest.
- **Q4. Exceptions in `K`.** Should Klara adopt `ex-info`/`ex-data`/`ex-message` as data, so that
  unmodified catch code runs?
- **Q5. Single arity (Δ23).** Should λK adopt multi-arity and variadic `fn` and `apply`?
- **Q10. Own repository.** Should CljCore later move to a repository of its own that depends on
  Ansatz (§5.3)? When: after the public document, or after M2?
- **Q11. Namespaces for `K`,** and **ownership of the delta register** (klara-lk, checked by the
  pseudo-host): confirm.
- **Q12. M0 follow-up probes**, to run before S4:
  - a non-BMP `count` through CljM's contract rows: does CljM claim a code-point count?
  - `(quot Long/MIN_VALUE -1)` (Δ22);
  - `(keyword nil)` (Δ21);
  - cljs and nbb function-object reuse for closure-free `fn*` (§3.3, D10);
  - the hash-order consistency probes (§7.3 item 16): run as `90-followups` F5 and S3's
    `15-evaluator` section "7.3 hash-order consistency" (done).
- **Q13. The 1.13 array-map rule.** Model `Host.arrayMap` per operation (assoc, creation,
  transients), or keep a jvm113 profile at "no order claim for 9–64 entries" (§3.6)?
