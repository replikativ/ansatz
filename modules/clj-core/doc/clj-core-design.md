# CljCore: a formal core of Clojure, and λK on top of it (M1 design)

<!-- Copyright (c) 2026 Christian Weilbach. Part of the CljCore module, licensed under the Eclipse
     Public License 1.0 (see ../LICENSE and ../NOTICE). Paths in this document are relative to the
     repository root; CljCore's own files live under modules/clj-core/. -->

**Start with [How does a Clojure expression get its value?](semantics.md)** for a
worked example, the two sets of rules and a guide to what has been proved.
This file records engineering decisions and proof plans.

**Status: design proposal for review, revision 3. Step S1a (the representation spike) is done: variant M, the mutual block (§3.1, §8). S1b (types, syntax, embeddings), S2 (the evaluator, loader and front end for the pure special forms) and S3 (state and the oracle) are built, completing M1a; "S2 as built" and "S3 as built" in §8 list where they refine this note. S4 (the library and the five host profiles on the full M0 corpus) is built in two stages, "S4, stage 1 as built" and "S4, stage 2 as built" in §8. S4b (real laziness, §10) is built: §10.13. No-claim causes, the fragment boundary and the
library additions of D23–D26 are built: §11. S5 (the clocked big-step relation, its equivalence with
`run`, and the metatheory) is planned in §12, for review, backed by a kernel-checked spike (§12.9).**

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
   Revised: real laziness moves into M1b as step S4b, specified in §10 (D16).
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
| **M1b** | S4, S4b, S5 | the library and the host profiles on the full M0 corpus, plus the metatheory, including the clocked big-step equivalence |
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
| BigInts | an atom distinct from longs for printing and class. `(= 1 1N)` is true (JVM category rule). Arithmetic on them is no claim in v1. A BigInt literal in long range is no claim (CljM folds it into a long), so `big` holds values outside the long range. Since D24 every BigInt constant is outside CljCore (§11.2); `big` remains for the embedding |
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
- sorted collections (M2; still out after D26, §11.3);
- records and types (outside CljCore, D24);
- regexes;
- transients (in since D26, copy on write: §11.3);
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
- Real laziness was planned for M4/M5 and is now step S4b of M1b (D16), specified in §10: a lazy
  seq is a heap object with a memo state, forced at the demand site, chunked from `Host.chunk`.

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
| Protocols, records, `deftype`/`reify` | **Excluded until M4 (decided, D9); outside CljCore (D24).** Multimethods are in since D26 (§11.3). See the note below the table | M4 |
| **Laziness and infinite seqs** | v1 realizes lazy results eagerly under `quiet`, so `(range)`, `(iterate f x)`, `(repeat x)`, `(cycle c)` and every program that consumes a prefix of an infinite seq are outside v1. Programs that depend on realization timing get no claim S4b (M1b, D16): heap objects with a memo state, plus `Host.chunk` (§10) |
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
;; as built since §10.14: the same finite maps, indexed (World a trie over the name's units,
;; Heap a trie over the id with a count of cell writes)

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
- **Laziness.** Eager under `quiet` (§1.4); from S4b, forced on demand (§10).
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
  (arrayMap   (=> Nat (=> Bool Bool)))       ; (entries after an assoc, the new key a keyword) → stays an array map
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
  (chunk      Nat))                          ; 32 on all five profiles (S4b, §10.4)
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
| `arrayMap n kw` | n ≤ 8 | n ≤ 8, or kw and n ≤ 64 (per operation, below) | n ≤ 8 | n ≤ 8 | n ≤ 8 | never (all maps hashed) |
| `hashOrd` | any | any | any | any | any | fixed: canonical (λK `cmp`) |
| `prims` | CljM ops through the embedding, plus throw refinements | the jvm112 table under `arrayMap`, `merge` on non-maps no claim (M0's 1.13 rows; `select-keys` on a non-map is no claim on every JVM profile) | = jvm112 (0 of 3066 contract instances differ, M0) | js column (numbers, equality) | = cljs, but `merge` on non-maps no claim (nbb follows 1.13) | λK `primApply` through `ιK` (`lk/prim.clj:225-252`) |
| `throwAny` | false | false | false | true | true | true |
| `defValue` | var | var | var | value | var | nil (Δ14) |
| `setRoot` | throws | throws | throws | sets | sets | — (no dynamic vars) |
| `bindNonDyn` | false | false | false | true | false (SCI checks the flag) | — |
| `arityCheck` | true | true | true | false | false | true |
| `staticReject` | true | true | false | true | false | true (expander) |

**The array-map rule is per operation (Q13, resolved in S4 stage 2: D22).** Clojure 1.13 decides
per operation: `PersistentArrayMap.assoc` stays an array map while the added key is a keyword
and the array holds fewer than 64 entries, creation (`canBePAM`) requires the keys after the 8th
to be keywords, and transients promote at 8 on master (`2cea6925`) but follow the assoc rule in
alpha11 (M0 `:order/kw-map-into-64`). So `(assoc (zipmap (range 8) (range 8)) :k 8)` is a
9-entry array map with mixed keys, which no function of `(entries, all keys keywords)`
describes. `arrayMap` is therefore read per operation: `arrayMap n kw` says whether an array map
that an assoc of a new key gives `n` entries stays one, `kw` being whether that key is a keyword;
a literal or `array-map` is built as by assoc from `{}` (`createAsIfByAssoc`, `canBePAM`), so it
is an array map when every entry passes at its position. Dissoc keeps an array map one, and the
positions of its entries only decrease, so every array map's entries pass, and the rule over
all entries is the rule for the new one. `arrayMap8` (n ≤ 8) gives jvm112, bb, cljs and nbb;
`arrayMap113` (n ≤ 8, or kw and n ≤ 64) gives jvm113. The JVM table takes the rule as a parameter
(`primsJvmA`). `hash-map` builds a hashed map whatever its size, on every profile. The 1.12
reader of the harness loses a 9–64-entry literal's source order, which 1.13 keeps: on jvm113 such
a literal is built in `litOrder`'s order (the oracle).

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
- The proposed Klara bridge would check its CEK machine against this reference.
- Equivalence with the other styles is a proof goal.

**Big-step, clocked (proposed, see §12).**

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

**Denotational (future work).**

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

The [sample figures](semantics.md) are hand-written. The eventual renderer should
generate the formal rules from kernel definitions. The surrounding exposition can
introduce one concept at a time.

- each constructor of an inductive relation becomes an inference rule: Prop arguments are premises,
  the index is the conclusion;
- each arm of `⟦·⟧` becomes an equation;
- names are recovered from de Bruijn indices (by binder hints, as λK's term data names binders by
  depth, `lk/prim.clj` ns doc).

The intended outputs are LaTeX and Markdown. An inference rule printed directly
from a constructor, a proved consequence and an informal simplification should
be distinguishable. A hand-written figure is an illustration until its connection
to the definitions has been checked.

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

1. Fuel-indexed big-step and its equivalence with small-step (M1b, S5; planned in §12).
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
- **M1b = S4, S4b, S5.** The library and the host profiles on the full M0 corpus, plus the metatheory,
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
| S5 (M1b) | Metatheory in Ansatz: run monotonicity, `WS` preservation and progress, context lifting, `noClaim` absorbing; **the clocked big-step relation and its equivalence with `run`**; the generic budgeted-observation library; `ObsC`, `ObsK`, `ObsC ⊆ ObsK`; the host-refinement theorem stated, and its evaluator part proved. **Planned in §12** (S5.1–S5.7; `ObsK` and `ObsC ⊆ ObsK` proposed for S6, Theorem B's full evaluator part for S7) | Kernel-checked; no `sorry`; only Lean's standard axioms | 2,300–2,800; §12.5 re-estimates 4,500–5,800 for S5.1–S5.4 and 7,500–9,900 in all | 2–2.5 weeks; §12.5: 5–7 weeks for S5.1–S5.4, 9–12 in all |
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
- **Atoms and volatiles** live in the heap, a log (a write puts the cell's new value in front;
  as built since §10.14 a map from ids that counts the writes to cells, the same reads).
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

**S4, stage 2 as built** (the library and the profiles on the full M0 corpus; resources
`ansatz/clj_core/{types,eval,prims,prelude}.edn`, `ansatz.clj-core.{front,eval}`, the harness
runner and `clj-hosts.verdict`):

- **Prelude.** clojure.core's everyday library as Clojure source over the primitives, from
  clojure.core 1.12 (the EPL module only, D19). Numbers: `quot rem mod / max min abs compare even?
  odd? integer? pos-int? neg-int? nat-int?`. Names: `keyword symbol name namespace subs ident?`
  and the simple/qualified predicates. Functions: `constantly complement comp partial juxt fnil`.
  Collections: `list* ffirst fnext nfirst not-empty every? not-every? some not-any? distinct?
  contains? dissoc disj hash-map array-map hash-set set peek pop subvec butlast nthnext nthrest
  take-last reverse merge merge-with zipmap select-keys get-in assoc-in update update-in
  reduce-kv update-vals update-keys frequencies group-by filterv run! doall dorun split-at
  split-with max-key min-key sort sort-by`, and `map` of two and three collections. A second
  library namespace, `clojure.string`, holds `join upper-case lower-case capitalize blank?
  starts-with? ends-with? includes?`: the prelude switches namespace with `in-ns`, the front end
  resolves `clojure.string/…` (`library-nss`), and its vars are as fixed as clojure.core's
  (`isCore`).
- **Lazy functions, eager under `quiet`** (§1.4), written as `map` and `filter` are so that S4b
  replaces them together: `remove keep keep-indexed map-indexed take take-while drop drop-while
  drop-last take-nth concat mapcat interleave interpose distinct partition partition-all
  partition-by`, and `map` of two and three collections. `drop` of a vector is not lazy: a vector
  is `IDrop` in 1.12 and in cljs 1.12, so it drops to its seq, or to `()`; a seq that may be
  `IDrop` or not (a vector's seq, a range, an argument seq) is no claim there.
- **`quiet` for unspecified calls.** A function whose number or order of calls of its function
  argument differs between the hosts (`sort`'s comparator under TimSort, `max-key`'s key fn,
  once per item on the JVM and twice per comparison on cljs) calls it under `quiet`, so an effect
  there is no claim.
- **`sort`** is stable on every host, so its result is the stable order of any comparator that
  is a total preorder on the items. The prelude merge-sorts, then checks the comparator on every
  pair of the result (signs reversed, a tie run contiguous and shared by all its members); other
  comparators are no claim, as are more than 64 items (the check is quadratic). The comparator's
  value is read as `Comparator.compare` and `fn->comparator` read it: a boolean asks again with
  the arguments swapped, a long in the int range is its sign.
- **Primitives** (`PrimOp` appended): `quot rem mod div max2 min2 abs compare keyword keyword2
  symbol symbol2 name namespace subs subs3 upperCase lowerCase blankQ startsWithQ endsWithQ
  includesQ dissoc disj containsQ hashMap setOf peek pop subvec charQ sequentialQ integerQ evenQ
  oddQ merge2 jsQ lazyQ noMatch`, and the JVM `:inline` arities of `max min / abs compare quot
  rem`. Maps and sets compare keys and elements with `=` (`eqTm`), as the hosts' do, so closures
  may be values and keys; `conj` and `assoc` on maps and sets are on terms. `hash-map` builds a
  hashed map of any size; `=` and the type predicates use an order-free projection to CljM
  (`piMq`), so a small hashed map compares as CljM's map. `jsQ` gives the tower to the prelude
  where cljs.core's definition gives another value (`reverse` of a vector is an `RSeq` there);
  `lazyQ` tells a lazy seq or Cons cell from other seqs, as clojure.core's `instance?` checks do.
  Strings are UTF-16 units; case and whitespace are decided on ASCII units only. `compare` gives
  String.compareTo's difference on the JVM and its sign on cljs; values of two comparable types
  throw `ClassCastException` (they cannot be identical); lists, maps and closures are no claim
  (`compare` is 0 on an identical object). `identical?` is false for values of two host classes.
  `get` gives the default for anything that is no lookup (`RT.get`, cljs `ILookup`), a closure
  default included (`get-in`'s sentinel).
- **Doubles.** The JVM table compares a double exactly from its bits (`<`, `<=`, `>`, `>=`,
  `==`, `zero?`, `pos?`, `neg?`): NaN false, ±0 equal; the JVM converts a long to double first,
  which rounds beyond 2^53: no claim there. Arithmetic on doubles stays no claim (R12). On the js
  tower an integral double literal in the safe range is the integer (cljs reads `1.0` as `1`);
  the other doubles stay no claim there.
- **Front end.** `case` is the expression once, then `=` against each test constant (a list
  groups alternatives); no match throws `IllegalArgumentException` (`noMatch`; cljs: an Error);
  duplicates are rejected (on nbb as its reader reads them, `\a` and `"a"` alike); cljs compiles
  a list inside a group as a call (M0 `:case/list-test-vector-value`): no claim on the js
  profile. A direct `hash-map` call with computed arguments evaluates the keys first on the js
  profile (cljs's macro, M0 `:order/hash-map-fn-args`).
- **jvm113** (D22): the jvm112 table under `arrayMap113`, with `merge` on non-maps no claim
  (`merge113`, which nbb's table applies too); §3.6.
- **Resource limits (D14) in the harness.** A host result that hit a resource limit (a
  `StackOverflowError`, an `OutOfMemoryError`, a JS `RangeError` for the call stack) is read as
  `{:resource-limit true}`, whose verdict is `no-claim` (`clj-hosts.verdict/host-claim`). The
  model has no stack: `run-move` takes a bound `*max-depth*` on the control terms the evaluation
  context nests, and the runner sets it to 1500 (a non-tail recursion about 1400 deep), beyond
  which the run is exhausted. `17-review-resource` (a caught overflow) and `22-laziness` (S4b)
  stay hosts-only.
- **Oracle search.** Every permutation of every consulted literal is tried when `(n!)^q ≤ 216`,
  `n` the largest literal and `q` the literals consulted (an index ranges over `n!`, a literal of
  `k` parts takes it mod `k!`); before, only literals of one size.
- **Result** (`results/cljcore.md`, the full corpus of 3837 probes: all corpus files but the two
  hosts-only ones; host claims `results/results.edn`): 0 `model-bug` and 0 `unresolved` on the
  five profiles. Coverage, jvm112 / jvm113 / bb / js / nbb: contract instances 90 / 90 / 90 / 79 /
  79 % (before: 62 / – / 62 / 55 / 55 %), hand probes 60 / 59 / 59 / 50 / 49 % (before: 42 / – /
  41 / 36 / 35 %). The guesses of the S4 row (≥ 60 % and ≥ 35 %) are met on every profile. The largest remaining causes: longs beyond 2^53 and
  doubles on the js tower, `hash`, the reader probes, transducers (`into` with a transducer),
  `meta`, printing (`pr-str`, M2), double arithmetic, `char`/`int` casts, and `clojure.string`'s
  regex functions.
- **The gate** (`clj-core-model-corpus-gate`) runs the full corpus on the five profiles, with
  4M moves per form instead of the report's 50M (a million-step loop and a 5000-deep lazy
  nesting are then exhausted there).

**Every step's gate** includes the model corpus (`tools/clj-hosts/model-corpus.edn`: no
`model-bug` on any profile; since S4 the module test checks it in CI), with the review probes
(`corpus/16-review.cljc`) and the contract corpora, and every primitive `prims.edn` re-implements
on terms is tested against its CljM original on closure-free inputs, since such copies can drop
CljM's guards (as `itemAt`, `getVec`, `assocVec` and `nthTm` dropped the int-range guard); S4
stage 2's in `clj-core-s4-stage2-prims-agree-with-cljm`, where a term-level copy may claim where
CljM does not (it refines CljM: hashed maps after dissoc, keys by `=`), and the host probes check
those claims.

Besides S6 and S7, M2 holds, in the order of §5.4:

- the denotation with adequacy, merged with the translator adequacy;
- the renderer and the public "Clojure Core Semantics" draft;
- output (`emit`, D8).

Laziness is not in M2: it is **S4b**, in M1b (D16, §10.11), built (§10.13).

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
| D5 | Laziness is eager in v1 (`quiet`); infinite seqs are out of scope until M4/M5 (revised by D16: S4b, in M1b) | §1.4, §1.6, §8 |
| D6 | Three universes, not merged, with the proved embedding chain `Value → CljM.V → Tm` and the `a/defn` contract as a theorem schema | §3.4 |
| D7 | Small-step is the reference. Clocked big-step first, then the denotation with adequacy (merged with M2), then the renderer and the public document | §5 |
| D8 | Output (`emit`) is not in M1; it comes in M2 (was Q6) | §1.5, §3.5, §8 |
| D9 | Protocols, multimethods and records stay excluded until M4 (was Q7; multimethods since D26) | §1.6 |
| D10 | Closure identity by activation stamps. The cljs/nbb function-object reuse probe remains an M0 follow-up (Q12) (was Q8) | §3.3 |
| D11 | Static rejection is a claim only for compiling hosts (`staticReject`); for SCI hosts it is no claim (was Q9) | §3.6, §7.2 |
| D12 | CljCore programs are a fragment decided by the front end: primitive type hints, `^:const` and computed metadata are outside it (no claim); corners at the syntactic edge are excluded there, not guarded in the evaluator | §1.1 |
| D13 | Hash order is a position per key; a hashed collection iterates in its insertion order stably sorted by them (collision groups keep insertion order) | §3.5 |
| D14 | A host run that hits a resource limit, even a caught one, is outside the claim; the theorems carry it as a hypothesis | §3.7, §7.2 |
| D15 | Map entries are `ent` values wherever CljCore iterates a map, and `vment` in CljM (Q14, resolved in S4: a new `CljM.V` constructor, which every operation that does not name it treats as the vector `[k v]`); `ιM`/`πM` map one to the other | §3.4 |
| D16 | Real laziness moves from M4/M5 into M1b, as step S4b after S4 stage 2 and before S5 (revises D5); its design is §10, approved | §10 |
| D17 | Lazy memo (Q15, Q16, Q21): states `pending`, `realizing`, `done`, `failed`; `failed` is terminal and a demand on it, or from inside the object's own thunk, is no claim on every profile; no `evaluated` state, so `realized?` of an inner LazySeq unwrapped by an outer one is no claim; Iterate and Cycle are heap objects with the same state machine | §10.2 |
| D18 | Host fields (`Host.lz`) for differences in how much an operation forces, while they stay few (Q17) | §10.6, §10.7 |
| D19 | Producers ported verbatim from clojure.core with attribution, into the EPL module only (Q18) | §10.4 |
| D20 | S4b.3's producer list as proposed (Q19); transducers (`sequence`/`eduction`) are a follow-up after S4b (Q20) | §10.11 |
| D21 | A1–A6 are the concurrency interface for Klara (Q22); jvm112 models Clojure 1.12.0 (before CLJ-2924, `74db134e`, first in 1.12.4), jvm113 1.13.0-alpha11 | §10.7, §10.8 |
| D23 | Every no claim carries its cause, the rule that declined (`CljCore.Why` on the no-claim outcomes; the registry `ansatz.clj-core.causes`); a cause is metadata no rule reads; the gate fails on a no claim without a known cause | §11.1 |
| D24 | The fragment boundary is a verdict of its own, `outside`, decided statically: reader probes, D12's forms, Ratio/BigInt/BigDecimal and host constants, interop, records/types/protocols, namespaces, `defmacro`, foreign macros, library redefinition | §11.2 |
| D25 | Hash values are unspecified and not formalized: `hash` and its kin are no claim (`:hash/value`); hash order stays the oracle's (D13) | §11.3 |
| D26 | Library additions: `float?`/`double?` per tower, transients copy on write (a stale one no claim), multimethods by `=` without hierarchies (revises D9 for multimethods); `reduce` over an Iterate under `quiet*` (A5); metadata and sorted collections deferred | §11.3 |
| D22 | `Host.arrayMap` is read per operation (Q13, resolved in S4 stage 2): whether an assoc of a new key keeps an array map, from the entries after it and whether the key is a keyword; a literal is built as by assoc from `{}`; jvm113 is the jvm112 table under 1.13's rule | §3.6, §8 |

### 9.2 Open

The numbering is kept stable; Q6–Q9, Q13 and Q14 moved to §9.1. The **Klara questions (Q1–Q5, Q11) block only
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
- **Q15–Q22. Laziness (S4b).** Resolved in review: D17–D21 (§10.12).
- **Q23–Q27. S5 (§12.10):** exact move counts; `ObsK` to S6; `HostWF` per profile; Theorem B's
  share of S5; where the generic observation library lives. The decisions proposed with them are
  D27–D35.

---

## 10. Laziness (S4b)

**Status: design approved in review (2026-11-30; the answers to Q15–Q22 are D17–D21, §10.12);
S4b.1–S4b.4 are built, as §10.13 "S4b as built" records (S4b.5 is part of S5).** Revision 3 put real laziness in
M4/M5 (§1.4, §1.6, D5). Review moved it forward into M1b, as step **S4b** between S4 and S5
(D16). This section specifies it; where it differs from §1.4 and §3.5, it replaces them from S4b
on.

Sources: Clojure `~/Development/clojure` @ `2cea6925` (1.13 master), with 1.12.0 read from the tag
`clojure-1.12.0`; ClojureScript **1.12.145**, read from the tag `r1.12.145` (the checkout's working
tree is a 2016 snapshot and must not be used); SCI @ `0d38f0c9`. Host facts marked "probe" come
from `tools/clj-hosts/corpus/22-laziness.cljc` (143 probes, run once on all five hosts on
2026-11-30; the claims are in `tools/clj-hosts/results/laziness-hosts.md`) or from M0's
`40-seqs-laziness.cljc`.

### 10.1 What changes, in brief

| | v1 (S3, S4 stage 1) | S4b |
|---|---|---|
| A lazy seq | the flat items of its eager realization, kind `lazy` | a heap object `lzy id` with a memo state (§10.2) |
| Library producers (`map`, `filter`, …) | realized at the call under `quiet` | ported from clojure.core: `lazy-seq` bodies with their chunked branches (§10.4) |
| When a thunk runs | at the call, under `quiet` (its effects are no claim) | when a demand reaches it, at the demand site: its effects, throws and reads are claims |
| Chunking | no claim (`:chunk/*`) | exact, per source and per transformation, from `Host.chunk` (§10.4) |
| Infinite seqs | out of scope (exhausted) | in scope; a program that demands infinitely many elements runs out of fuel (§10.5) |
| Which `try` catches a realization error | no claim (`:lazyex/*`) | the `try` around the demand (§10.6) |
| `quiet` | the eager realization frame | kept, narrowed: unported producers, and demands the hosts disagree on (§10.6) |
| Concurrency | — | sequential; the memo's atomicity is an interface assumption for Klara (§10.8) |

The rest of the model is untouched: the oracle, the frames `bound`/`try_`, the heap of atoms, the
moves of §1.5.

### 10.2 Representation

**Design rule.** The model distinguishes exactly the host objects whose differences show at claim
level: the item values; the predicates `seq?`, `list?`, `counted?`, `chunked-seq?`, `realized?`;
the claim's `:list`/`:seq` tag; and *when* user code runs (effects, throws, reads). Identity of
sequences stays no claim (§3.5). Pure arithmetic sources (ranges, `repeat`) are values; sources
that memoize the result of user code (`LazySeq`, `Iterate`, `Cycle`) are heap objects.

**Terms** (additions to the mutual block of §3.3):

```clojure
;; values
(lzy     [id Nat])                        ; a heap object: a LazySeq, an Iterate node or a Cycle node
(scons   [x Tm] [tl Tm])                  ; a Cons cell whose rest tl is any seq value, e.g. a lzy
(chunked [xs (List Tm)] [tl Tm])          ; a ChunkedCons: a non-empty chunk, then the rest tl
(rng     [start Int] [end (Option Int)] [step Int])  ; LongRange (JVM) / IntegerRange (cljs);
                                          ;   end none: unbounded (the js `(range)`)
(rep     [n (Option Nat)] [x Tm])         ; Repeat: n copies of x, or infinitely many
;; runtime frame
(forcing [id Nat] [ran Bool] [b Tm])      ; heap object id's pending computation b, running at the
                                          ;   demand site; ran: the thunk has returned (seq being taken)

(a/inductive CljCore.Kind [] … (cseq [k Nat]))  ; a vector's ChunkedSeq: k items left in its current chunk
```

- `scons x tl` arises only where the tail is not materialized: `cons` onto a `lzy`, and the
  `(cons x (lazy-seq …))` cells that producers build. A Cons onto a materialized seq keeps S4's
  flat `coll (cons t) items`. The two read alike through `first`/`rest`; the normal form
  (flat whenever the tail is materialized) keeps S4 stage 1's code and proofs valid.
- `chunked xs tl` is what a chunked branch builds (`chunk-cons`). Its `rest` drops one item inside
  the chunk and gives `tl` after the last one (`ChunkedCons.more`; cljs `-rest`).
- `rng` and `rep` hold no user code, so forcing them has no effect; they are values, and their
  chunk structure is arithmetic (§10.4). Ranges over doubles, BigInts and ratios (`Range`) stay
  no claim, since their elements are computed with double arithmetic (§3.2).
- `isVal` holds for `lzy`, `rng` and `rep`, and for `scons`/`chunked` with value parts. `isData`
  holds for none of `lzy`, `scons`, `chunked` (they may reach state); `rng` and `rep x` of data are
  data. `forcing` is a frame, never part of a value.

**Heap objects.** The heap gains a second kind of entry, in the same log and the same id space as
atoms (allocation counter `a`):

```clojure
;; the memo state of a heap object's pending computation
(a/inductive CljCore.LzSt []
  (pending   [f Tm])        ; not run yet: f is a closure of no arguments
  (realizing)               ; running: a `forcing id` frame is in the term
  (failed    [ran Bool])    ; it threw: f itself (ran false), or taking the seq of f's result (ran true)
  (done      [v Tm]))       ; realized: a LazySeq's seq (nil or a seq value), an Iterate node's seed,
                            ;   a Cycle node's current seq

(a/inductive CljCore.HObj []
  (lazy [st LzSt] [sure Bool])               ; LazySeq; sure: realized at a time every host agrees on
  (iter [f Tm] [st LzSt] [nxt (Option Nat)]) ; Iterate node: st computes the seed (f prev); nxt caches .next()
  (cyc  [all Tm] [st LzSt] [nxt (Option Nat)])) ; Cycle node: st computes current (or (next prev) all)

(a/inductive CljCore.Heap []
  (empty) (cell [id Nat] [vol Bool] [v Tm] [rest Heap])   ; atoms and volatiles (S3)
  (obj  [id Nat] [o HObj] [rest Heap]))                    ; lazy host objects (S4b)
;; as built since §10.14: a map from ids to slots (a cell and an object), the same reads
```

The three objects share one state machine (D17); only what a completion produces differs.

```
            demand                     completes with v
 pending f ────────▶ realizing ──────────────────────────▶ done v
                         │ throws
                         ▼
                      failed ran          (terminal: a later demand is no claim)
```

- `done` and `failed` are terminal; a demand that meets `failed` is no claim on every profile
  (D17, §10.2 "The memo on exceptions"). There is no transition out of `realizing` except through
  the frame's completion. Every other transition is a move (§10.3).
- **No state between "the thunk returned" and "its seq was taken".** The JVM has one (`sv` set,
  `lock` still held: the inner LazySeq that an outer one unwraps through `sval`), and `realized?`
  on it is false on the JVM hosts and true on the js hosts (probe `:lzr/inner-unwrapped`:
  `[true false]` on clj-1.12, clj-1.13, bb; `[true true]` on cljs, nbb). The model writes such an
  inner object `done s` with `sure` false, so `realized?` on it is no claim (D17).
- **Why `sure`.** A LazySeq realized inside `quiet` (§10.6), or realized only through another's
  unwrapping, was realized at a time or in a way the hosts do not agree on; `realized?` on it is no
  claim.
- **`failed ran`.** A thunk that threw leaves a LazySeq unrealized on every host (`realized?` false,
  `:lzr/after-throw`). A thunk whose result is not seqable (`(lazy-seq 1)`) throws when its seq is
  taken; afterwards `realized?` is false on the JVM (`lock` is still set) and true on cljs (`fn`
  is nil), so for `ran` true it is no claim.

**`lazy-seq` is a primitive, not a special form.** The front end intercepts the macro (as it does
`binding`, §1.1) and translates `(lazy-seq body…)` to `(prim lazySeq [(fn* [] body…)])`.

- The JVM expands it to `(new clojure.lang.LazySeq (^{:once true} fn* [] body))`, which is interop;
  SCI analyzes it as a special form (`sci.impl.analyzer/analyze-lazy-seq`) whose node builds a
  host `LazySeq`; cljs expands it to `(new cljs.core/LazySeq nil (fn [] body) nil nil)`.
- The closure gives the lexical capture for free, and its activation gives the body's closures
  their stamps (D10). The dynamic environment is not captured (§10.6).
- `lazySeq` allocates `lazy (pending f) true` and gives `lzy id`: an allocation outcome, one move.
- `^:once` (JVM locals clearing) is not modelled. It shows only when a thunk runs twice, which the
  model makes no claim on (below).

**What each operation does to a lazy seq.** Only `seq` forces a LazySeq; every other operation
reaches one through `seq` (`first`, `rest`, `next`, `count`, `nth`, `=`, `empty?`, destructuring,
`apply`'s spreading, `reduce`, `into`, `vec`, `doall`, `dorun`). Iterate and Cycle nodes are seqs
themselves: `seq` gives the node, and `first`/`rest`/`next` force their state. Counts are user-code
calls on an unchunked source; all five hosts agree unless the Forces column says otherwise.

| Operation on `s = (map g (list 1 2 3))` | Forces | Probe | Model |
|---|---|---|---|
| creating `s`; `lazy-seq` | nothing | `:lzf/create-forces-nothing`, `:lzf/lazy-seq-body-unforced` | allocation |
| `seq`, `first`, `rest`, `empty?` | the first cell | `:lzf/seq-forces-one`, `…/first-…`, `…/rest-…`, `…/empty?-…` | `seq` |
| `next`, `second`, `nth 1` | two cells | `:lzf/next-forces-two`, `:lzf/second-forces-two`, `:lzf/nth-1` | `seq` of `rest` |
| `nth n` past the end, `count`, `last`, `doall`, `dorun`, `vec`, `into` | all | `:lzf/nth-out-of-range`, `:lzf/count-forces-all`, … | prelude loops over `seq`/`next` |
| `(doall 1 s)`, `(dorun 2 s)` | 2, 3 | `:lzf/doall-n`, `:lzf/dorun-n` | as `dorun n` walks: `seq` then `next` |
| `[a b]` / `[a & r]` destructuring | 2 / 2 | `:lzf/destructure-2`, `…-rest` | `nth`; `seq`/`first`/`next` |
| `seq?`, `sequential?`, `coll?`, `counted?`, `list?`, `realized?` | nothing | `:lzf/seq?-forces-nothing` | no demand |
| `cons` onto `s` | nothing | `:lzf/cons-onto-lazy` | `scons x (lzy id)` |
| `conj` onto `s` | **JVM hosts: the first cell; js hosts: nothing** | `:lzf/conj-onto-lazy` | `Host.conjSeqs` (`LazySeq.cons` is `RT.cons(o, seq())`; cljs `-conj` is `(cons o coll)`) |
| `reduce` stopped by `reduced` at the 2nd item | 2 | `:lzf/reduce-early` | `reduce` checks `reduced` before demanding more |
| `take 2` then `vec` | 2 | `:lzf/take-2` | `take` (1.12's: no look-ahead) |
| `drop 2`; then `seq` | 0; 3 | `:lzf/drop-2-unforced`, `:lzf/drop-2-seq` | `drop`'s `lazy-seq` |
| `=` against `[9 9 9]`, `'(9 9 9)`, either side | the cells up to the first mismatch | `:lzd/eq-lazy-left`, `:lzd/eq-vector-left`, `:lzd/eq-list-left`, `:lzd/eq-lazy-lazy` | lockstep (`ASeq.equiv`; `APersistentVector.doEquiv`'s iterator; cljs `equiv-sequential`); a longer side is found by demanding one more cell (`:lzd/eq-shorter-lazy`, `:lzd/eq-prefix-equal`) |
| `hash`, `str`, `pr-str` | all | `:lzd/hash-forces-all`, `:lzd/str-forces-all`, `:lzd/pr-str-forces-all` | the JVM's `str` is `Object.toString`, which hashes; its value is no claim (hash), the forcing is claimed. `pr-str` is output (M2) |
| `apply` of `(fn [& r])`, `(fn [a & r])`, `(fn [a b c d])` | 2, 3, 4 | `:lzd/apply-variadic`, `…-mixed`, `…-fixed` | `apply` demands `required + 1` cells for a variadic fn (`RestFn.applyTo`'s `RT.boundedLength`) and, for a fixed-arity fn, up to 21 cells to count the arguments (`AFn.applyToHelper`): all of them for a matching call |

**The memo on exceptions.** On the JVM a thunk that throws leaves `fn` set: `force()` assigns
`sv = fn.invoke(); fn = null`, and the throw skips both (`LazySeq.java`, 1.12.0 and master). cljs
likewise (`(set! s (fn)) (set! fn nil)` in `sval`). So every host runs the thunk again at the next
demand. What the re-run does differs:

| Probe | clj-1.12, clj-1.13 | bb | cljs, nbb |
|---|---|---|---|
| `:lazyex/second-realization` (M0; the thunk closes over a local atom) | `[:first :second 1]`: the re-run throws, the atom is not incremented | `[:first () 1]` | `[:first :second 2]` |
| `:lzx/reforce-closing-over-local` (throws once, then gives `[:ok]`) | `[:first :second 1]` | `[:first nil 1]` | `[:first (:ok) 2]` |
| `:lzx/reforce-closed-thunk` (the same, closing over vars only) | `[:first [:ok] 2]`, as cljs | `[:first [] 1]` | `[:first [:ok] 2]` |
| `:lzx/reforce-map-cell` (a `map` cell whose `f` throws once) | `[:first nil 1]`: the re-run sees `coll` cleared and gives an empty seq | `[:first nil 1]` | `[:first 7 2]` |
| `:lzx/non-seqable-result` (`(lazy-seq 1)`, forced twice, then `realized?`) | `[:first nil true]` | `[:first nil true]` | `[:first :second true]` |

- **JVM: `^:once` locals clearing.** `lazy-seq`'s fn is `^{:once true}`: the compiler clears its
  closed-over fields at their last use in the first run. The re-run reads `nil` for them: in
  M0's probe `(swap! nil inc)` throws, before the atom changes, and a `map` cell re-run finds its
  `coll` cleared and silently gives an empty seq. A thunk that captures no locals (it reaches its
  state through vars) re-runs faithfully, as on cljs.
- **bb: the SCI node is cleared too.** SCI's `lazy-seq` node is a host `^:once` closure over the
  analyzer's node and bindings (`(lazy-seq (t/eval ana ctx bindings))`); its re-run evaluates
  nothing and gives `()` or `nil`, whatever the thunk.
- **js hosts** re-run the thunk with its closure intact.
- **A non-seqable result.** The JVM's `realize` sets `sv = null` before `RT.seq` throws, so the
  next demand finds no thunk and no value and gives `nil` (realized). cljs stored the raw result
  (`s`) and takes its seq again at each demand, which throws again.

**The model (D17): a demand that meets `failed` is no claim, on every profile and for every
heap object.** The hosts agree on a re-run only for a thunk that closes over no locals, and only
four of the five (bb clears even that one); modelling that case would need a front-end flag and a
Host field for a pattern no idiomatic program relies on. The first throw is a claim: it leaves the
object `failed`, and the probes' first components (`:first`) are claimed. A non-seqable result
throws at the first demand and leaves `failed true`.

**Re-entrant forcing** (a thunk that demands its own LazySeq). The JVM's lock is a
`ReentrantLock`, so the same thread re-enters `force()`, finds `fn` still set and runs the thunk
again, nested; cljs has no lock and does the same. Each completed run overwrites the memo, so the
outermost result wins: `:lzre/bounded-self-force` (a self-reference cut off by a counter) gives
`[[1 2 :base] 3]` on clj-1.12, clj-1.13, cljs and nbb (the thunk captures no locals), `[[1] 1]`
on bb. Unbounded self-reference overflows the stack on every host (a resource limit, §3.7). **The model answers no claim when a
demand meets `realizing`.** This is the analogue of Haskell's `<<loop>>` (a black hole entered by
its own thread) and of OCaml's `Lazy.Undefined` for a recursive force, which CljCore does not
claim because the hosts do neither.

**`realized?`** reads the state and forces nothing:

| Object | `realized?` | Probe |
|---|---|---|
| LazySeq `pending`, `realizing`, `failed false` | false | `:lzr/fresh`, `:lzr/inside-own-thunk`, `:lzr/after-throw` |
| LazySeq `failed true` (its result was not seqable) | no claim (JVM false, js true) | `:lzx/non-seqable-result` |
| LazySeq `done` | true; no claim when not `sure` (realized under `quiet`, or only through an outer LazySeq's unwrapping) | `:lzr/after-seq`, `:lzr/empty-lazy`; `:lzr/inner-unwrapped` (no claim for the inner) |
| Iterate node, Cycle node | whether its state is `done` (the head of `iterate` and of `cycle` is) | `:lzr/iterate-head`, `:lzr/iterate-rest`, `:lzr/cycle`, `:lzr/cycle-rest` |
| `rep` | JVM hosts throw (`Repeat` is not `IPending`); js hosts false (`-realized?` is constantly false) | `:lzr/repeat` |
| `rng`, `scons`, `chunked`, collections | throws (not `IPending`) | `:lzr/range`, `:lzr/cons-cell` |

**Equality and hashing.** `=` with a lazy operand is a control primitive that steps to a lockstep
walker in the prelude (one per tower if a probe ever separates them; so far one): demand the next
cell of each side, left side first, compare the items with `=`, stop at the first mismatch or at
the end of either side. This is what `ASeq.equiv`, the iterator loop of
`APersistentVector.doEquiv` (a `LazySeq` is `IPersistentCollection` and not `Counted`, so the
size test is skipped) and cljs `equiv-sequential` do: all the `:lzd/eq-*` probes agree on all
five hosts. The `Counted` short-cuts (a vector against a `rng`, cljs's `counted?` test) apply
only to sources without user code. `hash` and `str` demand every cell, in order.

**Kinds of the cells** (replaces S4 stage 1's `realized`, which was no claim):

| Value | `seq?` | `list?` | `chunked-seq?` | claim tag |
|---|---|---|---|---|
| `lzy` (LazySeq) | true | false | false | `:seq` |
| `lzy` (Iterate, Cycle) | true | false | false | `:seq` |
| `scons` | true | JVM false, js true (`IList`) | false | as `coll (cons t)` (§3.2) |
| `chunked` | true | false | true | `:seq` |
| `coll (cseq k)` | true | false | true | `:seq` |
| `rng` | true | false | true | `:seq` |
| `rep` | true | false | false | `:seq` |

Probes: `:cht/list?-of-cells` (`[false false false false]` on the JVM hosts,
`[true true false true]` on the js hosts: a `map` over a small vector builds Cons cells on cljs,
see §10.4), `:chs/seq-of-vector-chunked?`, `:chs/chunked?-of-map`, M0 `:s4s/*`.

### 10.3 Forcing in the evaluator

**Demands.** A primitive that needs the seq of a heap object answers, instead of a value, a
*demand* on it; `ev` turns the demand into moves. The primitive is retried afterwards: `ev`
re-traverses from the root at each step (§3.5), so the retry is the same redex seen again, now with
the object further along. Writing `D` for the redex that demanded object `id`:

| Heap object `id` | Move |
|---|---|
| `pending f` | write `realizing`; the redex becomes `(do (forcing id false (f)) D)` |
| `realizing` | `noClaim` (re-entrant, §10.2) |
| `failed ran` | `noClaim` (D17) |
| `done s` | the redex reads `s` |

For an Iterate node the demand comes from `first`, `rest` or `next` (`Iterate.next()` calls
`first()`, then allocates the next node once and caches it in `nxt`); for a Cycle node likewise
with `current()`. The probes fix the counts: `(rest (iterate g 0))` and `(next (iterate g 0))`
call `g` 0 times, `(rest (rest …))` once, `(nth … 5)` five times and a second `(nth … 3)` none
(`:inf/iterate-calls-*`, `:inf/iterate-memo`); `cycle` takes the seq of its argument when it is
called (`Cycle.create(RT.seq(coll))`; cljs `(seq coll)`), so one cell is forced before any use
(`:inf/cycle-seqs-at-creation`).

**The frame `forcing id ran b`.** It sits where the demand was made, so `b` runs in the demand
site's context: its `bound` frames, its `try_` handlers, inside or outside `quiet`. `ran` says
whether the thunk has returned. Its outcome function:

- `b` is a value `v` and `ran` is false (a LazySeq's thunk returned `v`): the frame becomes
  `forcing id true (seqU v)`, one move. `seqU` takes the seq of `v`, unwrapping nested LazySeqs
  as `LazySeq.unwrap` and cljs's `-seq` loop do: it demands each one in turn and writes the ones
  it realizes with `sure` false (§10.2).
- `b` is a value `v` and `ran` is true: write `done v` (a LazySeq's seq; an Iterate node's seed, a
  Cycle node's current, whose frames start with `ran` true) and leave `v`, which the enclosing
  `do` drops; one move.
- `b` throws `x`: write `failed ran` and throw `x` from the frame's place. The handlers around the *demand* see it: `:lzx/caught-at-force`,
  `:lzx/not-caught-at-creation`, M0 `:lazyex/escapes-try`, all common.
- every other outcome passes through, as through `bound`: `pub`, `setd` (a `set!` in a thunk sets
  the binding of the demand site: `:lzb/set!-in-thunk`), `store`, `alloc`, nested demands,
  `call`. `noClaim` is absorbing.

**New outcomes.** `Out.oalloc [o HObj] [k Tm]` (allocate a heap object; `k` binds `lzy id`) and
`Out.hw [id Nat] [o HObj] [k Tm]` (write a heap object). Both pass every frame: `bound`, `try_`,
`forcing`, and `quiet`, which instead of turning them into `noClaim` clears `sure` in a LazySeq
it writes (§10.6). `settle` applies them at the root.

**Moves** (§1.5): allocating an object, starting a force, the step to `seqU`, completing a force
and the retried primitive are one move each; the thunk's beta and the `do` that drops the frame's value are the
usual ones. So forcing is a step, and the budget counts it.

**`swap!`'s retry test** counts writes to atom cells only (S3 used the heap's length, which object
writes would now change).

### 10.4 Chunking

**Sources.** Which sources yield chunked seqs, and the shape of their chunks (probe counts are the
calls `(first (map g src))` makes, all hosts unless said):

| Source | JVM hosts | js hosts | Model | Probes |
|---|---|---|---|---|
| vector, more than 32 items | `ChunkedSeq`: the 32-item leaves of the trie and the tail, aligned to multiples of 32 of the vector index | the same | `coll (cseq k)`, k = items left in the current leaf | M0 `:chunk/vector` 32; `:chs/vector-33` and `:chs/vector-tail` 40 (leaf 32 + tail 8) |
| vector, at most 32 items | chunked (one leaf, the tail) | **unchunked**: `PersistentVector.-seq` gives an `IndexedSeq` of the tail for `cnt ≤ 32` | `cseq` on the JVM profiles, `seq ins` on the js profiles | `:lzx/throw-mid-chunk` (10 items: 4 calls then the throw, vs. 1 call and no throw), `:lzb/partial-chunked`, `:chs/seq-of-vector-chunked?` |
| `rest`, `next`, `drop n`, `nthnext n` of a vector seq | stays in its leaf: the first chunk is shorter | the same (`-drop` on a long vector) | `cseq (k - 1)` | `:chs/rest-vector`, `:chs/next-vector` 31; `:chs/drop-vector`, `:chs/nthnext-vector` 27 |
| `subvec` | unchunked (`APersistentVector.Seq`) | unchunked | `seq ins` | `:chs/subvec` 1 |
| `(range n)`, `(range a b)`, `(range a b s)` over longs | `LongRange`: chunks of 32 from its current start; `rest`/`drop` re-base | `IntegerRange`: the same | `rng`, chunks `min(32, remaining)` from `start` | M0 `:chunk/range-100`; `:chs/rest-range`, `:chs/drop-range`, `:chs/range-start-step` 32 |
| `(range)` | `(iterate inc' 0)`: unchunked | `IntegerRange` to `Number.MAX_VALUE`: chunked | JVM: an Iterate node; js: `rng 0 none 1` | M0 `:chunk/range-infinite` 1 vs 32; `:chs/chunked?-infinite-range` |
| ranges over doubles | `Range`: aligned (`rest` keeps its chunk) | `Range`: re-based | no claim (double arithmetic) | `:chs/range-double` 32; `:chs/rest-range-double` 31 vs 32 |
| lists, Cons cells, strings, maps, sets, `keys`, rest arguments | unchunked | unchunked | as now | M0 `:chunk/list`, `:chunk/set`; `:chs/string`, `:chs/array-map`, `:chs/hash-map`, `:chs/keys`, `:chs/rest-args` 1 |
| `iterate`, `repeat`, `cycle`, `repeatedly` | unchunked | unchunked | Iterate / `rep` / Cycle / LazySeq | M0 `:chunk/iterate`; `:chs/repeat-n`, `:chs/repeat-inf`, `:chs/cycle` 1 |

**`Host.chunk` = 32 on all five profiles**: the vector's branching factor, `LongRange`'s and
`IntegerRange`'s `CHUNK_SIZE`, and the chunk of `chunk-buffer`s in the producers. One new field
says which vectors seq to chunks: `Host.vecChunkMin` (the least count of a vector whose seq is
chunked: 1 on the JVM profiles, 33 on the js profiles).

**Transformations.** The producers are clojure.core's definitions, ported with their
`chunked-seq?` branches. A chunked branch applies the function to the whole current chunk, left to
right, before it returns the first cell, and builds `chunked`; an unchunked one builds
`scons x (lzy …)`. The probes confirm the counts on all five hosts:

| Producer | Chunk-preserving | Probes (`first`, chunked source of 100) |
|---|---|---|
| `map` (one collection), `filter`, `remove`, `keep`, `keep-indexed`, `map-indexed` | yes | M0 `:chunk/filter`, `:chunk/keep`; `:cht/remove`, `:cht/keep-indexed`, `:cht/map-indexed` 32; `:cht/map-map` 64 (two stages); `:cht/filter-sparse` 64 (the first hit is in the 2nd chunk); `:cht/filter-none` 100 |
| `concat`, `lazy-cat`, `mapcat` | yes (`concat` re-chunks a chunked argument) | M0 `:chunk/mapcat`; `:cht/concat-chunked`, `:cht/lazy-cat` 32 |
| `for` (`:when`, nested), `doseq` | yes (the macros' chunked expansions) | M0 `:chunk/for`; `:cht/for-when`, `:cht/for-nested` 32 |
| `drop`, `rest`, `next` of a `chunked` | keeps the rest of the chunk | `:cht/drop-then-map` 63 (32 + 31) |
| `take`, `take-while`, `partition`, `interleave`, `distinct`, `map` over two or more collections, `iterate`, `repeatedly`, `take-nth` | no: one cell per item; but they consume their source cell by cell, so a chunked source still realizes chunk-wise | M0 `:chunk/take-1`, `:chunk/map-two-colls` 1; `:cht/take-then-map` 1; `:cht/take-while-map`, `:cht/partition`, `:cht/interleave`, `:cht/distinct` 32 |
| `nth`, `drop` past a chunk boundary, `some`, `reduce` with `reduced` | demand chunk by chunk | `:cht/nth-32`, `:cht/second-chunk-via-rest` 64; `:cht/some-chunked` 64; `:cht/reduce-early-chunked` 32 |
| `sequence` with a transducer | `chunkIteratorSeq`: 32 items plus one look-ahead | M0 `:chunk/sequence-xform` 33: stays no claim in S4b; transducers are a follow-up (D20) |

**Chunk primitives.** `chunked-seq?`, `chunk-first` (a chunk value: the items, as a `coll`
of a new kind `chunk`), `chunk-rest`, `chunk-next`, `chunk-cons` and `count`/`nth` on a chunk
become primitives; the producers' `chunk-buffer`/`chunk-append` loops become one internal
primitive application per item, in order (`(chunk-cons (chunk-map f c) (map f (chunk-rest s)))`),
so the effects and the point where a throw stops the chunk are the same
(`:lzx/throw-mid-chunk`: on the JVM hosts the 4th call throws and `first` throws). User code that
calls `chunk-buffer`, `chunk-append` or `.nth` on a chunk is interop or a mutable buffer: no
claim. `for` and `doseq` are intercepted by the front end (§1.1) and translated to the model's
ports of their expansions.

**Porting the producers** (D19): they are copied verbatim from clojure.core, with attribution,
into the EPL-1.0 module only, in the header style `prelude.edn` already uses (clojure.core's
notice and "Derived from clojure/core.clj", `prelude.edn:1-10`); interop in their bodies becomes
the chunk primitives above. Nothing Clojure-derived goes into the Apache-licensed part of
Ansatz. A js profile uses the cljs definition where the two differ (§10.7).

### 10.5 Infinite sequences

- **Sources.** `(range)` (per profile, §10.4), `iterate`, `repeat`, `cycle`, `repeatedly`, and any
  recursive `lazy-seq` (`(fn nat [n] (lazy-seq (cons n (nat (inc n)))))`, M0 `:lazy/lazy-seq-fn`)
  produce cells only on demand; `lazy-cat`, `concat`, `map` over several of them likewise. The
  probes in `22-laziness` section "infinite sources" agree on all five hosts.
- **The step semantics stays deterministic.** A demand, its frame and its completion are moves of
  `step`, which stays a function of the configuration (and the oracle, unused here). Nothing about
  forcing is a choice.
- **The clock stays sound.** Divergence is running out of fuel, as before: `(count (range))` or
  `(last (iterate inc 0))` demands forever and is `exhausted` at every budget, which is no claim
  (the host loops or times out; `timeout` is no claim). A program that demands a finite prefix
  needs a finite budget, and `run_mono` (S2) gives the same result for every larger one. There is
  no step that "evaluates an infinite seq": `rng 0 none 1`, `rep none x` and an Iterate node are
  finite terms.
- **Observation.** The harness realizes a returned seq up to 1001 items (`norm-seq`:
  `(doall (take 1001 xs))`, then 1000 items and `:more`), *after* the probe's function returned and
  outside its `try`, capturing output; a throw there is the probe's claim (M0
  `:lazyex/returned-throws-on-realize`, `:lzx/throw-at-observation`). The model runs the same
  observation as a prelude function `observe` after the probe's thunk (§7.1 step 3), and `claimOf`
  (§3.7) reads realized objects through the heap and cuts at 1000 items, so `(map inc (range))`
  (M0 `:lazy/infinite-result`) is a claim. `ObsC` is defined on the observed result.

### 10.6 Interaction with the state model

**Dynamic bindings.** A thunk does not capture the dynamic environment; it sees the bindings of
its demand site, because the `forcing` frame is placed there and `ev` extends `dyn` at the `bound`
frames on the way down (§3.5). This is the classic escape, and it is what every host does:

| Probe | Result (all hosts) |
|---|---|
| `:dyn/lazy-escapes-binding`, `:lzb/created-inside-forced-outside` (created inside `binding`, realized outside) | the root: `[1 1]` |
| `:lzb/created-outside-forced-inside` | the binding: `[2 2]` |
| `:lzb/partial-unchunked` (first item inside the binding, the rest outside) | `[2 [2 1]]` |
| `:lzb/partial-chunked` (the same over a 2-item vector) | JVM hosts `[2 [2 2]]` (one chunk), js hosts `[2 [2 1]]` (a small vector is unchunked) |
| `:lzb/set!-in-thunk` | the binding at the demand site is set |

`bound-fn` and binding conveyance to other threads are not in M1.

**Vars and atoms** are read when the thunk runs: a redefinition between creation and realization
is seen (`:lzb/var-redef-between`, M0 `:rev/lazy-sees-redefinition`; cljs has no
`alter-var-root`), and so is an atom's new
value (`:lzb/atom-read-at-force`). With the demand point modelled, these reads are claims; §1.4's
rule that made them no claim applies only inside `quiet`.

**`quiet` remains, narrowed** to realizations whose timing the model does not know:

1. **Unported producers** (transitional). A library function not yet ported lazily keeps v1's
   eager realization under `quiet`, so the gate never sees a wrong claim while S4b proceeds one
   producer at a time. Its result is a LazySeq in state `done` with `sure` false.
2. **Demands the hosts disagree on.** Where a probe shows the hosts force different amounts and the
   difference is not worth a Host field, the primitive realizes under `quiet`. `22-laziness`
   found no such case: `=`, `hash`, `str`, `apply`, `nth`, destructuring and the producers force
   the same amounts on all five hosts, and the one difference, `conj`, gets a Host field. The
   mechanism stays for operations not probed yet.
3. Inside `quiet`, a demand still forces (a `forcing` frame inside `quiet`), object writes pass
   with `sure` cleared, and the thunk's state changes, throws and reads are no claim, as in v1.

**Errors at realization** are thrown at the demand site, through the `forcing` frame: the `try`
around the demand catches them, the `try` around the creation does not, and a `finally` around the
creation runs before the thunk (`:lzx/finally-runs-before-force`: `[:finally [:elem 1]]` on all
hosts). A throw part-way through a chunk leaves the object `failed` and the effects of the
chunk's earlier calls done.

**Outcome machinery.** Besides `Out.oalloc`/`Out.hw` (§10.3) nothing changes: `noClaim` absorbs,
`exhausted` is the budget, `thrown` crosses `forcing` as described, and `Allowed` (§3.5) is
unchanged, since forcing consults no oracle.

**Interplay with hash order.** A lazy seq over a hashed map or set iterates in the oracle's order
(§3.5); the oracle is a function of the keys, so realizing later does not change the order.

### 10.7 Profiles

| | jvm112 (Clojure 1.12.0) | jvm113 (1.13.0-alpha11) | bb (1.12.200: SCI over its bundled JVM library) | cljs (1.12.145) | nbb (1.6.215: SCI, cljs library) |
|---|---|---|---|---|---|
| LazySeq | `ReentrantLock`; non-volatile `lock` read on the fast path (§10.8, A3) | `ReentrantLock`; `volatile` `lock` (CLJ-2924) | the host's, built by SCI's `lazy-seq` node (its Clojure patch level not checked) | no lock (single-threaded) | cljs's, built by SCI's node over a plain fn |
| `Host.chunk` | 32 | 32 | 32 | 32 | 32 |
| `Host.vecChunkMin` | 1 | 1 | 1 | 33 | 33 |
| `(range)` | `(iterate inc' 0)` | the same | the same | `IntegerRange` to `MAX_VALUE` | the same |
| re-demand after a throw (`failed`) | no claim | no claim | no claim | no claim | no claim |
| `realized?` of an unwrapped inner LazySeq | no claim | no claim | no claim | no claim | no claim |
| `Host.conjSeqs` (`conj` onto a LazySeq forces it) | true | true | true | false | false |
| `realized?` of `repeat` | throws | throws | throws | false | false |
| re-entrant demand | no claim | no claim | no claim | no claim | no claim |

- The versions are the ones the harness runs (`tools/clj-hosts/deps.edn`: Clojure 1.12.0, as
  Ansatz pins; 1.13.0-alpha11; ClojureScript 1.12.145). jvm112 therefore models **1.12.0**, before
  the CLJ-2924 fix; jvm113 models alpha11, which has it. The sequential behaviour of every probe
  is the same on both (§10.8, A3).
- bb differs from jvm112 only where SCI's `^:once` node runs a second time: its closure holds the
  analyzer's node and bindings, so every re-run is cleared, even of a thunk that closes over no
  locals (`:lzx/reforce-closed-thunk` gives `[:first [] 1]`, `:lzre/bounded-self-force`
  `[[1] 1]`). The model makes both no claim on every profile, so bb is jvm112 here.
- nbb is cljs here: SCI's cljs branch builds `cljs.core/LazySeq` over an ordinary fn.
- The new fields go into a sub-record `Host.lz : LzProfile` to keep §3.6's table readable.
  Klara's profile `K` would need values for them; that is Klara's to decide (§10.8).

### 10.8 Concurrency: the interface Klara may rely on

CljCore's semantics is sequential (§1.5): one thread, and a heap object's computation runs inside
the one `forcing` frame that started it. CljCore does not model a second forcer. What it states, as
the interface for a memory model built on top (Klara's, §4), without fixing that model:

- **A1. Linearizable memo.** Each heap object's transitions (§10.2) are atomic: a reader sees
  `pending`/`failed`, `realizing`, or a completed state, never a torn one.
- **A2. At most one running computation per object.** A demand that meets `realizing` from another
  thread waits until the state leaves `realizing` (the JVM's `ReentrantLock`); from the same thread
  it is CljCore's re-entrant case (no claim).
- **A3. Publication.** A completed state happens-before every later read of it. Verified against
  the Clojure history: in 1.12.0 to 1.12.3 (tags `clojure-1.12.0` … `clojure-1.12.3`)
  `LazySeq.lock` is a plain field, and `seq()` reads it, then `s`, without taking the lock once it
  is null; `sval()` likewise tests the plain `fn`. A thread may therefore see `lock == null` before
  the write of `s`. Commit `74db134e` ("CLJ-2924 - LazySeq - fix visibility issues with
  non-volatile reads", 2025-12-09) makes `lock` `volatile`, reads `s` only after a read of `lock`
  and drops the unlocked `fn` test. The first tags that contain it are `clojure-1.12.4`
  (2025-12-10) and, on the 1.13 line, every tag from `clojure-1.13.0-alpha1` on. jvm112 models
  1.12.0 (§10.7), so a jvm112 memory model must either assume A3 or treat that read as racy;
  jvm113 (alpha11) gives A3 through the volatile.
- **A4. Failure releases.** A throwing computation leaves the object `failed` and releases
  waiters, which then run the thunk again themselves (JVM: a second thread re-runs the `^:once`
  fn with its locals possibly cleared). CljCore makes that re-run no claim (D17), sequentially as
  well.
- **A5. Iterate and Cycle are racy memos.** Their state fields are `volatile` without a lock
  (`Iterate.first()`, `Cycle.current()`): two threads may both run `f`. Their docstrings require
  `f` to be free of side effects; CljCore's sequential claims carry over only for such `f`.
- **A6. The dynamic environment is the forcer's** (§10.6): a LazySeq realized on another thread
  sees that thread's bindings (conveyed by `future`/`binding-conveyor-fn` on the JVM).
- cljs and nbb are single-threaded: A1–A6 hold trivially.

The JVM probe `:lzc/two-futures-force-once` (two futures realize one LazySeq whose thunk sleeps)
gives `[(1) (1) 1]` on clj-1.12, clj-1.13 and bb: one run, as A2 says.

For comparison: Haskell blocks other threads on a black hole and raises `<<loop>>` (`NonTermination`)
for its own; GHC's lazy black-holing may evaluate a thunk twice, harmless because it is pure.
OCaml 5's `Lazy.force` never blocks: a recursive or concurrent force raises (`Lazy.Undefined`; the
concurrent case is documented as raising too) **(recalled)**. Lean's `Thunk` is pure in the logic
(`Thunk.get (Thunk.mk f) = f ()`), and its memo is a runtime matter (`lean_thunk_get`)
**(recalled)**. Clojure's LazySeq is none of these: it blocks other threads, re-enters for its own,
and memoizes the results of effects. That is why CljCore states the memo as heap state, not as a
pure suspension.

### 10.9 Metatheory (S5)

What S4b changes in the invariants and theorems of S5 (§8). §12 plans S5 and refines this table:
the demand rules below become derived rules of the relation (§12.2), and S4b.5 is step S5.5
(§12.5).

| Property | Change |
|---|---|
| Determinism (`step` is a function per oracle) | unchanged: forcing consults no oracle |
| `run` monotone in fuel (`run_mono`) | unchanged: its proof uses only that `move` is a function (as for S3's outcomes) |
| `WS` | extended to the heap: every term in a heap object is closed (`WSHeap`); preserved because the closures a demand stores are values of a closed term |
| Heap well-formedness | new `HWF a h t`: every `lzy id` and `cell id` in `t` and `h` has `id ≤ a` and an entry of its sort (an id is an atom or an object, never both) |
| Frame coherence | new `FC h t`: an object is `realizing` iff exactly one `forcing id` frame occurs in `t`, in evaluation position; frames never occur inside values or under binders. Preserved by `step`; it is what makes "a demand meets `realizing`" mean re-entrance |
| Monotone objects | new: heap logs only grow; an object's state moves along §10.2's diagram (`done` and `failed` terminal); `sure` only goes from true to false |
| Progress | extended: a demand on `pending` steps, on `realizing` or `failed` halts with `noClaim`, on `done` the retried primitive steps |
| Context lifting (`lift-step`/`lift-star`) | adds the `forcing` frame (and `quiet`'s new arms) |
| `noClaim` absorbing | extended to `forcing` |
| Clocked big-step (§5.1) | new rules for a demand (below); equivalence with `run` as before |
| Observation (`ObsC`, §3.7) | defined after `observe` (§10.5), reading realized objects through the heap |

**Big-step rules for a demand** (configurations carry the heap; `⇓` with its clock as in §5.1):

```
h(id) = lazy (pending f) σ   ⟨h[id ↦ realizing], (f)⟩ ⇓ ⟨h₁, val v⟩
⟨h₁, seqU v⟩ ⇓ ⟨h₂, val s⟩   ⟨h₂[id ↦ done s], D⟩ ⇓ o
──────────────────────────────────────────────────────────── Force      (D a redex that demands id)
⟨h, D⟩ ⇓ o

h(id) = lazy (pending f) σ   ⟨h[id ↦ realizing], (f)⟩ ⇓ ⟨h₁, thrown x⟩
──────────────────────────────────────────────────────────────────── Force-throw
⟨h, D⟩ ⇓ ⟨h₁[id ↦ failed false], thrown x⟩

h(id) = lazy (pending f) σ   ⟨h[id ↦ realizing], (f)⟩ ⇓ ⟨h₁, val v⟩   ⟨h₁, seqU v⟩ ⇓ ⟨h₂, thrown x⟩
──────────────────────────────────────────────────────────────────────────────────────── Force-seq-throw
⟨h, D⟩ ⇓ ⟨h₂[id ↦ failed true], thrown x⟩

h(id) = lazy st σ,  st = realizing  or  st = failed r
────────────────────────────────────────────────── Force-stuck
⟨h, D⟩ ⇓ noClaim
```

plus the rule that reads a `done` memo, and the same rules for Iterate and Cycle nodes (without
the `seqU` premise). The clocked evaluator charges the moves of §10.3, so the equivalence theorem keeps its form
(`c ⇓ o ↔ ∃ n, run H or n c = o` for `o ≠ exhausted`). A divergent demand has no derivation, as
any divergent program.

**Optional, if cheap:** *memo transparency*: for an object whose computation is inert (no state
change, throw, read of state, or demand on itself), running it at each demand instead of once
gives the same result up to `realized?`. This is the statement that justifies Lean's view of
`Thunk` for that fragment, and it would let a denotation (§5.1) treat inert lazy seqs as streams.

**Regression property (tested, not proved):** wherever v1 claimed, S4b claims the same. The gate
checks it on the model corpus (no section loses an agreement); a theorem relating `quiet`'s eager
realization to the lazy one would need a simulation between flat and cell representations and is
not planned.

**Klara bridge.** λK's library is eager (Δ8, Δ16). Under S4b, Δ16's witness (`(try (map f xs)
(catch …))` with a throwing `f`) becomes a CljCore claim that differs from λK's, as the register
says; Theorem B's monitor must stop at a lazy producer whose function is not inert. That is a
Klara-side guard, listed here only because S4b makes it observable.

### 10.10 Regularity: what stays no claim, what becomes a claim

**Outside the claims, and why:**

| Behaviour | Why | Treatment |
|---|---|---|
| A demand that meets its own `realizing` object | the hosts re-run the thunk nested (outermost result wins) or overflow the stack; bb's re-run is cleared | no claim (D17) |
| Any demand on a `failed` object (a re-demand after a throw), on every profile | JVM: `^:once` locals clearing makes the re-run see cleared fields (compiler-dependent); bb clears every re-run; js re-runs faithfully | no claim (D17) |
| `realized?` of a LazySeq realized under `quiet`, or only through an outer LazySeq's unwrapping | realization time not shared by the hosts; the JVM keeps the inner one locked (`realized?` false), cljs marks it realized | no claim (`sure`, D17) |
| `realized?` after a thunk's non-seqable result threw | JVM false (lock still set), cljs true | no claim (`failed true`) |
| Transducers (`sequence`, `eduction`), `chunk-buffer`/`chunk-append`/`.nth` on chunks in user code | look-ahead (33), mutable buffer, interop | no claim; transducers are a recorded follow-up after S4b (D20) |
| `with-meta` on a LazySeq | the JVM realizes it (`new LazySeq(meta, seq())`); cljs copies the unrun `fn` into the new object, so the thunk may run twice | no claim (metadata, §1.1) |
| Ranges over doubles, BigInts, ratios | double arithmetic; JVM `Range` aligned vs cljs re-based | no claim |
| Holding the head, deep nesting of lazy seqs | memory and stack (`:stack/nested-lazy` overflows on four hosts, 5000 on bb) | resource limit, outside the claim (D14) |
| Two threads | concurrency is M5 / Klara | §10.8 |
| Printing beyond `str` | output | M2 (D8) |

**M0 and S4 probes that become claims** (when the corresponding producers are ported; they are
then added to the model corpus):

- `40-seqs-laziness`, now in the model corpus: `:lazy/basic`, `:lazy/lazy-seq-fn`,
  `:lazy/unrealized`, `:lazy/realized-after-first`, `:lazy/empty-lazy`, `:lazy/count-long-range`,
  `:lazy/infinite-result`, `:lazy/reduced`, `:lazy/partition` and `:lazy/dedupe-distinct` (when
  `partition`, `dedupe`, `distinct` are ported); all `:chunk/*` except `:chunk/sequence-xform`
  (transducers) and `:chunk/output-trace` (output, M2), with `:chunk/range-infinite` per profile;
  `:seqty/*`; `:lazyex/escapes-try`, `:lazyex/returned-throws-on-realize`,
  `:lazyex/realized-once`. `:lazyex/second-realization` stays no claim on every profile (D17).
- `10-evaluation`: `:order/for-is-lazy` (was "the macro for"), `:dyn/lazy-escapes-binding` (was a
  read inside `quiet`).
- `16-review`: `:rev/lazy-sees-redefinition` on jvm112, bb, nbb (with `constantly`).
- `21-entries-seqs`, js profiles: `:s4s/seq-lazy`, `:s4s/seq-lazy-list-q`, `:s4s/next-lazy`,
  `:s4s/seq-filter`, `:s4s/destructure-lazy-rest`, `:s4s/apply-lazy-rest-list-q` (S4's
  `realized` kind gives way to `scons`/`chunked`).
- `60-strings-names`: `:strof/lazy-seq` on the js profiles (the JVM's value is a hash).
- The contract corpora's "an empty lazy seq: no claim" notes (`:rest/any`, `:drop/any`,
  `:self/rest` in `80-contract-model`) become claims once `rest`/`drop` give `lzy` objects.
- All of `22-laziness` except the rows above: `:lzx/reforce-*` and `:lzx/non-seqable-result`
  (claimed up to the first throw, so no claim as a whole), `:lzr/inner-unwrapped`,
  `:lzre/bounded-self-force`, `:lzc/two-futures-force-once`, and the ranges over doubles
  (`:chs/range-double`, `:chs/rest-range-double`).

**Claims that change:** none known. A v1 claim was only made where realization was pure and
terminating and read nothing a later realization could see differently, and there the lazy result
has the same items (§1.4). The gate enforces it.

### 10.11 Build plan

| Step | Content | Exit criterion | Size |
|---|---|---|---|
| **S4b.0** | This section reviewed; `22-laziness.cljc` and its host claims committed (done with this proposal) | decided | — |
| **S4b.1** | Types: `lzy`, `scons`, `chunked`, `rng`, `rep`, `forcing`, `Kind.cseq`, `LzSt` (four states), `HObj`, `Heap.obj`, `Out.oalloc`/`Out.hw`, `Host.lz` (`vecChunkMin`, `conjSeqs`); `subst`/`lift`/`ws`/`erase`/`stamp`/`isVal` arms; `ιM`/`πM` unchanged (`πM` answers none on `lzy`) | kernel-checked; S1b–S4 tests green | 280–380 |
| **S4b.2** | Evaluator: `lazySeq`, demands from `seq`/`first`/`rest`/`next` and Iterate/Cycle, the `forcing` frame with `seqU`, `settle` arms, `quiet`'s new arms, atom-write counting for `swap!`, `realized?`; decode through the heap | the model corpus unchanged (no lost agreement); `:lzf/*`, `:lzr/*`, `:lzx/*`, `:lzb/*` claimed on their profiles, up to the no-claim rows of §10.10 | 450–650 |
| **S4b.3** | Prelude, ported verbatim from clojure.core with attribution into the EPL module only (`prelude.edn`'s header style; D19): `lazy-seq`-based `map` (1–n colls), `filter`, `remove`, `keep`, `keep-indexed`, `map-indexed`, `take`, `take-while`, `drop`, `drop-while`, `concat`, `lazy-cat`, `mapcat`, `range`, `iterate`, `repeat`, `cycle`, `repeatedly`, `doall`, `dorun`, `partition`, `interleave`, `distinct`; the chunk primitives; `for`/`doseq` intercepts; `=`/`hash`/`str` lockstep walkers; `apply`'s spreading | `40-seqs-laziness` and `22-laziness` in the model corpus: no `model-bug`, coverage reported | 700–900 |
| **S4b.4** | Harness: `observe` in the runner (§10.5); the host claims of `22-laziness` in `results/` (a full `bb hosts` + `bb classify`) | `bb cljcore-compare` clean on the whole model corpus | 100–150 |
| **S4b.5** (in S5) | The invariants and rules of §10.9; S5.5 in §12.5 | kernel-checked | +400–600 on S5 |

Time: about 2 weeks for S4b.1–S4b.4 (a guess). S4b starts after S4 stage 2, since both edit
`eval.edn` and `prelude.edn`, and before S5.

**Follow-ups after S4b** (recorded, not scheduled): transducers, i.e. `sequence` and `eduction`
with `chunkIteratorSeq`'s 32 + 1 look-ahead (M0 `:chunk/sequence-xform`), and the rest of the
lazy library beyond the S4b.3 list, which stays eager under `quiet` until then (D20).

### 10.12 Questions resolved in review

The user approved the design on 2026-11-30 with these answers; they are D17–D21 in §9.1.

- **Q15 (D17). Re-demand after a throw, and re-entrance: no claim on every profile.** `failed`
  is terminal; the closed-thunk flag and `Host.lzRetry` of the first draft are dropped, although
  `:lzx/reforce-closed-thunk` agrees on four hosts. A demand from inside the object's own thunk is
  no claim.
- **Q16 (D17). No `evaluated` state.** The states are `pending`, `realizing`, `done`, `failed`.
  `realized?` of an inner LazySeq unwrapped by an outer one is no claim (it is written `done` with
  `sure` false); `Host.lzEvalRealized` is dropped.
- **Q17 (D18). Host fields** for differences in how much an operation forces, while they stay
  few (now `conjSeqs`; `vecChunkMin` is a chunking field), in `Host.lz`; `quiet` only for
  unported producers and for differences not worth a field.
- **Q18 (D19). The producers are ported verbatim from clojure.core**, with attribution, into
  the EPL-1.0 module only, in `prelude.edn`'s existing header style. Nothing Clojure-derived
  goes into the Apache-licensed part of Ansatz.
- **Q19 (D20). S4b.3's producer list** as proposed (§10.11).
- **Q20 (D20). Transducers later**: `sequence`/`eduction` and their look-ahead are a follow-up
  after S4b (§10.11).
- **Q21 (D17). Iterate and Cycle are heap objects** sharing the memo state machine (§10.2).
- **Q22 (D21). A1–A6 (§10.8) are the interface for Klara.** The CLJ-2924 claim was checked
  against the Clojure history (commit `74db134e`, first in `clojure-1.12.4` and in every
  1.13.0 alpha); jvm112 models Clojure 1.12.0, the version the harness and Ansatz pin, and
  jvm113 models 1.13.0-alpha11.

### 10.13 S4b as built

Resources `ansatz/clj_core/{types,syntax,embed,eval,prims,prelude}.edn`, `ansatz.clj-core.{front,eval}`;
the harness runner (`clj-hosts.cljcore-runner`: the heap after a run, for `decode`); probes
`corpus/22-laziness.cljc`, now in `model-corpus.edn`. Where this differs from §10.1–§10.11 it
refines them; the spec's rules hold as written otherwise.

**Types (S4b.1).** `Tm` gains `lzy scons chunked rng rep forcing` as §10.2 has them, and one
more value, **`red [x Tm]`, a `Reduced` box**: §10.2's table claims that `reduce` stops at a
`reduced` item before demanding more (`:lzf/reduce-early`, M0 `:lazy/reduced`), which needs the
box as a value (`reduced`, `reduced?`, `deref`, `ensure-reduced`, `unreduced`). `Kind` gains
`cseq k` and `chunk` (§10.4) and **`svec`, a subvector**: §10.4's table makes `subvec`'s seq
unchunked (`:chs/subvec`, and on cljs it is a `Cons` over a lazy seq), and a subvector is not
`IDrop`, so the model must tell it from a vector; every other primitive sees it as a vector
(`primStep` converts it, and `conj`, `assoc`, `pop`, `subvec` keep or make one). `LzSt`, `HObj`,
`Heap.obj`, `Out.oalloc`/`Out.hw` and `Host.lz : LzProfile {vecChunkMin, conjSeqs}` are §10.2,
§10.3 and §10.7's. `(range)` and `realized?` of a repeat follow the tower (cljs.core's
definition, as other js differences do), so `LzProfile` has the two fields D18 names. The
syntax operations (`subst lift isVal wsb isData erase stamp`) have the new arms, and their 15
lemmas (now 48 minor premises each) are kernel-checked with their old proofs; `πM` answers none
on every new value, `collM` maps `cseq`, `chunk` to seqs and `svec` to a vector, and the
embedding round trips are unchanged.

**Evaluator (S4b.2)** (`eval.edn`, section "S4b"). A primitive goes through `lazyStep` first:
`seq first rest next` read a sequence through the heap (`hdSeq hdFirst hdRest hdNext`), whose
answer `Hd` is a result, a demand (§10.3's move: write `realizing`, the redex becomes
`(do (forcing id ran (f)) D)`), or a link (an Iterate or Cycle node's next, allocated once,
then recorded by `linkNext`: two moves). Refinements:

- **Unwrapping is iterative (forwarding).** A LazySeq whose thunk returned another LazySeq is
  written `done` with that LazySeq (`forcingOut`), and `lzRes` follows such links when it reads
  the seq; the inner one is demanded from the retried redex, not inside the outer frame. This is
  what `LazySeq.unwrap` and cljs's `-seq` loop do (one after the other, on one stack frame), and
  it keeps a long run of cells that a `filter` drops from nesting `forcing` frames (which
  `*max-depth*` would cut). §10.3's `seqU` remains for a thunk result that is not a LazySeq. The
  inner objects get `sure` false (the `u` flag of `lzRes`); `realized?` of the outer one follows
  the links (`chainDone`): a link to an object still running or failed is no claim (JVM false,
  its lock held; cljs true).
- **Whole-sequence primitives.** `count`, `nth`, `=` and `vec` on a lazy sequence read its
  realized spine (`spine`, `flat`); when a cell is not realized they step to the prelude's
  walkers `count-walk`, `nth-walk`, `vec-walk`, `eq-walk` (loops over `seq`/`next`, as
  `RT.countFrom`, `RT.nthFrom`, `LazilyPersistentVector` and `ASeq.equiv` walk), which demand the
  cells in order; `set`, `list`, `hash-map` and `str` demand and retry. A retried primitive
  re-reads its spine from the start, so a walker keeps a long sequence linear.
- **`=`** with a lazy operand follows §10.2: both realized and finite, the table compares them;
  otherwise `eq-walk` (lockstep, left first; a Counted pair short-cuts on counts; `nil` on the left
  is false; a non-sequential operand is false after the JVM took a LazySeq's seq, at once on cljs).
  A map or set holding a lazy seq is no claim.
- **`apply`** follows §10.2's demand (required + 2 cells for a variadic fn, up to 22 for a
  fixed one). With leading arguments the last one is passed as it is (`(apply f x args)`): the
  JVM's `list*` does not take a LazySeq's seq and cljs's `bounded-count` does, so a lazy last
  argument after leading ones is no claim unless the cells needed are realized.
- **`str`** realizes its arguments in print order; on the JVM a LazySeq argument prints as its
  hash, so the whole result is no claim there (the model has no "unknown value"): so are
  `:lzd/str-forces-all` and `:lzd/hash-forces-all` (`hash` is not modelled), against §10.10.
- `realized?`, `chunked-seq?`, `counted?`, the chunk primitives, `iterate`, `cycle`, `repeat`,
  `range`, `drop`/`idropQ` (IDrop) and `asSeq` (a vector's items as an unchunked `KeySeq`/
  `ArraySeq`: `keys`, `vals`, `sort`) are primitives; type tests read a collection's shape, so a
  vector holding a lazy seq is still a vector.
- `swap!`'s retry test counts cell writes (`cellWrites`); `quiet` passes object writes with
  `sure` cleared; `lazyOf` (an unported producer's eager result) allocates a `done`, not-sure
  LazySeq, and is unused: every lazy producer of the prelude is ported.

**Prelude (S4b.3).** clojure.core 1.12.0's `concat map mapcat filter remove take take-while drop
drop-last drop-while cycle repeat iterate repeatedly dorun doall nthnext nthrest partition
partition-all partition-by take-nth interleave interpose distinct keep keep-indexed map-indexed
reduce` (with `reduced`), ported verbatim but for their interop (D19: `chunk-map`,
`chunk-filter`, … are the chunk-buffer loops; `(instance? IDrop c)` is `idropQ`); `partition`,
`partition-all` and `nthrest` follow cljs.core 1.12.145 on the js profiles (no `doall`, `drop`
for `nthrest`: they force differently). `lazy-seq` is the primitive `lazySeq` (front end), and
`lazy-cat` its expansion; `for` and `doseq` are the front end's ports of the 1.12 macros
(`expand-for`, `expand-doseq`: the chunk buffer is an accumulated vector). Transducer arities
stay no claim (D20). `reduce` over an `iterate` or `cycle` walks the nodes (memoizing them),
where the hosts' `IReduce` does not: the two agree for an `f` free of side effects, which §10.8
A5 assumes.

**Harness (S4b.4).** `run-probe` observes the probe's value with the prelude's `observe` (what
`clj-hosts.norm` realizes, in its order: 1001 items of a seq, 1000 of them walked, every item of
a vector, list, set and map), only when the value holds a lazy seq (`lazyIn`), so other probes
neither move nor consult the oracle more; `decode` reads lazy sequences through the run's heap
(`with-heap`), at most 1001 items. The model corpus gate runs `22-laziness` too, against the
host claims of a full `bb hosts` + `bb classify` (`results/results.edn`).

**Result.** `bb hosts` (all five hosts, twice; 3982 results per run, none incomplete) and `bb
classify` put `22-laziness` into `results/results.edn`; no existing probe changed its claim.
`22-laziness` is in `model-corpus.edn`, so the CI gate checks it. `bb cljcore` at the default
budget, all five profiles, the whole corpus (`results/cljcore.md`): **0 model-bug, 0 unresolved
on every profile.** Coverage of the whole corpus, S4 stage 2 → S4b (the denominator grows by
`22-laziness`'s 144 probes): jvm112 84.0 % → 85.5 %, jvm113 83.6 % → 85.1 %, bb 83.6 % → 85.1 %,
js 72.9 % → 74.7 %, nbb 72.6 % → 74.4 %. Per file on jvm112: 10-evaluation 86 → 89,
16-review 11 → 12, 20-data-equality 41 → 45, 21-entries-seqs 108 → 109, 40-seqs-laziness
8 → 32, 80-contract-model 1779 → 1796, the others unchanged; `22-laziness` 131 of 144 on the
JVM profiles and bb, 129 on js and nbb. 28 hand probes outside `22-laziness` gained a claim
(the `:lazy/*`, `:lazyex/*` and `:order/for-is-lazy` probes on every profile; the `:s4s/*`
probes of lazy rests on js and nbb). Two lost one: `:lazy/partition` on js and nbb (cljs's
`partition` is followed there, and the model does not reach a claim on that probe) and
`:stack/nested-lazy` on bb (a resource limit, no claim by §S4 stage 2's rule).

**Cost.** Cold JVM, -Xmx1g, same Ansatz root, main → S4b: CljCore install 86.9 s → 112.0 s
(+29 %; the six resource files grow from 5,416 to 7,144 lines, +32 %, mostly `eval.edn`'s
forcing machinery, so the cost per line is unchanged); Init load 5.3 s → 5.0 s; a jvm112
session (the prelude) 254 ms → 454 ms. CI's `test-clj-core` stays silent past 10 min on a
medium executor and has a 20 min no-output limit now.

### 10.14 Evaluation cost: an indexed world and heap

With S4b the model corpus gate went from ~100 s per profile (S4 stage 2) to 430–780 s on CI.
Measured on jvm112 at the gate's budget (4M moves per form), with per-probe timings and JFR
sampling, three costs that grow with the session, none of them the laziness rules:

- **Decoding a probe read the whole session heap.** The runner reads a result through the heap
  (`with-heap`), which built a map of every object in the session's heap log for each outcome
  and each run of the oracle search. A session's heap holds every earlier probe's objects
  (~600k log entries after `:inf/count-take-range`), so every later probe paid ~80 ms: 280 s of a
  634 s run. `decode` now reads an object through `CljCore.objGet` when it meets one.
- **A var reference scanned the world.** `lookup` walked the world's list comparing names unit by
  unit; every library name shares the 13 units `clojure.core/`, and S4b's prelude (the lazy
  producers with their chunked branches) makes many references per item: `nameEq` was 31 % of the
  samples over the corpus's first ~800 probes, 46 % of `(count (take 4000 (range)))` alone. The world is a trie over the
  name's units now (`trieGet`/`trieSet`, keyed by `0 :: g` so that every name has a node), and a
  reference costs the length of its name.
- **The heap was a log.** `objGet`/`heapGet` scanned to an id's first entry and `cellWrites`
  (`swap!`'s retry test) counted every cell entry of the session. The heap is a binary trie over
  the id now (`HMap`: id 0 at the root, an odd n at (n - 1)/2 on the left, an even n at (n - 2)/2
  on the right) of slots {cell, object}, with the count of cell writes beside it; reaching an
  object costs the log of its id, as a host's reference costs nothing.

Both are finite maps with the reads of the old definitions: `lookup`, `intern`, `publish` and
`markDyn` answer as on the list (its names are unique: `intern` adds an absent name, `publish`
and `markDyn` replace in place), and `heapGet`, `objGet`, `cellWrites` as on the log (a slot
keeps an id's cell and its object apart, as the log's two kinds of entries did). The definitions
are kernel-checked (structural recursion; `hmPath` takes the id as fuel, which bounds the path);
`clj-core-world-and-heap-are-the-list-semantics` checks them against the old definitions,
transcribed, on random sequences of operations. On the five profiles at the gate's budget every
probe gives the same claim, detail (the oracle search included), verdict and cause as before
(20,110 outcomes compared); the install costs the same (117 s).

| gate, 4M moves | jvm112 | jvm113 | bb | js | nbb |
|---|---|---|---|---|---|
| CI before (main, #521's jobs) | 639 s | 617 s | 718 s | 560 s | 504 s |
| local before (one JVM, five profiles) | 502 s | 547 s | 537 s | 297 s | 286 s |
| local after (the same, started alongside) | 133 s | 111 s | 97 s | 89 s | 103 s |
| CI after (this change's jobs) | 132 s | 142 s | 140 s | 128 s | 121 s |

What remains is the model's design, not the session: every move re-traverses the term from the
root (§3.5), collection values included (a chunk's 32 items at each move), which is about half of
a move now; every call between compiled CljCore functions goes through the metadata wrapper that
Ansatz attaches to a compiled function (`tag-kernel-name`'s `vary-meta`, so `RestFn.applyTo`),
about a fifth of a move (measured by unwrapping the kernel's vars); and the probes that exhaust
the budget (`:inf/count-take-range` needs ~5M moves, `:eval/loop-recur-million`, the deep
recursions) cost the budget.

---

## 11. No-claim causes and the fragment boundary

**Status: built** (D23–D26). This section makes the residual exact: every probe the model makes no
claim on now says which rule declined, and the forms that are not CljCore programs are told apart
from the programs the model declines on. The semantics is unchanged: a cause is metadata.

### 11.1 Causes (D23)

**Representation.** `CljCore.Why` (`types.edn`, append only) is the rule that declined:

- `PrimRes.noClaim`, `Out.noClaim` and `Result.noClaim` carry one (`noClaim [w Why]`);
- every rule that declines names its own: `quiet` turns a throw, state change or read into
  `quiet`, a demand on a `realizing` or `failed` object is `lzReentrant`/`lzFailed` (`stateH`),
  and so on through the evaluator (`eval.edn`);
- the primitive tables name the specific rules (`inexact`, `ratio`, `jsNum`, `hashOrder`,
  `seqClass`, `unicode`, …) and otherwise `domain`, which the profiles' wrapper `withOp`
  (`prims.edn`) turns into `prim op`, the primitive that declined;
- the prelude names its causes, `(prim* :noClaim :cause)`, a key the front end checks against
  the registry at translation (`tr-prim*`); `settle` gives `emit` the cause `output` (D8) and a
  free variable `wrong`.

No rule reads a cause: `frame`, `quietOut`, `primOut` and `settle` pass it unchanged, `quiet`
keeps an inner no claim's own cause, and erasing every cause gives the S4b evaluator. `run_mono`
and `allowed_of_run` keep their proofs.

**The front end and the runner.** `no-claim!` and `outside!` (`front.clj`) take a cause; the
runner adds its own (the budget, the depth bound 1500, the observation's limit, a reader probe).
The comparison (`clj-hosts.verdict/cause`) attributes the two verdict-level no claims: a host
run that hit a resource limit (D14) and a static rejection on an SCI host (D11).

**The registry.** `ansatz.clj-core.causes/registry` (EPL module, pure data) maps each cause to its
class (`:outside` or `:no-claim`), the decision or section that states the rule, and a short text;
`:prim/OP` entries are generated. `why-ctors` is `CljCore.Why`'s constructor order, checked against
the env by the module test.

**The gate.** `clj-core-model-corpus-gate` fails on an outside or no-claim verdict whose cause is
not in the registry (or the comparison's two), on every profile; `bb cljcore-compare` exits 1 on
one too and writes the cause ledger (§11.4) into `results/cljcore.md`.

### 11.2 The fragment boundary (D24)

A form is **outside CljCore** when the front end (or the runner) decides statically that it is
not a CljCore program. That is a verdict of its own, `outside`, distinct from a no claim on a
program in the fragment:

| Outside | Cause |
|---|---|
| reader probes, and syntax-quote as the 1.12 reader expanded it for another host | `:outside/reader`, `:outside/reader-host` |
| primitive type hints, `^:const`, computed metadata (D12) | `:outside/prim-hint`, `:outside/const`, `:outside/computed-meta` |
| Ratio, BigInt and BigDecimal constants, and other host objects as constants | `:outside/ratio`, `:outside/bigint`, `:outside/bigdec`, `:outside/constant` |
| interop: methods, fields, classes, static members, `new`, `.`, `set!` of a field, the special forms of §1.2's list | `:outside/interop` |
| records, types, protocols, `reify` (D9) | `:outside/record` |
| namespaces and loading (`ns`, `require`, `import`, …) | `:outside/namespace` |
| `defmacro`; a macro outside clojure.core | `:outside/macro-def`, `:outside/foreign-macro` |
| redefining a clojure.core var (`def`, `set!`, `binding`, `with-redefs`, `alter-var-root`) | `:outside/library-redef` |

Everything else the front end declines stays a no claim with its cause: a library function or
macro the prelude does not model (`:lib/*`), a number the js tower has no value for
(`:tower/*`), a name an outside form may have defined (`:front/shadowed`), and so on. A BigInt
constant is now outside also when it is beyond the long range (S1b's `big` atom stays for the
embedding; the model has no BigInt arithmetic, §1.3).

### 11.3 Hash and the library additions (D25, D26)

**Hash (D25).** Hash values are unspecified and not formalized. `hash`, `hash-ordered-coll`,
`hash-unordered-coll`, `mix-collection-hash` and `hash-combine` are no claim with the cause
`:hash/value`; results that depend on hash order are the oracle's (D13) or `:hash/order`.
Law-level claims (equal values have equal hashes) are possible later, without values.

**Library additions (D26)**, in the EPL module, ported from clojure.core 1.12.0 where Clojure
defines them in Clojure:

- `float?`, `double?`: a double on the JVM profiles (a Ratio or BigDecimal is no value of the
  model); cljs.core's `number?` on the js profiles.
- **Transients**, copy on write: a transient is a heap object (`HObj.trans`, referenced by
  `cell id`) holding its contents. `conj!`, `assoc!`, `dissoc!`, `disj!` and `pop!` compute the new
  contents with the persistent operation, write the transient stale and return a new live one;
  `persistent!` writes it persisted. After `persistent!` every operation throws
  `IllegalAccessError` (`ErrKind.illegalAccess`, an `Error`: `(catch Exception …)` does not catch
  it). A stale transient is no claim (`:transient/stale`): the hosts change it in place or not, by
  implementation (a vector's `conj!` returns itself, a map's `assoc!` past 8 entries a new one), so
  bashing a transient in place is outside the claim; so is `identical?` on one. A transient's
  allocation or write under `quiet*` is an effect (no claim).
- **Multimethods**: `defmulti` and `defmethod` are the front end's expansions of clojure.core's
  macros (`expand-defmulti`, `expand-defmethod`) over the prelude's `multi-new`, `multi-add`,
  `multi-dispatch`; `methods` and `get-method` too. A multimethod is a closure; `multi-tables`
  (an atom of the prelude) holds, per multimethod and found by identity, its dispatch function,
  default dispatch value and methods (an atom of `[dispatch-value fn]` pairs, found by `=`: the
  host tables do not take closures as map keys, nor as values under a key they cannot compare on
  terms). Dispatch is by `=`; `isa?` differs from `=` only through a hierarchy, and only a
  namespace-qualified keyword or symbol (or a vector holding one) can be derived, so such a
  dispatch value without a method of its own is no claim (`:multi/hierarchy`), as are
  `:hierarchy`, `derive` and `prefer-method`. A repeated `defmulti` keeps the multimethod (the
  JVM's `MultiFn` root test; cljs's `defonce`), and its value is nil. A MultiFn is no `fn?` on
  any host (the prelude's `fn?` says false for one) and prints as an object: a multimethod in a
  probe's value is no claim (`:multi/fn-class`). This revises
  D9 for multimethods; protocols, records and types stay outside (D24).
- **A5 as a rule.** `reduce` over an Iterate node walks it under `quiet*`: the hosts' `IReduce`
  calls the generator again where the model reads memoized nodes, which agree only when nothing
  observes the calls (§10.8 A5); an effect there is now no claim (`:quiet/effect`), not a claim
  that rests on the assumption.

**Not added, and why.** Two of the requested additions are not cheap in this representation:

- **Metadata** (`meta`, `with-meta`, `vary-meta`) needs a value field on collections, symbols and
  closures: a new `Tm` constructor (or a field on `coll`/`hmap`), which every primitive and both
  host tables must see through and decide to keep or drop (conj/assoc/empty keep it, seq/map/vec
  drop it), plus the reader's own metadata on quoted lists and literals (the front end ignores
  constant metadata today, so `meta` of a literal would be wrong), the embedding's lemmas and the
  syntax operations' 15 lemmas. That is a step of its own.
- **Sorted collections** need an order that is neither insertion nor hash: an `Ord` or `Kind`
  constructor. Most primitives match `Kind` with a default arm that treats an unknown kind as a
  sequence (`conjKind`, `tailKind`, `seqItems`, …), so a sorted set would be misread silently
  (wrong claims) unless every arm is audited; lookups must also compare keys with `compare` (a
  JVM sorted map throws on an incomparable key that `=` simply misses). Both stay
  `:lib/unmodelled`.

### 11.4 Result

`bb hosts` (all five hosts, twice; 4023 results per run, none incomplete; no existing probe changed
its claim) and `bb classify` put `corpus/23-library.cljc` (41 probes: 22 transients, 16
multimethods, 3 `float?`) into `results/results.edn`; it is in `model-corpus.edn`. The model
profiles at the default budget on the whole model corpus (`results/cljcore.md`): **0 model-bug,
0 unresolved, 0 unattributed no claims on every profile.**

| profile | probes | agree before → after | coverage | no claim before → after | outside | coverage in the fragment |
|---|---|---|---|---|---|---|
| jvm112 | 3981 → 4022 | 3404 → 3439 | 85.5 % → 85.5 % | 576 → 532 | 50 | 86.6 % |
| jvm113 | 3981 → 4022 | 3387 → 3422 | 85.1 % → 85.1 % | 593 → 540 | 59 | 86.4 % |
| bb | 3981 → 4022 | 3387 → 3422 | 85.1 % → 85.1 % | 593 → 540 | 59 | 86.4 % |
| js | 3981 → 4022 | 2972 → 3003 | 74.7 % → 74.7 % | 1009 → 965 | 54 | 75.7 % |
| nbb | 3981 → 4022 | 2962 → 2993 | 74.4 % → 74.4 % | 1019 → 975 | 54 | 75.4 % |

"Before" is main's `results/cljcore.md` (S4b), where every outside form was a no claim; "in the
fragment" is agree / (probes − outside). No agreement was lost. The additions gained 5 existing
probes (`:multi/dispatch`, `:multi/no-method`, `:multi/methods-count`, `:state/transient`,
`:state/transient-after-persistent`) and 30 of `23-library`'s 41 on the JVM profiles (26 on js
and nbb); the rest of `23-library` is no claim by design (stale transients, hierarchies, a
MultiFn as a value, a double on the js tower). 98 probe×profile no claims became outside.

Per corpus file, after (before) — coverage, no claim, outside:

| file | probes | jvm112 | jvm113 | bb | js | nbb |
|---|---|---|---|---|---|---|
| 10-evaluation.cljc | 105 | 84.8% (84.8), nc 13 (16), out 3 | 83.8% (83.8), nc 13 (17), out 4 | 80.0% (80.0), nc 17 (21), out 4 | 78.1% (78.1), nc 20 (23), out 3 | 77.1% (77.1), nc 21 (24), out 3 |
| 15-evaluator.cljc | 61 | 100.0% (100.0), nc 0 (0), out 0 | 100.0% (100.0), nc 0 (0), out 0 | 95.1% (95.1), nc 3 (3), out 0 | 78.7% (78.7), nc 13 (13), out 0 | 82.0% (82.0), nc 11 (11), out 0 |
| 16-review.cljc | 33 | 36.4% (36.4), nc 11 (21), out 10 | 36.4% (36.4), nc 11 (21), out 10 | 36.4% (36.4), nc 11 (21), out 10 | 42.4% (42.4), nc 12 (19), out 7 | 42.4% (42.4), nc 12 (19), out 7 |
| 20-data-equality.cljc | 110 | 40.9% (40.9), nc 57 (65), out 8 | 40.9% (40.9), nc 57 (65), out 8 | 40.9% (40.9), nc 57 (65), out 8 | 33.6% (33.6), nc 65 (73), out 8 | 33.6% (33.6), nc 65 (73), out 8 |
| 21-entries-seqs.cljc | 112 | 97.3% (97.3), nc 3 (3), out 0 | 97.3% (97.3), nc 3 (3), out 0 | 97.3% (97.3), nc 3 (3), out 0 | 93.8% (93.8), nc 7 (7), out 0 | 93.8% (93.8), nc 7 (7), out 0 |
| 22-laziness.cljc | 144 | 91.0% (91.0), nc 12 (12), out 0 | 91.0% (91.0), nc 12 (12), out 0 | 91.0% (91.0), nc 12 (12), out 0 | 89.6% (89.6), nc 15 (15), out 0 | 89.6% (89.6), nc 15 (15), out 0 |
| 23-library.cljc | 41 | 73.2% (—), nc 11 (—), out 0 | 73.2% (—), nc 11 (—), out 0 | 73.2% (—), nc 11 (—), out 0 | 63.4% (—), nc 15 (—), out 0 | 63.4% (—), nc 15 (—), out 0 |
| 30-numbers.cljc | 97 | 25.8% (25.8), nc 50 (72), out 22 | 25.8% (25.8), nc 50 (72), out 22 | 25.8% (25.8), nc 50 (72), out 22 | 8.2% (8.2), nc 67 (89), out 22 | 8.2% (8.2), nc 67 (89), out 22 |
| 40-seqs-laziness.cljc | 41 | 78.0% (78.0), nc 9 (9), out 0 | 78.0% (78.0), nc 9 (9), out 0 | 78.0% (78.0), nc 9 (9), out 0 | 73.2% (73.2), nc 11 (11), out 0 | 73.2% (73.2), nc 11 (11), out 0 |
| 50-dispatch-state-errors.cljc | 75 | 44.0% (37.3), nc 38 (47), out 4 | 40.0% (33.3), nc 41 (50), out 4 | 42.7% (36.0), nc 39 (48), out 4 | 33.3% (26.7), nc 46 (55), out 4 | 28.0% (21.3), nc 50 (59), out 4 |
| 60-strings-names.cljc | 57 | 45.6% (45.6), nc 30 (31), out 1 | 45.6% (45.6), nc 30 (31), out 1 | 45.6% (45.6), nc 30 (31), out 1 | 28.1% (28.1), nc 40 (41), out 1 | 28.1% (28.1), nc 40 (41), out 1 |
| 80-contract-model.cljc | 2033 | 88.3% (88.3), nc 237 (237), out 0 | 87.9% (87.9), nc 242 (245), out 3 | 88.2% (88.2), nc 237 (240), out 3 | 73.0% (73.0), nc 545 (548), out 3 | 72.7% (72.7), nc 552 (555), out 3 |
| 81-contract-dsl.cljc | 1033 | 95.1% (95.1), nc 51 (51), out 0 | 94.6% (94.6), nc 51 (56), out 5 | 94.6% (94.6), nc 51 (56), out 5 | 91.1% (91.1), nc 87 (92), out 5 | 91.1% (91.1), nc 87 (92), out 5 |
| 90-followups.cljc | 80 | 85.0% (85.0), nc 10 (12), out 2 | 85.0% (85.0), nc 10 (12), out 2 | 85.0% (85.0), nc 10 (12), out 2 | 71.3% (71.3), nc 22 (23), out 1 | 71.3% (71.3), nc 22 (23), out 1 |

**The cause ledger** (counts per profile jvm112 / jvm113 / bb / js / nbb; the full list, one row
per cause with its decision, is `results/cljcore.md`, "No-claim causes"):

| class | causes | jvm112 | jvm113 | bb | js | nbb | the main rules |
|---|---|---|---|---|---|---|---|
| outside | `outside/*` | 50 | 59 | 59 | 54 | 54 | reader probes 12, BigInt 9, reader-host 0/10, primitive hints 7/4, Ratio 5, records 5, interop 4/1, BigDecimal 3, computed metadata 3 (D12, D24) |
| no claim | `prim/*` | 289 | 300 | 289 | 277 | 286 | a primitive table on arguments outside its domain (mostly the hosts' errors on ill-typed operands: `seq` 34/70, `assoc` 29/20, `add` 20; §1.4) |
| no claim | `tower/*` | 0 | 0 | 0 | 414 | 414 | a long beyond 2^53 or a double on the js tower (§1.3) |
| no claim | `lib/*` | 119 | 119 | 119 | 116 | 111 | not in the prelude 63, inline arities 24/17, transducers 12/11 (D20), `keys` of a non-map 5, macros 5 |
| no claim | `num/*` | 59 | 59 | 59 | 4 | 4 | a double or BigInt operand 52 (D3), a Ratio result 4, int range 3 |
| no claim | `js/*` | 0 | 0 | 0 | 82 | 84 | JS errors 50/54, js numbers (unsafe, -0) 24, arity padding 6 |
| no claim | `hash/*` | 22 | 19 | 22 | 22 | 22 | hash values 17 (D25), hash order 5/2 |
| no claim | `front/*`, `clj-core/*` | 14 | 14 | 14 | 18 | 16 | names an outside form may define 7, keyword-argument destructuring 6 |
| no claim | `lazy/*` | 8 | 8 | 8 | 6 | 6 | a failed object re-demanded 4, re-entrance 1, unsure `realized?` 1 (D17), JVM `str` of a LazySeq 2 |
| no claim | `static/*`, `sci/*` | 0 | 0 | 8 | 4 | 9 | a static rejection on an SCI host 7/4 (D11), cljs warns 4 |
| no claim | the rest | 21 | 21 | 21 | 22 | 23 | transients 4, `str/unicode` 4, state 4/1, output 3 (D8), multimethods 2, identity 1/4, the depth bound 2 (D14), seq classes 1/2 |

**Cost.** Cold JVM, -Xmx1g, same Ansatz root, main → this step, two runs each, alternated on a
shared machine (load about 9 on 8 cores): CljCore install 97.2 s / 94.0 s → 95.9 s / 84.9 s, so
no cost measurable above the noise (the six resource files grow from 7,144 to 7,429 lines, +4 %,
mostly the causes on the no-claim sites and the transient primitives); Init load 4.8 s / 4.0 s →
3.7 s / 5.3 s; a jvm112 session (the prelude) 217 ms / 475 ms → 403 ms / 269 ms. The S4b figure
of 112 s was taken under other load; these runs are the comparison.

---

## 12. S5: clocked big-step and metatheory — plan

**What is implemented?** CljCore already runs programs by small steps. This PR
adds a [paper-style example](semantics.md) and proof experiments (§12.9).
The big-step proof experiment uses a miniature language. The tests on CljCore
itself concern its existing small-step evaluator.

**What is proposed?** §§12.1–12.8 describe work still to do. The goal is a complete
big-step semantics for CljCore together with a readable account of both semantics.
The theorem table is a work list. T0 already exists. The equivalence in §12.3 is
the main open proof obligation. Decisions and open questions are in §12.10.

This section refines §5.1 (the styles), §8's S5 row and §10.9 (what S4b adds). Where it differs
from them, it replaces them.

### 12.1 What S5 would deliver

1. **The big-step relation** `Eval`, written `⟨σ, t⟩ ⇓ₖ ⟨σ', r⟩`, over the whole mutual block of
   §3.3 and §10.2: one rule per special form and runtime form, the primitive layer through the
   host's tables, the demand and forcing rules of §10.3. It is the presentation form of the
   semantics: the renderer (§5.2) turns its constructors into the figures of the public document
   (§5.3).
2. **Its equivalence with `run`, move for move** (§12.3, D31): under §12.3’s hypotheses a root derivation of
   `k` reductions halts with budget `k + 1`, with the same result and final state. The
   statement of §5.1 is a corollary:

   ```
   (∃ k σ', RootEval σ t k σ' r)  ↔  ∃ n, run H or n ⟨σ, t⟩ = r          (r ≠ exhausted)
   ```

3. **The clocked evaluator** `evalB n σ t` (functional big-step, Owens et al., ESOP 2016): sound,
   complete and monotone in its fuel with respect to `Eval`, and executable, so it runs the model
   corpus as a second reference beside `run` (§12.5, S5.1).
4. **The metatheory** of §12.4: value and lifting lemmas, determinism, progress with the
   classification of every halt (which makes the no-claim cause ledger of §11 complete by proof),
   the invariants (`WS`, and S4b's `HWF`, `FC`, monotone objects), the generic budgeted
   observation library and `ObsC`.

Everything is kernel-checked, with no `sorry` and no axiom beyond Lean's three (`propext`,
`Quot.sound`, `Classical.choice`). Assumptions enter as hypotheses of the theorems that use them,
never as axioms (D33).

### 12.2 The relation (D27–D30)

**Judgment** (D27).

```
Eval H or : St → Tm → Nat → St → Res → Prop          ⟨σ, t⟩ ⇓ₖ ⟨σ', r⟩
(a/structure CljCore.St [] (w World) (s Nat) (h Heap) (a Nat) (q Nat) (out (List Tm))
                           (ds (List Slot)))          ; Config minus the term, plus ds
(a/inductive CljCore.Slot [] (bnd [fr (List (Prod (List Nat) Tm))]) (qmark))
(a/inductive CljCore.Res  [] (val [v Tm]) (thrown [x Tm]) (noClaim [w Why]) (stopSet))
```

- **The state** `σ` is the configuration of §3.5 without its term, plus `ds`, the **dynamic
  stack**: the `bound` frames (with their current values) and the `quiet` marks between the
  current term and the root, innermost first. The small-step keeps these as frames in the term
  and recomputes `dyn` and `qt` on every descent (`ev`'s parameters); the big-step has no term
  around the current one, so it keeps them in the state. `ds` is state, not an environment: a
  `set!` changes a binding in it, and later evaluation in the same `binding` sees the change
  (`boundOut`'s `frSet`). `dyn` is the concatenation of the `bnd` slots, `qt` holds when a
  `qmark` is in `ds`. Only states with `ds = []` correspond directly to whole runs.
- **The internal result** distinguishes an ordinary `thrown x` from `stopSet`, a terminal
  failure of root assignment. Define `finish stopSet = Result.thrown (errTm illegalState)`
  and map the other constructors to their namesakes. There is no `exhausted` constructor.
  Define `RootEval σ t k σ' r` as `σ.ds = σ'.ds = []` and
  `∃ u, Eval σ t k σ' u ∧ finish u = r` (with fixed `H` and `or`).
- **`k`** counts the moves `run` takes (§1.5, §10.3): one per reduction, none for descending into
  a subterm, none for the halting move. The rules state it with an equation premise `hk : k = …`
  (D31). The renderer prints it as the cost of the rule or omits it.
- **The oracle** `or` and the host `H` are parameters of the relation, as of `ev`. The oracle is
  consulted only inside the shared contraction functions (`ordered`, `hashSort`, `litPermPrim`),
  at the choice counter `q` that `σ` threads; nothing about it is new. The relational reading
  quantifies over it as `Allowed` does (§3.5): `AllowedB H σ t r := ∃ or k σ', RootEval σ t k σ' r`,
  equal to `Allowed` under §12.3’s hypotheses.

**A mutual block of predicates**, one per container type `ev` visits, plus the outcome relation:

| Predicate | Judges | Rules |
|---|---|---|
| `Eval` | a term | one per `Tm` constructor and outcome kind (below) |
| `EvalL` | a `List Tm`, left to right: `vals vs` or the first abort | `nil`, `cons`, `consA` (the head aborts), `consB` (the tail aborts) |
| `EvalEs`, `EvalE` | map entries, key before value | likewise |
| `EvalOpt` | `Option Tm` (`def`'s init) | `none`, `some`, `someA` |
| `EvalO` | **the rest of an evaluation after a redex's outcome** `o : Out` | one per `Out` constructor (below) |

**Rules shared with `ev`** (D28). A rule's premises evaluate the subterms `ev` evaluates, in the
same order; the redex is then contracted by **the same function `ev` uses**, and `EvalO` applies
its outcome. The relation restates control, never the primitive layer:

| Form | Rule (premises ⟹ conclusion), abort rules not shown | Contraction shared with `ev` |
|---|---|---|
| values | `isVal t` ⟹ `⟨σ, t⟩ ⇓₀ ⟨σ, val t⟩` | — |
| `coll k xs`, `hmap`, `ent`, `exn`, `scons`, `chunked`, `rep`, `red` | the parts ⇓ values ⟹ the value built from them (sum of child costs, +0 for assembly) | — |
| `var i` | ⟹ `noClaim wrong` (excluded by `WS`, §12.4) | — |
| `app f xs` | `f ⇓ v`, `xs ⇓* vs`, `applyV H a q v vs = o`, `o ⇓ᵒ r` | `applyV` (arity selection, `inst` with stamping, keyword/map/vector/var calls, nil call) |
| `let_ e b` | `e ⇓ₖ₁ v`, `b[v] ⇓ₖ₂ r`, `k = k₁+k₂+1` | `subst` |
| `if_ c u e` | `c ⇓ v`, `pick v u e ⇓ r`, +1 | `pick` (truthiness) |
| `letfn_ fs b` | `b[members of group a+1] ⇓ r`, `a := a+1`, +1 | `membersRev`, `substAll` |
| `glob g` | `globOut w dyn(ds) qt(ds) a q g = o`, `o ⇓ᵒ r` | `globOut` (binding, root, unbound, `quiet`) |
| `prim op xs` | `xs ⇓* vs`, `primStep H or w h dyn qt a q op vs = o`, `o ⇓ᵒ r` | `primStep` (δ: `lazyStep`, the control primitives, the host table) |
| `throw_ e` | `e ⇓ v`, `throwOut H v = o`, `o ⇓ᵒ r` | `throwOut` (`Host.throwAny`, npe) |
| `try_ b cs fin` | evaluate `b`, then feed its value or raw throw to `tryOut` and use `EvalO`. A catch enters `try_ h [] fin` (+1). Returning a value through `some f` enters `let_ f v` (+1) and pays another move if `f` returns. An unmatched throw without `fin` propagates for free | `tryOut`, `finThen`, `caught` |
| `def_ g e` | `e ⇓ v` ⟹ `pub` outcome; `(def g)`: `defNone` | `publish`, `defVal` (in `EvalO.pub`) |
| `setv g e` | `e ⇓ v` ⟹ `setd` outcome | `frSet` on the innermost `bnd` slot, else `Host.setRoot` (in `EvalO.setd`) |
| `binding_ ps b` | use `EvalO` on **every** result of `bindOut`, including shape failure and illegal state | `bindOut` |
| `bound fr b` | push `bnd fr`, evaluate the body, discard the updated slot, charge +1 only for a value | `boundOut` |
| `quiet b` | push `qmark`, evaluate, pop. A value costs +1 and a raw throw becomes `noClaim quiet` for free | `quietOut` |
| `forcing id ran b` | evaluate `b`, then use `EvalO` on `forcingOut` for its value or raw throw, including the missing-object case, forwarding, retry and failed write | `forcingOut` |

Use the state **after** each premise for the next one. On a value pass the resulting value
as the body argument of the frame function. Its throw arm ignores that argument.
`noClaim` and `stopSet` pass through all these frames without executing handlers or cleanup.

**EvalO.** Handle ordinary returns and raw throws in syntactic order. In particular a catch
inside `quiet` gets first refusal. Only forwarded effects consult `ds` directly. Scan slots
from inside out, applying the effect arms of `boundOut` and `quietOut` in order, leaving
the surrounding syntax to the enclosing derivations. Stop at the first applicable handler.

| Outcome | Rule |
|---|---|
| `next a' q' e` | update counters and evaluate `e` (+1) |
| `setd g v k'` | a matching binding updates its slot and resumes with `subst 0 v k'` (+1). At the root `sets` publishes and resumes likewise, while `throws` yields `stopSet` (0) |
| `pub`, `store`, `alloc`, `oalloc` | apply the state update from `settle` and substitute its return term (respectively `defVal`, stored value, fresh cell, fresh object reference) in the continuation (+1) |
| `hw i o k'` | prepend the heap write and evaluate **unchanged** `k'` (+1) |
| `emit s k'` | at the root yield `noClaim output` (0) |
| `call g v xs F` | evaluate `F (app v xs)` (+1) |
| `thrown x`, `noClaim w`, `wrong` | raw throw, same cause, or `noClaim wrong`, respectively (0) |
| `val` | no rule for a contraction. Structural value rules handle it |

A `qmark` encountered before handling `setd`, publication, store, cell allocation, emission
or transient allocation/write gives `noClaim quiet` (0). Other object allocations and writes
continue with `unsure o`. Calls and ordinary reductions retain the surrounding slots.

**Laziness** needs no rule of its own beyond `forcing`: a demand is the outcome `hw id (realizing)
(let_ (forcing id ran (f)) D)` that `primStep` answers (`hdOut`), so `EvalO.hw`, `Eval.let_`,
`Eval.forcing` and the retried `Eval.prim` derive it. Refine §10.9's schemata to match §10.13
before deriving them. Require the actual demand outcome for the redex and thread the full
state, including changes to `sure` and the causes returned by stuck demands.

- `Force` and `Force-seq-throw` require `lazySeqTm h₁ v = false` after the thunk returns.
- `Force-forward` covers `true`. Write `done v` to the outer object and retry `D` through
  the pending `let_`, skipping `seqU`. If the forwarded thunk then throws, the outer
  object stays done. Only the inner object records that failure.
- `Force-throw` and `Force-seq-throw` write `failed ran` and resume at `throw_ x`.
  Iterate and Cycle start with `ran = true`. In each case use the current object
  and the actual write rule, including `unsure` when crossing a quiet frame.

These become **derived rules** of the form
`premises → Eval …`, proved from the constructors and rendered as rules (§12.6). The same holds for
the readable rules of application (a closure's β with arity selection and the rest parameter, a
`letfn` member, a keyword or map call): `App` is the primary rule with `applyV`, and
`App-closure`, `App-variadic`, `App-group`, `App-lookup` are derived. This keeps the relation in
lock step with `ev` (the spike shows each proof case is then a few lines, §12.9) without hiding
the readable rules from the reader.

**Abort rules** (D29). Every evaluation premise has an abort rule: except for the explicit handlers above, a
`thrown`, `stopSet` or `noClaim` passes to the conclusion, with the moves so far (`appF`, `appX`, `letA`, … in the spike).
They are about 25 of the roughly 85 constructors. The mechanization keeps them; the renderer
omits them and states the **exception convention** once, as The Definition of Standard ML
(Revised) does for its dynamic semantics **(recalled: §6.7)**.

**The clocked evaluator** (D30).

```
(a/defn CljCore.evalB [H or n σ t] EvRes …)      ; EvRes: timeout | done k σ' r
```

- `evalB (n+1)` passes `evalB n` to its recursive premises. Fuel bounds nested
  evaluator calls. The move count `k` is computed separately.
- List helpers recurse structurally on the list and receive `evalB n` eta-expanded
  (gap S5-G1, §12.9). Each element gets the same fuel, so a long list of literals
  can have an `EvalL` derivation taller than the fuel bound.
- CakeML's clock-in-the-state with `fix_clock` is not taken: in Ansatz it needs well-founded
  recursion on `(fuel, size)`, whose `WellFounded.fix` does not reduce in the kernel (so `rfl`
  examples and `decide` stop working) and whose equation lemmas are heavier; nothing in S5 needs
  the fuel to equal the move count, since `k` carries it.

### 12.3 The equivalence (D31)

Fix `H` and `or`. Assume `HostWF H`, `σ.ds = []` and `WSCfg (cfg σ t)`. Here `cfg`
just attaches a term to the root state. The target for a non-exhausted public result is

```
RootEval σ t k σ' r  ↔  σ'.ds = [] ∧
  (∃ t', runC H or (k+1) (cfg σ t) = (r, cfg σ' t')) ∧
  (∃ c,  runC H or k     (cfg σ t) = (exhausted, c))
```

**T6a.** Derive `Steps k (cfg σ t) c'` and `move c' = halt r` for some
`c' = cfg σ' t'`. Keep the entire residual term, including surrounding frames on abort.
Use `move` because a halt can originate in `settle`. For example, an unbound assignment
of a value with `setRoot = throws` passes through an enclosing `try_` as `setd`.
The root halts with illegal state at cost zero, even with a matching catch or a finally.
This specifies the existing machine. Changing catchability would be a separate decision.

**Induction invariant (T3).** Generalize over a valid evaluation context `E` (including
evaluated prefixes and pending siblings). Its projection to binding and quiet frames must
equal `σ.ds`. For each internal derivation exhibit exactly `k` moves from `E[t]` to
`E'[u]` with the final store and counters. The same context spine remains, with binding
slots updated according to the final stack. Stop at the hole boundary:

- for a value, `u` is that value, even if the parent can now reduce,
- for a throw, `ev` at the hole under the projected dynamic parameters answers that throw,
- for a declined claim, the residual whole configuration halts with that cause, and
- for `stopSet`, a residual `setd` reaches root settlement and halts as above.

For instance, a literal under `bound []` takes zero child moves. The parent spends one
move popping the frame. Also, `glob g` under a binding can read a different value than
at the root. Neither a whole run on a wrapped child nor arbitrary lifting of bare steps
gives this invariant.

Prove it by mutual rule induction, with list and entry motives tracking the first
unfinished element and `EvalO` quantified over redexes producing its input. First prove
one-frame equations for `ev` at the active child with the correct `dyn` and `qt`. Compose
the outcome transformers from the inside out. Transport `next` by rebuilding the context,
and effects by the slot scan in §12.2. A handled assignment rebuilds the prefix up to the
matching frame with its new bindings. For substitution, commute `subst 0 x` through only
the traversed frames using closed siblings at their binder depths (T4). Writes `hw`
need no substitution. Throws are intercepted by the first applicable syntactic handler.
The spike checks selected cases of these obligations (§12.9).

**T6b.** Prove both root lemmas, writing `R c k ρ` for `RootEval` with final state and
result paired as `ρ`:

```
move c = halt r                     → R c 0 (state c, r)
move c = go c₁ → R c₁ k ρ           → R c (k+1) ρ
```

Decompose the active path as above, invert the successor derivation along that path
and reconstruct the redex and parent rules. Include changes to binding slots and the
zero-cost propagation of terminal outcomes. Induct on the run budget using preservation
(T8). In the other direction compose T6a with `steps_runC` and the final halt.

**Scope (D33).** `WSCfg` covers the active term, every world root, heap payload (including
latent computations), output and dynamic frame payload. Require closed terms at the
appropriate binder depths, values where the machine assumes values, and well-formed
exception payloads for rethrows. Extend this to contexts and continuations in the induction,
allowing a result binder only where the machine substitutes. For example, a world root
containing free `var 0` would break preservation on a closed `glob`. `HostWF` requires
that primitive outcomes preserve these conditions on admissible inputs, that thrown
values satisfy the host's throwable predicate, and that primitives cannot manufacture
`PrimRes.noClaim Why.wrong`. These are proof obligations for each profile.

**Additional scope for T12.** Start from a well-formed load and prove preservation on
reachable configurations. Extend §10.9’s `HWF` and `FC` across all the payloads above.
References in world roots, closures and suspended computations must also resolve to the
right kind of cell or object. Only the active evaluation path can contain forcing frames.
Use the latest entry per object for the realizing/frame correspondence, since shadowed
entries record earlier states. Require primitives to preserve these properties, including
absence of fabricated references and dormant forcing frames. Closedness alone would let
`glob` expose a dangling cell stored in the world.

### 12.4 Theorems

Difficulty: **easy** (days, the spike's patterns apply), **medium** (a week), **hard** (more, or a
new technique). Sizes are lines of Ansatz DSL, measured against the spike's density (§12.9).

| # | Theorem | Statement | Strategy | Depends on | Difficulty, size |
|---|---|---|---|---|---|
| T0 | `run_mono`, `runC_mono`, `allowed_of_run` | (exist, S2/S3) | — | — | done |
| T1 | **Determinism** | root determinism for `RootEval` under §12.3’s hypotheses | from T6 and T0, no induction of its own | T6 | easy, 40 |
| T2 | **Values** `ev_val`, `ev_val_iff` | `isVal t ↔ ev … t = val` (every `H or w h dyn qt a q`) | 12-motive recursor, `simp_all` over `ev`'s arms (the spike's `ev_val` on the real block: 5.2 s) | — | easy, 80 |
| T3 | **Context lifting** `ev_plug`, `steps_plug`; `lift-step`/`lift-star` of §4.3 | active-frame outcome equations and relative simulation as in §12.3 | a `Ctx` type and one lemma per frame (`cases` on `ev`, `simp [ev]`: the spike's `lift_let`, `lift_bound_next`, under 1 s each); lists through `LCtx` | T2 | medium, 450 |
| T4 | **Frame substitution** | substitution commutes with closed traversed frames (§12.3) | induction on `Ctx`; `subst_id` (S1b) for the closed parts | T3, S1b's `subst_id` | easy, 150 |
| T5 | **`noClaim` absorbing** | `frameOut E (noClaim w) = noClaim w` for every frame (`quiet` keeps the inner cause, D23); a run that meets it halts with it | per frame; T3 | T3 | easy, 60 |
| T6a | **Big-step ⇒ run** | §12.3 | rule induction (§12.3) | T2–T5, T8's `WSCfg` | medium–hard, 900–1,200 (the spike: 24 rules in 170 lines; CljCore has about 85) |
| T6b | **Run ⇒ big-step** | the expansion lemma, then induction on the budget | §12.3; inversion lemmas per rule (spike `bs_let_inv`) | T2, T3, T6a's lemmas | **hard**, 1,200–1,600: every arm of `ev` × its outcome kinds, the largest risk |
| T6 | **Equivalence** | §12.3 at the root, hence §5.1 and `Allowed = AllowedB` under the same hypotheses | T6a + T6b + `steps_runC` | T6a, T6b | easy, 80 |
| T7 | **Clocked evaluator** | `evalB` sound, complete, monotone in `n` | soundness by induction on `n` (spike `eval_sound`: 9 constructors in 110 lines, under 2 s); completeness by rule induction with `max` of fuels; monotonicity by induction on `n` | `Eval` | medium, 700–900 |
| T8 | **Invariants**: `WSCfg` preserved | `HostWF H → WSCfg c → step c = some c' → WSCfg c'` | generic part: `ws_subst`, `ws_inst` (S1b), T3, `settle`'s arms; `HostWF H`: every primitive result closed on closed arguments, every heap read closed | S1b, T3 | generic medium, 400; `HostWF` per profile: **hard, large** (§12.5 S5.7) |
| T9 | **Progress and the cause classification** | for `HostWF H` and `WSCfg c`: `move c = go c'`, or `isVal t ∧ move c = halt (val t)`, or `move c = halt (thrown x)` with `Throwable H x` (an `exn` on `throwAny`-false hosts), or `move c = halt (noClaim w)` with `w ≠ wrong` | `ev_wrong_free` (`WS 0 t → ev t ≠ wrong`, recursor), T2, `throwable_thrown` (by recursor over `ev`, with `primOut`, `throwOut`, `forcingOut`'s rethrow) | T2, T8 | medium, 350 |
| T9' | **Totality** | `under §12.3’s hypotheses: (∃ k ρ, R c k ρ) ∨ ∀ n, run H or n c = exhausted` | classical, from T6 | T6 | easy, 30 |
| T10 | **Generic budgeted observation** (`runEnd`, `BSim`, `Obs`, `Agree` with refl/symm/trans, generic over a step function; λK's `lk/obs.clj:44-330`) | as λK | port; no CljCore dependency | — | medium, 400 |
| T11 | **`ObsC`** | `claimOf` (§3.7) in the kernel: a `Claim` type, the normal form of `norm.cljc` over `Tm` and the heap, after `observe` (§10.5) | definitions, and `ObsC` reflexive/symmetric on runs | T10 | medium, 500 |
| T12 | **S4b.5**: `HWF`, `FC`, monotone objects; the derived `Force` rules | reachable states only (§12.3), with the §12.2 corrections to §10.9 | recursor over `ev`; the forcing frame's arms; derived rules from the constructors | T3, T6a | medium–hard, 500–700 |
| T13 | **Theorem B**, stated; its evaluator part | §4.2's lock step for a relation `R` preserved by `subst`/`inst`/the frames, given `PrimRel H1 H2 R` | simulation by T3, T4 | T3, T4, T10 | hard, 800+; see S5.7 |

**The progress theorem and the cause ledger.** `move` is total, so the content of progress is
the classification of its halts (T9): no configuration of a loaded program is stuck without a
cause, no `noClaim` is `wrong`, and a value halt is a value. With `Why` a closed inductive whose
constructors the registry covers (checked by the module test against `why-ctors`, §11.1), every
no claim the model makes is one of the registry's causes **by proof**. Two causes stay outside the
proof and inside the test: `Why.named k` carries a keyword the prelude names, checked against the
registry by the front end at translation (`tr-prim*`); and `Why.shape` is the total guard for
argument shapes the front end never builds, whose absence would need an invariant of the front
end's output (out of scope).

### 12.5 Staging and scope cuts (D32)

Each step merges only complete theorems (no `sorry`). Within a step, the cases go pure forms
first (`lit`…`try_`, `def_`), then state (`setv`, `binding_`, `bound`, `quiet`, the effect
outcomes), then laziness (`forcing`, `hw`, `oalloc`).

| Step | Content | Early value | Size | Time |
|---|---|---|---|---|
| **S5.1** | `St`, `Slot`, `Res`; the relation (`Eval` … `EvalO`, about 85 rules); `evalB` with T7's soundness; the derived readable rules stated; **`evalB` against `run` on the model corpus** (a differential: the two must give the same result and move count on every probe and profile) | the rules exist for the renderer; the differential checks the rule set against `run` before any equivalence proof, so a mis-stated rule is found in a day, not in T6b | 1,000–1,300 | 1–1.5 weeks |
| **S5.2** | T2, T3, T4, T5, T6a; T8's generic part | every root derivation under §12.3’s hypotheses gives a run | 1,500–1,900 | 1.5–2 weeks |
| **S5.3** | T6b, T6, T1, T9', T7's completeness and monotonicity | **the equivalence** (§5.1's theorem) and determinism | 1,700–2,200 | 2–2.5 weeks |
| **S5.4** | T9: progress and the cause classification | the ledger complete by proof | 350 | 3–4 days |
| **S5.5** | T12: S4b.5's invariants, the derived `Force` rules (replaces §10.11's S4b.5 row) | the refined demand rules of §12.2 as theorems | 500–700 | 1 week |
| **S5.6** | T10 (in Ansatz proper, Apache: generic, not derived from Clojure); T11 | the observation layer for M2 | 900 | 1 week |
| **S5.7** (may move to M2) | `HostWF` for the five profiles; T13 stated, and its evaluator part for the fragment without heap objects | the closedness hypothesis discharged | 1,500–2,500 | 2–3 weeks |

**Total**: S5.1–S5.4, the core of S5, 4,500–5,800 lines in 5–7 weeks; S5.5–S5.6 another
1,400–1,600 in 2 weeks; S5.7 1,500–2,500 in 2–3 weeks: 7,500–9,900 lines and 9–12 weeks in all.
The core alone is about 1.7 times §8's estimate for S5 (2,300–2,800 lines, plus 400–600 for
S4b.5), the whole about three times: that row predates S4b, which doubled the `Tm` block and added
the heap objects, and it did not count moves or the expansion direction at this scale. The
spike's density is the basis (§12.9).

**Scope cuts.**

- **Fragments are a staging device, not a weaker theorem.** The rules share `primStep`, and a
  primitive may answer any outcome (a walker call, a demand, an allocation), so a "pure fragment"
  is not closed under evaluation unless the host is restricted too. S5 proves each theorem for the
  whole block; the order of cases inside a step is what gives early progress.
- **`ObsK` and `ObsC ⊆ ObsK` move to S6** (the Klara bridge): `ObsK`'s abstraction `abs_K` and the
  congruence `R≈` are Klara-facing, and Q1–Q5 decide them.
- **Theorem B** is stated in S5; its evaluator part is proved in S5.7 for configurations without
  heap objects, and in full with S7's obligations. The forcing frame and object writes add a
  simulation of heaps, which S7 needs anyway.
- **`HostWF` per profile** (S5.7) is the largest single obligation: `prims.edn`'s term-level
  primitives (about 200 definitions) must each return closed terms on closed arguments. The
  results that come through CljM are data (`isData → WS 0`, one lemma over `ιM`); the term-level
  ones need a lemma each. Until S5.7, the theorems take `HostWF H` as a hypothesis, and a cheap
  test can check it on the corpus (every primitive result of a `bb cljcore` run closed).
- **Not in S5**: coinductive big-step for divergence (§5.1); memo transparency (§10.9, optional);
  the denotation (M2); output (D8).

**Assumptions, not axioms** (D33).

- A1–A6 (§10.8) are the interface for a memory model on top; CljCore's semantics is sequential.
  S5 proves their **sequential shadows**: A1 → monotone objects (each object moves along §10.2's
  diagram), A2 → `FC` (one `forcing` frame per `realizing` object), A4 → `failed` is terminal,
  A6 → the forcing frame runs under the demand site's `ds` (T3). A3 has no sequential content. A5
  is already a rule (`reduce` over an Iterate walks it under `quiet*`, D26), so no theorem rests
  on it; memo transparency, if built, takes `Inert f` as a hypothesis.
- `HostWF H` and `WSCfg c` are hypotheses (§12.3).
- The resource-limit hypothesis (D14) belongs to statements about host runs, which S5 has none of.
- The conformance of the `Host` instances to the real hosts stays a matter of the harness, not of
  proof (§0).

### 12.6 What the renderer needs (§5.2)

Present each feature with a Clojure program, a small-step trace and a big-step
derivation of the same result. The [sample](semantics.md) sketches two sections.
Introduce state when a program can observe it. Keep costs on the machine trace
and in the formal appendix when they distract from the language rule.

| Figure | Source of the rule | What needs checking |
|---|---|---|
| Small-step | Equations for `ev`, the relevant frame handlers and `settle` | Prove the displayed contraction or context law for `move` under its stated conditions. A local `ev` outcome alone may still be handled by a parent. |
| Big-step | Constructors of `Eval` and its auxiliary judgments | Include every constructor in the reference, even if the paper groups cases. |
| Simplified or combined rule | A theorem naming the original rules and the assumptions used | For example, justify combining binding entry and exit for a read-only body returning a value. |
| Worked example | A closed core term shared by both presentations | Check the trace and the derivation independently, then compare their results and costs. |

For the first implementation milestone, use the `let`/`if` example as a test
of the whole path. The small-step budget checks already exist. Add the actual
CljCore derivation, check the clocked evaluator on it and render both figures
before extending the presentation to effects. Use the same full judgments for
later features. The following conventions would support rendering big-step rules.

- **One constructor per rule**, named after the form and the case (`Eval.let_`, `Eval.letA`,
  `EvalO.pub`); the name is the rule's label. Abort rules end in `A`/`B` (or carry a marker) so
  the renderer can drop them under the exception convention.
- **Fields in a fixed order**: the rule's metavariables (non-`Prop` fields), then the premises
  (`Prop` fields): evaluation premises left to right, then side conditions, then the move equation
  `hk`. The conclusion is the constructor's index tuple.
- **Indices are syntax**: the conclusion names the form with its constructor (`Tm.let_ e b`), never
  a variable with an equation; no `match`, `if` or `let` in an index. Evaluation premises have the
  same shape.
- **Side conditions** are `(= T (f …) v)` or `(= Bool (p …) true)` over named functions: printed
  `f(…) = v` and `p(…)`. The shared contraction functions (`applyV`, `primStep` as δ, `pick`,
  `findCatch`, `publish`, …) are printed once as definitions or tables, the host-dependent ones in
  the table of host-dependent behaviour (§5.3).
- **Names**: the constructors keep their binder names (Ansatz preserves them in the constructor
  types, as the spike's goals show), so `e`, `b`, `v`, `σ'` are the rule's. `Tm` is de Bruijn: a
  premise `subst 0 v b` prints as `b[v/x]`, with `x` invented by depth as λK's term data does.
- **The state**: rules that only thread it use one variable `σ`; effect rules use named updates
  (`σ.heap ↦ …`), never a re-built `St.mk` with seven fields.
- **Derived rules**: theorems of the form `premises → Eval …` that the renderer is told to show,
  labelled as derived (the readable application rules, the `Force` rules).

**Version 1 of the generated document** ("Clojure Core Semantics", §5.3), once S5.1–S5.4 are in:

- core syntax: `Tm` and the fragment boundary (§11.2), values, the state;
- small-step reductions, evaluation contexts and effect handlers paired with
  the big-step rules for special forms, application (derived readable rules), exceptions and
  `finally`, vars and dynamic binding, atoms and volatiles, laziness (demands, forcing, chunking
  through the producers' ports), under the exception convention, with their move costs;
- the primitive layer by reference: per primitive its host column and whether it is CljM through
  the embedding or a term-level definition, with the test status (§8);
- the theorems, with their kernel names: equivalence with the executable small-step,
  determinism, progress with the cause classification, the clocked evaluator's soundness,
  completeness and monotonicity;
- the table of host-dependent behaviour from the `Host` instances, the no-claim cause ledger
  (§11.4), and the conformance numbers of the harness.

Not in version 1: the denotational equations (M2), output (D8), the Klara bridge.

### 12.7 Cost and install time (D34)

- The spike: the tiny language with all its definitions and 33 theorems, about 1,000 lines,
  checks in 20 s in a fresh JVM (72 forms, the compiled definitions included); on the real block,
  `ev_val` (48 minor premises, `ev`'s 30 arms) takes 5–6 s and each lifting lemma under 1 s
  (§12.9).
- Extrapolated: S5's 7,500–9,900 lines cost **3–6 minutes** of elaboration and checking (the S1a
  spike found the kernel at about 5 % of it).
- So S5's metatheory goes into **separate resources** (`ansatz/clj_core/meta/*.edn`), installed by
  `ansatz.clj-core.meta/install!`, never by `ansatz.clj-core.eval/install!`. The evaluator, the
  harness and every model session keep today's install time (84–97 s, §11.4). `evalB` and the
  relation are in the meta part too; the runner needs neither.
- CI runs the metatheory as its own test job, parallel to the corpus gate (#521's per-profile
  split); it is the one job that pays the S5 install. A checked-env cache (R2) would remove the
  cost from repeated runs; it is not part of S5.
- S5 changes `eval.edn` only where a lemma needs a definition split for rewriting (§12.8); no
  semantic change, checked by the model corpus gate.

### 12.8 Dependencies on the evaluator's representation

The perf work on `perf/clj-core-eval` may change `eval.edn`, `prims.edn`, `prelude.edn` and
`types.edn` internals, the heap representation included. S5 depends on them as follows:

- **The heap.** `EvalO`'s effect rules use the functions `settle` uses (`heapSet`, the `Heap.obj`
  and `Heap.cell` conses, `objGet`, `heapGet`, `cellWrites`); T8, T12 and the effect cases of T6
  reason about them. S5.1 therefore names the heap operations (`heapAllocCell`, `heapAllocObj`,
  `heapWriteObj`, `heapWriteCell`; `settle` uses them) and proves a small **heap algebra** (a read
  after a write or an allocation, writes leaving other ids alone, allocation fresh above `a`). A
  later change of representation re-proves only those lemmas.
- **`ev`'s architecture.** The plan relies on the re-traversing `ev` with outcomes and frames
  (§3.5): context lifting is a lemma per frame of `ev`. If the perf work replaced `ev` itself
  (a CEK machine, a cached decomposition), the relation would stay and the equivalence would be
  re-targeted at the new step function, or, better, the new step would be proved equal to `ev`'s
  `move` and S5 would keep `move` as the specification. A faster driver (`run-move`, codegen) or
  a faster primitive behind the same definition changes nothing for S5.
- **Order.** S5.1 starts after the perf branch has landed, so that the heap algebra is written
  once against the representation that stays.

### 12.9 Feasibility spike

**What was built** (module test `ansatz.clj-core-s5-spike-test`, resource
`test/ansatz/clj_core_s5_spike.edn`, about 1,000 lines). A tiny language with CljCore's evaluator
architecture: terms `lit var lam app let_ if_ prim throw_ try_` (`prim` with a `List` of
arguments, so the term type is nested), a re-traversing one-step `ev` with outcomes
`val next thrown noClaim`, `frame`, `settle`/`move`/`runC` with one move per reduction and one to
observe the result, an allocation counter that β increments (as stamping does), a primitive that
answers a value, a throw or a no claim (as `PrimRes` does), and `try` that catches. On it:

- **The relation**: a mutual block `BS`/`BSL`/`BSO` of three indexed inductive predicates (17 + 4
  + 3 rules, with abort rules and move equations), defined by `a/mutual` in about 1 s.
- **The clocked evaluator** `eval`, structural on fuel, with `rfl` examples (`eval_ex`, and
  `run_ex` for `runC`).
- **eval ⇒ big-step**: `evalO_sound`, `evalL_sound`, `eval_sound` (induction on the fuel, `cases`
  on the term, the evaluator's results case by case).
- **big-step ⇒ run, move for move**: `bs_steps` by rule induction over the three predicates
  (`apply at!S5.BS.rec` with three motives; 24 cases, about 170 lines), using context lifting
  (`steps_lift` over a `NextCtx` frame; `FrameCtx` for aborts, `fin_frame`; list frames `LCtx`,
  `lc_tail`, `fc_head`), then `steps_runC`, `fin_halt`, `bs_run`: `runC (k+1) c` gives the
  derivation's result; and `eval_run`.
- **Inversion and expansion**: `bs_let_inv` (`cases` on `BS a (let_ e b) k a2 r` eliminates the
  other constructors and the value rule) and `exp_let_val` (one expansion step of T6b).

All 33 theorems are kernel-checked with Lean's standard axioms only. The 72 forms take 20 s in a
fresh JVM (-Xmx2g, a loaded shared machine), definitions with their compiled code included; the
rule induction `bs_steps` alone took 6.5 s in a warm REPL, `eval_sound` under 2 s.

**On the real evaluator** (resource `test/ansatz/clj_core_s5_real_probe.edn`, run with
`CLJ_CORE_S5_PROBE=1`): `ev_val` over the whole 12-type mutual block (48 minor premises, `ev`'s 30
arms through `simp_all`) in 5.2 s (REPL) and 6.2 s (test JVM); `lift_let` (the lifting lemma for
`let_`), `lift_bound_next` (through `bound`, which extends `dyn`) and `ev_let_val` together in
under 1 s. So proofs that
unfold `ev` arm by arm are cheap; the cost of S5 is in the number of cases, not in `ev`'s size.

The real probe also checks `example_two` and `example_three` by reduction on
`CljCore.run` for the [worked example](semantics.md). Neither depends on
the miniature language.

**Not in the spike**: the expansion lemma for every redex (T6b), `eval`'s monotonicity and
completeness (T7), effect outcomes with continuations (the spike has no `pub`/`store`, so T4 is
untested), and `ds`.

**What the spike changed in the plan.**

- Move counts are **equation premises** (`hk : k = k1 + k2 + 1`), not arithmetic in the indices:
  `0 + k + 1` and `k + 1` are not definitionally equal for a variable `k`, so with arithmetic in
  the indices every use of a constructor would need a rewrite first; with equation premises
  `omega` closes them (`exp_let_val`).
- Motives are **named definitions** (`TFin`, `LFin`, `OFin`): `simp only [TFin]` clears the
  recursor's beta-redexes (G7) and the cases stay short.
- List positions go through one **list-frame predicate** (`LCtx`) for every parent, not a lemma per
  parent and position.
- The relation follows `ev`'s arms one to one (D28): each proof case is then a few lines.

**Ansatz gaps and recipes found**:

| # | Finding | Status |
|---|---|---|
| S5-G1 | A structurally recursive call partially applied past its decreasing argument (`(S5.eval m)` passed as a function) is refused ("Recursive call has too few arguments"). Lean accepts it: its `replaceRecApps` needs only the recursive argument (`Elab/PreDefinition/Structural/BRecOn.lean`, v4.36.0) | **gap**: an Ansatz fix; workaround: eta-expand (`(fn [a t] (eval m a t))`) |
| S5-G2 | `cases h` on an indexed predicate names the remaining fields in an order other than the constructor's (the equation premise came before an evaluation premise), so `(case [ctor names…])` binds the wrong names | **gap** (Lean keeps the field order); workaround: read the context once, or use `rename_i` |
| S5-G3 | No `by` inside a term (`(And.intro (by (omega)) …)`) | **gap**, minor; workaround: `apply`/`constructor`, then the tactic on the goal |
| S5-G4 | `simp_all` splits a `∀ qt : Bool` induction hypothesis into a conjunction (`Bool.forall_bool`) and then cannot use it | recipe: `simp_all [… -Bool.forall_bool]` (Lean's simp set has the same lemma) |
| S5-G5 | A definition written with `List.append` unfolds to `++` (`HAppend.hAppend`); a hypothesis written with `List.append` does not match | recipe: `simp only [List.append_eq] at h`; write S5's statements with `++` |
| S5-G6 | `unfold f at h` on a `Prop`-valued function defined by `match` did not expose the arm; `simp only [f] at h` did | to check against Lean's `unfold` (equation lemmas); recipe: `simp only` |
| S5-G7 | Large theorem forms could lose escaped recursor symbols during readback | Fixed on main in #523. Keep the large-form regression for S5.2 |
| G3, G7 | Mutual predicates: `induction` refuses them, as Lean does; `apply at!T.rec` with explicit motives leaves beta-redexes | known (§8); the workaround scales (three motives, 24 cases) |

### 12.10 Decisions proposed for review

| | Proposed decision | Section |
|---|---|---|
| D27 | The big-step judgment `⟨σ, t⟩ ⇓ₖ ⟨σ', r⟩` over a state `St` (the configuration without its term, plus the dynamic stack `ds` of `bound` frames and `quiet` marks), results without `exhausted`, `k` the moves of `run`; a mutual block `Eval`, `EvalL`, `EvalEs`, `EvalE`, `EvalOpt`, `EvalO` | §12.2 |
| D28 | The rules follow `ev`'s arms one to one and contract a redex with `ev`'s own functions (`applyV`, `primStep` as δ, `throwOut`, `globOut`, `findCatch`, …); §10.9's `Force` rules and the readable application rules are derived rules | §12.2 |
| D29 | Abort rules are in the mechanization; the renderer omits them under the exception convention | §12.2, §12.6 |
| D30 | `evalB` is structural on fuel (the fuel bounds nested evaluator calls) and returns the move count; CakeML's clock-in-state is not taken | §12.2 |
| D31 | Under §12.3’s hypotheses at the root: `R c k ρ ↔ runC (k+1) c` halts with `ρ` and `runC k c` is exhausted; §5.1's existential form is a corollary | §12.3 |
| D32 | Staging S5.1–S5.7 (§12.5); `ObsK` and `ObsC ⊆ ObsK` move to S6; Theorem B's full evaluator part moves to S7 | §12.5 |
| D33 | No axioms: `HostWF H`, `WSCfg c` and (for memo transparency) `Inert f` are hypotheses; A1–A6 enter as their sequential shadows | §12.5 |
| D34 | S5's metatheory is a separately installed part (`ansatz.clj-core.meta`), with its own CI job | §12.7 |
| D35 | S5 starts after the perf branch lands; S5.1 names the heap operations and proves the heap algebra once | §12.8 |

**Questions for review.**

- **Q23.** Exact move counts (D31) cost a few lines per rule and make the relation a cost
  semantics; the alternative is §5.1's existential form only. Keep exact?
- **Q24.** `ObsK` and `ObsC ⊆ ObsK` to S6 (D32)? They need Klara's abstraction, which Q1–Q5
  decide.
- **Q25.** `HostWF` per profile (S5.7): prove it for every term-level primitive (2–3 weeks), or
  keep it a hypothesis checked by test until M2?
- **Q26.** Theorem B in S5: statement plus the heap-free evaluator part (S5.7), or entirely in S7?
- **Q27.** The generic observation library (T10) in Ansatz proper (Apache-2.0, generic, not derived
  from Clojure) or in the EPL module? This plan proposes Ansatz proper, as §4.3 does.
