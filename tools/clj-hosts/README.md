# clj-hosts: a differential harness for Clojure semantics across hosts

Milestone M0 of the Clojure formalization plan ("CljCore"). The harness runs the same Clojure
forms on several Clojure implementations and records, by observation, which behaviour is
**common**, **host-dependent**, or **unspecified** (it differs between runs, or between two
versions of the same host). The observations ground the host-parameterized semantics: what is
common becomes a shared claim, what is host-dependent becomes a `Host` parameter, and what is
unspecified becomes "no claim".

It is self-contained and not part of the Ansatz test suite or CI.

| host | what it is | factorization |
|---|---|---|
| `clj-1.12` | JVM Clojure 1.12.0 (the version Ansatz pins) | JVM compiler + JVM library |
| `clj-1.13` | JVM Clojure 1.13.0-alpha11 (latest alpha on Maven Central) | JVM compiler + JVM library |
| `bb` | babashka (`bb` on PATH) | SCI evaluator + JVM library |
| `cljs` | ClojureScript 1.12.145, compiled for and run on node | cljs compiler + cljs library |
| `nbb` | nbb 1.6.215 on node | SCI evaluator + cljs library |

Comparing `bb` with `clj-1.12` isolates evaluator differences (same library); comparing the JVM
hosts with the JS hosts isolates library differences.

## Running

Prerequisites: `clojure` (CLI), `bb`, `node` (v24 used), and nbb installed user-locally:

```bash
mkdir -p ~/.cache/ansatz-clj-hosts/nbb && cd ~/.cache/ansatz-clj-hosts/nbb \
  && npm init -y && npm install nbb@1.6.215
```

Then, from `tools/clj-hosts/`:

```bash
bb hosts              # run every corpus file on every host, twice -> results/raw/ (not committed)
bb classify           # results/raw -> results/{summary,matrix,contract-matrix}.md + results.edn
bb gen-contract       # regenerate corpus/8*-contract-*.cljc from the Ansatz contract tables
```

`bb hosts --hosts bb,nbb --runs 1` runs a subset (seconds); `bb classify bb,nbb` classifies it.
`bb hosts --corpus corpus/30-numbers.cljc` runs one file.

JVMs are shared with other sessions on this machine: all JVM work (both JVM hosts, both runs, and
the cljs compile) runs one after the other inside ONE claim of
`~/Development/ansatz/.internal/scripts/jvm-slot.sh run --` with `-Xmx1g`. Set
`CLJ_HOSTS_JVM_WRAP` to another wrapper command, or to the empty string to run the JVMs directly.

A full run takes a few minutes of JVM time (four JVM runs and the cljs compile) plus the wait for a slot; bb, nbb and node take seconds per run.

## How it works

- **One process per host and run.** Each runner evaluates all corpus files in one process and
  prints one line per probe: `CLJHOSTS {:id … :claim … :detail …}`.
  - `src/clj_hosts/eval_runner.cljc` is the runner for hosts with `eval` (JVM Clojure, bb, nbb).
    It reads the corpus with the host's own reader, reader conditionals on, in the scratch
    namespace `clj-hosts.scratch`. Per probe it evaluates the `:setup` forms at top level, then
    evaluates `(fn [] FORM)` (an exception here is **rejected**: compile or analysis error) and
    calls it. The call has a 10 s timeout on the JVM hosts; node has none.
  - `src/clj_hosts/cljs_gen.clj` + `norm_cljs.cljs` is the ClojureScript runner. cljs has no
    `eval`, so the corpus is compiled ahead of time: read with tools.reader as the cljs compiler
    reads, each probe analyzed separately (an analyzer error rejects only that probe; analyzer
    warnings are kept as detail), and the accepted probes are written in corpus order into one
    namespace that runs them while it loads. It is built for `:target :nodejs`,
    `:optimizations :none`, and `node` runs it.
- **Outcomes** (`src/clj_hosts/norm.cljc`, shared by all runners). A **claim** is compared
  across hosts and runs: a returned value, `throws` (ex-info with message and data / host error /
  a thrown non-error value), `rejected`, or `timeout`, plus everything printed to `*out*`. The
  **detail** is kept for reading but never compared: the host's `pr-str`, the type, and the
  exception class and message. So "both throw, with different classes" is common at the claim
  level, as the report's claim semantics wants (`throws`, not which class).
- **Normalization.** Values become host-neutral EDN whose vectors are tags: numbers as
  `[:int "1"]`, `[:double "1.0"]`, `[:ratio "1/2"]`, `[:bigint …]`, `[:decimal …]`. A JS number is
  `:int` exactly when it is a safe integer, so JVM `3.0` and cljs `3` differ: that difference is
  real, since `(= 3 3.0)` differs. Doubles are rendered canonically from the host's shortest
  digits, so Java `1.0E21` equals JS `1e+21`. Characters are `[:char "a"]`, and on cljs, where
  chars are strings, `"a"`. Strings with a lone surrogate become `[:utf16 [code units]]`.
  Collections are `[:vec …]`, `[:list …]` (`list?`), `[:seq …]` (other seqs, realized up to
  1000 elements, then `:more`), `[:map …]` and `[:set …]` (sorted by printed key: hash
  iteration order is not compared), sorted collections in their order, and records by simple
  name. Order-sensitive probes observe order explicitly, e.g. `(vec (keys m))`.
- **Classification** (`src/clj_hosts/classify.clj`), per probe:
  - **nondeterministic**: a host's two runs disagree.
  - **version-dependent**: `clj-1.12` and `clj-1.13` disagree.
  - **common**: all hosts make the same claim.
  - **host-dependent**: deterministic per host but different across hosts. These are annotated
    with the **split**: `library` (JVM hosts vs JS hosts), `evaluator-jvm` (bb ≠ clj-1.12),
    `evaluator-js` (nbb ≠ cljs). They are also annotated with the **kind** of difference:
    `number-repr` (equal after erasing int/double tags), `char-vs-string`, `seq-kind` (list vs
    other seq only), `value-vs-throws`, `rejected-on-some`, `output`, and so on.

  Nondeterministic and version-dependent together are the report's U.
  Hand probes carry the report's prediction (S/H/U, from `{:section … :predict …}` markers). The
  summary scores each one as confirmed / contradicted / consistent / not observed.

## Adding probes

A corpus file is a sequence of top-level forms, read by every host:

```clojure
{:section "3.3 overflow" :predict :H}          ; applies to the probes below it
{:id :ovf/inc-long-max :form (inc 9223372036854775807)}
{:id :proto/default :predict :H                 ; per-probe override of the prediction
 :setup [(defprotocol ProbeQ (pq [x]))          ; top-level forms evaluated first, in order
         (extend-protocol ProbeQ #?(:clj Object :cljs default) (pq [_] :default))]
 :form [(pq 1) (pq nil)]
 :note "shown in the tables"}
{:id :read/ratio :src "1/2"}                    ; read from text at run time (reader probes)
```

Rules:
- `:id` must be unique; names a probe defines (`def`, `defrecord`, …) share the namespace
  `clj-hosts.scratch` across the whole corpus, so make them unique too. Probes run in file order,
  and file order is sorted by name.
- Keep forms deterministic and terminating. On node there is no timeout.
- Use reader conditionals only where a form cannot be written portably, e.g. a class name in
  `catch`.
- One probe that throws hides the others in the same vector, so split forms that may throw.
- Prefer observing a behaviour directly, e.g. `(vec (keys m))` for order or an atom log for
  evaluation order, rather than relying on printing.

`corpus/80-contract-model.cljc` and `81-contract-dsl.cljc` are generated from the CljM contract
(`src/ansatz/clj_model/contract.clj`, 183 rows) and the `a/defn` contract
(`src/ansatz/clj_contract.clj`, 136 rows). Each row becomes up to 12 calls
`((fn [params…] FORM) args…)` at evenly spaced points of the product of the rows' edge values,
the same edges as `ansatz.clj-check`. Do not edit them; run `bb gen-contract`.

## Results

`results/summary.md` holds the counts and the comparison with the report's predicted tables.
`results/matrix.md` holds every hand probe on every host, and `results/contract-matrix.md` one
line per contract row. `results/results.edn` is the full data, one map per probe. See
"Findings" below for the reading of the current run.

## CljCore as a harness host

The CljCore model (modules/clj-core/doc/clj-core-design.md §7) runs the corpus as five model profiles,
`model-jvm112`, `model-jvm113` (since S4 stage 2), `model-bb`, `model-js` (cljs) and `model-nbb`,
each compared with its host:

```bash
bb cljcore              # model profiles on the model corpus (model-corpus.edn)
                        #   -> results/raw/model-*.run1.out (one JVM slot; Ansatz from ../..)
bb cljcore-compare      # claim-level comparison with the hosts -> results/cljcore.md
```

`clj-hosts.cljcore-runner` reads each probe with the 1.12 reader (features `:clj` for
jvm112/jvm113/bb, `:cljs` for js/nbb), sends the `:setup` forms and `(fn [] FORM)` through the CljCore
front end (macroexpanded by Clojure 1.12) and runs the model under the default oracle; where the
host's claim differs and the run consulted the oracle, it searches for an oracle that produces
the host's claim (§7.2, bounded). It prints the hosts' line format; where the model makes no
claim, the claim is `{:no-claim true}`, where the form is not a CljCore program (the fragment
boundary, D24) `{:outside true}`, either with its cause in `:detail` (`:cause`, a key of
`ansatz.clj-core.causes/registry`, with its `:class`, `:ref` and `:text`; D23), and the search
is in `:detail :oracle`. `clj-hosts.cljcore-compare` applies §7.2: `agree` when the claims are
equal, `outside` for a form outside CljCore, `no-claim` when the model claims nothing or rejects
statically against an SCI host (bb, nbb; D11), `unresolved` when the oracle search was cut off,
`model-bug` otherwise. Every outside and no-claim verdict has a cause (`clj-hosts.verdict/cause`);
`results/cljcore.md` counts them per cause and profile (the cause ledger) and per corpus file. The
command exits 1 on a `model-bug` or on an outside or no-claim verdict without a known cause. Host claims come from
`results/raw/HOST.run1.out` when present, else from the committed `results/results.edn` (the
runner reads them too, for the search). The gate since S3: no `model-bug` on any section of the
model corpus, the review probes (`corpus/16-review.cljc`) included; since S4 the model corpus
(`model-corpus.edn`) includes the two contract corpora and `corpus/21-entries-seqs.cljc`, and
the CljCore module test `clj-core-model-corpus-gate` checks it in CI against the committed host
claims, with the verdict rule of `clj-hosts.verdict` that `bb cljcore-compare` uses. Since S4
stage 2 the model corpus is the full M0 corpus except the hosts-only file
`17-review-resource.cljc` (a caught stack overflow); `22-laziness.cljc` joined with S4b and
`23-library.cljc` (transients, multimethods, `float?`) with D26. Since D23 the module gate also
fails on an outside or no-claim verdict without a known cause.

Resource limits (D14). A host result that hit a resource limit (a `StackOverflowError`, an
`OutOfMemoryError`, a JS `RangeError` for the call stack) is outside the claim: the comparison
reads it as `{:resource-limit true}` and the verdict is `no-claim` (`clj-hosts.verdict/host-claim`).
The model has no stack; its runs end `exhausted` (no claim) when the evaluation context nests more
than `cljcore-runner/max-depth` (1500) control terms, which a non-tail recursion about 1400 deep
reaches. The module gate also runs each form with 4M moves (`cljcore-runner/*fuel*`) instead of
the report's 50M, which leaves two probes (a million-step loop, a 5000-deep lazy nesting)
exhausted there.

## Findings (run of 2026-11-29)

The quirks below are collected, one row each with their treatment in CljCore, in
[QUIRKS.md](QUIRKS.md).

Corpus: 3551 probes, 485 hand-written (6 files, one per section of the report's §3 tables) and
3066 generated from the contract rows (183 CljM rows and 135 `a/defn` rows; one DSL row has an
`Option Unit` parameter, which has no Clojure spelling, and is skipped). Each probe ran on all five
hosts, twice per host.

| | probes | common | host-dependent | version-dependent (1.12 vs 1.13) | nondeterministic | runner errors |
|---|---|---|---|---|---|---|
| hand | 485 | 287 | 178 | 20 | 0 | 0 |
| contract | 3066 | 2716 | 315 | 35 | 0 | 0 |
| all | 3551 | 3003 | 493 | 55 | 0 | 0 |

The committed `results/` also include the 80 follow-up probes of `corpus/90-followups.cljc`
(565 hand probes, 3631 in all; see "Follow-up probes" below), the review probes, and CljCore S4's
112 probes of `corpus/21-entries-seqs.cljc` (map entries, `empty`, Cons cells, lazy seqs, small
sets on the js hosts, -0, macros that expand to nil; re-run 2026-11-30: 3838 probes in all).
Adding them changed the class of no earlier probe.

The splits of the non-common probes:
- library (JVM hosts vs JS hosts): 398;
- evaluator-js (nbb ≠ cljs): 98;
- evaluator-jvm (bb ≠ clj-1.12): 27;
- clj-1.13 alone: 33.

No probe differed between two runs of the same host: nothing observed here depends on identity
hashes or timing. Against the report's predictions (hand probes):
- confirmed 297;
- consistent 33 (U predicted, differences observed);
- contradicted 32;
- not observed 36 (U predicted, all hosts agree);
- unpredicted 87.

The predictions are the report's (`clojure-formalization.md` §3). Hand probes without a report
claim behind them are "unpredicted". Probe ids below refer to `results/matrix.md`.

### Contradicting the report

- **Hashes of strings, keywords and symbols agree between JVM and cljs.** Modern cljs uses the
  same Murmur3 hashing (`:hash/strings`, `:hash/keywords-symbols`, `:hash/nan-inf` are common on
  all five hosts). Only numbers hash differently: cljs `(hash 1)` is `1`, the JVM gives
  `1392991556` (`:hash/scalars`, `:hash/long-big`). So hash iteration order is identical on all
  hosts for keyword- and string-keyed hash maps and for sets of keywords or strings
  (`:order/kw-hash-map-fn-9`, `:order/kw-map-into-65`, `:order/str-map-into-65`), and it differs
  only for numeric keys (`:order/int-map-into-9`, `:order/set-ints-40`). §3.2 ("the values
  differ, so hash order differs too") rests on the 2016 cljs source. Hash order is still
  unspecified, but in practice it is a function of the key type, not of the host.
- **Core macro expansions print identically** on all five hosts: `when`, `cond` and `->`
  (`:macro/expand-*`; §3.1 says they differ textually). The reader's syntax-quote expansion does
  differ: the JVM LispReader emits `(seq (concat …))`, tools.reader (cljs) and edamame (bb, nbb)
  emit `(sequence (seq (concat …)))`, and cljs resolves core symbols to `cljs.core/…`
  (`:macro/syntax-quote`).
- **Argument evaluation order is not always left to right in cljs.** `(hash-map k1 v1 k2 v2)`
  evaluates both keys before the values (`:order/hash-map-fn-args`). `array-map`, `hash-set`,
  `vector`, `list` and `assoc` are left to right everywhere.
- **Chunking is not unspecified in practice.** Realization counts are identical on all hosts:
  32 for range/vector/filter/keep/for/mapcat, 33 for `sequence` with a transducer, 1 for lists,
  `iterate` and multi-collection `map` (14 of 15 `:chunk/*` probes are common). The one
  difference is `(range)` with no arguments: unchunked on the JVM (1), chunked on cljs (32)
  (`:chunk/range-infinite`).
- **Division by zero on the JVM depends on whether any operand is a double literal, not on
  primitive locals** (§3.3 inferred the latter). `(/ 1.0 0)`, `(/ 1 0.0)`,
  `(/ (identity 1.0) 0.0)` and `((fn [x] (/ x 0.0)) 1.0)` all return `##Inf` on clj-1.12 and
  clj-1.13. Only a fully boxed call `((identity /) 1.0 0.0)` throws "Divide by zero". bb
  (SCI calls `/` as a function) throws in every case, so this is a JVM-compiler-vs-SCI
  split (`:div0/*`).
- **Mixed-type `compare` and sorted maps throw on every host** (`:sorted/compare-incomparable`,
  `:sorted/mixed-types`). §3.2 calls this H, but at the claim level it is "throws" everywhere,
  and `(compare 1 1.0)` is `0` everywhere. The *magnitude* of `compare` on strings and keywords
  does differ: the JVM gives `-31`, cljs `-1` (`:sorted/compare-magnitude`, only the sign is shared).
- **The report's §11 probe `(keys (zipmap (map keyword "abcdefghij") (range)))` does not test
  map promotion on the JVM.** `(keyword \a)` is `nil` there (it is `:a` on cljs, where chars
  are strings), so the map has one entry (`:order/kw-map-zipmap-10`, `:name/keyword-of-char`).
  `:order/kw-map-zipmap-10-fixed` is the intended probe.

### Confirmed, with detail

- **Clojure 1.13-alpha11 keeps keyword-keyed maps as array maps up to 64 entries** (the 9-64
  probes are version-dependent; 65 entries and any non-keyword key fall back to hash order on
  both versions). Two consequences the report did not list:
  - a 9+ entry map literal with side-effecting values now evaluates in source order on 1.13 and
    in hash order on 1.12, cljs and bb (`:order/map-literal-9`);
  - in the CljM contract, every `:shrink/*`, `:keys/map` and `:destr/fn` instance over a
    10-entry keyword map is version-dependent (`results/contract-matrix.md`).

  CljM stays sound here, as the report predicted: it answers none on those inputs.
- **Clojure 1.13-alpha11 also changes library functions** that the report does not mention,
  found by the contract rows (`:lib/*`, `cm :merge/any`, `cm :select-keys/*`):
  - `merge` with non-map arguments: `(merge [1] [2 3])` is `[1 [2 3]]` on 1.12 and `[1 2 3]`
    on 1.13; `(merge {:a 1} [:b 2])` returns on 1.12 and throws on 1.13;
    `(merge nil :a)` throws on 1.12 and returns `:a` on 1.13. 1.13 agrees with cljs on all three.
  - `select-keys` on a non-map throws on 1.12 and returns `{}` on 1.13 (as cljs).
  - `(bigdec 1)` is `1M` on 1.12 and `1.0M` on 1.13.

  **This affects CljM's claims:** `CljM.merge` conjoins every argument onto the first
  (`src/ansatz/clj_model/colls.clj:267-271`), so it claims `(merge [] true :c)` =
  `[true :c]`, which 1.13 throws on. That is a model bug against 1.13, not a loss of
  precision. The `:merge/any` row is 1.12-only.
- **Numbers (§3.3) are H as predicted**: `=` across categories, overflow (JVM throws, JS loses
  precision), `/` giving Ratio vs double, BigInt/Ratio/BigDecimal, and ill-typed arithmetic
  (`(+ "a" 1)` is `"a1"` on cljs, `(+ nil 1)` is `1`). cljs *rejects* Ratio literals at compile
  time ("not a valid ClojureScript constant"), while nbb reads `1/2` as `0.5`.
  `(+ nil)`, `(< 1 0 "x")` and `(odd? 1.5)` agree on all hosts.
- **Characters are H**; strings count UTF-16 units everywhere (`:str/count-non-bmp` and
  `subs` common). New library differences:
  - `(clojure.string/split "abc" #"")` gives a leading `""` on cljs;
  - `trim` removes NBSP on cljs but not on the JVM;
  - `subs` out of range throws on the JVM and clamps/swaps on cljs;
  - `replace` with `"$0"`;
  - `(str (map inc [1 2]))` is `"clojure.lang.LazySeq@402"` on the JVM.
- **NaN and `identical?` are U as predicted, with a compiler-path effect on the JVM:**
  `(let [x ##NaN] (= x x))` is false on clj (a primitive local) and true on bb (boxed).
  `(identical? :a :a)` is true on JVM hosts and false on cljs. `compare-and-set!` against an
  equal but distinct vector succeeds on cljs and fails on the JVM (`:ident/atom-cas-equal-value`).
- **Exceptions:** at the claim level, built-in errors throw on all hosts in 28 of 34 probes;
  the class and message are detail. The exceptions where cljs returns instead:
  - `(contains? '(1) 0)`, `(reduce max [])`, `(get [1 2] 1.5)`;
  - `(nil 1)`, rejected at compile time by clj and cljs but thrown at run time by SCI.

  `ex-info` with nil data gives `{}` on the JVM and `nil` on cljs. `(throw 1)` throws the value
  on cljs.
- **Laziness:** exceptions escaping `try` through a lazy seq agree everywhere. Re-realizing a
  lazy seq whose thunk threw has three behaviours: the JVM rethrows without rerunning the
  thunk, bb returns `()`, and cljs reruns the thunk (`:lazyex/second-realization`).

### Evaluator (SCI) findings: bb vs clj-1.12, nbb vs cljs

- **bb agrees with clj-1.12 on every contract instance (0 of 3066 differ)**, so CljM's corpus
  does not tell the SCI evaluator from the JVM compiler. The hand probes do:
  - a non-tail `recur` is accepted by both SCI hosts, where clj and cljs reject it at compile
    time. At run time bb throws ClassCastException and nbb returns `"[object Object]1"`
    (`:eval/recur-non-tail`);
  - a `recur` with the wrong arity is accepted by bb and loops forever (`:eval/recur-arity-mismatch`);
  - `dissoc` of a record field keeps the record type on bb; it becomes a plain map elsewhere
    (`:rec/dissoc-field`);
  - bb has no `println-str`;
  - JVM primitive paths do not exist in SCI: NaN self-equality, division by zero,
    `(- -1 Long/MIN_VALUE)` throwing on bb (`:ovf/sub-min-prim`), and nested lazy `map`
    depth (`:stack/nested-lazy`).
- **nbb reads `-0.0` inside a fn body as `+0`**: `((fn [] (/ 1 -0.0)))` is `##Inf` on nbb and
  `##-Inf` on cljs. At top level nbb is correct. This accounts for most nbb-vs-cljs contract
  differences (`cm :add/float` etc.).
- **Small set literals iterate differently in cljs and nbb.** The cljs compiler reads source
  with the JVM reader, so a set literal keeps the JVM's hash order; nbb builds it in
  insertion order. This accounts for the other nbb-vs-cljs contract differences (`first`/
  `seq`/`vec` of `#{:a :b :c}`).
- **cljs compiles an undeclared var with only a warning** and fails at run time (`bound-fn`,
  `future`, `format`, `bigdec`). nbb rejects them at analysis time.
- **cljs `case` on a grouped list constant** (`(case x (quote (1 2)) …)`) emits a function
  call and throws TypeError (`:case/list-test-vector-value`). `def` returns the value, not
  the var, on cljs (`:eval/def-returns-var`).

### Follow-up probes (`corpus/90-followups.cljc`)

- **Non-BMP strings are UTF-16 on every host** (`:nb/*`): `(count "😀")` is 2, `(count "a😀b")`
  is 4, `(subs "a😀b" 1 2)` is a lone high surrogate, the `length` of `"😀"` is 2;
  `upper-case` and `str` leave the emoji unchanged. Only `seq`/`nth` differ (a char vs a
  one-unit string). **CljM is sound on these inputs**: run through `ansatz.clj-check` it answers
  none for `count`, `subs`, `seq`, `first`, `nth`, `vec`, `reverse`, `sort` and `upper-case` of a
  non-BMP string (the `CljM.bmpL` guard; `upper-case` is ASCII-only), and agrees with Clojure
  where it answers (`str`, `join`, `=`, `starts-with?`, `ends-with?`, `includes?`, `keyword`,
  `name`).
- **`Long/MIN_VALUE`** (`:minval/*`): on the JVM hosts `(quot MIN -1)` and `(abs MIN)` return
  `MIN` silently, while `(- MIN)` and `(* MIN -1)` throw "long overflow"; `rem` and `mod` give 0.
  The literal is a double on the JS hosts, so everything there returns `9.223372036854776E18`
  (and `mod` gives `-0.0`). CljM has no `quot`/`abs`; its `-`, `*` and `dec` answer none at
  `MIN`.
- **Keyword/symbol constructors agree on all hosts** (`:kwedge/*`): `(keyword nil)` is nil,
  `(keyword "")` is `:`, `(keyword nil "a")` is `:a`, `(keyword "" "a")` is `:/a` (namespace
  `""`, not equal to `:a`), `(symbol nil "a")` is `a`, `name`/`namespace` of nil throw.
- **No host reuses function objects** (`:fnid/*`): a closure-free inner `fn` yields a fresh,
  non-`=` object per evaluation on all five hosts; only the same binding is `=` to itself.
- **Equal maps and sets do not always iterate alike** (`:hord/*`). Iteration is deterministic
  within a run (`:hord/same-map-twice`), and equal hash maps/sets of distinct hashes iterate
  identically regardless of insertion order or build path (transient `into` vs `assoc`). But
  insertion history shows through:
  - array maps (all hosts up to 8 entries, clj-1.13 up to 64 keyword keys) iterate in
    insertion order, so `(keys m1)` and `(keys m2)` differ;
  - `(dissoc (assoc m k v) k)` returns a map that iterates differently from `m` when the
    `assoc` promoted an array map to a hash map (8 entries on 1.12/bb/cljs, 64 keyword entries
    on 1.13);
  - cljs and nbb back a set of at most 8 elements with an array map: small sets iterate in
    insertion order there (`:hord/set-kw-3-hash-set`, `:hord/set-kw-8-into`), never on the JVM;
  - hash collisions keep insertion order on every host: `"Aa"` and `"BB"` share a hash, so two
    equal 20-key maps or sets iterate differently (`:hord/str-collision-20`,
    `:hord/set-str-collision`); on the JS hosts integers `0` and `2147483647` collide too
    (`:hord/int-mod-collision-20`).

  So an oracle that keys iteration order on the insertion history is needed (not just
  over-approximate) for array maps, cljs small sets and colliding keys; for hash-ordered
  collections without collisions the order is a function of the contents. (S3 states it as a
  position per key with collision groups in insertion order; modules/clj-core/doc/clj-core-design.md §3.5.)

### For M1 (CljCore) and CljM

- The `Host` record needs:
  - a number tower;
  - a `charIsStr` flag;
  - the small-map policy, version-indexed: 1.12 `<= 8`; 1.13 `<= 64` with all-keyword keys;
  - a hash function for numbers (string, keyword and symbol hashes can be shared);
  - an exception-taxonomy map.

  Chunk size (32) is the same everywhere except the zero-argument `(range)`.
- CljM is the clj-1.12 instance. Its claims hold on bb (no contract instance differs). Under
  1.13 they stay sound for map order but not for `merge` on non-maps. Pin CljM to 1.12, or make
  `CljM.merge` answer none when an argument is not a map or nil.
- Claims should be stated at the level this harness compares: value, throws, or rejected.
  Class and message are detail. Compile-time rejection is observable and host-dependent
  (`(nil 1)`, non-tail `recur`).
