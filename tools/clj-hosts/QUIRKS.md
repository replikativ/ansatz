# Clojure quirks register

Behaviour the harness has found that a formal semantics must either model, leave as "no claim", or
exclude. One row per quirk, with the probes that show it (ids in `results/matrix.md`) and how
CljCore treats it (`modules/clj-core/doc/clj-core-design.md`).

**Coverage is partial by design.** Clojure has no standard, and its hosts differ in many corners. We
do not try to cover every edge case. Behaviour that is not listed here, and not specified in the
model, is **no claim**: the model makes no promise, and no host result contradicts it. A row is added
when a probe finds a new quirk. It is promoted from "no claim" to a modelled treatment only when a
use needs it.

Treatment values:

- **Host**: a field of the `Host` record (per-dialect choice).
- **Oracle**: an unspecified choice the semantics quantifies over.
- **Model**: specified directly, the same on all hosts.
- **No claim**: deliberately not specified (the model answers none).
- **Host bug**: a dialect deviates from the others in a way that looks unintended. It is recorded,
  not modelled, and only that host's profile is affected.
- **Out of scope**: excluded from CljCore v1 (§1.6).

Hosts: clj-1.12, clj-1.13 (1.13.0-alpha11), bb (babashka 1.12.200), cljs (1.12.145 on node), nbb
(1.6.215). "JVM" means clj-1.12, clj-1.13 and bb; "JS" means cljs and nbb.

## Numbers

| Quirk | Hosts | Probes | Treatment |
|---|---|---|---|
| `(= 1 1.0)` is false on JVM, true on JS; numeric categories differ | JVM vs JS | `:num/*` | Host (tower) |
| A JS number is a double: `1.0` is the integer 1 there (`(int? 1.0)`, `(case 1.0 1 …)` match) | JS | `:case/long-double`, `cm :*/num` | Host (S4 stage 2: on the js tower an integral double literal in the safe range is a long; other doubles stay no claim) |
| Comparisons with a double: Java's primitive `<`, `==` on IEEE values (NaN false, ±0 equal); a long beyond 2^53 is rounded to double first | JVM | `cm :lt/float`, `cm :eqeq/float-literal` | Model (S4 stage 2: exact from the bits; a long beyond 2^53 against a double is no claim) |
| Long overflow throws on JVM; JS loses precision | JVM vs JS | `:ovf/*` | Host (tower) |
| `(quot Long/MIN_VALUE -1)` and `(abs Long/MIN_VALUE)` return `MIN` silently on JVM, while `(- MIN)` and `(* MIN -1)` throw | JVM | `:minval/*` | Model (JVM tower), in the primitive table |
| `/` gives a Ratio on JVM, a double on JS; cljs rejects Ratio literals at compile time, nbb reads `1/2` as `0.5` | JVM vs JS; cljs vs nbb | `:div/ratio`, `:big/ratio-literal` | Host (tower); Ratio out of scope in v1 |
| JVM division by zero returns `##Inf` when a double literal is involved, throws only on a fully boxed call; bb always throws | clj vs bb | `:div0/*` | No claim (compiler path) |
| `(let [x ##NaN] (= x x))` false on clj (primitive local), true on bb (boxed) | clj vs bb | `:nan/*` | No claim (compiler path) |
| `(bigdec 1)` is `1M` on 1.12, `1.0M` on 1.13 | clj-1.12 vs 1.13 | `:lib/bigdec-long` | Out of scope (BigDecimal) |
| nbb reads `-0.0` inside a fn body as `+0` | nbb | `cm :add/float` | Host bug |
| Ill-typed arithmetic: `(+ "a" 1)` is `"a1"` on cljs, `(+ nil 1)` is `1` | JS | `:bad/*` | No claim |
| Integer negation or product that is zero with a negative sign is `-0` (a double) on JS: `(- 0)`, `(* 0 -7)` | JS | `cm :neg/long`, `cm :mul/long`, `cd :mul/int`, `:s4n/*` | No claim on the js profiles (their tower has no integer `-0`) |

## Strings, characters, names

| Quirk | Hosts | Probes | Treatment |
|---|---|---|---|
| Strings count UTF-16 units: `(count "😀")` is 2; `subs` can split a surrogate pair | all | `:nb/*`, `:str/count-non-bmp` | Model (UTF-16) |
| `seq`/`nth` of a string give chars on JVM, one-unit strings on JS; `\a` is `"a"` on cljs | JVM vs JS | `:nb/seq*`, `:char/*` | Host (`charIsStr`) |
| `(keyword \a)` is nil on JVM, `:a` on cljs | JVM vs JS | `:name/keyword-of-char` | Host (`charIsStr`) |
| `(keyword nil)` nil, `(keyword "")` `:`, `(keyword "" "a")` `:/a` (not `= :a`), `(symbol nil "a")` `a` | all | `:kwedge/*` | Model |
| `split` with `#""` gives a leading `""` on cljs; `trim` removes NBSP on cljs only; `subs` out of range throws on JVM, clamps on cljs; `replace` with `"$0"` differs | JVM vs JS | `:str/*` | Host (library profile) |
| `(str (map inc [1 2]))` prints `clojure.lang.LazySeq@402` on JVM | JVM | `:strof/lazy-seq` | No claim (printing) |
| `(compare "a" "b")` magnitude: -31 on JVM, -1 on cljs; only the sign is shared | JVM vs JS | `:sorted/compare-magnitude` | Host (S4 stage 2: the JVM table gives String.compareTo's difference, the js table its sign) |
| `(keyword "a/b/c")`: the JVM splits at the first slash (`:a/b/c` with namespace `a`), cljs keeps two parts only when there is exactly one slash | JVM vs JS | `:name/keyword-odd-strings` | Model for no slash and for one slash after the first unit; no claim otherwise (S4 stage 2) |
| `char?` of a one-unit string is true on cljs (chars are strings there) | JS | `cm :preds/any` | Host (S4 stage 2: the js table) |
| `upper-case`, `lower-case`, `blank?`, `trim` follow Java's and JS's Unicode tables, which differ (`ß`, NBSP, U+001C–U+001F) | JVM vs JS | `:str/upper-sharp-s`, `:str/trim-nbsp` | Model on ASCII units; no claim beyond (S4 stage 2) |

## Collections and order

| Quirk | Hosts | Probes | Treatment |
|---|---|---|---|
| Array maps iterate in insertion order up to 8 entries; clj-1.13 keeps keyword-keyed maps as array maps up to 64 | all; 1.13 | `:order/*`, `:hord/*` | Host (`Host.arrayMap` per operation, S4 stage 2: an assoc of a new key stays an array map when the result has at most 8 entries, or on 1.13 when the key is a keyword and it has at most 64; a literal is built as by assoc from `{}`; Q13) |
| A literal of 9–64 entries is an array map in source order on 1.13, which the model's 1.12 reader does not keep | 1.13 | `:order/kw-map-literal-12` | Oracle (S4 stage 2: on jvm113 such a literal is built in `litOrder`'s order) |
| `hash-map` builds a hash map at any size (hash order even for 2 entries) | all | `cm :*/any` with `(hash-map :a 1 :b 2)` | Model (S4 stage 2: a hashed map of any size; `=` on maps is order-free) |
| `drop` of a vector (IDrop in 1.12 and cljs 1.12) is the vector's seq, or `()` (a list) when nothing is left; of a list or lazy seq a lazy seq; other seqs may be IDrop or not | all | `:seqty/drop-to-nothing`, `cm :drop/any` | Model for vectors, lists, lazy seqs and Cons cells; no claim for other seqs (S4 stage 2) |
| `(reverse [1 2])` is a list on the JVM, an `RSeq` (a seq) on cljs | JVM vs JS | — | Host (S4 stage 2: the prelude asks the tower) |
| `distinct` destructures its argument with `nth`: `(distinct #{1 2})` throws on every host (when realized) | all | `cm :distinct/ints` | No claim (eager under `quiet`) |
| `max-key`/`min-key` call the key fn once per item on the JVM, twice per comparison on cljs; `sort`'s comparator calls depend on TimSort | JVM vs JS | — | No claim for effects (the prelude calls them under `quiet`, S4 stage 2) |
| A 9+ entry map literal evaluates its values in hash order on 1.12/cljs/bb, in source order on 1.13 | 1.12 vs 1.13 | `:order/map-literal-9` | Oracle (`litOrder`), Host (1.13) |
| Hash iteration order: deterministic within a run; equal hash maps and sets with distinct hashes iterate alike whatever the insertion order | all | `:hord/same-map-twice`, `:hord/*` | Oracle (`hashOrder`: a key's position; a hashed collection iterates in insertion order stably sorted by its keys' positions, S3) |
| Hash collisions keep insertion order (`"Aa"`/`"BB"` on all hosts; ints `0`/`2147483647` on JS) | all; JS | `:hord/str-collision-20`, `:hord/int-mod-collision-20` | Oracle (keys of equal position are a collision group and keep their insertion order, S3) |
| `(dissoc (assoc m k v) k)` iterates differently from `m` when the `assoc` promoted an array map | all (at the host's threshold) | `:hord/*` | Oracle + Host (small-map rule) |
| Small sets (≤ 8) iterate in insertion order on cljs/nbb (array-map backed), never on JVM | JS | `:hord/set-kw-3-hash-set`, `:hord/set-kw-8-into`, `:s4s/set-conj-order-*` | Host (S4: a js profile iterates a small set in the order of its items, which `conj` appends to) |
| Small set literals: cljs keeps JVM hash order (JVM reader), nbb builds them in insertion order | cljs vs nbb | `cm :seq/any` (`#{:a :b :c}`), `:s4s/set-literal-order`, `:s4s/set-quoted` | Oracle (S4: on the js profiles a set literal or constant of 2+ elements is built in `litOrder`'s order) |
| Number hashes differ (`(hash 1)`: 1 on cljs, 1392991556 on JVM); string, keyword and symbol hashes agree | JVM vs JS | `:hash/*` | Host (number hash); otherwise Model |
| `merge` on non-maps: `(merge [1] [2 3])`, `(merge {:a 1} [:b 2])`, `(merge nil :a)` changed in 1.13; nbb follows 1.13, cljs 1.12 | 1.12, cljs vs 1.13, nbb | `:lib/*`, `cm :merge/any` | Host (S4 stage 2: `merge2` claims on non-maps on jvm112, bb and cljs, no claim on jvm113 and nbb) |
| `select-keys` on a non-map throws on 1.12, returns `{}` on 1.13 and cljs | 1.12 vs 1.13/cljs | `cm :select-keys/*` | Host (version) |
| `(contains? '(1) 0)`, `(reduce max [])`, `(get [1 2] 1.5)` throw on JVM, return on cljs | JVM vs JS | `:err/*` | Host (library profile) |
| `dissoc` of a record field keeps the record type on bb | bb | `:rec/dissoc-field` | Host bug; records out of scope in v1 |
| `compare-and-set!` against an equal but distinct vector succeeds on cljs, fails on JVM | JVM vs JS | `:ident/atom-cas-equal-value` | Host (JVM: `identical?`, no claim on data identity; cljs: `=`) |
| `(identical? :a :a)` true on JVM, false on cljs | JVM vs JS | `:ident/*` | No claim (identity of data) |
| `(list? (cons 1 '(2)))`: a `Cons` is not a list on JVM, is one on cljs/nbb (it implements `IList`); `conj` onto a seq or lazy seq makes a `Cons` too | JVM vs JS | `:ev/recur-variadic-rest-as-seq`, `cm :conj/coll`, `:s4s/cons-*-list-q`, `:s4s/conj-*` | Host (S4: `Kind.cons`, `list?` true on the js profiles) |
| The rest of a `Cons` is the seq it was built on: `(rest (cons 1 '(2)))` is a list, `(rest (cons 1 [2 3]))` a seq | all | `:s4s/rest-cons-*`, `:s4s/next-cons-*` | Model (S4: `Kind.cons t` keeps the tail's kind) |
| The realized cells of a lazy seq: `(seq (map inc [0 1]))` is a list on cljs/nbb (`Cons` cells) for an unchunked source (a vector of at most 32 elements), not for a chunked one; a seq on the JVM | JS; by source | `cm :seq/any`, `cm :next/any`, `cm :destr/rest`, `:s4s/seq-lazy-*` | No claim on the js profiles (S4: `Kind.realized`, whose `list?` is unknown) |
| `nth` on a set (or anything not indexed) throws on cljs whatever the index; the JVM gives a negative index's default first | JVM vs JS | `cm :nth/default` | No claim on the js profiles |
| `find` on a set or a string throws on the JVM, gives nil on cljs | JVM vs JS | `:s4e/find-set` | No claim |
| A map entry is the vector `[k v]` to every operation except `key`, `val`, `map-entry?` and `empty` (nil for an entry) | all | `:s4e/*` | Model (S4: `ent`, CljM's `vment`) |

## Evaluation

| Quirk | Hosts | Probes | Treatment |
|---|---|---|---|
| Function position and arguments evaluate left to right; `(hash-map k1 v1 k2 v2)` on cljs evaluates both keys before the values | all; cljs | `:order/hash-map-fn-args` | Model; Host (cljs `hash-map`) |
| Every evaluation of `fn*` creates a fresh object; a fn is `=` only to itself; no host reuses closure-free fns | all | `:fnid/*`, `:eq/fn-identity`, `:ident/fn` | Model (activation stamps) |
| A non-tail `recur` is rejected at compile time by clj and cljs; accepted by bb (throws ClassCastException) and nbb (returns `"[object Object]1"`) | SCI hosts | `:eval/recur-non-tail` | Model (static rejection, compiling hosts); Host bug (SCI) |
| A wrong-arity `recur` loops forever on bb | bb | `:eval/recur-arity-mismatch` | Host bug |
| `(nil 1)` is rejected at compile time by clj and cljs, thrown at run time by SCI | SCI hosts | `:err/call-nil` | Host (`staticReject`) |
| SCI accepts what the compilers reject: a fixed arity above the variadic one, two arities of the same count, `recur` in an `if` test (bb, nbb) | SCI hosts | `:ev/fixed-above-variadic`, `:ev/same-arity`, `:ev/recur-in-if-test` | Model (static rejection, compiling hosts); no claim on SCI hosts (D11) |
| A keyword called on 3 arguments throws on clj (ArityException) and cljs (TypeError), is rejected statically by bb and nbb | SCI hosts | `:arity/keyword-call-3` | Model (throws) on compiling hosts; no claim on SCI hosts (`staticReject`) |
| `def` returns the var on JVM, the value on cljs | JVM vs cljs | `:eval/def-returns-var` | Host |
| cljs compiles an undeclared var with only a warning and fails at run time; nbb rejects it at analysis time | cljs vs nbb | `:dyn/bound-fn`, `:state/future`, `:str/format`, `:big/bigdec` | Host |
| cljs `case` on a grouped list constant emits a call and throws TypeError | cljs | `:case/list-test-vector-value` | Host bug; no claim on the js profile (S4 stage 2: the front end) |
| `case` compares with `=` (JVM `case*` modes and cljs's switch agree with it); a `\a` test matches `"a"` on cljs; nbb's reader makes `\a` and `"a"` duplicate tests and rejects | all; JS | `:case/*` | Model (S4 stage 2: `=` per test, `IllegalArgumentException` without a match; js chars are strings; duplicates on nbb compared as read) |
| `(hash-map k1 v1 k2 v2)` with computed arguments: see Evaluation | cljs | `:order/hash-map-fn-args` | Host (S4 stage 2: the front end evaluates the keys first on the js profile) |
| A dynamic binding is not captured by a closure created inside `binding` | all | `:dyn/binding-not-captured` | Model (`bound` frames live in the term) |
| `set!` of a dynamic var outside any `binding` throws on the JVM, sets the root on cljs/nbb; binding a non-dynamic var throws on the JVM hosts and nbb, works on cljs | JVM vs JS; cljs vs nbb | `:dyn/set-bang-root`, `:dyn/binding-non-dynamic` | Host (`setRoot`, `bindNonDyn`) |
| `swap!` is a compare-and-set loop on the JVM (a write by the function itself retries it), a plain read-then-write on cljs | JVM vs JS | — | Host; the JVM retry is no claim (S3) |
| A lazy result realized later observes the state then (dynamic bindings, atoms, redefined vars) | all | `:dyn/lazy-escapes-binding`, `:lazy/*` | No claim (eager under `quiet`: state changes, throws and reads of non-core vars and cells inside it) |
| Core macro expansions (`when`, `cond`, `->`) agree; syntax-quote expansion differs by reader | all; by reader | `:macro/*` | Model (expansions); reader out of scope in v1 (M3) |

## Laziness and exceptions

| Quirk | Hosts | Probes | Treatment |
|---|---|---|---|
| Chunk size 32 everywhere (33 for `sequence` with a transducer, 1 for lists and `iterate`); zero-argument `(range)` is unchunked on JVM (`(iterate inc' 0)`), chunked on cljs | all; JVM vs JS | `:chunk/*`, `:chunk/range-infinite`, `:chs/*`, `:cht/*` | Model (S4b: `Host.chunk` 32, the producers' chunked branches; `(range)` per tower); transducers (33) no claim until the follow-up (D20) |
| A vector of at most 32 items seqs to an unchunked `IndexedSeq` on cljs, to a `ChunkedSeq` on the JVM | JVM vs JS | `:lzx/throw-mid-chunk`, `:lzb/partial-chunked`, `:chs/seq-of-vector-chunked?` | Host (S4b: `Host.lz.vecChunkMin`, 1 vs 33) |
| `conj` onto a LazySeq takes its seq first on the JVM (`LazySeq.cons`), not on cljs (`-conj` is `cons`) | JVM vs JS | `:lzf/conj-onto-lazy` | Host (S4b: `Host.lz.conjSeqs`) |
| A subvector's seq is not chunked (`APersistentVector.Seq`; cljs: a `Cons` over a lazy seq, `list?` true), and a subvector is not `IDrop` | all | `:chs/subvec`, `:chs/seq-of-vector-chunked?` | Model (S4b: `Kind.svec`) |
| `partition`, `partition-all` and `nthrest` force differently: the JVM's take `(doall (take n s))` and `(nthrest s step)` (which takes the seq of the rest), cljs's `(take n s)` and `(drop step s)` | JVM vs JS | `:cht/partition` (agrees when chunked) | Host (S4b: the js profiles follow cljs.core's definitions) |
| Re-realizing a lazy seq whose thunk threw: JVM reruns a `^:once` thunk with its locals cleared, bb's SCI node returns `()`, cljs reruns the thunk | three-way | `:lazyex/second-realization`, `:lzx/reforce-*`, `:lzx/non-seqable-result` | No claim (D17: a demand on a `failed` object, on every profile) |
| A thunk that demands its own LazySeq re-enters (JVM `ReentrantLock`, cljs no lock): the outermost result wins; bb's rerun is cleared | three-way | `:lzre/bounded-self-force` | No claim (D17: a demand on a `realizing` object) |
| `realized?` of an inner LazySeq another one unwrapped: false on the JVM (its lock is held), true on cljs; likewise of a LazySeq whose seq threw (non-seqable result, or an inner thunk that threw) | JVM vs JS | `:lzr/inner-unwrapped`, `:lzx/non-seqable-result` | No claim (D17: `sure` false, `failed true`) |
| `realized?` of `repeat` throws on the JVM (`Repeat` is not `IPending`), is false on cljs | JVM vs JS | `:lzr/repeat` | Host (tower) |
| `str` of a LazySeq is `Object.toString` on the JVM (a hash), its printed items on cljs | JVM vs JS | `:strof/lazy-seq`, `:lzd/str-forces-all` | Host: the js profiles print; the JVM's value is no claim (so is the whole probe: the model has no unknown value) |
| `=` of a LazySeq with `nil` or a non-sequential value takes the LazySeq's seq first on the JVM (`LazySeq.equiv`, `Util.pcequiv`), not on cljs (`equiv-sequential`) | JVM vs JS | — | Host (tower, the prelude's `eq-walk`); a map or set holding a lazy seq compared with `=` is no claim |
| `apply` with leading arguments before a LazySeq: the JVM's `list*` does not take its seq (`RT.cons`), cljs's `bounded-count` does | JVM vs JS | — | No claim (S4b) unless the cells it needs are realized |
| `reduce` over an `iterate` or `cycle` uses their `IReduce`, which does not memoize the nodes; the model walks them (and memoizes) | all | — | Model under §10.8 A5 (their `f` must be free of side effects: only then do the two agree) |
| Built-in errors throw on all hosts in 28 of 34 probes; class and message differ | all | `:err/*` | Model (throws), class/message no claim; Host (exception taxonomy) |
| `ex-info` with nil data: `ex-data` is `{}` on JVM, nil on cljs; `(throw 1)` throws the value on cljs | JVM vs JS | `:ex/ex-info-nil-data`, `:throw/any`, `:ex/throw-non-throwable` | Host (`throwAny`) |
| Nested lazy `map` depth before a stack overflow differs (JVM compiler vs SCI) | clj vs bb | `:stack/nested-lazy` | No claim (resource limits, D14: a host result that hit one is outside the claim, S4 stage 2) |
| A non-tail recursion 100000 deep overflows every host's stack | all | `:stack/depth-100000` | No claim (D14; the model's runs end at a context depth of 1500, S4 stage 2) |

## Missing functions

| Quirk | Hosts | Probes | Treatment |
|---|---|---|---|
| bb has no `println-str` | bb | — | Host (library table) |
| `bound-fn`, `future`, `format`, `bigdec` are undeclared on cljs | cljs | `:dyn/bound-fn`, `:state/future`, `:str/format`, `:big/bigdec` | Host (library table) |

## Found by the review (corpus/16-review.cljc, 17-review-resource.cljc)

Host claims in `results/review-hosts.md`; treatments as built in S3 (`modules/clj-core/doc/clj-core-design.md`
§1.1 for the fragment, §8 "S3 as built").

| Quirk | Hosts | Probes | Treatment |
|---|---|---|---|
| A `^long`/`^double` tag on a parameter, argument vector or `defn` name coerces (`1` → `1.0`, `1.5` → `1`) or throws (`\a`, `"a"`) on the compiling JVM; SCI and cljs ignore it | clj vs bb, JS | `:rev/hint-*` | Outside the fragment: no claim on every profile |
| `^:const` is inlined: a later redefinition is not seen (clj, bb, nbb); cljs rejects the redefinition | all; cljs | `:rev/const-redef` | Outside the fragment: no claim (the def and every later def of the var) |
| Metadata on literals and `fn` forms is evaluated everywhere; `def` metadata on the JVM hosts and nbb, not on cljs | all; cljs | `:rev/*-meta-throws` | Outside the fragment when a value is not a constant: no claim |
| `(throw nil)` throws a `NullPointerException` on the JVM hosts (not a `ClassCastException`); cljs throws `nil` | JVM vs JS | `:rev/throw-nil-*` | Model (`ErrKind.npe`; calling nil too) |
| Vector `get`/`invoke`/`assoc` wrap an index outside the int range (`intValue()`); `nth` throws there; cljs answers by the full number | JVM vs JS | `:rev/*-2p32`, `:rev/get-vec-neg` | Model where CljM answers: outside the int range the term-level paths defer to CljM's guard (no claim) |
| A rest parameter filled by `apply` from a list is that list (`list?` true) | all | `:rev/apply-rest-*` | Model (`RestFn.applyTo`: the rest of the argument seq as passed) |
| `keys`/`vals` of a non-map seqable throw unless its elements are map entries | all | `:rev/keys-of-*`, `:rev/vals-of-pairs`, `:rev/key-of-vector` | Model for maps and empty input; no claim otherwise |
| A var repeated in one `binding` vector: the last value wins | all | `:rev/binding-duplicate-var` | Model |
| A `def` without `^:dynamic` clears the flag on clj and nbb, not on bb and cljs | clj, nbb vs bb, cljs | `:rev/redef-clears-dynamic` | No claim |
| A caught `StackOverflowError` (`catch Throwable` / `:default`) | all | `:rev/catch-stack-overflow` | Out of scope: a host run that hits a resource limit, even a caught one, is outside the claim |

## Library additions (corpus/23-library.cljc, D26)

Treatments as built in D26 (`modules/clj-core/doc/clj-core-design.md` §11). Every no claim names
its cause (D23, `results/cljcore.md`, "No-claim causes").

| Quirk | Hosts | Probes | Treatment |
|---|---|---|---|
| A transient used after an operation returned its successor ("bashing in place"): a vector's `conj!` returns itself, a map's `assoc!` past 8 entries a new object; the result is the implementation's | all | `:trn/stale-*`, `:order/transient-bash-*` | No claim (`:transient/stale`): copy on write, the stale transient is not specified |
| After `persistent!` a transient throws `IllegalAccessError` (an `Error`, not caught by `(catch Exception …)`) on the JVM hosts, a `js/Error` on cljs and nbb | JVM vs JS | `:trn/after-persistent-*`, `:trn/persistent-twice` | Model (`ErrKind.illegalAccess`; on the js profiles caught by `:default` only) |
| `identical?` of a transient and its successor | all | `:trn/conj-arities` | No claim (`:identity/data`) |
| A multimethod dispatches by `isa?`: through `derive` a dispatch value reaches an ancestor's method | all | `:multi/hierarchy-dispatch`, `:mm/namespaced-default` | Model by `=`; no claim (`:multi/hierarchy`) for a namespaced keyword or symbol (or a vector holding one) without a method of its own |
| A MultiFn is no `fn?` (JVM and cljs), prints as an object | all | `:mm/fn?` | Model (`fn?` false); its printed value no claim (`:multi/fn-class`) |
| A repeated `defmulti` keeps the multimethod and its methods (JVM: a MultiFn root; cljs: `defonce`) and gives nil | all | `:mm/redefine-keeps-methods`, `:mm/defmulti-value` | Model (the JVM's test on the JVM profiles, `defonce`'s on the js profiles) |
| `float?`/`double?` are `number?` on cljs and nbb (`(float? 1)` true), a `Double` test on the JVM | JVM vs JS | `:flt/*`, `:dbl/predicates` | Host (the prelude asks the tower) |
