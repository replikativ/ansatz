# How much do the Clojure implementations agree?

Clojure code is often written once and run in several places: a `.cljc` library on the JVM and
in the browser, a script in babashka, a tool in nbb. How much can you rely on the same code
meaning the same thing everywhere?

To find out, we ran the same Clojure programs on five implementations and compared the
answers. This page reports what we found. The numbers are regenerated from the test results
(`bb conformance` in `tools/clj-hosts`), so they stay current.

## The implementations

<!-- conformance:BEGIN versions -->
- **Clojure 1.12**: clojure 1.12.0, java 25.0.5.1
- **Clojure 1.13 (alpha)**: clojure 1.13.0-alpha11, java 25.0.5.1
- **babashka**: clojure 1.12.0-SCI, java 24, babashka 1.12.200
- **ClojureScript**: clojurescript 1.12.145, node v24.15.0
- **nbb**: nbb 1.6.215
<!-- conformance:END versions -->

## Overall

<!-- conformance:BEGIN headline -->
- **4023 programs** ran on all five implementations, twice each (957 written by hand, 3066 generated from tables of `clojure.core` functions).
- **3374 (84 %)** give the same answer on all five.
- **588** differ between implementations, and **61** between Clojure 1.12 and 1.13.
<!-- conformance:END headline -->

The programs were written to find differences: they concentrate on edge cases (`nil`
arguments, empty collections, numbers at their limits, laziness with side effects), so
everyday code agrees more often than these numbers suggest. A program "gives the same answer"
when it returns equal values or throws the same kind of error; printed forms may differ (a
hash set may print its elements in a different order and still be the same set).

## Which implementations agree with which

The share of programs on which two implementations give the same answer:

<!-- conformance:BEGIN pairwise -->
| | Clojure 1.12 | Clojure 1.13 (alpha) | babashka | ClojureScript | nbb |
|---|---|---|---|---|---|
| **Clojure 1.12** |  | 98 % | 99 % | 87 % | 86 % |
| **Clojure 1.13 (alpha)** | 98 % |  | 97 % | 86 % | 85 % |
| **babashka** | 99 % | 97 % |  | 87 % | 86 % |
| **ClojureScript** | 87 % | 86 % | 87 % |  | 97 % |
| **nbb** | 86 % | 85 % | 86 % | 97 % |  |
<!-- conformance:END pairwise -->

Two clusters stand out. On the JVM, Clojure 1.12, Clojure 1.13 and babashka agree almost
everywhere: babashka interprets Clojure with SCI, but it uses Clojure's own library, so the
same functions behave the same. ClojureScript and nbb form the other cluster. Between the two
clusters, roughly one program in eight behaves differently, mostly because the JavaScript
library and number system differ from the JVM's.

## Where they split

<!-- conformance:BEGIN splits -->
| Where the implementations split | Programs |
|---|---|
| the JVM library vs the JavaScript library (Clojure and babashka on one side, ClojureScript and nbb on the other) | 465 |
| babashka's interpreter vs the Clojure compiler (same library) | 40 |
| nbb's interpreter vs the ClojureScript compiler (same library) | 115 |
| Clojure 1.12 vs Clojure 1.13 only | 39 |
<!-- conformance:END splits -->

Most differences come from the library: the same `clojure.core` function, written once for the
JVM and once for JavaScript, handles some argument differently. A smaller group comes from the
interpreters (babashka, nbb): they accept a few things the compilers reject at compile time,
or the reverse.

## How the answers differ

<!-- conformance:BEGIN differences -->
| How the answers differ | Programs |
|---|---|
| returns a value on some, throws on others | 216 |
| the same number, represented differently (for example `1` vs `1.0`) | 54 |
| refused (at compile time) by some | 37 |
| the same items in a different kind of collection (for example a list vs a seq) | 31 |
| a character on some, a one-letter string on others | 4 |
| throws everywhere, but different kinds of error | 2 |
| runs out of time on some | 1 |
<!-- conformance:END differences -->

"Returns on some, throws on others" is the most common kind, and the one most likely to matter
in practice: a function given an argument it does not expect throws on the JVM but quietly
returns something in ClojureScript, or the other way round.

```clojure
(realized? (repeat 1))   ;; JVM: throws (Repeat is not IPending)   ClojureScript: false
(reduce max [])          ;; JVM: throws (wrong number of arguments)  ClojureScript: nil
(list? (cons 1 '(2)))    ;; JVM: false                               ClojureScript: true
```

## By topic

<!-- conformance:BEGIN topics -->
| Topic | Programs | Same everywhere | Differ by implementation | Differ by version |
|---|---|---|---|---|
| Evaluation: special forms, functions, vars, binding | 105 | 79 % | 20 | 2 |
| Evaluation: arities, recur, closures | 61 | 75 % | 15 | 0 |
| Data and equality | 110 | 58 % | 35 | 11 |
| Map entries and kinds of sequences | 112 | 77 % | 26 | 0 |
| Numbers | 97 | 20 % | 77 | 1 |
| Strings, characters, keywords and symbols | 57 | 54 % | 26 | 0 |
| Sequences and laziness | 41 | 90 % | 4 | 0 |
| Laziness in depth: chunking, realization, errors | 144 | 88 % | 17 | 0 |
| Dispatch, state (atoms, volatiles) and errors | 75 | 71 % | 16 | 6 |
| Transients and multimethods | 41 | 95 % | 2 | 0 |
| clojure.core functions on many argument shapes | 2033 | 87 % | 236 | 35 |
| clojure.core functions on typed arguments | 1033 | 92 % | 79 | 0 |
| Cases found in review | 33 | 48 % | 17 | 0 |
| Resource limits | 1 | 100 % | 0 | 0 |
| Follow-up cases | 80 | 70 % | 18 | 6 |
<!-- conformance:END topics -->

Numbers are the least portable topic, and that is no surprise: JavaScript has one number type,
so a ClojureScript `1` and `1.0` are the same, integers beyond 2⁵³ lose precision, and division
by zero does not throw. Laziness, on the other hand, is remarkably consistent: chunks of 32,
the order in which elements are realized, and what happens when realizing an element throws
mostly agree, with a few documented exceptions (small vectors are chunked on the JVM, not in
ClojureScript).

## See for yourself

Every number above comes from programs you can run. The [quirks register](../../../tools/clj-hosts/QUIRKS.md)
lists each difference with the programs that show it, and CljCore answers for each
implementation from your REPL:

```clojure
(require '[ansatz.clj-core.api :as cc])
(cc/on-all-hosts '(realized? (repeat 1)))
;; => {:jvm112 {:throws {:error :type, …}}, :jvm113 {:throws …}, :bb {:throws …},
;;     :js {:returns false}, :nbb {:returns false}}
```

See [Getting started](getting-started.md).

## Adding an implementation

The test programs and the harness that runs them (`tools/clj-hosts`) are not tied to these
five implementations. Another Clojure (ClojureCLR, jank, Basilisp, ClojureDart, cherry,
squint, …) can be added by teaching the harness to run a program on it and read back the
answer; the report then shows where it agrees with the others. If you maintain an
implementation and would like it included, please open an issue.
