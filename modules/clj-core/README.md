# CljCore: what Clojure code does, on every Clojure

Clojure runs in many places: on the JVM, in the browser and on Node as ClojureScript, as a
script with babashka and nbb. Most code means the same everywhere, but not all of it. Lazy
sequences are realized in different amounts. Some functions throw on one host and return on
another. Numbers behave differently on JavaScript.

CljCore is a precise, executable description of what core Clojure code does. You hand it a
form; it tells you what the form returns or throws on each of five Clojure implementations, or
it tells you that it does not know, and why. It never guesses.

```clojure
(require '[ansatz.clj-core.api :as cc])

(cc/on-all-hosts
  '(let [calls (atom 0)]
     (first (map (fn [x] (swap! calls inc) x) [1 2 3 4 5]))
     @calls))
;; => {:jvm112 {:returns 5}
;;     :jvm113 {:returns 5}
;;     :bb     {:returns 5}
;;     :js     {:returns 1}
;;     :nbb    {:returns 1}}
```

Taking the first element of a mapped vector runs the function on the whole chunk on the JVM,
but only once in ClojureScript. CljCore knows this because it models how each
implementation realizes lazy sequences.

## What it is

- **An interpreter for core Clojure** with one *profile* per implementation, which records
  that implementation's choices: Clojure 1.12 and 1.13 on the JVM, babashka, ClojureScript and
  nbb.
- **Checked against the real thing.** About 4,000 small Clojure programs run on all five
  implementations, and the recorded results are compared with CljCore's answers on every
  change. CljCore currently answers about 85 % of them on the JVM implementations and 75 % on
  the JavaScript ones, and none of its answers is wrong.
- **Honest about what it does not know.** When the implementations leave something
  unspecified (the order of a hash set, the value of `hash`), or when CljCore does not cover it
  yet, the answer is `:no-claim` with the reason.
- **A mathematical definition.** CljCore is written in [Ansatz](../../README.md), a proof
  assistant in Clojure that is compatible with Lean 4. The same definition you run can be used
  to prove facts about Clojure programs. You do not need to know anything about proofs to use
  it.

## Where to go next

- [Why CljCore exists](doc/why.md): Clojure has no standard; how we measured what the
  implementations do and built a description of it.
- [Getting started](doc/getting-started.md): running forms, reading the answers, what "no
  claim" and "outside" mean.
- [Documentation index](doc/README.md).

## Status

CljCore is young. It covers the core language (functions, `let`, `loop`/`recur`, `try`, vars
and `binding`, atoms, the persistent collections, lazy sequences and a large part of
`clojure.core`). It does not yet cover metadata, sorted collections, printing, transducers,
host interop, records and protocols, or the reader; forms that use them are reported as such.

## License

CljCore contains material derived from Clojure and is licensed under the Eclipse Public License
1.0 (see [LICENSE](LICENSE) and [NOTICE](NOTICE)). It depends on Ansatz (Apache-2.0); Ansatz
does not depend on it. Artifact: `org.replikativ/ansatz-clj-core`.
