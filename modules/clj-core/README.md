# CljCore: what Clojure code does, on every Clojure

Clojure runs in many places: on the JVM, in the browser and on Node as ClojureScript, as
scripts with babashka and nbb. Most code means the same everywhere, but not all of it, and
Clojure has no standard that says which. CljCore finds out and writes it down.

We ran the same 4,000 Clojure programs on five implementations. **84 % give the same answer
on all five.** Clojure 1.12, 1.13 and babashka agree on 97–99 % of them, ClojureScript and nbb
on 97 %, but the JVM and JavaScript implementations agree on only about 86 %:

```clojure
(list? (cons 1 '(2)))    ;; JVM: false                          ClojureScript: true
(realized? (repeat 1))   ;; JVM: throws                         ClojureScript: false
(reduce max [])          ;; JVM: throws (wrong number of args)  ClojureScript: nil
```

The full picture is in **[How much do the Clojure implementations agree?](doc/conformance.md)**:
which implementations agree with which, where they split, how the answers differ, topic by topic.

## Ask about your own code

CljCore is also a precise, executable description of what core Clojure code does on each
implementation, checked against all 4,000 programs. Hand it a form; it tells you what the form
returns or throws on each implementation, or that it does not know, and why. It never guesses.

```clojure
(require '[ansatz.clj-core.api :as cc])

(cc/on-all-hosts
  '(let [calls (atom 0)]
     (first (map (fn [x] (swap! calls inc) x) [1 2 3 4 5]))
     @calls))
;; => {:jvm112 {:returns 5}, :jvm113 {:returns 5}, :bb {:returns 5},
;;     :js {:returns 1}, :nbb {:returns 1}}
```

Taking the first element of a mapped vector runs the function on the whole chunk on the JVM,
but only once in ClojureScript. If your `.cljc` code relies on side effects inside `map`, it
behaves differently on the two platforms.

## Prove things about Clojure code

CljCore is written in [Ansatz](../../README.md), a proof assistant in Clojure that is
compatible with Lean 4. Ansatz offers two routes:

- **For new code**, the `a/defn` language: Clojure syntax over precise types, mapped directly
  onto Lean, the easiest code to prove things about.
- **For Clojure as it is**: plain functions are translated from their source into a model of
  `clojure.core`, checked against Clojure, and can then be proved correct for every input. CljCore
  is the reference for what that code means on each implementation.

[Proving things about Clojure code](doc/proving.md) walks through a complete example, says
honestly what is proved today and what is not yet, and how larger tools can build on it.

## Documentation

- [How much do the Clojure implementations agree?](doc/conformance.md)
- [Getting started](doc/getting-started.md): running forms, reading the answers.
- [Proving things about Clojure code](doc/proving.md)
- [Why CljCore exists](doc/why.md): how it was built and checked.
- [Documentation index](doc/README.md)

## Status

CljCore covers the core language (functions, `let`, `loop`/`recur`, `try`, vars and `binding`,
atoms, the persistent collections, lazy sequences and a large part of `clojure.core`). It
answers about 85 % of the test programs on the JVM implementations and 75 % on the JavaScript
ones, and none of its answers is wrong. Not yet covered: metadata, sorted collections, printing,
transducers. Outside its scope: host interop, records and protocols, the reader.

## License

CljCore contains material derived from Clojure and is licensed under the Eclipse Public License
1.0 (see [LICENSE](LICENSE) and [NOTICE](NOTICE)). It depends on Ansatz (Apache-2.0); Ansatz
does not depend on it. Artifact: `org.replikativ/ansatz-clj-core`.
