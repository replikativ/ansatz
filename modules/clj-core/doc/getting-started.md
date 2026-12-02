# Getting started

## Setup

CljCore runs on the JVM. Add the artifact to your `deps.edn`:

```clojure
{:deps {org.replikativ/ansatz-clj-core {:mvn/version "RELEASE"}}}
```

and start a REPL with a larger stack, which CljCore's interpreter needs:

```shell
clj -J-Xss16m -J-Xmx1g
```

From a checkout of the Ansatz repository, run `clj -T:build javac` at the root once, then start
the REPL in `modules/clj-core`.

```clojure
(require '[ansatz.clj-core.api :as cc])
```

The first call takes about one to two minutes: it loads CljCore's definition and checks it.
After that, small forms take milliseconds.

## Ask what a form does

`cc/run` takes a quoted form and answers for one implementation, Clojure 1.12 on the JVM unless
you say otherwise:

```clojure
(cc/run '(reduce + (map inc (range 10))))
;; => {:returns 55, :host :jvm112}

(cc/run '(frequencies "hello"))
;; => {:returns {\h 1, \e 1, \l 2, \o 1}, :host :jvm112}

(cc/run '(->> (range 20) (filter even?) (map #(* % %)) (take 3)))
;; => {:returns (0 4 16), :host :jvm112}
```

Lazy results are realized the way the REPL realizes them when it prints them.

Pick another implementation with `:host`. The five are listed in `cc/hosts`:

```clojure
cc/hosts
;; => {:jvm112 "Clojure 1.12 on the JVM"
;;     :jvm113 "Clojure 1.13 (alpha) on the JVM"
;;     :bb     "babashka (Clojure interpreted by SCI, compiled with GraalVM)"
;;     :js     "ClojureScript"
;;     :nbb    "nbb (ClojureScript interpreted by SCI on Node.js)"}

(cc/run '(list? (cons 1 '(2))) :host :js)
;; => {:returns true, :host :js}
```

`cc/on-all-hosts` asks all five at once:

```clojure
(cc/on-all-hosts '(list? (cons 1 '(2))))
;; => {:jvm112 {:returns false}, :jvm113 {:returns false}, :bb {:returns false},
;;     :js {:returns true}, :nbb {:returns true}}
```

On the JVM, `cons` builds a `Cons`, which is not a list; in ClojureScript a `Cons` counts as a
list. `cc/same-everywhere?` tells you whether all five agree:

```clojure
(cc/same-everywhere? '(reduce + (range 10)))   ;; => true
(cc/same-everywhere? '(list? (cons 1 '(2))))   ;; => false
```

If the form needs definitions, pass them as `:setup`:

```clojure
(cc/run '(square 7) :setup ['(defn square [x] (* x x))])
;; => {:returns 49, :host :jvm112}
```

## Reading the answers

### `:returns` and `:throws`

`{:returns v}` means the form returns `v` on that implementation. `{:throws …}` means it throws:

```clojure
(cc/run '(throw (ex-info "boom" {:x 1})))
;; => {:throws {:message "boom", :data {:x 1}}, :host :jvm112}

(cc/run '(nth [1 2] 5))
;; => {:throws {:error :index,
;;              :note "a built-in error; the exception class and message are not modelled"},
;;     :host :jvm112}
```

For errors raised by Clojure itself, CljCore tells you the kind of error (`:index`, `:arith`,
`:type`, `:arity`, …) but not the exception class or message, because those differ between
implementations.

Implementations really do differ here:

```clojure
(cc/on-all-hosts '(realized? (repeat 1)))
;; => {:jvm112 {:throws {:error :type, …}}, :jvm113 {:throws {:error :type, …}},
;;     :bb {:throws {:error :type, …}}, :js {:returns false}, :nbb {:returns false}}
```

### `:no-claim`: CljCore does not say

When CljCore cannot be sure, it does not answer. `:no-claim` names the rule that stopped it, and
`:why` explains it:

```clojure
(cc/run '(hash "a"))
;; => {:no-claim :hash/value, :why "a hash value (hash is unspecified)", …}

(cc/run '(seq #{1 3 2}))
;; => {:no-claim :hash/order,
;;     :why "the result depends on the order of a hash set or map, which the hosts leave unspecified",
;;     :one-possible-answer {:returns (1 3 2)}, …}

(cc/run '(+ 0.1 0.2))
;; => {:no-claim :num/inexact,
;;     :why "a double or BigInt operand: rounding and promotion are unspecified", …}

(cc/run '(meta (with-meta [1] {:a 1})))
;; => {:no-claim :lib/unmodelled, :why "a library function the prelude does not define", …}
```

There are two kinds of no-claim:

- **Left open by the implementations.** The order of a hash set and the value of `hash` are
  not part of the language: they differ between implementations and versions, so CljCore will
  never claim them. For order, `:one-possible-answer` shows what you would get if the elements
  came out in insertion order. It is an example, not a promise.
- **Not covered yet.** Metadata, sorted collections and floating-point arithmetic, for example.
  These may get answers in later versions.

A form that runs too long also ends in a no-claim (`:resource/budget`). CljCore is an
interpreter written for precision, not speed: a loop of a million iterations takes about 20
seconds per implementation.

### `:outside`: not part of CljCore

Some forms are outside the part of Clojure that CljCore describes, mostly host interop:

```clojure
(cc/run '(.toUpperCase "a"))
;; => {:outside :outside/interop,
;;     :why "host interop: a method, field, class or static member, new, .", …}
```

Use the Clojure function instead, and CljCore answers:

```clojure
(cc/run '(clojure.string/upper-case "abc"))
;; => {:returns "ABC", :host :jvm112}
```

### `:compile-error`

The implementation would refuse to compile the form, for example a ClojureScript-only `catch`
on the JVM:

```clojure
(cc/on-all-hosts '(try (throw (ex-info "boom" {:x 1})) (catch :default e (ex-data e))))
;; => {:jvm112 {:compile-error "Unable to resolve classname: :default"}, …,
;;     :js {:returns {:x 1}}, :nbb {:returns {:x 1}}}
```

## A closer look at laziness

How many times does `f` run when you take the first element of `(map f xs)`? It depends on `xs`
and on the implementation:

```clojure
(cc/on-all-hosts
  '(let [calls (atom 0)]
     (first (map (fn [x] (swap! calls inc) x) (range 100)))
     @calls))
;; => 32 everywhere: a range is realized in chunks of 32

(cc/on-all-hosts
  '(let [calls (atom 0)]
     (first (map (fn [x] (swap! calls inc) x) (list 1 2 3 4 5)))
     @calls))
;; => 1 everywhere: a list is not chunked

(cc/on-all-hosts
  '(let [calls (atom 0)]
     (first (map (fn [x] (swap! calls inc) x) [1 2 3 4 5]))
     @calls))
;; => 5 on :jvm112, :jvm113 and :bb; 1 on :js and :nbb
```

A small vector is chunked on the JVM but not in ClojureScript, where vectors of up to 32
elements give an unchunked sequence. Code that relies on side effects inside `map` therefore
behaves differently on the two platforms.

## Next

- [Why CljCore exists](why.md): how CljCore was built and checked.
- The [quirks register](../../../tools/clj-hosts/QUIRKS.md): every difference between the
  implementations found so far, with the programs that show it.
