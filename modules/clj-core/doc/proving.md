# Proving things about Clojure code

Tests check the inputs you thought of. A proof covers every input. This page shows what can be
proved about Clojure code today, what a proof rests on, and where this is heading. You do not
need any background in proofs to follow it.

## Two ways to bring Clojure into Ansatz

[Ansatz](../../../README.md) is a proof assistant written in Clojure and compatible with Lean 4. It
offers two routes, for two situations:

- **New code: the `a/defn` language.** You write functions in Clojure syntax over precise types
  (`Nat`, `Int`, `List`, structures), and each definition maps directly onto Lean. This is the
  easiest code to prove things about, and it compiles back to ordinary Clojure. See the
  [Ansatz tutorial](../../../doc/tutorial.md).
- **Existing code: Clojure as it is.** Your function is plain Clojure, with keywords, maps,
  `nil` and everything else. Ansatz translates its source into a model of `clojure.core`,
  checks that the model behaves like Clojure, and lets you prove facts about it. CljCore is
  this effort's reference for what Clojure code means, on each implementation.

The two meet: a plain Clojure function can be shown to compute exactly what an `a/defn`
function computes, and from then on everything proved about one holds for the other.

## A worked example

Here is an ordinary Clojure function:

```clojure
(fn [x lo hi] (cond (< x lo) lo (> x hi) hi :else x))
```

It clamps `x` into the range from `lo` to `hi`. We want to know that its result always lies in
that range, for every possible input. The whole example is runnable:
[`examples/clojure_model.clj`](../../../examples/clojure_model.clj).

**1. Bring the function in.** `a/foreign ^:model` translates the source into a definition and
gives it the types you state:

```clojure
(a/foreign ^:model clamp [x :- Int, lo :- Int, hi :- Int] Int
  (fn [x lo hi] (cond (< x lo) lo (> x hi) hi :else x)))

(clamp 15 0 10)   ;; => 10, the plain Clojure function still runs as before
```

**2. Check it against Clojure.** The translation is tested against `clojure.core` on many
generated inputs, of the declared types and of any other kind:

```clojure
(require '[ansatz.clj-check :as check])
(check/check-model! 'clamp :runs 40)   ;; => {:status :conforming, …}
```

**3. Prove that it always answers.** `a/conforms` proves that, for every triple of integers, the
model of the function returns an integer (it never throws, never runs forever):

```clojure
(a/conforms clamp)
```

**4. Connect it to a typed version.** Write the same function in the `a/defn` language and
prove the two equal:

```clojure
(a/defn clamp-dsl [x :- Int, lo :- Int, hi :- Int] Int
  (if (< x lo) lo (if (> x hi) hi x)))

(a/port clamp clamp-dsl)   ;; proves clamp.ported: clamp x lo hi = clamp-dsl x lo hi, for all inputs
```

**5. Prove the property.**

```clojure
(a/theorem clamp-in-range [x :- Int, lo :- Int, hi :- Int, h :- (<= lo hi)]
  (And (<= lo (clamp x lo hi)) (<= (clamp x lo hi) hi))
  (rw [clamp.ported]) (unfold clamp-dsl) (grind))
```

The statement reads: for all integers `x`, `lo` and `hi` with `lo ≤ hi`, `lo ≤ (clamp x lo hi)`
and `(clamp x lo hi) ≤ hi`. The last line is the proof: replace `clamp` by its typed version,
unfold it, and let the `grind` tactic finish the case analysis. Ansatz's kernel checks every
step; if the function had a bug (say, `(> x lo)` in the first test), the proof would fail.

## What a proof rests on

Every theorem can tell you what it depends on:

```clojure
(a/trust-report clamp-in-range)
;; => {:axioms {:standard ["Classical.choice" "Quot.sound" "propext"], :other []},
;;     :modelled {"clamp" :ported}, :tested [], …}
```

- **Axioms:** only Lean's three standard ones, which all of Lean's mathematics uses.
- **Modelled:** the proof is about `clamp` as translated from its Clojure source, and the
  translation is connected to the typed version by a proof (`:ported`), not only by tests.
- **What remains a matter of trust** is the model of `clojure.core` itself: that `<`, `>` and
  `cond` in the model mean what they mean in Clojure. That is exactly what CljCore and its
  conformance tests are for (see [How much do the implementations agree?](conformance.md)).

A function the model cannot fully describe stays `:tested` instead of `:proved`, and the report
says so. For example `(fn [x] (+ x 1))` at type `Int` is not provable: at the largest long,
Clojure throws an overflow error, so "it always returns an integer" is false. Code with mutable
state (atoms inside the function) is refused, with a reason.

## Where this is heading

Be clear about the current state:

- **Today**, proofs about plain Clojure functions go through Ansatz's model of `clojure.core`,
  which follows Clojure 1.12 on the JVM. CljCore, the reference for all five implementations,
  is itself a definition in Ansatz and is checked against the implementations by about 4,000
  programs, but so far only a few small facts about it are proved.
- **Next**, the two connect: a proof about a Clojure function will say on which
  implementations it holds, because CljCore knows where they differ. CljCore also gets
  readable evaluation rules (one rule per special form, the way an interpreter is written) and
  proofs about itself: that evaluation is deterministic, and that every "no claim" has one of
  the listed reasons.

Because a Clojure function's meaning is a definition in Ansatz, larger tools can build on it:

- an optimizer that rewrites a function and proves the rewrite keeps its meaning (this is
  already done for data pipelines written in the `a/defn` language);
- a check that a refactoring changes nothing, on every implementation;
- a test oracle for Clojure compilers, interpreters and tools, from the conformance programs
  and CljCore's answers;
- reasoning about whole programs: data pipelines, state machines, protocols between services.

## Next

- [Getting started](getting-started.md): ask CljCore what a form does on each implementation.
- [Clojure semantics in Ansatz](../../../doc/clojure-semantics.md): the two routes in detail,
  with the exact contracts.
