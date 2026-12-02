(ns clojure-model
  "The Clojure model, end to end — the worked example of doc/clojure-semantics.md.

   Plain Clojure functions become kernel definitions from their source (a/foreign ^:model,
   a/defmodel), are checked against clojure.core, proved to conform to their declared types
   (a/conforms) and ported to the DSL (a/port). Every step asserts what the doc shows;
   ansatz.examples-test loads this file.

   Run: clj -M -i examples/clojure_model.clj"
  (:require [ansatz.core :as a]
            [ansatz.clj-check :as cc]
            [ansatz.clj-model.boundary :as b]
            [ansatz.surface.data :as data]))

(binding [a/*verbose* false]
  (a/load-init!)
  (data/install-value-type!))   ; only needed for the `Value` codec (any EDN value)

;; ── 1. A plain Clojure function becomes a definition ─────────────────────────────────────
;; The source is translated into the model: clamp.clj : CljM.V → CljM.V → CljM.V → Option CljM.V.
;; clamp itself is that model read back at the declared types; its runtime is the fn below.

(a/foreign ^:model clamp [x :- Int, lo :- Int, hi :- Int] Int
  (fn [x lo hi] (cond (< x lo) lo (> x hi) hi :else x)))

(assert (= 10 (clamp 15 0 10)))
(assert (= :tested (b/status 'clamp)))

;; ── 2. Check it against clojure.core ────────────────────────────────────────────────────
;; Faithfulness: the model against the source, on random EDN of any kind and on inputs of the
;; declared types. Conformance: on the declared types the model always answers.

(let [r (cc/check-model! 'clamp :runs 40)]
  (assert (= :conforming (:status r)) r))

;; ── 3. Prove it conforms, then port it to the DSL ───────────────────────────────────────
;; a/conforms proves clamp.conforms (the model answers on every Int triple) and clamp.spec
;; (clamp is that answer). a/port proves clamp = clamp-dsl and makes the DSL function the runtime.

(binding [a/*verbose* false] (a/conforms clamp))
(assert (= :proved (b/status 'clamp)))

(a/defn clamp-dsl [x :- Int, lo :- Int, hi :- Int] Int
  (if (< x lo) lo (if (> x hi) hi x)))

(binding [a/*verbose* false] (a/port clamp clamp-dsl))
(assert (= :ported (b/status 'clamp)))
(assert (= 0 (clamp -5 0 10)))

;; ── 4. What a theorem rests on ──────────────────────────────────────────────────────────

(a/defn use-clamp [x :- Int] Int (+ (clamp x 0 10) 1))
(a/theorem use-clamp-refl [x :- Int] (= Int (use-clamp x) (use-clamp x)) (rfl))
(assert (= {"clamp" :ported} (:modelled (a/trust-report use-clamp-refl))))

;; ── 5. The :tested gap ──────────────────────────────────────────────────────────────────
;; (+ x 1) overflows a long: the model answers none at Long/MAX_VALUE, so it does not conform
;; at Int, and a/conforms fails. succ stays :tested — a proof about it holds of the model,
;; which answers the default 0 where it makes no claim; the runtime throws there instead.

(a/foreign ^:model succ [x :- Int] Int (fn [x] (+ x 1)))
(assert (= 6 (succ 5)))
(assert (try (succ Long/MAX_VALUE) false (catch ArithmeticException _ true)))
(assert (= :nonconforming (:status (cc/check-model! 'succ :runs 40))))
(assert (try (binding [a/*verbose* false] (a/conforms succ)) false (catch Throwable _ true)))
(assert (= :tested (b/status 'succ)))

;; ── 6. Maps, keywords and a/defmodel ────────────────────────────────────────────────────
;; a/defmodel is a drop-in defn that records its source; any EDN crosses as a `Value`, which
;; a caller passes in the DSL's runtime representation (data/edn->value, back with value->edn).

(a/defmodel total [m] (+ (:a m 0) (:b m 0)))
(a/foreign ^:model total-of [m :- Value] Int total)
(assert (= 3 (total-of (data/edn->value {:a 1 :b 2}))))
(assert (= 1 (total-of (data/edn->value {:a 1}))))

;; ── 7. Recursion ────────────────────────────────────────────────────────────────────────
;; loop/recur, self-calls and mutual recursion between a/defmodel functions run on a fuel sized
;; from the arguments; this one also conforms, proved by induction over the fixpoint.

(a/defmodel has-zero? [xs]
  (loop [s (seq xs)] (cond (nil? s) false (= 0 (first s)) true :else (recur (next s)))))
(a/foreign ^:model has-zero-of [xs :- (List Int)] Bool has-zero?)
(assert (true? (has-zero-of [3 0 4])))
(binding [a/*verbose* false] (a/conforms has-zero-of))
(assert (= :proved (b/status 'has-zero-of)))

;; ── 8. A property of the Clojure function ───────────────────────────────────────────────
;; clamp.ported (from a/port) says the Clojure function computes what clamp-dsl does, on every
;; input. So a property proved through it holds of the plain Clojure function: for all integers,
;; not for the inputs a test happened to try.

(binding [a/*verbose* false]
  (a/theorem clamp-in-range [x :- Int, lo :- Int, hi :- Int, h :- (<= lo hi)]
    (And (<= lo (clamp x lo hi)) (<= (clamp x lo hi) hi))
    (rw [clamp.ported]) (unfold clamp-dsl) (grind)))
(assert (= {"clamp" :ported} (:modelled (a/trust-report clamp-in-range))))
(assert (= [] (:other (:axioms (a/trust-report clamp-in-range)))))

;; ── 9. Refusals ─────────────────────────────────────────────────────────────────────────
;; What the model cannot express is refused at definition time, with a reason.

(let [data (try (binding [a/*verbose* false]
                  (eval '(ansatz.core/foreign ^:model bump [x :- Int] Int
                           (fn [x] (let [a (atom x)] (swap! a inc))))))
                nil
                (catch Throwable t (ex-data (or (.getCause t) t))))]
  (assert (= :mutable-state (:reason data)) data))

(println "clojure_model example: all steps hold")
