(ns ansatz.codegen-nested-match-test
  "Nested matches compile in time linear in their depth. Codegen used to compile every
   argument of an application before choosing a lowering; a match auxiliary is unfolded and a
   recursor's minors are compiled from their kernel terms, so that work was discarded and each
   nesting level compiled its inner matches again (5 levels: 18 s, now 0.2 s)."
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [ansatz.core :as a]
            [ansatz.codegen :as cg]
            [ansatz.fixtures :as fixtures]
            [ansatz.inductive :as ind]
            [ansatz.surface.ingest :as ingest]))

(use-fixtures :once fixtures/isolated-session
  (fn [f]
    (binding [a/*verbose* false *ns* (the-ns 'ansatz.codegen-nested-match-test)]
      (a/load-init!)
      (a/inductive NmShape [] (a) (b [x Nat]) (c [x Nat] [y Nat]) (d [t NmShape]))
      ;; nested (List/Option) and mutual: the shape of an evaluator's term type
      (ind/define-mutual-inductive (a/env) []
        [["NmTm" [['lit '[n Nat]]
                  ['fnv '[self Bool ars (List NmAr)]]
                  ['app '[f NmTm as (List NmTm)]]
                  ['opt '[o (Option NmTm)]]
                  ['quiet '[b NmTm]]]]
         ["NmAr" [['mk '[n Nat body NmTm]]]]])
      (f))))

(defn- nested-body
  "match v_{depth-1} … match v0, each level falling through `d` to the next."
  [depth]
  (reduce (fn [inner i]
            (list 'match (symbol (str "v" i))
                  'a 0 '(b x) 'x '(c x y) '(+ x y) '(d t) inner))
          1 (range depth)))

(defn- define! [depth]
  (let [nm (gensym (str "nm-nest-" depth "-"))
        params (vec (mapcat (fn [i] [(symbol (str "v" i)) :- 'NmShape]) (range depth)))]
    (binding [*ns* (the-ns 'ansatz.codegen-nested-match-test)]
      (eval (list 'ansatz.core/defn nm params 'Nat (nested-body depth))))
    @(ns-resolve 'ansatz.codegen-nested-match-test nm)))

(defn- codegen-calls [depth]
  (let [n (atom 0) f cg/ansatz->clj]
    (with-redefs [cg/ansatz->clj (fn [& xs] (swap! n inc) (apply f xs))]
      (define! depth))
    @n))

(deftest nested-match-codegen-is-linear-in-depth
  (let [c3 (codegen-calls 3) c6 (codegen-calls 6)]
    ;; linear growth doubles the work from depth 3 to 6; eager argument compilation
    ;; multiplied it by roughly 4 per level (≈ 64×)
    (is (< c6 (* 4 c3)) (str "codegen calls: depth 3 = " c3 ", depth 6 = " c6))))

(deftest nested-match-results
  (let [f2 (define! 2) f3 (define! 3)]
    ;; tagged representation [cidx field…]: a = [0], b x = [1 x], c x y = [2 x y], d t = [3 t]
    (is (= 7 (f2 [1 7] [3 [0]])))
    (is (= 5 (f2 [1 7] [2 2 3])))
    (is (= 0 (f2 [0] [3 [0]])))
    (is (= 1 (f2 [3 [0]] [3 [0]])))
    (is (= 9 (f3 [2 4 5] [3 [0]] [3 [0]])))))

;; Patterns over a nested and mutual inductive. Each NmTm.casesOn unfolds to the recursor of
;; the whole group (NmTm, NmAr, List NmTm, List NmAr, Option NmTm). Lowering an induction
;; hypothesis used to force all of the recursor's arguments, so the enclosing minors (with
;; every inner match) were lowered again per hypothesis: one level took 0.4 s, four levels
;; did not finish in 600 s on a 23-constructor type.

(def ^:private nested-patterns
  [;; one level under NmTm.app
   '(NmTm.app f (List.cons x List.nil))
   ;; four: NmTm.app > NmTm.fnv > List.cons > NmAr.mk (a beta redex)
   '(NmTm.app (NmTm.fnv false (List.cons (NmAr.mk n b) List.nil)) (List.cons x List.nil))])

(def ^:private fallback
  ;; not small (LCNF isSmall), so a wildcard reached from many branches is shared
  '(NmTm.quiet (NmTm.app t (List.cons NmTm (NmTm.lit 4242) (List.nil NmTm)))))

(defn- lower-nested
  "Define `match t pattern => b | _ => fallback`; the defined fn, the number of codegen
   calls and the outermost lowered form."
  [pattern]
  (let [nm (gensym "nm-tm-") n (atom 0) depth (atom 0) form (atom nil) f cg/ansatz->clj]
    (with-redefs [cg/ansatz->clj (fn [& xs]
                                   (swap! n inc)
                                   (swap! depth inc)
                                   (try (let [r (apply f xs)]
                                          (when (= 1 @depth) (reset! form r))
                                          r)
                                        (finally (swap! depth dec))))]
      (binding [*ns* (the-ns 'ansatz.codegen-nested-match-test)]
        (eval (list 'ansatz.core/defn nm '[t :- NmTm] 'NmTm
                    (list 'match 't pattern (if (= pattern (first nested-patterns)) 'x 'b)
                          '_ fallback)))))
    {:f @(ns-resolve 'ansatz.codegen-nested-match-test nm) :calls @n :form @form}))

(deftest nested-inductive-patterns-lower-linearly
  (let [run (fn [pattern]
              (let [r (future (lower-nested pattern))]
                (or (deref r 60000 nil)
                    (do (future-cancel r) {:timeout true}))))
        [shallow deep] (mapv run nested-patterns)]
    (is (not (:timeout deep)) "four pattern levels lower within 60 s")
    (when-not (:timeout deep)
      ;; linear: 92 vs 218 calls; when lowering an IH forced the minors this was 1767 vs 254055
      (is (< (:calls deep) (* 5 (:calls shallow)))
          (str "codegen calls: one level = " (:calls shallow) ", four levels = " (:calls deep)))
      ;; Lean inlineMatchers: the wildcard is let-bound once, not copied into each failing branch
      (is (= 1 (count (filter #{4242} (tree-seq coll? seq (:form deep)))))
          "the shared wildcard alternative is lowered once")
      (let [f (:f deep) g (:f shallow)
            ;; tagged [cidx field…]; NmAr has one constructor: [n body]; List is a seq
            beta [2 [1 false (list [1 [0 9]])] (list [0 5])]
            self [2 [1 true (list [1 [0 9]])] (list [0 5])]
            two [2 [1 false nil] (list [0 5] [0 6])]]
        (is (= [0 9] (f beta)))
        (is (= [4 [2 self (list [0 4242])]] (f self)))
        (is (= [4 [2 two (list [0 4242])]] (f two)))
        (is (= [4 [2 [0 3] (list [0 4242])]] (f [0 3])))
        (is (= [0 5] (g beta)))
        (is (= [4 [2 two (list [0 4242])]] (g two)))))))

(deftest shared-alternative-is-not-evaluated-eagerly
  ;; A shared alternative is let-bound; binding must not run its body. Its lowering throws, so
  ;; evaluating it in a branch that is not taken would throw.
  (binding [*ns* (the-ns 'ansatz.codegen-nested-match-test)]
    (eval '(ansatz.core/defn nm-boom [n :- Nat] NmTm (NmTm.lit n))))
  (swap! ingest/codegen-registry assoc "nm-boom"
         (fn [_ _ _] '(throw (ex-info "nm-boom evaluated" {}))))
  (let [nm (gensym "nm-lazy-") depth (atom 0) form (atom nil) f cg/ansatz->clj]
    (with-redefs [cg/ansatz->clj (fn [& xs]
                                   (swap! depth inc)
                                   (try (let [r (apply f xs)]
                                          (when (= 1 @depth) (reset! form r))
                                          r)
                                        (finally (swap! depth dec))))]
      (binding [*ns* (the-ns 'ansatz.codegen-nested-match-test)]
        (eval (list 'ansatz.core/defn nm '[t :- NmTm] 'NmTm
                    (list 'match 't (second nested-patterns) 'b
                          '_ '(NmTm.quiet (NmTm.quiet (nm-boom 1))))))))
    (let [g @(ns-resolve 'ansatz.codegen-nested-match-test nm)
          throws (filter #{"nm-boom evaluated"} (tree-seq coll? seq @form))]
      (is (= 1 (count throws)) "the wildcard alternative is shared (lowered once)")
      (is (= [0 9] (g [2 [1 false (list [1 [0 9]])] (list [0 5])])) "the β branch does not run the wildcard")
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"nm-boom evaluated" (g [0 3]))
          "the wildcard runs when taken"))))
