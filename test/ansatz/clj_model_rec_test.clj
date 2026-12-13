(ns ansatz.clj-model-rec-test
  "PR G3: recursion (self-calls, loop/recur, letfn, mutually recursive a/defmodel functions) as
   fuel-indexed models, calls into DSL functions, and opaque calls of unmodelled functions."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [ansatz.core :as a]
            [ansatz.fixtures :as fixtures]
            [ansatz.clj-check :as cc]
            [ansatz.clj-model :as m]
            [ansatz.clj-model.translate :as tr]
            [ansatz.clj-model.boundary :as b]
            [ansatz.clj-model.proof :as proof]
            [ansatz.clj-model.recursion :as rec]
            [ansatz.surface.data :as data]
            [clojure.set]))

;; loop/recur over a vector
(a/defmodel sum-loop [xs]
  (loop [s (seq xs) acc 0]
    (if s (recur (next s) (+ acc (first s))) acc)))

(a/defmodel walk-acc [xs acc] (if (seq xs) (walk-acc (next xs) acc) acc))
(a/defmodel tot [xs acc] (if (seq xs) (tot (next xs) (+ acc (first xs))) acc))

;; self-recursion over nested maps and vectors (an EDN tree)
(a/defmodel leaf-sum [t]
  (cond (map? t) (reduce + 0 (map leaf-sum (vals t)))
        (vector? t) (reduce + 0 (map leaf-sum t))
        (int? t) t
        :else 0))

;; mutual recursion between two a/defmodel functions
(declare od?)
(a/defmodel ev? [n] (if (zero? n) true (od? (dec n))))
(a/defmodel od? [n] (if (zero? n) false (ev? (dec n))))

(a/defmodel clamp-arity
  ([x] (clamp-arity x 0 10))
  ([x lo hi] (cond (< x lo) lo (> x hi) hi :else x)))

;; multi-arity, calling its own other arity
(a/defmodel cnt
  ([xs] (cnt xs 0))
  ([xs acc] (if (seq xs) (recur (next xs) (inc acc)) acc)))

;; recursion that conforms at its declared types (no arithmetic that can overflow):
;; a loop, mutual recursion, an arity calling the next with an accumulator, a non-tail `and`
(a/defmodel has-zero? [xs] (loop [s (seq xs)] (cond (nil? s) false (= 0 (first s)) true :else (recur (next s)))))
(declare od-len?)
(a/defmodel ev-len? [xs] (if (seq xs) (od-len? (next xs)) true))
(a/defmodel od-len? [xs] (if (seq xs) (ev-len? (next xs)) false))
(a/defmodel lastv ([xs] (lastv xs 0)) ([xs acc] (if (seq xs) (recur (next xs) (first xs)) acc)))
(a/defmodel all-pos? [xs] (if (seq xs) (and (pos? (first xs)) (all-pos? (next xs))) true))

;; a modelled function calling a DSL function and an unmodelled Clojure function
(defn ext-width
  "Not an a/defmodel: calls of it are opaque."
  [m] (count (str m)))

(declare dbl vdsl)                      ;; a/defns, defined once the fixture has an env
(a/defmodel quad [x] (dbl (dbl x)))
(a/defmodel widths [m] (+ 1 (ext-width m)))

;; a modelled function passed to a higher-order function
(a/defmodel sq [x] (* x x))
(a/defmodel sum-sq [xs] (reduce + 0 (map sq xs)))

;; the default fuel cuts this one short (its argument grows), a user :fuel does not
(a/defmodel sq-down [x] (cond (neg? x) (sq-down (* x x)) (zero? x) :done :else (sq-down (dec x))))
(a/defmodel ^{:fuel (+ (* x x) 2)} sq-down-fueled [x]
  (cond (neg? x) (sq-down-fueled (* x x)) (zero? x) :done :else (sq-down-fueled (dec x))))

(defn- define-models! []
  (a/defn dbl [x :- Int] Int (* 2 x))
  (a/defn vdsl [v :- Value] Int 0)
  (a/foreign ^:model sum-sq-of [xs :- (List Int)] Int sum-sq)
  (a/foreign ^:model sqd [x :- Int] Value sq-down)
  (a/foreign ^:model sqd-fueled [x :- Int] Value sq-down-fueled)
  (a/foreign ^:model capped [xs :- (List Int)] Nat
             (fn [xs] (loop ^{:fuel 3} [s (seq xs) n 0] (if s (recur (next s) (inc n)) n))))
  (a/foreign ^:model walk-entry [xs :- (List Int) acc :- Int] Int walk-acc)
  (a/foreign ^:model rec-total [xs :- (List Int) acc :- Int] Int tot)
  (a/foreign ^:model sum-of [xs :- (List Int)] Int sum-loop)
  (a/foreign ^:model leaves [t :- Value] Int leaf-sum)
  (a/foreign ^:model even-nat [n :- Nat] Bool ev?)
  (a/foreign ^:model budget-entry [n :- Int] Bool
             (fn f ([ignored] (f -3 true))
               ([x y] (if (neg? x) (recur (* x x) y) (if (zero? x) y (recur (dec x) y))))))
  (a/foreign ^:model clamp-direct [x :- Int] Int clamp-arity)
  (a/foreign ^:model clamp-via-var [x :- Int] Int (fn [x] (clamp-arity x)))
  (a/foreign ^:model count-of [xs :- (List Int)] Nat cnt)
  (a/foreign ^:model quad-of [x :- Int] Int quad)
  (a/foreign ^:model width-of [m :- Value] Int widths)
  (a/foreign ^:model has-zero-of [xs :- (List Int)] Bool has-zero?)
  (a/foreign ^:model ev-len-of [xs :- (List Int)] Bool ev-len?)
  (a/foreign ^:model last-of [xs :- (List Int)] Int lastv)
  (a/foreign ^:model all-pos-of [xs :- (List Int)] Bool all-pos?))

(defn- setup [f]
  (binding [a/*verbose* false]
    (a/load-init!)
    (data/install-value-type!)
    (b/install-codecs!)
    (define-models!)
    (f)))

(use-fixtures :once fixtures/isolated-session setup)

(defn- proves? [prop tactics]
  (try (binding [a/*verbose* false] (a/prove-theorem (gensym "clj-model-rec-fact") '[] prop tactics)) true
       (catch Throwable _ false)))

(defn- faithful? [f]
  (let [r (cc/check-model! f :runs 40)]
    (and (zero? (get-in r [:faithful :model-bug])) (pos? (get-in r [:faithful :agree])))))

(deftest loop-recur
  (is (= 6 (sum-of [1 2 3])))
  (is (proves? '(= Int (sum-of (List.cons 1 (List.cons 2 (List.cons 3 List.nil)))) 6) '[(rfl)])
      "the kernel evaluates the fuel-indexed model")
  (is (faithful? 'sum-of)))

(deftest tree-walk
  (is (= 10 (leaves (data/edn->value {:a 1 :b [2 {:c 3}] :d 4}))))
  (is (faithful? 'leaves)))

(deftest mutual-recursion
  (testing "two a/defmodel functions form one group"
    (is (true? (even-nat 10)))
    (is (proves? '(= Bool (even-nat 7) false) '[(rfl)]))
    (is (faithful? 'even-nat))))

(deftest acyclic-arity-delegation
  (testing "a call into a cycle retains the original caller's fuel, even for dropped arguments"
    (is (true? (some-> ((:model-fn (b/info 'budget-entry)) (m/edn->cljv 100))
                       m/opt-value :some m/cljv->edn))))
  (doseq [n '[clamp-direct clamp-via-var]]
    (binding [a/*verbose* false] (b/prove-conforms! n []))
    (is (= :proved (b/status n)))
    (is (faithful? n)))
  (let [model (fn [form n]
                (:body (tr/translate form 'ansatz.clj-model-rec-test nil {:arity n})))
        fix? (fn [body] (some #(and (symbol? %) (re-matches #"CljM.fix[0-9]+" (str %)))
                              (tree-seq coll? seq body)))]
    (testing "fixed arities win over variadic; higher-order calls dispatch after expansion"
      (is (not (fix? (model '(fn f ([x] (f x x)) ([x y] y) ([x y & more] (f x))) 1))))
      (is (not (fix? (model '(fn f ([x] (map f x x)) ([x y] x)) 1))))
      (is (not (fix? (model '(fn f ([x] (-> x (f 1))) ([x y] y)) 1)))))
    (testing "a real cross-arity cycle stays recursive, unrelated entries stay direct"
      (let [form '(fn f ([x] (f x 0)) ([x y] (f y)) ([x y z] z))]
        (is (fix? (model form 1)))
        (is (not (fix? (model form 3))))))
    (testing "explicit fuel still bounds delegation and is read only at the chosen entry"
      (is (fix? (model '(fn ^{:fuel 1} f ([x] (f x 0)) ([x y] y)) 1)))
      (is (fix? (model '(fn ^{:fuel x} f ([x] (if (zero? x) x (recur (dec x)))) ([z y] y)) 1))))
    (testing "splitting preserves the original literal contribution to fuel"
      (is (some #{100} (tree-seq coll? seq (model '(fn f ([x] (recur x)) ([x y] 100)) 1)))))
    (testing "two calls to the preceding local function share its translated body"
      (let [g #(symbol (str "g" %))
            size (fn [n]
                   (let [defs (into '[(g0 [x] x)]
                                    (for [i (range 1 (inc n)) :let [call (list (g (dec i)) 'x)]]
                                      (list (g i) '[x] (list 'if 'x call call))))
                         form (list 'fn '[x] (list 'letfn defs (list (g n) 'x)))]
                     (count (tree-seq coll? seq (model form 1)))))]
        (is (< (size 12) (* 4 (size 6))))))))

(deftest multi-arity
  (is (= 3 (count-of [5 6 7])))
  (is (proves? '(= Nat (count-of (List.cons 5 (List.cons 6 List.nil))) 2) '[(rfl)]))
  (is (faithful? 'count-of)))

(deftest dsl-callee
  (is (= 12 (quad-of 3)))
  (is (proves? '(= Int (quad-of 3) 12) '[(rfl)]))
  (is (faithful? 'quad-of))
  (is (empty? (:opaque (b/info 'quad-of)))))

(deftest opaque-callee
  (is (= ["ansatz.clj-model-rec-test/ext-width"] (:opaque (b/info 'width-of))))
  (is (= 2 (width-of (data/edn->value 7))))
  (is (= ["ansatz.clj-model-rec-test/ext-width"] (:opaque (a/trust-report width-of))))
  (is (faithful? 'width-of) "the compiled model calls the real ext-width"))

(deftest modelled-callee-as-a-function-argument
  (is (= 14 (sum-sq-of [1 2 3])))
  (is (proves? '(= Int (sum-sq-of (List.cons 1 (List.cons 2 (List.cons 3 List.nil)))) 14) '[(rfl)]))
  (is (faithful? 'sum-sq-of)))

(deftest fuel
  (testing "out of fuel is no claim: the kernel's sqd is the default where the model has none"
    (is (proves? '(= Value (sqd 2) (Value.vkw "done")) '[(rfl)]) "counting down: within the default fuel")
    (is (proves? '(= Value (sqd -5) Value.vnil) '[(rfl)]) "25 levels from a weight of 7: cut short")
    (is (= (data/edn->value :done) (sqd -5)) "the runtime is the impl")
    (is (proves? '(= Value (sqd-fueled -5) (Value.vkw "done")) '[(rfl)]) "^{:fuel (+ (* x x) 2)}"))
  (testing "a loop's :fuel"
    (is (proves? '(= Nat (capped (List.cons 1 (List.cons 2 List.nil))) 2) '[(rfl)]))
    (is (proves? '(= Nat (capped (List.cons 1 (List.cons 2 (List.cons 3 List.nil)))) 0) '[(rfl)])
        "3 levels: a list of 3 needs 4")
    (is (= 3 (capped [1 2 3])))
    (is (faithful? 'capped) "no claim is never a model bug")))

(deftest conformance-proofs
  (testing "a model calling a DSL function: the default script unfolds the callee's model"
    (binding [a/*verbose* false] (a/conforms quad-of))
    (is (= :proved (b/status 'quad-of)))))

(defn- prove-recursive [f base params prop & branches]
  ;; Unfold only the wrapper so the proof goes through the recursive group even
  ;; when simp could evaluate the entire call on nil at the entry.
  (let [{:keys [model-name codecs ret-codec]} (b/info f)
        unfold (proof/model-unfold (str f))]
    (binding [a/*verbose* false]
      (proof/prepare! model-name codecs ret-codec)
      (proof/with-deep-stack
        #(let [compute (into [(list 'unfold (first unfold))] branches)
               script (rec/recursive-script params prop compute unfold base)]
           (a/prove-theorem (symbol base) params prop script)
           (ansatz.kernel.env/lookup (a/env) (ansatz.kernel.name/from-string (str base ".rec0"))))))))

(deftest recursive-result-locals
  (testing "the list varies while the accumulator stays fixed across recursive calls"
    (is (some? (prove-recursive 'walk-entry "walkAccumulator" '[xs :- (List Int) acc :- Int]
                                '(= (Option CljM.V)
                                    (walk-entry.clj (CljM.enc_List_Int xs) (CljM.V.vlong acc))
                                    (Option.some (CljM.V.vlong acc)))))))
  (let [prove (partial prove-recursive 'rec-total)
        result '(= (Option CljM.V) (rec-total.clj CljM.V.vnil (CljM.encInt acc))
                   (Option.some (CljM.encInt acc)))]
    (testing "the accumulator is fixed in both the argument template and the result"
      (is (some? (prove "totAccumulator" '[acc :- Int] result))))
    (testing "equal conclusions with opposite branch hypotheses use their own theorems"
      (is (some? (prove "totSplit" '[acc :- Int] result '(by_cases h :- (≤ acc 10))))))
    (testing "a local used only in the result survives a new proof state"
      (is (some? (prove "totContext" '[a :- Int]
                        '(= (Option CljM.V)
                            (Option.bind (rec-total.clj CljM.V.vnil CljM.V.vnil)
                                         (fn [x :- CljM.V] (Option.some (CljM.encInt a))))
                            (Option.some (CljM.encInt a)))))))
    (testing "the step can use a hypothesis on a fixed local after an unrelated binder"
      (is (some? (prove "totBound" '[unused :- Int acc :- Int h :- (≤ acc 10)]
                        (list 'And result '(≤ acc 10))))))))

(deftest recursive-conformance
  (testing "recursion that conforms is proved by the default script (ansatz.clj-model.recursion)"
    (doseq [f '[has-zero-of ev-len-of last-of all-pos-of]]
      (binding [a/*verbose* false] (b/prove-conforms! f []))
      (is (= :proved (b/status f)) (str f))
      (is (= :conforming (:status (cc/check-model! f :runs 40))) (str f " agrees with testing"))))
  (testing "the generic adequacy lemma, once per arity"
    (is (some? (ansatz.kernel.env/lookup (a/env) (ansatz.kernel.name/from-string "CljM.fix1.induct"))))
    (is (some? (ansatz.kernel.env/lookup (a/env) (ansatz.kernel.name/from-string "CljM.fix2.induct")))))
  (testing "recursion that does not conform at its declared types stays :tested"
    ;; even-nat: past Long/MAX_VALUE `dec` makes no claim where Clojure's BigInt answers;
    ;; count-of: `inc` overflows on a list of 2^63 elements (too long for check-model! to find)
    (doseq [f '[even-nat count-of]]
      (is (thrown? Throwable (binding [a/*verbose* false] (b/prove-conforms! f []))) (str f))
      (is (= :tested (b/status f)) (str f)))
    (is (= :nonconforming (:status (cc/check-model! 'even-nat :runs 40))))))

(deftest refusals
  (doseq [[form reason] '[[(fn [x] (vdsl x)) :unmodelled-fn]
                          [(fn [x] (clojure.set/union x x)) :unmodelled-fn]
                          [(fn f [a b c d e g h i j] (f a b c d e g h i j)) :recursion]]]
    (is (= reason (:reason (try (tr/translate form 'ansatz.clj-model-rec-test nil) nil
                                (catch clojure.lang.ExceptionInfo ex (ex-data ex)))))
        (pr-str form))))

(deftest literal-fuel-does-not-drive-symbolic-reduction
  (is (= '(+ (+ 7 (CljM.weight x)) 1) (tr/default-fuel '[x x] 7)))
  (is (= '(+ (+ (CljM.weight x) (CljM.weight y)) 1) (tr/default-fuel '[x y] 0)))
  (is (= '(+ 7 1) (tr/default-fuel [] 7))))
