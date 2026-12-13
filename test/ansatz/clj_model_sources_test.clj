(ns ansatz.clj-model-sources-test
  "PR G2b: destructuring, `a/defmodel` and source lookup, and the List/Option/Prod/Float/
   structure/Subtype boundary codecs of the Clojure model."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [ansatz.core :as a]
            [ansatz.fixtures :as fixtures]
            [ansatz.clj-check :as cc]
            [ansatz.clj-model :as m]
            [ansatz.clj-model.translate :as tr]
            [clojure.walk]
            [ansatz.clj-model.boundary :as b]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.name :as name]
            [ansatz.surface.data :as data]))

;; A plain defn in a source file: the model finds its source with clojure.repl/source-fn.
(defn pair-sum [[a b]] (+ a b))

(a/defmodel clamp-total
  "Sum of :a and :b, at most 100."
  [{:keys [a b] :or {b 0}}]
  (min 100 (+ a b)))

(defn- define-models! []
  (a/structure Pt [] (x Int) (y Int))
  (a/foreign ^:model total [m :- Value] Int clamp-total)
  (a/foreign ^:model psum [p :- (Prod Int Int)] Int pair-sum)
  (a/foreign ^:model swap [p :- (Prod Int Int)] (Prod Int Int) (fn [[a b]] [b a]))
  (a/foreign ^:model incs [xs :- (List Int)] (List Int) (fn [xs] (mapv inc xs)))
  (a/foreign ^:model id-list [xs :- (List Int)] (List Int) (fn [xs] xs))
  (a/foreign ^:model len-of [xs :- (List Int)] Nat (fn [xs] (count xs)))
  (a/foreign ^:model first-of [xs :- (List Int)] (Option Int) (fn [xs] (first xs)))
  (a/foreign ^:model pos-or-none [x :- Int] (Option Int) (fn [x] (when (pos? x) x)))
  (a/foreign ^:model id-float [x :- Float] Float (fn [x] x))
  (a/foreign ^:model pt-flip [p :- Pt] Pt (fn [{:keys [x y]}] {:x y :y x}))
  (a/foreign ^:model small-inc [n :- (Subtype Int (fn [i :- Int] (< i 100)))] Int (fn [n] (inc n))))

(defn- setup [f]
  (binding [a/*verbose* false]
    (a/load-init!)
    (data/install-value-type!)
    (b/install-codecs!)
    (define-models!)
    (f)))

(use-fixtures :once fixtures/isolated-session setup)

(defn- proves? [prop tactics]
  (try (binding [a/*verbose* false] (a/prove-theorem (gensym "clj-model-fact") '[] prop tactics)) true
       (catch Throwable _ false)))

(deftest destructuring
  (testing "Clojure's destructure, over modelled functions"
    (doseq [form '[(fn [c] (let [[a b & r :as all] c] [a b r all]))
                   (fn [m] (let [{:keys [a b] :or {b 5} :as all} m] [a b all]))
                   (fn [m] (let [{x :a [y z] :b, :strs [s]} m] [x y z s]))
                   (fn [[k v]] [v k])]]
      (is (map? (tr/translate form 'ansatz.clj-model-sources-test 'f)) (pr-str form))))
  (testing "keyword arguments (a seq destructured as a map) are no claim, not a refusal"
    (let [{:keys [counts]} (cc/run-model-row {:id :showcase/kwargs :form '(let [{:keys [a]} m] a)
                                              :params '[[m :seqable]]})]
      (is (zero? (:model-bug counts)))
      (is (pos? (:agree counts)))))
  (testing "what Clojure itself rejects is refused"
    (is (= :destructuring (:reason (try (tr/translate '(fn [x] (let [[a & b c] x] a)) 'ansatz.clj-model-sources-test 'f)
                                        (catch clojure.lang.ExceptionInfo ex (ex-data ex))))))))

;; ── CljM's destructuring against clojure.core/destructure ─────────────────────────────

(def ^:private destructure-gensym #"^(vec|seq|first|map|default)__\d+$")

(defn- normalize-gensyms
  "Rename destructure's gensyms in order of first appearance, so two expansions compare."
  [form]
  (let [order (distinct (filter #(and (symbol? %) (re-matches destructure-gensym (name %)))
                                (tree-seq coll? seq form)))
        ren (zipmap order (map #(symbol (str "g" %)) (range)))]
    (clojure.walk/postwalk #(get ren % %) form)))

(defn- seq-to-map->no-claim
  "clojure.core/destructure's output with its keyword-argument conversion as CljM writes it."
  [bv]
  (vec (mapcat (fn [[s init]]
                 [s (if (and (seq? init) (= 'if (first init)) (= s (last init))
                             (some #{'clojure.lang.PersistentArrayMap/createAsIfByAssoc} (tree-seq coll? seq init)))
                      (list 'if (list 'clojure.core/seq? s) '(throw nil) s)
                      init)])
               (partition 2 bv))))

(def ^:private binding-cases
  "[binding vector, values for v]: every vector binds `v` to each value."
  (let [vs '[[1 2 3 4] [1] [] nil (1 2 3) [[5 6] {:b 7}]]
        ms '[{:a 1 :b 2 "s" 3 p 4 q 5 :inner {:x 9} :n/a 7 :n/b 8} {:b nil} {} nil (:a 1 :b 2) (:a 1) ({:a 3})]]
    [['[[a b] v] vs]
     ['[[a & r] v] vs]
     ['[[a b & r :as all] v] vs]
     ['[[[a b] c] v] '[[[1 2] 3] [[1] nil] [] nil]]
     ['[[a {:keys [b]}] v] '[[1 {:b 2}] [1] nil]]
     ['[[a & {:keys [b]}] v] '[[1 :b 2] [1] nil (1 :b 3)]]
     ['[{:keys [a b]} v] ms]
     ['[{:keys [a b] :or {b 5} :as all} v] ms]
     ['[{x :a [y z] :b, :strs [s]} v] '[{:a 1 :b [2 3] "s" 4} {} nil (:a 1)]]
     ['[{:syms [p q] :or {q :none}} v] ms]
     ['[{:keys [n/a] :n/keys [b]} v] ms]
     ['[{{:keys [x]} :inner} v] ms]
     ['[{:keys [a b] :or {a 1 b a}} v] ms]
     ['[a 1 [b c] [a 2] {:keys [d]} {:d [b c]}] '[nil]]]))

(defn- locals-of [expanded]
  (vec (distinct (remove #(re-matches destructure-gensym (name %)) (take-nth 2 expanded)))))

(defn- run-let [head bv out val]
  (try {:value (eval (list 'let ['v (list 'quote val)] (list head bv out)))}
       (catch Throwable t
         (if (some #(= "kwargs-marker" (ex-message %)) (take-while some? (iterate ex-cause t)))
           :kwargs
           :threw))))

(deftest destructuring-agrees-with-clojure-core
  (doseq [[bv vals] binding-cases]
    (let [ours (tr/destructure-bindings bv bv)
          core (destructure bv)]
      (testing (pr-str bv)
        (is (= (normalize-gensyms (seq-to-map->no-claim core)) (normalize-gensyms ours))
            "clojure.core/destructure's expansion, its seq-to-map conversion as no claim")
        (let [out (locals-of core)]
          (doseq [val vals]
            (let [clj (run-let 'let bv out val)
                  cljm (run-let 'let* ours out val)
                  ;; does a seq reach a map pattern (keyword arguments)? core's own expansion,
                  ;; its conversion replaced by a marker
                  kwargs? (= :kwargs (run-let 'let* (clojure.walk/postwalk-replace
                                                     {'(throw nil) '(throw (ex-info "kwargs-marker" {}))}
                                                     (seq-to-map->no-claim core))
                                              out val))]
              (if kwargs?
                (is (= :threw cljm) (str "a seq as keyword arguments is no claim: " (pr-str val)))
                (is (= clj cljm) (pr-str val)))))))))
  (testing "what clojure.core/destructure rejects, or let* would, is refused"
    (doseq [bv '[[[a & b c] x] [a/b x] [{:keys [a]} x c/d 1] [#{a} x]]]
      (is (= :destructuring (:reason (try (tr/destructure-bindings bv bv) nil
                                          (catch clojure.lang.ExceptionInfo ex (ex-data ex)))))
          (pr-str bv)))))

(deftest sources
  (testing "a/defmodel records the source; the foreign function translates it"
    (is (= :defmodel (get-in (b/info 'total) [:source-info :from])))
    (is (= 30 (total (data/edn->value {:a 10 :b 20}))))
    (is (= 100 (total (data/edn->value {:a 99 :b 20}))))
    (is (= 7 (total (data/edn->value {:a 7}))) ":or default")
    (is (proves? '(= Int (total (Value.vmap (Value.ventry (Value.vkw "a") (Value.vint 4) Value.vnil))) 4) '[(rfl)]))
    (is (zero? (get-in (cc/check-model! 'total :runs 40) [:faithful :model-bug]))))
  (testing "a plain defn from a source file: clojure.repl/source-fn, with the file's hash"
    (let [{:keys [from file sha256]} (:source-info (b/info 'psum))]
      (is (= :source-fn from))
      (is (re-find #"clj_model_sources_test" (str file)))
      (is (= 64 (count sha256))))
    (is (= 5 (psum [2 3]))))
  (testing "a REPL defn has no source: refused"
    (let [data (try (binding [*ns* (the-ns 'ansatz.clj-model-sources-test) a/*verbose* false]
                      (eval '(defn repl-fn [x] x))
                      (eval '(ansatz.core/foreign ^:model repl-model [x :- Int] Int repl-fn)))
                    nil
                    (catch Throwable t (some #(when (:kind (ex-data %)) (ex-data %))
                                             (take-while some? (iterate #(.getCause ^Throwable %) t)))))]
      (is (= :no-source (:reason data))))))

(deftest codecs-agree-per-type
  (testing "List"
    (is (= [2 3] (vec (incs [1 2]))))
    (is (= [] (vec (id-list []))))
    (is (proves? '(= (List Int) (incs (List.cons 1 (List.cons 2 List.nil))) (List.cons 2 (List.cons 3 List.nil))) '[(rfl)]))
    (is (thrown? ArithmeticException (incs [Long/MAX_VALUE])) "the impl throws on overflow (no claim in the model)")
    (is (= [1 2] (vec (id-list (list 1 2))))))
  (testing "Option: none is nil"
    (is (= 5 (pos-or-none 5)))
    (is (nil? (pos-or-none -5)))
    (is (proves? '(= (Option Int) (pos-or-none -5) Option.none) '[(rfl)]))
    (is (= :clj-model/no-codec (:kind (try (b/codec '(Option (List Int))) nil (catch Exception ex (ex-data ex)))))
        "nil would be ambiguous")
    (is (map? (b/codec '(Option Bool))) "false is not nil"))
  (testing "Prod, Float, a structure, a Subtype parameter"
    (is (= [2 1] (vec (swap [1 2]))))
    (is (= 1.5 (id-float 1.5)))
    (is (= {:x 2 :y 1} (into {} (pt-flip ((resolve 'ansatz.clj-model-sources-test/->Pt) 1 2)))))
    (is (proves? '(= Pt (pt-flip (Pt.mk 1 2)) (Pt.mk 2 1)) '[(rfl)]))
    (is (= 6 (small-inc 5)))
    (is (= :clj-model/no-codec (:kind (try (b/define-modelled 'bad-sub '[x :- Int] '(Subtype Int (fn [i :- Int] (< i 1)))
                                             '(fn [x] x) identity 'ansatz.clj-model-sources-test)
                                           nil (catch Exception ex (ex-data ex)))))
        "a Subtype has no default value: parameters only")))

(deftest default-script-splits-compound-parameters
  (is (= '[(cases p) (induction xs) (cases o)]
         (take 3 (ansatz.clj-model.proof/default-script 'g '[[p (Prod Int Int)] [xs (List Int)] [o (Option Int)] [n Int]])))))

(deftest prod-conformance-is-proved
  (is (= :tested (b/status 'swap)))
  (binding [a/*verbose* false]
    (a/conforms swap))
  (is (= :proved (b/status 'swap)))
  (is (some? (env/lookup (a/env) (name/from-string "swap.spec"))))
  (is (= [4 3] (vec (swap [3 4]))) "the :proved runtime decodes the impl's vector"))

(deftest list-conformance-is-proved
  (testing "count over a List codec: the default script (induction on a List parameter)"
    (binding [a/*verbose* false]
      (a/conforms len-of))
    (is (= :proved (b/status 'len-of)))
    (is (= 3 (len-of [4 5 6]))))
  (testing "first into an Option codec: the default script"
    (binding [a/*verbose* false]
      (a/conforms first-of))
    (is (= :proved (b/status 'first-of)))
    (is (= [4 nil] [(first-of [4 5]) (first-of [])]))))

(a/defmodel shadowed [x] ((fn shadowed [y] y) x))

(deftest local-names-do-not-create-recursive-edges
  (let [recursive? (comp tr/recursive? tr/parse-fn)]
    (doseq [form '[(fn f [x] ((fn f [y] y) x))
                   (fn f [f] f)
                   (fn f [x] (let [f x] f))
                   (fn f [x] (quote f))]]
      (is (not (recursive? form)) (pr-str form)))
    (is (recursive? '(fn f [x] (let [f (f x)] f))))
    (is (recursive? '(fn f [x] ((fn g [y] (f y)) x))))
    (is (recursive? '(fn f [x] (recur x)))))
  (let [model ((requiring-resolve 'ansatz.clj-model.callees/ensure-var-model!) #'shadowed)]
    (is (some? (env/lookup (a/env) (name/from-string (str (:base model) ".a1")))))
    (is (nil? (env/lookup (a/env) (name/from-string (str (:base model) ".F")))))))
