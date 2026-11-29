(ns ansatz.clj-model-test
  "PR G1: the kernel model of plain Clojure (ansatz.clj-model), its translator, the boundary
   codecs and `a/foreign ^:model` — a foreign function becomes a definition from its source."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [ansatz.core :as a]
            [ansatz.fixtures :as fixtures]
            [ansatz.clj-check :as cc]
            [ansatz.clj-model :as m]
            [ansatz.clj-model.translate :as tr]
            [ansatz.clj-model.boundary :as b]
            [ansatz.clj-core :as core]
            [ansatz.clj-core.embed :as emb]
            [ansatz.codegen :as cg]
            [ansatz.surface.data :as data]
            [ansatz.surface.ingest :as ingest]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.expr :as e]
            [ansatz.kernel.name :as name]))

(defn- define-models!
  "The modelled functions the tests use, defined once Init and the codecs are in place. The
   identities (one per boundary type) check that the kernel's dec_R, by evaluation, and the
   runtime, the compiled dec_R on the result, agree."
  []
  (a/foreign ^:model clamp [x :- Int, lo :- Int, hi :- Int] Int
             (fn [x lo hi] (cond (< x lo) lo (> x hi) hi :else x)))
  (a/foreign ^:model add-total [m :- Value] Value
             (fn [m] (assoc m :total (+ (:a m) (:b m)))))
  (a/foreign ^:model id-nat [x :- Int] Nat (fn [x] x))
  (a/foreign ^:model id-int [x :- Int] Int (fn [x] x))
  (a/foreign ^:model id-bool [x :- Bool] Bool (fn [x] x))
  (a/foreign ^:model id-str [x :- String] String (fn [x] x))
  (a/foreign ^:model id-val [x :- Value] Value (fn [x] x))
  (a/foreign ^:model not-a-string [x :- Int] String (fn [x] (if (pos? x) "pos" x)))
  (a/foreign ^:model succ-int [x :- Int] Int (fn [x] (+ x 1)))
  (a/defn use-succ [x :- Int] Int (succ-int x))
  (a/defn use-succ-map [xs :- (List Int)] (List Int) (List.map succ-int xs)))

(defn- setup [f]
  (binding [a/*verbose* false]
    (a/load-init!)
    (data/install-value-type!)
    (b/install-codecs!)
    (define-models!)
    (f)))

(use-fixtures :once fixtures/isolated-session setup)

(defn- run-op [k & xs]
  (if-let [{v :some} (m/opt-value (apply (m/model-fn k) (map m/edn->cljv xs)))]
    (m/cljv->edn v)
    :none))

(defn- const [s] (e/const' (name/from-string s) []))

(defn- proves? [prop tactics]
  (try (binding [a/*verbose* false]
         (a/prove-theorem (gensym "clj-model-fact") '[] prop tactics))
       true
       (catch Throwable _ false)))

;; ── The model ───────────────────────────────────────────────────────────────────────────

(deftest constructors-are-fixed
  (is (= 15 (count m/ctors)))
  (is (= '[vnil vbool vlong vdouble vchar vstr vkw vsym vcons ventry vlist vlseq vvec vmap vset]
         (mapv first m/ctors))
      "append-only: the runtime representation and every exhaustive match depend on this order")
  (is (= 15 (alength (.ctors ^ansatz.kernel.ConstantInfo (env/lookup (a/env) (name/from-string "CljM.V")))))))

(deftest ops-at-runtime
  (doseq [[k args expected]
          [["CljM.add" [1 2] 3] ["CljM.add" [Long/MAX_VALUE 1] :none] ["CljM.add" [9223372036854775808N 1] 9223372036854775809N]
           ["CljM.sub" [-1 Long/MIN_VALUE] :none] ["CljM.sub" [5 3] 2] ["CljM.mul" [3 4] 12]
           ["CljM.neg" [Long/MIN_VALUE] :none] ["CljM.inc" [1.5] 2.5] ["CljM.num" [nil] nil] ["CljM.num" ["a"] :none]
           ["CljM.lt" [1 2] true] ["CljM.lt" [1 2.0] :none] ["CljM.ge" [2 2] true] ["CljM.zeroQ" [-0.0] true]
           ["CljM.eq" [[1 2] '(1 2)] true] ["CljM.eq" [{:a 1 :b [1]} {:b '(1) :a 1}] true] ["CljM.eq" [1 1.0] false]
           ["CljM.eq" [Double/NaN Double/NaN] :none] ["CljM.eq" [nil ()] false] ["CljM.eq" [#{1 2} #{2 1}] true]
           ["CljM.get" [{:a 1} :a] 1] ["CljM.get3" [{:a nil} :a 5] nil] ["CljM.get3" [{} :a 5] 5]
           ["CljM.get" [[1 2 3] 1] 2] ["CljM.get" [[1 2 3] 4294967297] :none] ["CljM.get" [5 :a] nil]
           ["CljM.assoc" [{:a 1 :b 2} :a 3] {:a 3 :b 2}] ["CljM.assoc" [[1 2] 2 9] [1 2 9]] ["CljM.assoc" [[1 2] 3 9] :none]
           ["CljM.dissoc" [{:a 1 :b 2} :a] {:b 2}] ["CljM.count" [nil] 0] ["CljM.count" ["ab"] 2] ["CljM.count" ["😀"] :none]
           ["CljM.not" [0] false] ["CljM.not" [nil] true] ["CljM.intQ" [9223372036854775808N] false]]]
    (is (m/strict= expected (apply run-op k args)) (str k " " (pr-str args)))))

(deftest option-results-decode-in-the-runtime-representation
  ;; No G1 dec_R yields `some x` with x running as nil (their payloads are numbers, booleans,
  ;; strings and Value vectors); the model's own `Option (Option V)` lookup does: an absent key
  ;; is `some none`, which runs as a SomeBox around nil.
  (let [find (m/model-fn "CljM.find")
        chain (m/edn->cljv {:a 1})
        entries (nth chain 1)
        absent (find (m/edn->cljv :b) entries)
        present (find (m/edn->cljv :a) entries)]
    (is (instance? ansatz.codegen.lean_runtime.SomeBox absent))
    (is (= {:some nil} (m/opt-value absent)) "some none")
    (is (= {:some (m/edn->cljv 1)} (m/opt-value present)) "some (some 1)")
    (is (nil? (m/opt-value nil)) "none"))
  (is (= {:some false} (m/opt-value ((m/model-fn "CljM.decBool") (m/edn->cljv false)))) "some false is false"))

(deftest kernel-spot-checks
  (testing "the kernel evaluates the model to the same answers"
    (is (proves? '(= (Option CljM.V) (CljM.add (CljM.V.vlong 2) (CljM.V.vlong 3)) (Option.some (CljM.V.vlong 5))) '[(rfl)]))
    (is (proves? '(= Bool (Option.isSome (CljM.add (CljM.V.vlong 9223372036854775807) (CljM.V.vlong 1))) false) '[(rfl)]))
    (is (proves? '(= Bool (Option.isSome (CljM.sub (CljM.V.vlong -1) (CljM.V.vlong -9223372036854775808))) false) '[(rfl)]))
    (is (proves? '(= Bool (CljM.truthy (CljM.V.vlist CljM.V.vnil)) true) '[(rfl)]))
    (is (proves? '(= (Option CljM.V) (CljM.get (CljM.V.vmap (CljM.V.ventry (CljM.V.vkw "a") (CljM.V.vlong 1) CljM.V.vnil))
                                               (CljM.V.vkw "a"))
                     (Option.some (CljM.V.vlong 1))) '[(rfl)]))))

(deftest runtime-codec
  (doseq [x [nil true 0 -1 Long/MIN_VALUE 9223372036854775808N 1.5 -0.0 \a "s" :a :ns/k 'sym () '(1 2) [1 [2]]
             {:a 1 :b {:c [nil]}} #{1 :a} (map inc [0 1]) (map inc [])]]
    (is (m/strict= x (m/cljv->edn (m/edn->cljv x))) (pr-str x)))
  (testing "strict= keeps what = forgets"
    (is (not (m/strict= [1] '(1))))
    (is (not (m/strict= '(1) (map identity [1]))))
    (is (not (m/strict= 1 1.0)))
    (is (not (m/strict= 0.0 -0.0)))
    (is (m/strict= Double/NaN Double/NaN))
    (is (m/strict= 1 1N))
    (is (m/strict= {:a [1] :b 2} (hash-map :b 2 :a [1])))))

(deftest clojure-facts-the-model-relies-on
  ;; UNSURE 6 of the plan, settled by running Clojure 1.12.0 (G.4 rows check the model against them)
  (let [throws? (fn [f] (try (f) false (catch Throwable _ true)))
        sub (fn [a b] (- a b))
        big (zipmap (range 9) (range 9))]
    (is (throws? #(sub -1 Long/MIN_VALUE)) "boxed - negates its second operand: MIN_VALUE throws")
    (is (= Long/MAX_VALUE (- -1 Long/MIN_VALUE)) "the primitive path does not (both operands literals)")
    (is ((fn [x] (= x x)) Double/NaN) "a boxed NaN equals itself (identity), so = on NaN is no claim")
    (is (not (= Double/NaN (Double. Double/NaN))))
    (is (instance? clojure.lang.PersistentHashMap (dissoc big 0)) "dissoc keeps a hash map a hash map")
    (is (list? (rest [1])) "(rest [1]) is () — an EmptyList, list?")
    (is (nil? (+ nil)) "(+ nil) is (cast Number nil)")
    (is (nil? (get "abc" :a)))))

;; ── Translation ─────────────────────────────────────────────────────────────────────────

(deftest refusals
  (doseq [[form reason]
          '[[(fn [x] (mapcat inc x)) :higher-order] [(fn [x] (let [[a & b c] x] a)) :destructuring] [(fn [x] (let [a/b x] a)) :destructuring]
            [(fn [x] (println x) x) :multi-form-body]
            [(fn [x] (Math/abs x)) :interop] [(fn [x] (.length x)) :interop] [(fn [x] Long/MAX_VALUE) :interop]
            [(fn f [a b c d e g h i j] (f a b c d e g h i j)) :recursion] [(fn [x] (self x)) :recursion] [(fn [x] (zipmap x x)) :unmodelled-fn]
            [(fn [x] (swap! x inc)) :mutable-state] [(fn [x] (try x (catch Exception e nil))) :try-catch]
            [(fn [x] (print-method x nil)) :dispatch] [(fn ([x] x) ([x y] y)) :multi-arity] [(fn [x] (re-find #"a" x)) :regex]
            [(fn [x] (iterate inc x)) :lazy-infinite] [(fn [x] (eval x)) :eval] [(fn [x] *out*) :dynamic-var]
            [(fn [x] inc) :escaping-fn] [(fn [x] (fn [y] y)) :escaping-fn] [(fn [x] (apply + x)) :higher-order]
            [(fn [x] [(partial + x)]) :escaping-fn] [(fn [x] (let [f (fn [y] y)] f)) :escaping-fn]
            [(fn [x] (into [] (mapcat inc) x)) :higher-order]]]
    (let [data (try (tr/translate form 'ansatz.clj-model-test 'self) nil
                    (catch clojure.lang.ExceptionInfo ex (ex-data ex)))]
      (is (= :clj/refused (:kind data)) (pr-str form))
      (is (= reason (:reason data)) (pr-str form))
      (is (contains? tr/refusal-reasons (:reason data))))))

(deftest macros-expand-in-the-source-namespace
  (let [{:keys [body]} (tr/translate '(fn [a b] (when-some [x a] (cond-> x (pos? b) inc)))
                                     'ansatz.clj-model-test 'f)]
    (is (seq? body))
    (is (not-any? #{'when-some 'cond-> 'clojure.core/let} (flatten (seq body))))))

;; ── a/foreign ^:model ────────────────────────────────────────────────────────────────────

(deftest clamp-is-a-definition-and-proves-conforming
  (let [ci (env/lookup (a/env) (name/from-string "clamp"))]
    (is (.isDef ^ansatz.kernel.ConstantInfo ci) "an a/foreign ^:model name is a definition, not an axiom")
    (is (= "irreducible" (get (env/get-extension (a/env) :reducibility-status {}) "clamp"))))
  (is (= [3 1 2] [(clamp 5 1 3) (clamp -2 1 3) (clamp 2 1 3)]))
  (is (= :tested (b/status 'clamp)))
  (is (= :conforming (:status (cc/check-model! 'clamp :runs 30))))
  (binding [a/*verbose* false]
    (a/conforms clamp
                (simp [clamp.clj CljM.encInt CljM.lt CljM.ltL CljM.gt CljM.truthy])
                (split)
                (all_goals (simp [CljM.decInt CljM.lt CljM.ltL CljM.truthy]))
                (split)
                (all_goals (rfl))))
  (is (= :proved (b/status 'clamp)))
  (is (some? (env/lookup (a/env) (name/from-string "clamp.conforms"))))
  (is (some? (env/lookup (a/env) (name/from-string "clamp.spec"))) "f.spec from the generic lemma")
  (is (= 3 (clamp 5 1 3)) "the :proved runtime is the impl"))

(deftest value-showcase-is-tested-with-witnesses
  (is (= {:a 1 :b 2 :total 3} (data/value->edn (add-total (data/edn->value {:a 1 :b 2})))))
  (is (thrown? ArithmeticException (add-total (data/edn->value {:a Long/MAX_VALUE :b 1})))
      "the runtime is the user's function: it throws on overflow")
  (let [{:keys [status faithful witnesses]} (cc/check-model! 'add-total :runs 40)
        clj (map :clojure witnesses)]
    (is (= :nonconforming status))
    (is (zero? (:model-bug faithful)))
    (is (pos? (:agree faithful)))
    (is (some #(= "java.lang.ArithmeticException" (:threw %)) clj) "an overflow witness")
    (is (some #(#{"java.lang.NullPointerException" "java.lang.ClassCastException"} (:threw %)) clj)
        "a non-int witness")))

(deftest boundary-agrees-per-type
  (testing "Nat: dec requires 0 ≤ i"
    (is (= 5 (id-nat 5)))
    (is (= :clj-model/nonconforming (:kind (try (id-nat -1) nil (catch clojure.lang.ExceptionInfo ex (ex-data ex))))))
    (is (proves? '(= Nat (id-nat 5) 5) '[(rfl)]))
    (is (proves? '(= Nat (id-nat -1) 0) '[(rfl)]) "the kernel's d_Nat where the runtime refuses"))
  (testing "Int"
    (is (= -7 (id-int -7)))
    (is (proves? '(= Int (id-int -7) -7) '[(rfl)])))
  (testing "Bool"
    (is (false? (id-bool false)))
    (is (proves? '(= Bool (id-bool true) true) '[(rfl)])))
  (testing "String"
    (is (= "pos" (not-a-string 1)))
    (is (= :clj-model/nonconforming
           (:kind (try (not-a-string -1) nil (catch clojure.lang.ExceptionInfo ex (ex-data ex))))))
    (is (proves? '(= String (not-a-string 1) "pos") '[(rfl)]))
    (is (proves? '(= String (not-a-string -1) "") '[(rfl)])))
  (testing "Value: ofValue/toValue? as edn->value/value->edn"
    (doseq [x [nil {:a 1 :b [1 "s" :k]} [1 2.5] #{3} {:a {:b nil}}]]
      (is (= (data/edn->value x) (id-val (data/edn->value x))) (pr-str x)))
    (is (= :clj-model/nonconforming
           (:kind (try (id-val (data/edn->value (zipmap (range 9) (range 9)))) nil
                       (catch clojure.lang.ExceptionInfo ex (ex-data ex)))))
        "a map over 8 entries has hash order: toValue? is none")
    (is (proves? '(= Value (id-val (Value.vmap (Value.ventry (Value.vkw "a") (Value.vint 1) Value.vnil)))
                     (Value.vmap (Value.ventry (Value.vkw "a") (Value.vint 1) Value.vnil))) '[(rfl)]))
    (is (proves? '(= Value (id-val (Value.vmap (Value.ventry (Value.vkw "a") (Value.vint 1)
                                                             (Value.ventry (Value.vkw "a") (Value.vint 2) Value.vnil))))
                     (Value.vmap (Value.ventry (Value.vkw "a") (Value.vint 1) Value.vnil))) '[(rfl)])
        "ofValue dedupes first-wins, like value->edn")))

(deftest an-untranslatable-source-is-refused-at-definition
  (let [data (try (binding [a/*verbose* false]
                    (eval '(ansatz.core/foreign ^:model bad-model [x :- Int] Int (fn [x] (zipmap x x)))))
                  nil
                  (catch Throwable t (some #(when (:kind (ex-data %)) (ex-data %)) (take-while some? (iterate #(.getCause ^Throwable %) t)))))]
    (is (= :unmodelled-fn (:reason data)))))

;; ── Review risk: once f has a value, codegen must call the impl, never the model ──────────

(deftest codegen-calls-the-impl-not-the-model
  (let [env (a/env)
        syms (fn [code] (set (filter symbol? (tree-seq coll? seq code))))
        app (cg/ansatz->clj env (e/lam "x" (const "Int") (e/app (const "succ-int") (e/bvar 0)) :default) [])
        value (cg/ansatz->clj env (const "succ-int") [])]
    (is (contains? (syms app) 'ansatz.clj-model-test/succ-int) "FAP through the arity registry")
    (is (= 'ansatz.clj-model-test/succ-int value) "value position")
    (is (not-any? #(re-find #"CljM|succ-int\.clj|succ-int\$dot\$clj" (str %)) (syms app)))
    (is (contains? @ingest/arity-registry "succ-int") "registered: storedef compilation is never reached")
    (is (nil? (get (env/get-extension env :csimp {}) "succ-int")))
    (is (not= ansatz.kernel.ConstantInfo/HINTS_ABBREV
              (.getHints ^ansatz.kernel.ConstantInfo (env/lookup env (name/from-string "succ-int"))))
        "not an abbrev: codegen never inlines its value"))
  (testing "where the model says none (kernel: d_R = 0), the runtime runs the impl, which throws"
    (is (= 5 (use-succ 4)))
    (is (thrown? ArithmeticException (use-succ Long/MAX_VALUE)))
    (is (= [2 3] (vec (use-succ-map [1 2]))))
    (is (thrown? ArithmeticException (doall (use-succ-map [Long/MAX_VALUE]))))
    (is (proves? '(= Int (succ-int 9223372036854775807) 0) '[(rfl)])
        "the :tested gap, visible: the kernel's value where the model has no claim")))

;; ── CljCore S1b (ansatz.clj-core): types, syntax operations, the embedding chain ─────────────
;; The round trips πV ∘ ιV and πM ∘ ιM are theorems (resource ansatz/clj_core/embed.edn); here
;; the compiled functions run on generated values, doubles included (not provable: Lean's Float
;; is opaque), and the generators are checked to stay in the theorems' domain (wfV, wfM).

(defn- clj-core! []
  (binding [a/*verbose* false] (emb/install!)))

(def ^:private clj-core-theorems
  ["CljCore.subst_id" "CljCore.ws_weaken" "CljCore.ws_closed" "CljCore.ws_subst" "CljCore.isVal_lift"
   "CljCore.isData_isVal" "CljCore.erase_subst" "CljCore.erase_stamp" "CljCore.wsb_stamp" "CljCore.isVal_stamp"
   "CljCore.erase_substAll" "CljCore.erase_inst" "CljCore.erase_inst_subst" "CljCore.ws_substAll" "CljCore.ws_inst"
   "CljCore.char_ofNat_toNat" "CljCore.unutf16_utf16" "CljCore.joinNs_splitNs" "CljCore.piM_iotaM"
   "CljCore.dedupe_nodup" "CljCore.piV_iotaV"])

(deftest clj-core-is-kernel-checked
  (clj-core!)
  (doseq [n clj-core-theorems]
    (let [^ansatz.kernel.ConstantInfo ci (env/lookup (a/env) (name/from-string n))]
      (is (and ci (.isThm ci)) n)))
  (is (.isOpaq ^ansatz.kernel.ConstantInfo (env/lookup (a/env) (name/from-string "CljCore.dblBits")))
      "the double bits are an opaque constant, as Lean's Float.toBits")
  (is (= 12 (.numMotives ^ansatz.kernel.ConstantInfo (env/lookup (a/env) (name/from-string "CljCore.Tm.rec"))))
      "one mutual block {Tm, Arity, Entry, Catch}, with its 8 nested container types")
  (testing "the trust base is Lean's standard axioms"
    (doseq [n ["CljCore.piM_iotaM" "CljCore.piV_iotaV" "CljCore.ws_inst" "CljCore.erase_inst"]]
      (let [r ((requiring-resolve 'ansatz.clj-model.proof/trust-report) (symbol n))]
        (is (empty? (get-in r [:axioms :other])) n)))))

;; Runtime terms in the tagged representation [ctor-index field…] (Tm: lit 0, coll 1, fnv 4,
;; var 9, app 10, let_ 11); an Arity is [n rest body]; lists are Clojure lists.
(defn- tvar [i] [9 i])
(def ^:private tnil [0 [0]])
(defn- tapp [f & xs] [10 f (apply list xs)])
(defn- tfn [id body] [4 id false (list [1 false body])])
(defn- tvec [& xs] [1 [1] (apply list xs)])
(defn- tlet [e b] [11 e b])

(deftest clj-core-syntax-at-runtime
  (clj-core!)
  (let [f core/core-fn
        ;; (let [x (fn [y] (fn [z] z))] [(fn [w] w) x <free 0>])
        body (tlet (tfn 0 (tfn 0 (tvar 0))) (tvec (tfn 0 (tvar 0)) (tvar 0) (tvar 1)))]
    (testing "subst, wsb, isVal, isData"
      (is (= (tapp tnil (tvar 0)) ((f "CljCore.subst") 0 tnil (tapp (tvar 0) (tvar 1)))))
      (is (true? ((f "CljCore.wsb") 1 body)))
      (is (false? ((f "CljCore.wsb") 0 body)))
      (is (true? ((f "CljCore.isVal") (tvec tnil (tfn 3 (tvar 0))))))
      (is (false? ((f "CljCore.isVal") (tapp (tvar 0)))))
      (is (false? ((f "CljCore.isData") (tfn 0 (tvar 0)))))
      (is (true? ((f "CljCore.isData") (tvec tnil tnil)))))
    (testing "stamping: the body's own fn* nodes get fresh ids, nested bodies wait for their activation"
      (let [[a t] ((f "CljCore.stamp") 5 body)]
        (is (= 7 a))
        (is (= (tlet (tfn 6 (tfn 0 (tvar 0))) (tvec (tfn 7 (tvar 0)) (tvar 0) (tvar 1))) t))
        (is (= [7 t] ((f "CljCore.stamp") 7 t)) "stamped nodes are left alone")))
    (testing "inst: stamp, then substitute the arguments (head = index 0)"
      (let [[a t] ((f "CljCore.inst") 5 (list tnil) body)]
        (is (= 7 a))
        (is (= (tlet (tfn 6 (tfn 0 (tvar 0))) (tvec (tfn 7 (tvar 0)) (tvar 0) tnil)) t))
        (is (true? ((f "CljCore.wsb") 0 t)))
        (is (= ((f "CljCore.erase") t) ((f "CljCore.erase") ((f "CljCore.substAll") (list tnil) body)))
            "erase ∘ inst = subst (CljCore.erase_inst_subst)")))))

;; ── Generators (seeded) ──────────────────────────────────────────────────────────────────────

(defn- gen-str [^java.util.Random r]
  (apply str (repeatedly (.nextInt r 4)
                         #(case (.nextInt r 4)
                            0 "a" 1 "/" 2 "é" 3 (String. (Character/toChars (+ 0x1F600 (.nextInt r 64))))))))

(defn- gen-name [^java.util.Random r]
  (let [s (str (gen-str r) "x")] (if (zero? (.nextInt r 2)) s (str (gen-str r) "y/" s))))

(def ^:private sample-doubles [0.0 -0.0 1.5 -2.25 ##NaN ##Inf ##-Inf Double/MIN_VALUE Double/MAX_VALUE 1e-310])

(defn- gen-cljm
  "A Clojure value CljM models (doubles included), depth-bounded; maps of up to 12 entries."
  [^java.util.Random r depth]
  (let [atom* #(case (.nextInt r 9)
                 0 nil 1 (zero? (.nextInt r 2)) 2 (- (.nextInt r 2000) 1000)
                 3 (rand-nth [Long/MIN_VALUE Long/MAX_VALUE 9223372036854775808N -9223372036854775809N])
                 4 (nth sample-doubles (.nextInt r (count sample-doubles)))
                 5 (char (+ 32 (.nextInt r 90))) 6 (gen-str r)
                 7 (keyword (gen-name r)) 8 (symbol (gen-name r)))]
    (if (or (zero? depth) (< (.nextInt r 3) 1))
      (atom*)
      (let [xs (vec (repeatedly (.nextInt r 4) #(gen-cljm r (dec depth))))]
        (case (.nextInt r 6)
          0 xs 1 (apply list xs) 2 (seq (map identity (cons 0 xs))) 3 (set xs)
          4 (into {} (map (fn [x] [x (gen-cljm r (dec depth))]) xs))
          5 (zipmap (range (+ 9 (.nextInt r 4))) (range)))))))

(defn- gen-value
  "A well-formed DSL Value (CljCore.wfV): longs in range, maps of at most 8 entries and sets of
   at most one element; doubles included."
  [^java.util.Random r depth]
  (if (or (zero? depth) (< (.nextInt r 3) 1))
    (case (.nextInt r 6)
      0 nil 1 (zero? (.nextInt r 2)) 2 (- (.nextInt r 2000) 1000) 3 (gen-str r)
      4 (keyword (gen-name r)) 5 (nth sample-doubles (.nextInt r (count sample-doubles))))
    (case (.nextInt r 3)
      0 (vec (repeatedly (.nextInt r 4) #(gen-value r (dec depth))))
      1 (into {} (map (fn [i] [(keyword (str "k" i)) (gen-value r (dec depth))]) (range (.nextInt r 9))))
      2 (if (zero? (.nextInt r 2)) #{} #{(gen-value r (dec depth))}))))

(defn- rt=
  "Structural equality of runtime representations, doubles by their bits (NaN = NaN)."
  [x y]
  (cond (and (double? x) (double? y)) (= (Double/doubleToRawLongBits x) (Double/doubleToRawLongBits y))
        (and (sequential? x) (sequential? y)) (and (= (count x) (count y)) (every? true? (map rt= x y)))
        :else (= x y)))

(deftest clj-core-embedding-round-trips
  (clj-core!)
  (let [f core/core-fn
        iotaM (f "CljCore.iotaM") piM (f "CljCore.piM") wfM (f "CljCore.wfM")
        iotaV (f "CljCore.iotaV") piV (f "CljCore.piV") wfV (f "CljCore.wfV")
        r (java.util.Random. 20261129)]
    (testing "πM (ιM x) = some x on generated CljM values, doubles included (theorem: CljCore.piM_iotaM)"
      (let [xs (repeatedly 300 #(gen-cljm r 3))
            no-double? (fn [x] (not-any? double? (tree-seq coll? seq x)))]
        (doseq [x xs]
          (let [v (m/edn->cljv x)
                back (m/opt-value (piM (iotaM v)))]
            (is (and back (rt= v (:some back))) (pr-str x))
            ;; (EDN maps with NaN inside a key cannot be looked up: compared above, by bits)
            (when-not (some #(and (double? %) (Double/isNaN %)) (tree-seq coll? seq x))
              (is (m/strict= x (m/cljv->edn (:some back))) (pr-str x)))
            (is (= (no-double? x) (wfM 0 v)) (str "in the theorem's domain exactly when double-free: " (pr-str x)))))
        (is (< 30 (count (filter no-double? xs))) "the generator reaches the theorem's domain")))
    (testing "the embedding's choices"
      (let [lit (fn [x] (nth (iotaM (m/edn->cljv x)) 1))]
        (is (= [2 1] (lit 1)) "a long")
        (is (= [3 9223372036854775808N] (lit 9223372036854775808N)) "out of range: a BigInt atom")
        (is (= [6 '(55357 56832)] (lit "😀")) "strings are UTF-16 units")
        (is (= [7 '(97) '(98 47 99)] (lit (keyword "a/b/c"))) "the namespace splits at the first /")
        (is (= [7 nil '(47)] (lit (keyword "/"))) "the name / has no namespace")
        (is (= [4 (emb/float-bits -0.0)] (lit -0.0)) "a double is its bit pattern")
        (is (= nil (nth (iotaM (m/edn->cljv {1 2})) 1)) "a small map is an array map (Ord.ins)")
        (is (= 1 (nth (iotaM (m/edn->cljv (zipmap (range 9) (range 9)))) 1)) "9 entries: hashed (Ord.hashed)")
        (is (nil? (m/opt-value (piM [2 1 (list [tnil tnil])])))
            "a hashed map of at most 8 entries has no CljM counterpart")))
    (testing "πV (ιV v) = some v on generated well-formed Values (theorem: CljCore.piV_iotaV)"
      (doseq [x (repeatedly 300 #(gen-value r 3))]
        (let [v (data/edn->value x)
              back (m/opt-value (piV (iotaV v)))]
          (is (true? (wfV 0 v)) (pr-str x))
          (is (and back (rt= v (:some back))) (pr-str x))
          (testing "the whole chain Value → CljM.V → Tm → CljM.V → Value"
            (let [m (m/opt-value (piM (iotaM (iotaV v))))
                  back2 (some-> m :some piV m/opt-value)]
              (is (and back2 (rt= v (:some back2))) (pr-str x)))))))
    (testing "outside the conventions: a set of two elements iterates in hash order, πV refuses it"
      (is (nil? (m/opt-value (piV (iotaV (data/edn->value #{1 2}))))))
      (is (false? (wfV 0 (data/edn->value #{1 2})))))))
