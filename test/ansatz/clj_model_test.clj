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
            [ansatz.clj-core.eval :as cev]
            [ansatz.clj-core.front :as front]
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
;; var 9, app 10, let_ 11); an Arity is its record (front/arity n rest body); lists are Clojure lists.
(defn- tvar [i] [9 i])
(def ^:private tnil [0 [0]])
(defn- tapp [f & xs] [10 f (apply list xs)])
(defn- tfn [id body] [4 id false (list (front/arity 1 false body))])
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
        (is (nil? (m/opt-value (piM [2 1 (list (front/entry tnil tnil))])))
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

;; ── CljCore S2 (ansatz.clj-core.eval/front): the evaluator, the loader, the front end ────────
;; The evaluator, the primitive tables and the profiles are kernel-checked definitions, run here
;; through Ansatz codegen. Forms are compared with this JVM's Clojure 1.12 evaluating them (the
;; jvm112 profile's host), in clj-hosts.norm's sense: lists, vectors and seqs are distinct.

(defn- clj-core-eval! []
  (binding [a/*verbose* false] (cev/install!)))

(def ^:private eval-sessions (atom {}))

(defn- session [p]
  (or (get @eval-sessions p)
      (let [s (cev/session p "clj-core.s2-test")] (swap! eval-sessions assoc p s) s)))

(defn- model
  "The model's outcome of FORM (as a probe: (fn [] FORM) analyzed, then called) under profile p,
   from the profile's fresh session: {:value v} | {:thrown obj} | {:no-claim true} |
   {:exhausted true} | {:rejected msg}."
  [p form & {:keys [setup fuel] :or {fuel 2000000}}]
  (let [[o _] (cev/run-probe (session p) {:setup setup :form form} :fuel fuel)]
    (cond (:result o) (try (cev/result-value (:result o))
                           (catch clojure.lang.ExceptionInfo e
                             (if (:ansatz.clj-core.eval/unclaimable (ex-data e)) {:no-claim true} (throw e))))
          (:setup-failed o) {:setup-failed (:setup-failed o)}
          :else o)))

(defn- kind-of [x]
  (cond (list? x) :list (vector? x) :vec (seq? x) :seq (map? x) :map (set? x) :set
        (fn? x) :fn (var? x) :var :else :atom))

(defn- same-claim?
  "Equal as clj-hosts.norm compares: kinds of sequential collections kept, numbers by category,
   closures as [:fn], vars by name."
  [x y]
  (and (= (kind-of x) (kind-of y))
       (case (kind-of x)
         (:list :vec :seq) (and (= (count x) (count y)) (every? true? (map same-claim? x y)))
         :map (and (= (set (keys x)) (set (keys y))) (every? #(same-claim? (get x %) (get y %)) (keys x)))
         :set (= x y)
         :fn true
         :var (= [(str (:ns (meta x))) (str (:name (meta x)))] [(str (:ns (meta y))) (str (:name (meta y)))])
         (let [cat (fn [v] (cond (int? v) :long (instance? clojure.lang.BigInt v) :bigint :else (class v)))]
           (and (= x y) (= (cat x) (cat y)))))))

(defn- host
  "This JVM's Clojure on FORM, as the eval runner runs it: {:value v} | {:thrown e} | {:rejected}."
  [form]
  (let [n (or (find-ns 'clj-core.s2-host) (let [n (create-ns 'clj-core.s2-host)] (binding [*ns* n] (refer-clojure)) n))]
    (binding [*ns* n]
      (let [thunk (try (eval (list 'fn [] form)) (catch Throwable _ ::rejected))]
        (if (= ::rejected thunk)
          {:rejected true}
          (try {:value (let [v (thunk)] (if (seq? v) (doall v) v))}
               (catch Throwable e {:thrown e})))))))

(defn- agrees?
  "The model's claim on FORM (jvm112) equals the host's, or the model makes no claim."
  [form]
  (let [m (model :jvm112 form) h (host form)]
    (cond
      (or (:no-claim m) (:exhausted m)) :no-claim
      (:rejected m) (boolean (:rejected h))
      (contains? m :value) (and (contains? h :value) (same-claim? (:value m) (:value h)))
      (:thrown m) (and (:thrown h)
                       (if (instance? clojure.lang.ExceptionInfo (:thrown m))
                         (and (instance? clojure.lang.ExceptionInfo (:thrown h))
                              (= (ex-message (:thrown m)) (ex-message (:thrown h)))
                              (same-claim? (ex-data (:thrown m)) (ex-data (:thrown h))))
                         (not (instance? clojure.lang.ExceptionInfo (:thrown h)))))
      :else false)))

(def ^:private s2-theorems
  ["CljCore.runC_mono_all" "CljCore.runC_mono" "CljCore.run_mono" "CljCore.allowed_of_run"])

(def ^:private s2-defs
  ["CljCore.ev" "CljCore.evL" "CljCore.evEs" "CljCore.evE" "CljCore.evO" "CljCore.settle" "CljCore.move"
   "CljCore.step" "CljCore.runC" "CljCore.run" "CljCore.loadForm" "CljCore.loadAll" "CljCore.primsJvm"
   "CljCore.primsJs" "CljCore.jvm112" "CljCore.bb" "CljCore.js" "CljCore.nbb"
   ;; S3
   "CljCore.Allowed" "CljCore.hashSort" "CljCore.permOf" "CljCore.boundOut" "CljCore.quietOut" "CljCore.markDynAll"])

(deftest clj-core-evaluator-is-kernel-checked
  (clj-core-eval!)
  (doseq [n s2-defs]
    (let [^ansatz.kernel.ConstantInfo ci (env/lookup (a/env) (name/from-string n))]
      (is (and ci (.isDef ci)) n)))
  (doseq [n s2-theorems]
    (let [^ansatz.kernel.ConstantInfo ci (env/lookup (a/env) (name/from-string n))]
      (is (and ci (.isThm ci)) n)
      (is (empty? (get-in ((requiring-resolve 'ansatz.clj-model.proof/trust-report) (symbol n)) [:axioms :other])) n))))

(def ^:private s2-forms
  "Forms whose jvm112 claim must equal Clojure 1.12's (or be no claim): the M0 special-form and
   arity probes and §7.3's evaluator probes 3, 7, 8, 9, plus primitive edge cases."
  '[(quote (a b [c])) (if true (do 1 2) 3) (let [x 1 x (inc x) y x] [x y])
    (loop [i 0 acc []] (if (< i 5) (recur (inc i) (conj acc i)) acc))
    ((fn fact [n] (if (zero? n) 1 (* n (fact (dec n))))) 10)
    (let [f (fn ([] :zero) ([x] [:one x]) ([x y & more] [:many x y more]))] [(f) (f 1) (f 1 2) (f 1 2 3 4)])
    ((fn [a & r] [a r]) 1) ((fn [& r] [(seq? r) (vector? r) r]) 1 2)
    ((fn f [acc & xs] (if xs (recur (+ acc (first xs)) (next xs)) acc)) 0 1 2 3)
    (letfn [(ev? [n] (if (zero? n) true (od? (dec n)))) (od? [n] (if (zero? n) false (ev? (dec n))))] [(ev? 10) (od? 7)])
    (let [fs (mapv (fn [i] (fn [] i)) (range 3))] (mapv (fn [f] (f)) fs))
    (#'inc 1) (throw (ex-info "boom" {:k 1}))
    (try (throw (ex-info "boom" {:k 1})) (catch Exception e [(ex-message e) (ex-data e)]))
    (try 1 (finally 2)) (try (throw (ex-info "x" {:a 1})) (catch clojure.lang.ExceptionInfo e (ex-data e)))
    (loop [i 0] (try (if (< i 3) (recur (inc i)) i))) (loop [i 0] (inc (recur i))) (loop [i 0] (if (< i 3) (recur) i))
    ((fn [x] x)) ((fn [x] x) 1 2) (inc 1 2) ((fn ([x] x) ([x y] y)) 1 2 3) (:a {:a 1} 2 3)
    (fn [] probe-s2-undeclared) (do probe-s2-later (def probe-s2-later 1))
    (loop [i 0] (try (throw (ex-info "x" {})) (catch Exception e (if (< i 3) (recur (inc i)) i))))
    (loop [i 0] (try i (finally (when (< i 3) (recur (inc i))))))
    (try (throw (ex-info "x" {})) (catch Exception e (loop [i 0] (if (< i 3) (recur (inc i)) i))))
    (letfn [(f [n acc] (if (zero? n) acc (recur (dec n) (conj acc n))))] (f 3 []))
    (loop [a 1 b a] (if (< b 3) (recur (inc a) (+ a b)) [a b])) (let [x 10] (loop [x 1 y x] [x y]))
    (loop [i 0] ((fn [j] (if (< j 3) (recur (inc j)) j)) i)) (loop [i 0] (let [j (recur 1)] j))
    ((fn [n & xs] (if (pos? n) (recur (dec n) (cons n xs)) xs)) 3)
    (let [f (fn ([x] [:fixed x]) ([x & r] [:var x r]))] [(f 1) (f 1 2)])
    (fn ([x y] 1) ([x & r] 2)) (fn ([& a] 1) ([x & r] 2)) (fn ([x] 1) ([y] 2))
    (apply + []) (apply + 1 []) (apply + 1 2 [3 4]) (apply list 1 2 [3]) (apply (fn [a & r] [a r]) 1 [2 3])
    (apply (fn [a] a) [1 2]) (apply vector 1 2 3 4 [5 6]) (apply vector nil) (apply #'+ 1 [2])
    (try (throw (ex-info "x" {})) (catch ArithmeticException e :first) (catch clojure.lang.ExceptionInfo e :second))
    (try (inc 9223372036854775807) (catch IllegalArgumentException e :iae) (catch ArithmeticException e :arith))
    (try (throw (ex-info "x" {:k 1})) (catch ArithmeticException e :arith))
    (try (try (throw (ex-info "a" {})) (catch Exception e (throw (ex-info "b" {}))) (finally :ignored)) (catch Exception e (ex-message e)))
    (try (try 1 (finally (throw (ex-info "fin" {})))) (catch Exception e (ex-message e)))
    (try (try (throw (ex-info "body" {})) (finally (throw (ex-info "fin" {})))) (catch Exception e (ex-message e)))
    (try ((fn [x] x)) (catch clojure.lang.ArityException e :arity))
    ;; primitives at their edges
    (+ 9223372036854775807 1) (- -9223372036854775808 1) (* 4611686018427387904 2) (dec -9223372036854775808)
    (nth [1 2] 2) (nth [1 2] 2 :nf) (nth '(1 2) -1 :nf) (get [1 2] 5) (get {:a 1} :b :nf) (assoc [1] 1 2) (assoc [1] 3 2)
    (conj nil 1) (conj [1] 2) (conj '(1) 2) (rest [1]) (next [1]) (rest '(1 2)) (seq []) (cons 1 nil) (cons 1 [2])
    (count "a😀") (str 1 :a nil "s") (= [1 2] '(1 2)) (= (fn []) (fn [])) (let [f (fn [])] (identical? f (first [f])))
    (let [g (fn [] (fn [] 1))] (identical? (g) (g))) {(identity :a) 1 :a 2} #{(identity 1) 2}
    (ex-data (ex-info "m" {:a [1]})) (ex-message (ex-info "m" {})) (ex-data 1) (#'+) ([1 2] 1) ({:a 1} :a) (:b {:a 1} :d)
    (let [[a & r :as all] [1 2 3]] [a r all]) (let [{:keys [a b] :or {b 2}} {:a 1}] [a b])])

(deftest clj-core-agrees-with-clojure-1-12
  (clj-core-eval!)
  (let [verdicts (mapv (fn [f] [f (agrees? f)]) s2-forms)]
    (doseq [[f v] verdicts]
      (is (not (false? v)) (str "model-bug: " (pr-str f) "\n  model " (pr-str (model :jvm112 f)) "\n  host " (pr-str (host f)))))
    (testing "the model claims most of them"
      (is (< (count (filter #(= :no-claim (second %)) verdicts)) 12)
          (str "no claim on: " (pr-str (map first (filter #(= :no-claim (second %)) verdicts))))))))

(deftest clj-core-front-end
  (clj-core-eval!)
  (let [env (:env (session :jvm112))
        tr (fn [form] (front/translate env form))]
    (testing "static rejections, as the JVM compiler"
      (doseq [f '[(fn [] (loop [i 0] (inc (recur i)))) (fn [] (loop [i 0] (try (recur 1))))
                  (fn [] (loop [i 0] (recur))) (fn [] undefined-s2-sym) (fn ([& a] 1) ([& b] 2))
                  (fn ([x] 1) ([y] 2)) (fn ([x y] 1) ([x & r] 2)) (inc 1 2) (if 1) (nil 1)
                  (fn [] (loop [i 0] (try 1 (catch Exception e (recur 1)))))]]
        (is (:rejected (tr f)) (pr-str f))))
    (testing "no claim where the model does not cover the form"
      (doseq [f '[(.toString 1) (String. "a") (atom-s2) (set! *warn-on-reflection* true)
                  (case 1 1 :a) (binding [*out* nil] 1) 1N (with-redefs [inc dec] 1) (set! (.-x 1) 2)]]
        (let [r (tr f)] (is (or (:no-claim r) (:rejected r)) (pr-str f)))))
    (testing "loop* becomes a let and a self-application; a non-recurring loop just the let"
      (let [t (:tm (tr '(loop [i 0] (if (< i 3) (recur (inc i)) i))))]
        (is (= 11 (nth t 0)) "let_")
        (is (= 10 (nth (nth t 2) 0)) "app of the loop function"))
      (is (= [11 [0 [2 0]] [9 0]] (:tm (tr '(loop [i 0] i))))))
    (testing "defs are interned when analyzed"
      (is (= ["clj-core.s2-test/s2-def-a"] (:defs (tr '(let [v (def s2-def-a 1)] v))))))
    (testing "a ^:dynamic def is marked when analyzed; a later def without the flag is no claim"
      (is (= ["clj-core.s2-test/*s3-dyn*"] (:dyns (tr '(def ^:dynamic *s3-dyn* 1)))))
      (is (:no-claim (tr '(def *s3-dyn* 2)))))
    (testing "outside the fragment (§1.1): primitive hints, ^:const, computed metadata are no claim"
      (doseq [f '[((fn [^double x] x) 1) ((fn ^long [x] x) 1.5) (fn [x] (let [^long y x] y)) (def ^:const s3-k 1)
                  ^{:k (throw (ex-info "m" {}))} [1 2] (let [f ^{:k (inc 1)} (fn [] 1)] (f))
                  (def ^{:k (inc 1)} s3-m 1)]]
        (is (:no-claim (tr f)) (pr-str f)))
      (is (:no-claim (tr '(def s3-k 2))) "a later def of a ^:const var")
      (is (:tm (tr '((fn [^String x] x) 1))) "a non-primitive tag is a hint")
      (is (:tm (tr '(def ^{:doc "d" :private true} s3-doc 1))) "constant metadata is in the fragment"))
    (testing "hash-ordered literals: their parts become thunks called in the oracle's order"
      (is (= (front/prim-op :litPerm) (nth (:tm (tr '#{(inc 1) (dec 1)})) 1)))
      (is (= (front/prim-op :mapLit) (nth (:tm (tr '{(inc 1) 1 (dec 1) 2})) 1)) "a small map literal: source order")
      (is (= (front/prim-op :litPerm) (nth (:tm (tr (into {} (map (fn [i] [(keyword (str "k" i)) (list 'inc i)])) (range 9)))) 1))))))

(deftest clj-core-profiles
  (clj-core-eval!)
  (testing "def returns the var (jvm112, nbb) or the value (cljs)"
    (is (true? (:value (model :jvm112 '(var? (def s2-p1 3))))))
    (is (false? (:value (model :js '(var? (def s2-p2 3))))))
    (is (true? (:value (model :nbb '(var? (def s2-p3 3)))))))
  (testing "arity errors: thrown on the JVM, no claim on js (cljs pads or drops)"
    (is (:thrown (model :jvm112 '((fn [x] x)))))
    (is (:no-claim (model :js '((fn [x] x))))))
  (testing "js: chars are strings, longs only as safe integers, any value can be thrown"
    (is (= "a" (:value (model :js '(str \a)))))
    (is (:no-claim (model :js '(+ 9007199254740991 1))))
    (is (= 1 (:value (model :js '(try (throw 1) (catch :default e e))))))
    (is (:thrown (model :jvm112 '(throw 1))) "JVM: a ClassCastException")))

;; ── CljCore S3: state and the oracle ─────────────────────────────────────────────────────────

(def ^:private s3-forms
  "Forms with state whose jvm112 claim must equal Clojure 1.12's (or be no claim): vars and
   dynamic binding, atoms and volatiles, evaluation order observed through an atom, and §7.3's
   probes 2, 4, 5, 6."
  '[(let [a (atom 1)] [(swap! a inc) (reset! a 5) @a (swap! a + 1 2) @a])
    (let [v (volatile! 1)] (vswap! v inc) [@v (volatile? v) (volatile? 1)])
    (let [a (atom [1])] [(compare-and-set! a [1] [2]) @a])
    (let [a (atom :x)] [(compare-and-set! a :x :y) (compare-and-set! a :x :z) @a])
    (let [l (atom []) t (fn [k v] (swap! l conj k) v)] [((t :f vector) (t :a 1) (t :b 2)) @l])
    (let [l (atom []) t (fn [k v] (swap! l conj k) v)] (let [a (t :a 1) b (t :b 2)] [a b @l]))
    (let [l (atom []) t (fn [k v] (swap! l conj k) v)] [{:a (t :a 1) :b (t :b 2)} @l])
    (let [l (atom [])] (try (try (swap! l conj :body) (throw (ex-info "x" {})) (finally (swap! l conj :finally))) (catch Exception _ (swap! l conj :catch))) @l)
    (let [a (atom 0)] (swap! a (fn [x] (reset! a 10) (inc x))))
    (let [a (atom 0) s (map (fn [x] (swap! a inc) x) [1 2])] [(vec s) @a])
    (vec (map inc [1 2 3])) (vec (filter odd? [1 2 3])) (map inc []) (keys {:a 1 :b 2}) (vals {:a 1 :b 2}) (keys {})
    (atom 1)
    ;; review fixes
    (apply (fn [& r] r) '(1 2)) (apply (fn [& r] (list? r)) '(1 2)) (apply (fn [a & r] (list? r)) '(1 2 3))
    (apply (fn [& r] (list? r)) [1 2]) ((fn [& r] (list? r)) 1 2) (apply (fn [a & r] [a r]) 1 2 '(3 4))
    (apply (fn [& r] (list? r)) 1 nil) (apply (fn [a b c d e & r] [r (list? r)]) 1 2 3 4 5 '(6 7))
    (try (throw nil) (catch ClassCastException e :cce)) (try (throw nil) (catch NullPointerException e :npe))
    (try (let [f nil] (f)) (catch NullPointerException e :npe))
    (get [1 2] 4294967296) ([1 2] 4294967296) (assoc [1 2] 4294967296 :x) (nth [1 2] 4294967296 :d) (get [1 2] 1)
    (vec (keys [[1 2]])) (keys {:a 1}) (vals {}) (seq {:a 1 :b 2}) (first {:a 1}) (rest {:a 1 :b 2})])

(def ^:private s3-dyn-forms
  "Forms run after (def ^:dynamic *s3d* 1), (defn s3-read [] *s3d*), (def s3-static 1)."
  '[[(s3-read) (binding [*s3d* 2] [(s3-read) (binding [*s3d* 3] (s3-read)) (s3-read)]) (s3-read)]
    (let [f (binding [*s3d* 2] (fn [] *s3d*))] (f))
    (binding [*s3d* 2] (set! *s3d* 3) (s3-read))
    (do (set! *s3d* 5) *s3d*)
    (binding [s3-static 2] s3-static)
    [(with-redefs [s3-static 9] s3-static) s3-static]
    [(try (with-redefs [s3-static 9] (throw (ex-info "x" {}))) (catch Exception _ :caught)) s3-static]
    (try (binding [*s3d* 2] (throw (ex-info "x" {}))) (catch Exception _ (s3-read)))
    (binding [*s3d* 2] (binding [*s3d* 3] (set! *s3d* 4) (s3-read)))
    (let [r (binding [*s3d* 2] (set! *s3d* 3) *s3d*)] [r (s3-read)])
    (vec (map (fn [_] *s3d*) [1 2]))
    (let [s (binding [*s3d* 2] (map (fn [_] *s3d*) [1 2]))] (vec s))
    (do (alter-var-root #'s3-static + 10) s3-static)
    (loop [i 0] (binding [*s3d* i] (if (< i 2) (recur (inc i)) i)))
    [(bound? #'s3-static) (bound? #'*s3d*)]
    (alter-var-root #'inc identity)
    [(binding [*s3d* 1 *s3d* 2] *s3d*) *s3d*]])

(deftest clj-core-state-agrees-with-clojure-1-12
  (clj-core-eval!)
  (let [setup '[(def ^:dynamic *s3d* 1) (defn s3-read [] *s3d*) (def s3-static 1) (def s3-unbound)]]
    (doseq [f setup] (host f))
    (doseq [f (concat s3-forms s3-dyn-forms)]
      (let [m (model :jvm112 f :setup setup) h (host f)
            v (cond (or (:no-claim m) (:exhausted m)) :no-claim
                    (:rejected m) (boolean (:rejected h))
                    (contains? m :value) (and (contains? h :value) (same-claim? (:value m) (:value h)))
                    (:thrown m) (boolean (:thrown h))
                    :else false)]
        (is (not (false? v)) (str "model-bug: " (pr-str f) "\n  model " (pr-str m) "\n  host " (pr-str h)))))
    (testing "the model claims these"
      (doseq [f '[(let [a (atom 1)] [(swap! a inc) (reset! a 5) @a (swap! a + 1 2) @a])
                  (let [v (volatile! 1)] (vswap! v inc) [@v (volatile? v) (volatile? 1)])
                  (vec (map inc [1 2 3])) (keys {:a 1 :b 2})]]
        (is (contains? (model :jvm112 f) :value) (pr-str f)))
      (doseq [f '[[(s3-read) (binding [*s3d* 2] [(s3-read) (binding [*s3d* 3] (s3-read)) (s3-read)]) (s3-read)]
                  (let [f (binding [*s3d* 2] (fn [] *s3d*))] (f))
                  (binding [*s3d* 2] (set! *s3d* 3) (s3-read))
                  [(try (with-redefs [s3-static 9] (throw (ex-info "x" {}))) (catch Exception _ :caught)) s3-static]
                  (do (alter-var-root #'s3-static + 10) s3-static)]]
        (is (contains? (model :jvm112 f :setup setup) :value) (pr-str f)))
      (is (:thrown (model :jvm112 '(do (set! *s3d* 5) *s3d*) :setup setup)) "set! at the root throws on the JVM")
      (is (:thrown (model :jvm112 '(binding [s3-static 2] s3-static) :setup setup)) "binding a non-dynamic var throws on the JVM")
      (is (= [2 1] (:value (model :jvm112 '[(binding [*s3d* 1 *s3d* 2] *s3d*) *s3d*] :setup setup))) "a repeated var: the last value")
      (is (= '(1 2) (:value (model :jvm112 '(apply (fn [& r] r) '(1 2))))))
      (is (list? (:value (model :jvm112 '(apply (fn [& r] r) '(1 2))))) "apply's rest from a list is the list")
      (is (true? (:value (model :jvm112 '(apply (fn [a & r] (list? r)) '(1 2 3))))))
      (is (= :npe (:value (model :jvm112 '(try (throw nil) (catch NullPointerException e :npe))))))
      (is (:no-claim (model :jvm112 '(vec (keys [[1 2]]))))))
    (testing "quiet: the eager result of a lazy function does not claim its state changes or late reads"
      (is (:no-claim (model :jvm112 '(let [a (atom 0) s (map (fn [x] (swap! a inc) x) [1 2])] [(vec s) @a]))))
      (is (:no-claim (model :jvm112 '(let [s (binding [*s3d* 2] (map (fn [_] *s3d*) [1 2]))] (vec s)) :setup setup)))
      (is (= [2 3 4] (:value (model :jvm112 '(vec (map inc [1 2 3])))))))
    (testing "js profiles: set! at the root sets it, a non-dynamic var can be bound"
      (is (= 5 (:value (model :js '(do (set! *s3j* 5) *s3j*) :setup '[(def ^:dynamic *s3j* 1)]))))
      (is (= 2 (:value (model :js '(binding [s3j-static 2] s3j-static) :setup '[(def s3j-static 1)])))))))

(deftest clj-core-term-prims-agree-with-cljm
  ;; prims.edn re-implements some primitives on terms (vectors, lists, seqs: they must also see
  ;; closures); on closure-free inputs each must claim only what its CljM original claims
  (clj-core-eval!)
  (let [prims (core/core-fn "CljCore.primsJvm")
        iotaM (core/core-fn "CljCore.iotaM")
        r (java.util.Random. 20261130)
        idx #(case (.nextInt r 6) 0 4294967296 1 -4294967295 2 2147483648 3 -1 (.nextInt r 5))
        coll #(let [xs (vec (repeatedly (.nextInt r 4) (fn [] (.nextInt r 9))))]
                (case (.nextInt r 3) 0 xs 1 (apply list xs) 2 (if (seq xs) (seq xs) [])))
        cases (repeatedly 400 #(let [c (coll) i (idx)]
                                 (rand-nth [["get" "CljM.get" [c i]] ["nth" "CljM.nth" [c i]] ["nth3" "CljM.nth3" [c i :d]]
                                            ["get3" "CljM.get3" [c i :d]] ["assoc" "CljM.assoc" [(vec c) i :x]]])))]
    (doseq [[op cljm args] cases]
      (let [res (prims (front/prim-op (keyword op)) (apply list (map #(iotaM (m/edn->cljv %)) args)))
            want (apply run-op cljm args)
            term (case (long (nth res 0))
                   0 {:value (cev/decode (nth res 1))}
                   1 :throws
                   2 :no-claim)]
        (when (and (map? term) (not= :none want))
          (is (same-claim? (:value term) want) (str op " " (pr-str args) ": " (pr-str term) " vs CljM " (pr-str want))))
        (when (= :none want)
          (is (not (map? term)) (str op " " (pr-str args) ": the term-level copy claims " (pr-str term) " where CljM does not")))))))

(defn- run-with-oracle
  "The jvm112 outcome of FORM under an oracle given by the functions hash (key term → position)
   and lit (choice counter → permutation index)."
  [form hash lit]
  (let [s (assoc (session :jvm112) :orc ((core/record-ctor "CljCore.Oracle") hash lit))
        [o _] (cev/run-probe s {:form form} :fuel 2000000)]
    (cev/result-value (:result o))))

(deftest clj-core-oracle-choice-points
  (clj-core-eval!)
  ;; the literal as an array map, so the front end sees its entries in textual order (the reader
  ;; would make a 9-entry literal a hash map, in the JVM's hash order)
  (let [lit9 (list 'let '[l (atom []) t (fn [k v] (swap! l conj k) v)]
                   (list 'do (apply array-map (mapcat (fn [k i] [k (list 't k i)]) [:a :b :c :d :e :f :g :h :i] (range 1 10)))
                         '@l))]
    (testing "litOrder: a 9-entry literal's parts in the chosen permutation (index i of 9!)"
      (is (= [:a :b :c :d :e :f :g :h :i] (:value (run-with-oracle lit9 (constantly 0) (constantly 0)))))
      (is (= [:a :b :c :d :e :f :g :i :h] (:value (run-with-oracle lit9 (constantly 0) (constantly 1)))))
      (is (= [:i :h :g :f :e :d :c :b :a] (:value (run-with-oracle lit9 (constantly 0) (constantly 362879))))))
    (testing "the JVM's order (M0 :order/map-literal-9) is some oracle's: the permutation of index 188433"
      (is (= [:e :g :c :h :b :d :f :i :a] (:value (run-with-oracle lit9 (constantly 0) (constantly 188433))))))
    (testing "hashOrder: a hashed collection iterates in its insertion order stably sorted by key positions"
      (let [ks [:k0 :k1 :k2 :k3 :k4 :k5 :k6 :k7 :k8]
            build (fn [ks] (list 'vec (list 'keys (list 'into {} (list 'map '(fn [k] [k 1]) (vec ks))))))
            pos (fn [order] (let [m (zipmap order (range))] (fn [t] (get m (cev/decode t) 0))))]
        (is (= ks (:value (run-with-oracle (build ks) (constantly 0) (constantly 0)))) "all at 0: insertion order")
        (is (= (reverse ks) (:value (run-with-oracle (build ks) (pos (reverse ks)) (constantly 0)))))
        (is (= (reverse ks) (:value (run-with-oracle (build (shuffle ks)) (pos (reverse ks)) (constantly 0))))
            "distinct positions: the order does not depend on the insertion history")
        (testing "a collision group keeps its insertion order"
          (let [p (fn [t] (if (#{:k3 :k4} (cev/decode t)) 0 1))]
            (is (= [:k4 :k3 :k0 :k1 :k2 :k5 :k6 :k7 :k8]
                   (:value (run-with-oracle (build [:k4 :k0 :k1 :k3 :k2 :k5 :k6 :k7 :k8]) p (constantly 0)))))))
        (is (true? (:value (run-with-oracle (list '= (list 'seq (build ks)) (list 'seq (build (reverse ks))))
                                            (pos ks) (constantly 0))))
            "§7.3 probe 16: equal maps built in different orders iterate alike under an injective oracle")))))

(deftest clj-core-run-is-monotone-in-fuel
  (clj-core-eval!)
  (let [s (session :jvm112)
        run-c (core/core-fn "CljCore.runC")
        forms ['((fn fact [n] (if (zero? n) 1 (* n (fact (dec n))))) 6)
               '(loop [i 0 acc []] (if (< i 4) (recur (inc i) (conj acc i)) acc))
               '(try (throw (ex-info "x" {:a 1})) (catch Exception e (ex-data e)) (finally 1))]
        r (java.util.Random. 2)]
    (doseq [f forms]
      (let [{:keys [tm defs]} (cev/translate s (list (list 'fn [] f)))
            [w st h a0 q out] (:config s)
            [a1 t1] ((core/core-fn "CljCore.stamp") a0 tm)
            c [w st h a1 q out t1]
            full (run-c (:H s) (:orc s) 100000 c)
            n (loop [k 0] (if (= 3 (nth (first (run-c (:H s) (:orc s) k c)) 0)) (recur (inc k)) k))]
        (is (= full (cev/run-move (:H s) (:orc s) 100000 c)) "the unfolded run is runC")
        (is (= [3] (first (run-c (:H s) (:orc s) (dec n) c))) "one move less is exhausted")
        (dotimes [_ 5]
          (let [k (+ n (.nextInt r 50))]
            (is (= full (run-c (:H s) (:orc s) k c)) (str "run with " k " >= " n " moves"))))))))
