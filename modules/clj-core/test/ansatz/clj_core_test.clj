;   Copyright (c) 2026 Christian Weilbach. All rights reserved.
;   The use and distribution terms for this software are covered by the
;   Eclipse Public License 1.0 (http://opensource.org/licenses/eclipse-1.0.php)
;   which can be found in the file epl-v10.html at the root of this distribution.
;   By using this software in any fashion, you are agreeing to be bound by
;   the terms of this license.
;   You must not remove this notice, or any other, from this software.

(ns ansatz.clj-core-test
  "CljCore (ansatz.clj-core, doc/clj-core-design.md): S1b types, syntax operations and the
   embedding chain; S2 the evaluator, the loader and the front end; S3 state and the oracle;
   S4 map entries, the kinds of sequences and the model corpus gate; S4 stage 2 the library and
   the jvm113 profile.
   Moved from ansatz.clj-model-test with the module."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [clojure.edn :as edn]
            [clojure.string :as str]
            [ansatz.core :as a]
            [ansatz.fixtures :as fixtures]
            [ansatz.clj-model :as m]
            [ansatz.clj-core :as core]
            [ansatz.clj-core.causes :as causes]
            [ansatz.clj-core.embed :as emb]
            [ansatz.clj-core.eval :as cev]
            [ansatz.clj-core.front :as front]
            [ansatz.surface.data :as data]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.name :as name]))

(defn- setup [f]
  (binding [a/*verbose* false]
    (a/load-init!)
    (data/install-value-type!)
    (f)))

(use-fixtures :once fixtures/isolated-session setup)

(defn- run-op
  "Run the CljM model function `k` on EDN arguments: the result as EDN, or :none."
  [k & xs]
  (if-let [{v :some} (m/opt-value (apply (m/model-fn k) (map m/edn->cljv xs)))]
    (m/cljv->edn v)
    :none))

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
    (cond (:result o) (try (binding [cev/*host* p] (cev/with-heap (:heap o) (cev/result-value (:result o))))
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
   "CljCore.Allowed" "CljCore.hashSort" "CljCore.permOf" "CljCore.boundOut" "CljCore.quietOut" "CljCore.markDynAll"
   ;; S4b
   "CljCore.lzRes" "CljCore.hdSeq" "CljCore.hdFirst" "CljCore.hdRest" "CljCore.hdNext" "CljCore.spine"
   "CljCore.forcingOut" "CljCore.lazyStep" "CljCore.applyPrimL" "CljCore.realizedQPrim" "CljCore.cellWrites"
   ;; the indexed world and heap
   "CljCore.trieGet" "CljCore.trieSet" "CljCore.lookup" "CljCore.publish" "CljCore.intern" "CljCore.markDyn"
   "CljCore.hmGet" "CljCore.hmSet" "CljCore.heapGet" "CljCore.objGet" "CljCore.cellPut" "CljCore.objPut" "CljCore.heapSet"])

(deftest clj-core-evaluator-is-kernel-checked
  (clj-core-eval!)
  (doseq [n s2-defs]
    (let [^ansatz.kernel.ConstantInfo ci (env/lookup (a/env) (name/from-string n))]
      (is (and ci (.isDef ci)) n)))
  (doseq [n s2-theorems]
    (let [^ansatz.kernel.ConstantInfo ci (env/lookup (a/env) (name/from-string n))]
      (is (and ci (.isThm ci)) n)
      (is (empty? (get-in ((requiring-resolve 'ansatz.clj-model.proof/trust-report) (symbol n)) [:axioms :other])) n))))

;; The world and the heap are finite maps (a trie over a name's units, a trie over an id): they
;; answer as S3's list world and S4b's heap log did. The references below are those definitions
;; transcribed: a world is a list of [name cell] (first match; intern prepends, publish replaces
;; in place or appends, markDyn replaces), a heap a log of entries (the first entry of an id is
;; current; a store of a cell id prepends a cell entry; cell entries count the writes).
(deftest clj-core-world-and-heap-are-the-list-semantics
  (clj-core-eval!)
  (let [f #(core/core-fn (str "CljCore." %))
        some-val (requiring-resolve 'ansatz.codegen.lean-runtime/some-val)
        opt (fn [o] (when (some? o) (some-val o)))
        cell (fn [c] (when c [(opt (:root c)) (:stamp c) (:dynamic c)]))
        r (java.util.Random. 7)
        pick (fn [xs] (nth xs (.nextInt r (count xs))))]
    (testing "world: lookup after intern, publish, markDyn"
      (let [names (mapv #(apply list (map long %)) ["" "a" "ab" "b" "clojure.core/map" "clojure.core/mapcat" "clojure.core/ma"
                                                    "clojure.string/join" "clj-hosts.scratch/x" "clj-hosts.scratch/xs"])
            ref-lookup (fn [w g] (some (fn [[g2 c]] (when (= g g2) c)) w))
            ref-intern (fn [w g] (if (ref-lookup w g) w (cons [g [nil 0 false]] w)))
            ref-publish (fn [w g s v] (if (ref-lookup w g)
                                        (map (fn [[g2 c]] (if (= g g2) [g2 [v s (nth c 2)]] [g2 c])) w)
                                        (concat w [[g [v s false]]])))
            ref-mark (fn [w g] (map (fn [[g2 c]] (if (= g g2) [g2 [(nth c 0) (nth c 1) true]] [g2 c])) w))]
        (loop [i 0 w (nth ((f "config0") nil) 0) rw ()]
          (when (< i 400)
            (let [g (pick names)
                  [w2 rw2] (case (.nextInt r 3)
                             0 [((f "intern") w g) (ref-intern rw g)]
                             1 (let [v [0 [2 i]]] [((f "publish") w g i v) (ref-publish rw g i v)])
                             2 [((f "markDyn") w g) (ref-mark rw g)])]
              (doseq [g names]
                (is (= (ref-lookup rw2 g) (cell (opt ((f "lookup") w2 g)))) (str "lookup " (pr-str g) " after op " i)))
              (recur (inc i) w2 rw2))))))
    (testing "heap: cell and object reads, the write count"
      (let [ref-get (fn [log id] (some (fn [[k i & xs]] (when (and (= :cell k) (= i id)) (vec xs))) log))
            ref-obj (fn [log id] (some (fn [[k i o]] (when (and (= :obj k) (= i id)) o)) log))
            ref-writes (fn [log] (count (filter #(= :cell (first %)) log)))]
        (loop [i 0 h (nth ((f "config0") nil) 2) log () a 0]
          (when (< i 600)
            (let [ids (vec (range 0 (+ a 3)))
                  v [0 [2 i]]
                  o [0 [3 v] (even? i)]
                  [h2 log2 a2] (case (.nextInt r 5)
                                 ;; an allocation (after a gap of closure stamps)
                                 0 (let [id (+ a 1 (.nextInt r 40))] [((f "cellPut") h id (odd? i) v) (cons [:cell id (odd? i) v] log) id])
                                 1 (let [id (+ a 1 (.nextInt r 40))] [((f "objPut") h id o) (cons [:obj id o] log) id])
                                 ;; a new state of any id (an object, or a cell's id)
                                 2 (let [id (pick ids)] [((f "objPut") h id o) (cons [:obj id o] log) a])
                                 ;; a store to any id (a no-op unless it is a cell)
                                 (let [id (pick ids)]
                                   [((f "heapSet") h id v)
                                    (if-let [[vol] (ref-get log id)] (cons [:cell id vol v] log) log)
                                    a]))]
              (doseq [id (into (set (map second log2)) (repeatedly 8 #(.nextInt r (+ a2 3))))]
                (is (= (ref-get log2 id) (some-> (opt ((f "heapGet") h2 id)) vec)) (str "heapGet " id " after op " i))
                (is (= (ref-obj log2 id) (opt ((f "objGet") h2 id))) (str "objGet " id " after op " i)))
              (is (= (ref-writes log2) ((f "cellWrites") h2)) (str "cellWrites after op " i))
              (recur (inc i) h2 log2 a2))))))))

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
    (testing "no claim or outside CljCore where the model does not cover the form, with a cause"
      (doseq [f '[(.toString 1) (String. "a") (atom-s2) (set! *warn-on-reflection* true)
                  (dotimes [i 1] i) (binding [*out* nil] 1) 1N (with-redefs [inc dec] 1) (set! (.-x 1) 2)]]
        (let [r (tr f)]
          (is (or (:no-claim r) (:outside r) (:rejected r)) (pr-str f))
          (when-not (:rejected r) (is (causes/known? (:cause r)) (pr-str f r)))))
      (testing "the fragment boundary (D24): interop, BigInt constants, library redefinition are outside"
        (doseq [[f k] '[[(.toString 1) :outside/interop] [(String. "a") :outside/interop] [1N :outside/bigint]
                        [(with-redefs [inc dec] 1) :outside/library-redef] [(set! (.-x 1) 2) :outside/interop]
                        [(defrecord S2R [a]) :outside/record]]]
          (is (= k (:cause (tr f))) (pr-str f))
          (is (:outside (tr f)) (pr-str f)))))
    (testing "case (S4 stage 2): = against each constant; a duplicate constant is rejected"
      (is (:tm (tr '(case 1 1 :a))))
      (is (:rejected (tr '(case 1 1 :a 1 :b)))))
    (testing "loop* becomes a let and a self-application; a non-recurring loop just the let"
      (let [t (:tm (tr '(loop [i 0] (if (< i 3) (recur (inc i)) i))))]
        (is (= 11 (nth t 0)) "let_")
        (is (= 10 (nth (nth t 2) 0)) "app of the loop function"))
      (is (= [11 [0 [2 0]] [9 0]] (:tm (tr '(loop [i 0] i))))))
    (testing "defs are interned when analyzed"
      (is (= ["clj-core.s2-test/s2-def-a"] (:defs (tr '(let [v (def s2-def-a 1)] v))))))
    (testing "a ^:dynamic def is marked when analyzed; a later def without the flag is no claim"
      (is (= ["clj-core.s2-test/*s3-dyn*"] (:dyns (tr '(def ^:dynamic *s3-dyn* 1)))))
      (is (= :front/dynamic-dropped (:cause (tr '(def *s3-dyn* 2))))))
    (testing "outside the fragment (§1.1, D12, D24): primitive hints, ^:const, computed metadata"
      (doseq [f '[((fn [^double x] x) 1) ((fn ^long [x] x) 1.5) (fn [x] (let [^long y x] y)) (def ^:const s3-k 1)
                  ^{:k (throw (ex-info "m" {}))} [1 2] (let [f ^{:k (inc 1)} (fn [] 1)] (f))
                  (def ^{:k (inc 1)} s3-m 1)]]
        (is (:outside (tr f)) (pr-str f))
        (is (#{:outside/prim-hint :outside/const :outside/computed-meta} (:cause (tr f))) (pr-str f)))
      (is (= :outside/const (:cause (tr '(def s3-k 2)))) "a later def of a ^:const var")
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
    (is (= {:no-claim true :cause :js/arity} (model :js '((fn [x] x))))))
  (testing "js: chars are strings, longs only as safe integers, any value can be thrown"
    (is (= "a" (:value (model :js '(str \a)))))
    (is (= :js/number (:cause (model :js '(+ 9007199254740991 1)))))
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
    (testing "S4b: a lazy seq is realized at its demand site, where its effects and reads are claims"
      (is (= [[1 2] 2] (:value (model :jvm112 '(let [a (atom 0) s (map (fn [x] (swap! a inc) x) [1 2])] [(vec s) @a])))))
      (is (= [1 1] (:value (model :jvm112 '(let [s (binding [*s3d* 2] (map (fn [_] *s3d*) [1 2]))] (vec s)) :setup setup)))
          "the binding is the demand site's (the classic escape)")
      (is (= [2 3 4] (:value (model :jvm112 '(vec (map inc [1 2 3])))))))
    (testing "js profiles: set! at the root sets it, a non-dynamic var can be bound"
      (is (= 5 (:value (model :js '(do (set! *s3j* 5) *s3j*) :setup '[(def ^:dynamic *s3j* 1)]))))
      (is (= 2 (:value (model :js '(binding [s3j-static 2] s3j-static) :setup '[(def s3j-static 1)])))))))

;; ── CljCore S4b: laziness (doc/clj-core-design.md §10) ──────────────────────────────────────
;; The model's claim on each form against this JVM's Clojure 1.12 (the effects counted with an
;; atom, read after the demand), and claims it must make: forcing at the demand site, chunking,
;; infinite sources, the memo states.

(def ^:private s4b-forms
  '[(let [c (atom 0) s (map (fn [x] (swap! c inc) x) (list 1 2 3))] (first s) @c)
    (let [c (atom 0) s (map (fn [x] (swap! c inc) x) (list 1 2 3))] (next s) @c)
    (let [c (atom 0) s (map (fn [x] (swap! c inc) x) (range 100))] (first s) @c)
    (let [c (atom 0) s (map (fn [x] (swap! c inc) x) (vec (range 40)))] (nth s 33) @c)
    (let [c (atom 0) s (filter (fn [x] (swap! c inc) (> x 40)) (range 100))] (first s) @c)
    (let [c (atom 0) s (for [x (range 100) :when (do (swap! c inc) (odd? x))] x)] (first s) @c)
    (let [c (atom 0)] (doseq [x (range 40) :while (< x 3)] (swap! c inc)) @c)
    (let [c (atom 0) s (iterate (fn [x] (swap! c inc) (inc x)) 0)] [(nth s 5) (nth s 3) @c])
    (let [c (atom 0) s (lazy-seq (swap! c inc) [1 2])] (seq s) (first s) (count s) @c)
    (let [c (atom 0) s (map (fn [x] (swap! c inc) x) (list 1 2 3 4))] [(apply (fn [a & r] a) s) @c])
    (let [c (atom 0) s (map (fn [x] (swap! c inc) x) (list 1 2 3))] [(= s [9 9 9]) @c])
    (let [c (atom 0) s (map (fn [x] (swap! c inc) x) (list 1 2 3 4))] [(reduce (fn [a x] (if (= x 2) (reduced a) (+ a x))) 0 s) @c])
    (try (doall (map (fn [x] (throw (ex-info "f" {:x x}))) [1])) (catch Exception e (ex-data e)))
    (let [s (try (map (fn [x] (throw (ex-info "c" {}))) (list 1)) (catch Exception _ :caught))] (try (first s) (catch Exception _ :later)))
    (take 5 (range)) (take 3 (drop 10 (iterate inc 0))) (take 5 (cycle [1 2 3])) (take 2 (repeat :x))
    (letfn [(fib [a b] (lazy-seq (cons a (fib b (+ a b)))))] (nth (fib 0 1) 50))
    (partition 2 1 [1 2 3]) (partition-all 2 [1 2 3]) (partition-by odd? [1 3 2 4 5]) (distinct [1 2 1 3])
    (interpose :s [1 2 3]) (interleave [1 2] [:a :b :c]) (mapcat (fn [x] [x x]) [1 2]) (keep-indexed (fn [i x] (when (odd? i) x)) [:a :b :c])
    (drop-last 2 [1 2 3 4]) (take-nth 2 (range 7)) (drop-while odd? [1 3 4 5]) (take-while odd? [1 3 4 5])
    [(realized? (lazy-seq [1])) (let [s (lazy-seq [1])] (seq s) (realized? s)) (realized? (iterate inc 0))]
    [(chunked-seq? (seq [1 2])) (chunked-seq? (range 3)) (chunked-seq? (seq (subvec [1 2 3] 1)))]])

(deftest clj-core-s4b-laziness-agrees-with-clojure-1-12
  (clj-core-eval!)
  (doseq [f s4b-forms]
    (let [m (model :jvm112 f) h (host f)]
      (is (contains? m :value) (str "the model claims " (pr-str f) ": " (pr-str m)))
      (when (contains? m :value)
        (is (same-claim? (:value m) (:value h)) (str (pr-str f) "\n  model " (pr-str m) "\n  host " (pr-str h))))))
  (testing "an infinite result is observed up to 1000 items, as the harness does"
    (is (= 1001 (count (:value (model :jvm112 '(map inc (range))))))))
  (testing "js profiles: a small vector's seq is not chunked; conj does not force a LazySeq"
    (is (= 1 (:value (model :js '(let [c (atom 0) s (map (fn [x] (swap! c inc) x) [1 2 3])] (first s) @c)))))
    (is (= 0 (:value (model :js '(let [c (atom 0) s (map (fn [x] (swap! c inc) x) (list 1 2))] (conj s 0) @c)))))
    (is (= 1 (:value (model :jvm112 '(let [c (atom 0) s (map (fn [x] (swap! c inc) x) (list 1 2))] (conj s 0) @c))))))
  (testing "no claim: re-demand after a throw (D17)"
    (is (:no-claim (model :jvm112 '(let [s (lazy-seq (throw (ex-info "x" {})))] (try (seq s) (catch Exception _ nil)) (seq s)))))))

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

(deftest clj-core-s4-prims-agree-with-cljm
  ;; S4's term-level primitives against their CljM originals on closure-free inputs: map entries
  ;; (key, val, map-entry?, find, empty, count) exactly; the sequence kinds CljM has no
  ;; counterpart for (lazy seqs and Cons cells are CljM seqs) by `=`, with the same rule that a
  ;; term-level copy claims nothing where CljM claims nothing
  (clj-core-eval!)
  (let [prims (core/core-fn "CljCore.primsJvm")
        iotaM (core/core-fn "CljCore.iotaM")
        piM (core/core-fn "CljCore.piM")
        run (fn [op args] (let [res (prims (front/prim-op op) (apply list args))]
                            (case (long (nth res 0)) 0 {:value (cev/decode (nth res 1))} 1 :throws 2 :no-claim)))
        cljm (fn [k args] (let [vs (map piM args)]
                            (if (some nil? vs) :none
                                (if-let [{v :some} (m/opt-value (apply (m/model-fn k) vs))] (m/cljv->edn v) :none))))
        check (fn [same? op k args & {:keys [refines?]}]
                (let [term (run op args) want (cljm k args)]
                  (if (= :none want)
                    (when-not refines?
                      (is (not (map? term)) (str (name op) " " (pr-str args) ": the term-level copy claims " (pr-str term) " where CljM does not")))
                    (when (map? term)
                      (is (same? (:value term) want) (str (name op) " " (pr-str args) ": " (pr-str term) " vs CljM " (pr-str want)))))))
        tm (fn [x] (iotaM (m/edn->cljv x)))
        data [(first {:a 1}) (first {:a [1 2]}) [:a 1] [1 2 3] '(1 2) {:a 1 :b 2} #{1} nil 5 "s" :k [] {} ()]]
    (doseq [x data]
      (doseq [[op k] [[:key "CljM.key"] [:val "CljM.val"] [:mapEntryQ "CljM.mapEntryQ"] [:empty "CljM.empty"] [:count "CljM.count"]]]
        (check same-claim? op k [(tm x)]))
      (doseq [key [:a :b 0 1 2 -1 4294967296 [1] nil]]
        (check same-claim? :find "CljM.findV" [(tm x) (tm key)])))
    (testing "find gives a map entry"
      (is (map-entry? (:value (run :find [(tm {:a 1}) (tm :a)]))))
      (is (map-entry? (:value (run :find [(tm [7 8]) (tm 1)])))))
    (let [lazy (fn [xs] [1 [4] (apply list (map tm xs))])
          cons-on (fn [t xs] [1 [5 t] (apply list (map tm xs))])
          seqs [(lazy [1 2]) (lazy [1]) (lazy []) (cons-on [0] [1 2]) (cons-on [0] [1]) (cons-on [4] [1 2])
                (cons-on [2 nil] [1 2 3]) (cons-on [5 [0]] [1 2 3])]]
      (doseq [x seqs]
        (doseq [[op k] [[:seq "CljM.seq"] [:first "CljM.first"] [:next "CljM.next"] [:count "CljM.count"]]]
          (check = op k [x]))
        ;; the rest after the last item is the kind's (a Cons cell's tail, an empty lazy seq),
        ;; which CljM, with no such kinds, leaves open; the S4 host probes check it
        (check = :rest "CljM.rest" [x] :refines? true)
        (check = :cons "CljM.cons" [(tm 0) x])
        (check = :conj "CljM.conj1" [x (tm 0)])))))

(deftest clj-core-s4-stage2-prims-agree-with-cljm
  ;; S4 stage 2's term-level primitives against the CljM operations they re-implement, on
  ;; closure-free inputs: where both claim, the claims are equal (`=` for collections the term
  ;; level orders by insertion, CljM by its own rule). Where CljM claims nothing the term level
  ;; may claim (it refines CljM: maps of 9+ entries after dissoc stay hashed, strings outside the
  ;; BMP, keys compared by `=` rather than as scalars); the host probes check those claims.
  (clj-core-eval!)
  (let [prims (core/core-fn "CljCore.primsJvm")
        iotaM (core/core-fn "CljCore.iotaM")
        piM (core/core-fn "CljCore.piM")
        run (fn [op args] (let [res (prims (front/prim-op op) (apply list args))]
                            (case (long (nth res 0)) 0 {:value (cev/decode (nth res 1))} 1 :throws 2 :no-claim)))
        cljm (fn [k args] (let [vs (map piM args)]
                            (if (some nil? vs) :none
                                (if-let [{v :some} (m/opt-value (apply (m/model-fn k) vs))] (m/cljv->edn v) :none))))
        tm (fn [x] (iotaM (m/edn->cljv x)))
        check (fn [op k args]
                (let [term (run op args) want (cljm k args)]
                  (when (and (map? term) (not= :none want))
                    (is (= (:value term) want) (str (name op) " " (pr-str args) ": " (pr-str term) " vs CljM " (pr-str want))))))
        data [nil 0 1 -5 "" "ab" "a/b" "AbC" " \t" :k :a/b 'x 'a/b [] [1 2] '(1 2) {} {:a 1 :b 2} #{1 2} true]]
    (doseq [x data]
      (doseq [[op k] [[:keyword "CljM.keyword"] [:name "CljM.name"] [:upperCase "CljM.upperCase"]
                      [:lowerCase "CljM.lowerCase"] [:blankQ "CljM.blankQ"] [:sequentialQ "CljM.sequentialQ"]
                      [:charQ "CljM.charQ"] [:evenQ "CljM.evenQ"] [:oddQ "CljM.oddQ"]]]
        (check op k [(tm x)]))
      (doseq [y data]
        (doseq [[op k] [[:containsQ "CljM.containsQ"] [:dissoc "CljM.dissoc"] [:startsWithQ "CljM.startsWithQ"]
                        [:endsWithQ "CljM.endsWithQ"] [:includesQ "CljM.includesQ"] [:keyword2 "CljM.keyword2"]
                        [:max2 "CljM.max2"] [:min2 "CljM.min2"] [:subs "CljM.subs"] [:conj "CljM.conj1"]]]
          (check op k [(tm x) (tm y)]))))
    (doseq [s ["" "abc" "hello"] i [-1 0 1 2 5] j [0 1 3 6]]
      (check :subs3 "CljM.subs3" [(tm s) (tm i) (tm j)]))
    (testing "set: the items deduplicated, first kept"
      (doseq [xs [[] [1 2 1] [:a :b :a :c] ["x" "x"]]]
        (check :setOf "CljM.set" [(tm (seq xs))])))
    (testing "the JVM's long division and compare"
      (is (= {:value 3} (run :quot [(tm 7) (tm 2)])))
      (is (= {:value -1} (run :rem [(tm -7) (tm 2)])))
      (is (= {:value 1} (run :mod [(tm -7) (tm 2)])))
      (is (= {:value Long/MIN_VALUE} (run :quot [(tm Long/MIN_VALUE) (tm -1)])))
      (is (= :throws (run :quot [(tm 1) (tm 0)])))
      (is (= :no-claim (run :div [(tm 1) (tm 2)])) "a Ratio is out of scope")
      (is (= {:value -1} (run :compare [(tm "a") (tm "b")])))
      (is (= {:value -31} (run :compare [(tm "a") (tm "")])) "String.compareTo's difference")
      (is (= :throws (run :compare [(tm 1) (tm "a")]))))
    (testing "double comparisons by their bits"
      (is (= {:value true} (run :lt [(tm 1.5) (tm 2)])))
      (is (= {:value false} (run :lt [(tm ##NaN) (tm 2)])))
      (is (= {:value true} (run :numEq [(tm 0.0) (tm -0.0)])))
      (is (= {:value true} (run :zeroQ [(tm -0.0)])))
      (is (= :no-claim (run :lt [(tm 9007199254740993) (tm 1.0)])) "the JVM rounds the long"))))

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

;; ── CljCore S4: the model corpus gate (§7.2) ──────────────────────────────────────────────────

(def ^:private hosts-dir "../../tools/clj-hosts")

(defn- gate-profile?
  "Is `profile` (\"model-jvm112\") selected by CLJ_CORE_GATE_PROFILES (a comma list such as
   \"jvm112,js\"; unset or empty = all)? CI runs one profile per parallel job."
  [profile]
  (let [sel (some-> (System/getenv "CLJ_CORE_GATE_PROFILES") str/trim not-empty)]
    (or (nil? sel)
        (contains? (set (map #(str "model-" (str/replace (str/trim %) #"^model-" "")) (str/split sel #",")))
                   profile))))

(deftest ^:gate clj-core-model-corpus-gate
  ;; the harness's model corpus (tools/clj-hosts/model-corpus.edn: since S4 stage 2 the full M0
  ;; corpus but its hosts-only files) on the five profiles, each against its
  ;; host's committed claims (results/results.edn) with the runner's oracle search: no model-bug,
  ;; the verdict `bb cljcore-compare` reports
  (clj-core-eval!)
  (let [run-corpus (requiring-resolve 'clj-hosts.cljcore-runner/run-corpus)
        read-claims (requiring-resolve 'clj-hosts.cljcore-runner/read-claims)
        results-dir (requiring-resolve 'clj-hosts.cljcore-runner/*results-dir*)
        fuel (requiring-resolve 'clj-hosts.cljcore-runner/*fuel*)
        profiles @(requiring-resolve 'clj-hosts.verdict/profiles)
        verdict (requiring-resolve 'clj-hosts.verdict/verdict)
        cause (requiring-resolve 'clj-hosts.verdict/cause)
        verdict-causes @(requiring-resolve 'clj-hosts.verdict/causes)
        files (mapv #(str hosts-dir "/" %) (edn/read-string (slurp (str hosts-dir "/model-corpus.edn"))))]
    ;; 4M moves per form (the report's 50M would add minutes for two probes: a million-step loop,
    ;; a 5000-deep lazy nesting); exhausted is no claim
    (with-bindings {results-dir (str hosts-dir "/results") fuel 4000000}
      (doseq [{:keys [profile host] :as p} (filter (comp gate-profile? :profile) profiles)]
        (let [claims (read-claims host)
              bugs (atom [])
              unattributed (atom [])
              n (atom 0)
              t0 (System/nanoTime)]
          (run-corpus (subs profile (count "model-")) files
                      (fn [{:keys [id claim detail]}]
                        (swap! n inc)
                        (let [h (get claims id)
                              v (verdict p id claim h (:oracle detail))
                              k (cause v claim detail h)]
                          (when (= :model-bug v)
                            (swap! bugs conj [id claim h]))
                          ;; D23: every outside and no-claim verdict has a known cause
                          (when (and (#{:outside :no-claim} v) (not (or (causes/known? k) (contains? verdict-causes k))))
                            (swap! unattributed conj [id k])))))
          (println (format "clj-core-model-corpus-gate: %s, %d probes, %d model-bug, %d unattributed, %.0f s" profile @n (count @bugs)
                           (count @unattributed) (/ (- (System/nanoTime) t0) 1e9)))
          (flush)
          (is (< 3000 @n) (str profile ": the corpus ran"))
          (is (empty? @bugs) (str profile ": model-bug on " (count @bugs) " probes, e.g. " (pr-str (take 5 @bugs))))
          (is (empty? @unattributed) (str profile ": no claim without a cause on " (count @unattributed) " probes, e.g. "
                                          (pr-str (take 5 @unattributed)))))))))

;; ── No-claim causes (doc/clj-core-design.md §11, D23) ────────────────────────────────────────

(deftest clj-core-no-claim-causes
  (clj-core-eval!)
  (testing "CljCore.Why's constructors are the registry's, each with a known cause"
    (is (= causes/why-ctors @front/why-names))
    (doseq [k causes/why-ctors :when (not (#{:prim :named} k))]
      (is (causes/known? (causes/why-cause k)) (str k))))
  (testing "a no claim names the rule that declined"
    (doseq [[form k] '[[(let [s (lazy-seq (throw (ex-info "x" {})))] (try (seq s) (catch Exception _ nil)) (seq s)) :lazy/failed]
                       [(/ 1 2) :num/ratio]
                       [(+ 1.5 1) :num/inexact]
                       [(sort (fn [a b] 1) [3 1 2]) :sort/comparator]
                       [(into [] (map inc) [1]) :lib/transducer]
                       [(println 1) :output]
                       [(count (range)) :lazy/infinite]
                       [(str (map inc [1])) :lazy/jvm-str]
                       [(keys [[1 2]]) :lib/keys-of-non-map]]]
      (is (= k (:cause (model :jvm112 form))) (pr-str form))))
  (testing "a primitive table names the primitive that declined"
    (is (= :prim/key (:cause (model :jvm112 '(key 1)))))))

;; ── D26: transients, multimethods, float? ──────────────────────────────────────────────────

(deftest clj-core-library-d26
  (clj-core-eval!)
  (testing "transients: copy on write; after persistent! IllegalAccessError; a stale one no claim"
    (is (= [1 2] (:value (model :jvm112 '(persistent! (conj! (conj! (transient []) 1) 2))))))
    (is (= {:a 1 :b 2} (:value (model :jvm112 '(persistent! (assoc! (transient {}) :a 1 :b 2))))))
    (is (:thrown (model :jvm112 '(let [t (transient [])] (persistent! t) (conj! t 1)))))
    (is (= :error (:value (model :jvm112 '(let [t (transient [])] (persistent! t)
                                             (try (conj! t 1) (catch Exception _ :exception) (catch Throwable _ :error)))))))
    (is (= :transient/stale (:cause (model :jvm112 '(let [t (transient [])] (conj! t 1) (persistent! t))))))
    (is (= :identity/data (:cause (model :jvm112 '(let [t (transient [])] (identical? t (conj! t 1))))))))
  (testing "multimethods: dispatch by =, the :default method, no method; hierarchies no claim"
    (let [setup '[(defmulti d26-mm :k) (defmethod d26-mm :a [_] :a) (defmethod d26-mm :default [_] :d)]]
      (is (= [:a :d] (:value (model :jvm112 '[(d26-mm {:k :a}) (d26-mm {})] :setup setup))))
      (is (= :multi/hierarchy (:cause (model :jvm112 '(d26-mm {:k :x/y}) :setup setup))))
      (is (false? (:value (model :jvm112 '(fn? d26-mm) :setup setup))) "a MultiFn is no fn?"))
    (is (:thrown (model :jvm112 '(d26-mm2 3) :setup '[(defmulti d26-mm2 identity) (defmethod d26-mm2 1 [_] :one)]))))
  (testing "float? and double?: a double on the JVM, any number on the js profiles"
    (is (= [true false false] (:value (model :jvm112 '[(float? 1.5) (float? 1) (double? nil)]))))
    (is (= [true true false] (:value (model :js '[(float? 1) (double? 2) (float? nil)]))))))
