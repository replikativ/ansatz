(ns ansatz.codegen-value-test
  "Kernel data as runtime values (ansatz.codegen.value): large closed literals are decoded, not
   compiled (gap 29), and the signature-directed differential lane checks functions over
   structures and inductives without a malli schema (gap 28)."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [ansatz.core :as a]
            [ansatz.fixtures :as fixtures]
            [ansatz.clj-check :as cc]
            [ansatz.codegen :as cg]
            [ansatz.codegen.value :as value]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.expr :as e]
            [ansatz.kernel.name :as name]
            [ansatz.malli :as am]))

(def ^:private this-ns 'ansatz.codegen-value-test)

(defn- define!
  "Evaluate a definition in this namespace (fixtures and tests run with another *ns*)."
  [form]
  (binding [*ns* (the-ns this-ns) a/*verbose* false] (eval form)))

(defn- defined [sym] @(ns-resolve this-ns sym))

(def ^:private definitions
  '[(ansatz.core/structure GvRow [] (id Nat) (tags (List Nat)) (open Bool))
    (ansatz.core/inductive GvItem [] (none) (write [x Nat] [v Nat]) (batch [xs (List Nat)]))
    (ansatz.core/inductive GvColor [] (red) (green) (blue))
    (ansatz.core/inductive GvMaybe [] (nothing) (just [n Nat]))
    (ansatz.core/inductive GvTree [] (leaf) (node [l GvTree] [v Nat] [r GvTree]))
    (ansatz.core/structure GvWorld []
                           (rows (List GvRow)) (items (List GvItem)) (color GvColor) (best (Option Int)) (next Nat))

    (ansatz.core/defn gv-weight [it :- GvItem] Nat
      (match it (none) 0 (write x v) (+ x v) (batch xs) (gv-len xs)))
    (ansatz.core/defn gv-bump [r :- GvRow] GvRow
      (GvRow.mk (+ (:id r) 1) (List.cons Nat (:id r) (:tags r)) (not (:open r))))
    (ansatz.core/defn gv-step [w :- GvWorld, it :- GvItem] GvWorld
      (GvWorld.mk (:rows w) (List.cons GvItem it (:items w)) (:color w) (:best w)
                  (+ (:next w) (gv-weight it))))
    (ansatz.core/defn gv-bumps [rs :- (List GvRow)] (List GvRow)
      (match rs nil (List.nil GvRow) (cons h t) (List.cons GvRow (gv-bump h) (gv-bumps t))))
    (ansatz.core/defn gv-next [c :- GvColor] GvColor
      (match c red GvColor.green green GvColor.blue blue GvColor.red))
    (ansatz.core/defn gv-just [m :- GvMaybe, k :- Nat] GvMaybe
      (match m (nothing) (GvMaybe.just k) (just n) (GvMaybe.just (+ n k))))
    (ansatz.core/defn gv-sum [t :- GvTree] Nat
      (match t leaf 0 (node l v r) (+ v (+ (gv-sum l) (gv-sum r)))))
    (ansatz.core/defn gv-mirror [t :- GvTree] GvTree
      (match t leaf GvTree.leaf (node l v r) (GvTree.node (gv-mirror r) v (gv-mirror l))))

    ;; closed data constants: decoded, not compiled
    (ansatz.core/defn gv-rows [] (List GvRow)
      (List.cons GvRow (GvRow.mk 1 (List.cons Nat 7 (List.nil Nat)) true)
                 (List.cons GvRow (GvRow.mk 2 (List.nil Nat) false) (List.nil GvRow))))
    (ansatz.core/defn gv-items [] (List GvItem)
      (List.cons GvItem GvItem.none
                 (List.cons GvItem (GvItem.write 3 4)
                            (List.cons GvItem (GvItem.batch (List.cons Nat 1 (List.nil Nat)))
                                       (List.nil GvItem)))))
    ;; refers to the constants above by name: their runtime values are reused
    (ansatz.core/defn gv-world [] GvWorld
      (GvWorld.mk gv-rows gv-items GvColor.blue (Option.some Int -3) 5))
    (ansatz.core/defn gv-tree [] GvTree
      (GvTree.node (GvTree.node GvTree.leaf 1 GvTree.leaf) 2 GvTree.leaf))
    (ansatz.core/defn gv-colors [] (List GvColor)
      (List.cons GvColor GvColor.red (List.cons GvColor GvColor.green (List.nil GvColor))))])

(defn- lit
  "An explicit right-nested `List.cons Nat` spine of n elements (n-1 … 0), as generated code
   writes it."
  [n]
  (reduce (fn [t x] (list 'List.cons 'Nat x t)) '(List.nil Nat) (range n)))

(defn- init-once [f]
  (binding [a/*verbose* false]
    (a/load-init!)
    (define! '(ansatz.core/defn gv-len [xs :- (List Nat)] Nat
                (match xs nil 0 (cons h t) (+ 1 (gv-len t)))))
    (doseq [d definitions] (define! d))
    (f)))

(use-fixtures :once fixtures/isolated-session init-once)

(defn- kernel-value [cname]
  (.value ^ansatz.kernel.ConstantInfo (env/lookup! (a/env) (name/from-string cname))))

(defn- compiled
  "What codegen produces for the definition's body (the path a data value no longer takes)."
  [cname]
  (eval (cg/ansatz->clj (a/env) (kernel-value cname) [])))

;; ── Gap 29: closed literals are decoded ─────────────────────────────────────────────────

(deftest large-closed-literals-define
  (doseq [n [2000 10000]]
    (testing (str n " elements")
      (let [sym (symbol (str "gv-big" n))]
        (define! `(ansatz.core/defn ~sym [] (~'List ~'Nat) ~(lit n)))
        (let [v (defined sym)]
          (is (= (reverse (range n)) v))
          (is (= n (count v)))
          (is (env/lookup (a/env) (name/from-string (str sym))) "kernel-checked into the env"))))))

(deftest large-vector-literal-defines
  (define! `(ansatz.core/defn ~'gv-vec300 [] (~'List ~'Nat) ~(vec (range 300))))
  (is (= (range 300) (defined 'gv-vec300)))
  (testing "an untyped literal (an argument) keeps its nested conses"
    (define! `(ansatz.core/defn ~'gv-rev100 [] (~'List ~'Nat) (~'List.reverse ~'Nat ~(vec (range 100)))))
    (is (= (reverse (range 100)) (defined 'gv-rev100)))))

(deftest closed-data-values-agree-with-codegen
  (doseq [sym ['gv-rows 'gv-items 'gv-world 'gv-tree 'gv-colors]]
    (testing (str sym)
      (let [cname (str sym)
            d (value/type-desc (a/env) (.type ^ansatz.kernel.ConstantInfo
                                        (env/lookup! (a/env) (name/from-string cname))))]
        (is (value/codec? d) (pr-str d))
        (is (some? (value/closed-data-value (a/env) (.type ^ansatz.kernel.ConstantInfo
                                                     (env/lookup! (a/env) (name/from-string cname)))
                                            (kernel-value cname)))
            "a data constant takes the decoding path")
        (is (value/same? d (compiled cname) (defined sym)) "decoded value = codegen's value")
        (is (= (compiled cname) (defined sym)))
        ;; the codec round-trips the value through a kernel term
        (is (value/same? d (defined sym)
                         (value/kernel->runtime (a/env) (value/whnf-normalizer (a/env)) d
                                                (value/runtime->kernel d (defined sym)))))))))

(deftest a-computed-constant-is-still-compiled
  (define! '(ansatz.core/defn gv-computed [] Nat (gv-weight (GvItem.write 2 3))))
  (is (= 5 (defined 'gv-computed)))
  (is (nil? (value/closed-data-value (a/env) (.type ^ansatz.kernel.ConstantInfo
                                              (env/lookup! (a/env) (name/from-string "gv-computed")))
                                     (kernel-value "gv-computed")))))

(deftest codec-built-constants-and-statements
  ;; a runtime value enters the kernel as a term: as a definition body (no surface spelling
  ;; of the value) and inside a theorem statement
  (let [w (defined 'gv-world)
        f (a/define-verified 'gv-world-copy [] 'GvWorld (value/encode (a/env) "GvWorld" w))]
    (is (= w f))
    (a/prove-theorem 'gv-weight-write [] (list '= 'Nat (list 'gv-weight (value/encode (a/env) "GvItem" [1 3 4])) 7)
                     '[(rfl)])
    (is (env/lookup (a/env) (name/from-string "gv-weight-write")))))

;; ── Gap 28: the signature-directed differential lane ────────────────────────────────────

(deftest descriptors-cover-structures-and-inductives
  (let [{:keys [params ret]} (cc/signature (a/env) "gv-step")]
    (is (= :struct (first (first params))))
    (is (= :inductive (first (second params))))
    (is (= ret (first params)))
    (is (every? value/codec? (conj params ret))))
  (is (= [:rec "GvTree"] (-> (cc/type-desc (a/env) (e/const' (name/from-string "GvTree") [])) (nth 2) second :fields first))))

(deftest lane-agrees-on-structures-inductives-and-lists
  (doseq [f ['gv-weight 'gv-bump 'gv-step 'gv-bumps 'gv-next 'gv-just 'gv-sum 'gv-mirror]]
    (testing (str f)
      (let [r (cc/check-verified! (ns-resolve this-ns f) :runs 15)]
        (is (pos? (:ok r)))
        (is (= (:runs r) (:ok r)))))))

(deftest lane-takes-caller-inputs
  (let [world ((resolve 'ansatz.codegen-value-test/->GvWorld) nil nil nil nil 0)
        r (cc/check-verified! (ns-resolve this-ns 'gv-step) :runs 0
                              :inputs [[world [1 3 4]]])]
    (is (pos? (:ok r)))))

(deftest a-wrong-runtime-is-a-divergence
  (let [ex (try (cc/check-verified! (fn [r] (assoc r :id 0)) :kernel-name "gv-bump" :runs 5)
                nil
                (catch clojure.lang.ExceptionInfo ex ex))]
    (is (some? ex))
    (is (re-find #"DIFFERENTIAL DIVERGENCE" (ex-message ex)))
    (is (= "gv-bump" (:fn (ex-data ex))))))

(deftest malli-check-verified-falls-back-to-the-signature
  (is (pos? (:ok (am/check-verified! this-ns 'gv-weight :runs 5)))))
