;; §3.1 Evaluation — special forms, evaluation order, truthiness, vars, binding, macros.
;; Probe format: see ../README.md. A map with :section sets :section/:predict for the probes
;; after it; :predict is the report's class (:S shared, :H host-dependent, :U unspecified).

{:section "3.1 special forms core" :predict :S}
{:id :eval/quote :form (quote (a b [c]))}
{:id :eval/if-do :form (if true (do 1 2) 3)}
{:id :eval/let-shadow :form (let [x 1 x (inc x) y x] [x y])}
{:id :eval/loop-recur :form (loop [i 0 acc []] (if (< i 5) (recur (inc i) (conj acc i)) acc))}
{:id :eval/loop-recur-million :form (loop [i 0] (if (< i 1000000) (recur (inc i)) i))}
{:id :eval/fn-named-self :form ((fn fact [n] (if (zero? n) 1 (* n (fact (dec n))))) 10)}
{:id :eval/fn-multi-arity :form (let [f (fn ([] :zero) ([x] [:one x]) ([x y & more] [:many x y more]))] [(f) (f 1) (f 1 2) (f 1 2 3 4)])}
{:id :eval/fn-variadic-empty-rest :form ((fn [a & r] [a r]) 1)}
{:id :eval/fn-variadic-rest-seq :form ((fn [& r] [(seq? r) (vector? r) r]) 1 2)}
{:id :eval/fn-recur-variadic :form ((fn f [acc & xs] (if xs (recur (+ acc (first xs)) (next xs)) acc)) 0 1 2 3)}
{:id :eval/letfn-mutual :form (letfn [(ev? [n] (if (zero? n) true (od? (dec n)))) (od? [n] (if (zero? n) false (ev? (dec n))))] [(ev? 10) (od? 7)])}
{:id :eval/closure-capture :form (let [fs (mapv (fn [i] (fn [] i)) (range 3))] (mapv (fn [f] (f)) fs))}
{:id :eval/def-returns-var :form (let [v (def probe-def-1 3)] [(var? v) probe-def-1])}
{:id :eval/var-deref :setup [(def probe-def-2 41)] :form (inc @(var probe-def-2))}
{:id :eval/var-call :form (#'inc 1)}
{:id :eval/throw-ex-info :form (throw (ex-info "boom" {:k 1}))}
{:id :eval/try-catch-ex-info :form (try (throw (ex-info "boom" {:k 1})) (catch #?(:clj Exception :cljs :default) e [(ex-message e) (ex-data e)]))}
{:id :eval/try-finally-value :form (try 1 (finally 2))}
{:id :eval/try-finally-order :form (let [l (atom [])] (try (try (swap! l conj :body) (throw (ex-info "x" {})) (finally (swap! l conj :finally))) (catch #?(:clj Exception :cljs :default) _ (swap! l conj :catch))) @l)}
{:id :eval/try-catch-class :form (try (throw (ex-info "x" {:a 1})) (catch #?(:clj clojure.lang.ExceptionInfo :cljs ExceptionInfo) e (ex-data e)))}
{:id :eval/finally-output :form (try (println "a") (finally (println "b")))}
{:id :eval/recur-across-try :form (loop [i 0] (try (if (< i 3) (recur (inc i)) i)))}
{:id :eval/recur-non-tail :form (loop [i 0] (inc (recur i)))}
{:id :eval/recur-arity-mismatch :form (loop [i 0] (if (< i 3) (recur) i))}

{:section "3.1 argument and let evaluation order" :predict :S}
{:id :order/fn-position-first :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] [((t :f vector) (t :a 1) (t :b 2) (t :c 3)) @l])}
{:id :order/nested-args :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] [((t :f +) ((t :g -) (t :a 1) (t :b 2)) (t :c 3)) @l])}
{:id :order/let-bindings :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] (let [a (t :a 1) b (t :b 2) c (t :c 3)] [a b c @l]))}
{:id :order/vector-literal :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] [[(t :a 1) (t :b 2) (t :c 3) (t :d 4) (t :e 5)] @l])}
{:id :order/map-literal-3 :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] [{:a (t :a 1) :b (t :b 2) :c (t :c 3)} @l])}
{:id :order/map-literal-keys-3 :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] [{(t :ka :a) (t :va 1) (t :kb :b) (t :vb 2)} @l])}
{:id :order/apply :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] [(apply (t :f +) (t :a 1) [(t :b 2)]) @l])}
{:id :order/str-args :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] [(str (t :a "x") (t :b "y")) @l])}
{:id :order/do :form (let [l (atom [])] (do (swap! l conj 1) (swap! l conj 2)) @l)}
{:id :order/and-or-short-circuit :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] [(and (t :a 1) (t :b nil) (t :c 3)) (or (t :d nil) (t :e 2) (t :f 3)) @l])}
{:id :order/if-one-branch :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] [(if (t :test true) (t :then 1) (t :else 2)) @l])}
{:id :order/case-one-branch :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] [(case (t :test 2) 1 (t :one 1) 2 (t :two 2) (t :default 3)) @l])}
{:id :order/doseq-nested :form (let [l (atom [])] (doseq [x [1 2] y [:a :b]] (swap! l conj [x y])) @l)}
{:id :order/for-is-lazy :form (let [l (atom [])] (for [x [1 2]] (swap! l conj x)) @l)}
{:id :order/hash-map-fn-args :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] [(hash-map (t :ka :a) (t :va 1) (t :kb :b) (t :vb 2)) @l])}
{:id :order/hash-set-fn-args :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] [(hash-set (t :a 1) (t :b 2)) @l])}
{:id :order/array-map-fn-args :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] [(array-map (t :ka :a) (t :va 1) (t :kb :b) (t :vb 2)) @l])}
{:id :order/vector-fn-args :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] [(vector (t :a 1) (t :b 2) (t :c 3)) @l])}
{:id :order/list-fn-args :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] [(list (t :a 1) (t :b 2) (t :c 3)) @l])}
{:id :order/assoc-fn-args :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] [(assoc {} (t :ka :a) (t :va 1) (t :kb :b) (t :vb 2)) @l])}

{:section "3.1 map/set literal evaluation order (9+ entries)" :predict :U}
{:id :order/map-literal-8 :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] (do {:a (t :a 1) :b (t :b 2) :c (t :c 3) :d (t :d 4) :e (t :e 5) :f (t :f 6) :g (t :g 7) :h (t :h 8)} @l))}
{:id :order/map-literal-9 :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] (do {:a (t :a 1) :b (t :b 2) :c (t :c 3) :d (t :d 4) :e (t :e 5) :f (t :f 6) :g (t :g 7) :h (t :h 8) :i (t :i 9)} @l))}
{:id :order/map-literal-12 :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] (do {:a (t :a 1) :b (t :b 2) :c (t :c 3) :d (t :d 4) :e (t :e 5) :f (t :f 6) :g (t :g 7) :h (t :h 8) :i (t :i 9) :j (t :j 10) :k (t :k 11) :l (t :l 12)} @l))}
{:id :order/map-literal-9-int-keys :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] (do {1 (t 1 1) 2 (t 2 2) 3 (t 3 3) 4 (t 4 4) 5 (t 5 5) 6 (t 6 6) 7 (t 7 7) 8 (t 8 8) 9 (t 9 9)} @l))}
{:id :order/set-literal-9 :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] (do #{(t :a 1) (t :b 2) (t :c 3) (t :d 4) (t :e 5) (t :f 6) (t :g 7) (t :h 8) (t :i 9)} @l))}
{:id :order/set-literal-3 :form (let [l (atom []) t (fn [k v] (swap! l conj k) v)] (do #{(t :a 1) (t :b 2) (t :c 3)} @l))}

{:section "3.1 truthiness" :predict :S}
{:id :truth/values :form (mapv (fn [x] (if x :t :f)) [nil false true 0 0.0 "" [] () {} #{} ##NaN :a])}
{:id :truth/boolean-fn :form (mapv boolean [nil false 0 "" ()])}
{:id :truth/boxed-false-object :predict :U :note "JVM `if` tests identity against Boolean/FALSE (Compiler.java:3244); JS tests !== false: a boxed false object is truthy on both."
 :form (if #?(:clj (Boolean. false) :cljs (js/Boolean. false)) :then :else)}
{:id :truth/boxed-false-equal :predict :U :form (= false #?(:clj (Boolean. false) :cljs (js/Boolean. false)))}

{:section "3.1 arity errors" :predict nil}
{:id :arity/too-few :form ((fn [x] x))}
{:id :arity/too-many :form ((fn [x] x) 1 2)}
{:id :arity/core-too-many :form (inc 1 2)}
{:id :arity/multi-no-match :form ((fn ([x] x) ([x y] y)) 1 2 3)}
{:id :arity/keyword-call-3 :form (:a {:a 1} 2 3)}

{:section "3.1 case" :predict :S}
{:id :case/long-double :note "(case 1.0 1 …): hash and category differ on the JVM" :predict :H :form [(case 1.0 1 :long :none) (case 1 1.0 :double :none)]}
{:id :case/vector-list :form [(case (list 1 2) [1 2] :vec :none) (case [1 2] (quote (1 2)) :quoted-list :none)]}
{:id :case/vector-test-list-value :form (case (list 1 2) [1 2] :vec :none)}
{:id :case/list-test-vector-value :form (case [1 2] (quote (1 2)) :quoted-list :none)}
{:id :case/vector-test-vector-value :form (case [1 2] [1 2] :vec :none)}
{:id :case/char-vs-string :predict :H :form (case "a" \a :char-test "a" :string-test :none)}
{:id :case/symbol :form (case (quote a) a :sym :none)}
{:id :case/grouped :form (mapv (fn [x] (case x (1 2) :low (3 4) :mid :none)) [1 3 5])}
{:id :case/nil-test :form (case nil nil :nil :none)}
{:id :case/no-match :form (case 3 1 :a 2 :b)}
{:id :case/duplicate-test :form (case 1 1 :a 1 :b)}
{:id :case/many-ints :form (mapv (fn [x] (case x 0 :a 1 :b 2 :c 3 :d 4 :e 5 :f 6 :g 7 :h 8 :i 9 :j 100 :k -1 :l :none)) [0 9 100 -1 50])}
{:id :case/many-keywords :form (mapv (fn [x] (case x :a 1 :b 2 :c 3 :d 4 :e 5 :f 6 :g 7 :h 8 :i 9 :none)) [:a :i :z])}
{:id :case/bigint-long :predict nil :form [(case 1N 1 :long :none) (case 1 1N :bigint :none)]}
{:id :case/hash-collision :note "\"Aa\" and \"BB\" have equal Java String.hashCode" :form (mapv (fn [x] (case x "Aa" :aa "BB" :bb :none)) ["Aa" "BB" "C"])}

{:section "3.1 vars and dynamic binding" :predict :S}
{:id :dyn/binding-basic :setup [(def ^:dynamic *probe-dyn* 1) (defn probe-read-dyn [] *probe-dyn*)]
 :form [(probe-read-dyn) (binding [*probe-dyn* 2] [(probe-read-dyn) (binding [*probe-dyn* 3] (probe-read-dyn)) (probe-read-dyn)]) (probe-read-dyn)]}
{:id :dyn/binding-not-captured :form (let [f (binding [*probe-dyn* 2] (fn [] *probe-dyn*))] (f))}
{:id :dyn/lazy-escapes-binding :form (let [s (binding [*probe-dyn* 2] (map (fn [_] *probe-dyn*) [1 2]))] (vec s))}
{:id :dyn/set-bang-inside-binding :form (binding [*probe-dyn* 2] (set! *probe-dyn* 3) (probe-read-dyn))}
{:id :dyn/set-bang-root :predict :H :form (do (set! *probe-dyn* 5) *probe-dyn*)}
{:id :dyn/binding-non-dynamic :predict nil :setup [(def probe-static 1)] :form (binding [probe-static 2] probe-static)}
{:id :dyn/with-redefs :form [(with-redefs [probe-static 9] probe-static) probe-static]}
{:id :dyn/late-binding-1 :setup [(defn probe-callee [] 1) (defn probe-caller [] (probe-callee))] :form (probe-caller)}
{:id :dyn/late-binding-2 :note "redefinition is seen by an earlier caller (no direct linking)" :setup [(defn probe-callee [] 2)] :form (probe-caller)}
{:id :dyn/unbound-var :predict nil :setup [(def probe-unbound)] :form probe-unbound}
{:id :dyn/bound-fn :predict :H :form (let [f (binding [*probe-dyn* 2] (bound-fn [] *probe-dyn*))] (f))}
{:id :dyn/var-meta-dynamic :form (boolean (:dynamic (meta (var *probe-dyn*))))}
{:id :dyn/defonce :setup [(defonce probe-once 1) (defonce probe-once 2)] :form probe-once}

{:section "3.1 macroexpansion" :predict :S :note "the phase is shared; the text of core expansions is host-specific"}
{:id :macro/expand-when :predict :H :note "compared as printed text" :form (pr-str (macroexpand-1 (quote (when a b c))))}
{:id :macro/expand-thread :form (pr-str (macroexpand (quote (-> a (b c) d))))}
{:id :macro/expand-thread-list? :predict nil :note "the concrete type of an expansion" :form (list? (macroexpand (quote (-> a (b c) d))))}
{:id :macro/expand-cond :predict :H :form (pr-str (macroexpand-1 (quote (cond a b :else c))))}
{:id :macro/threading :form [(-> 1 inc (* 2)) (->> [1 2] (map inc) (reduce +)) (cond-> 1 true inc false (* 10)) (as-> 1 x (+ x 1) (* x 3)) (some-> {:a {:b 1}} :a :b inc)]}
{:id :macro/when-let-if-let :form [(when-let [x (first [1])] x) (if-let [x (first [])] x :none) (when-some [x false] [x]) (if-some [x nil] x :none)]}
{:id :macro/condp :form [(condp = 2 1 :a 2 :b :c) (condp some [1 2] #{0} :zero #{2} :>> inc :none)]}
{:id :macro/dotimes :form (let [l (atom [])] (dotimes [i 3] (swap! l conj i)) @l)}
{:id :macro/while :form (let [a (atom 0)] (while (< @a 5) (swap! a inc)) @a)}
{:id :macro/syntax-quote :predict nil :form (quote `(a ~(+ 1 2) ~@[3 4] map))}
{:id :macro/gensym-shape :form (let [g (gensym "p")] [(symbol? g) (clojure.string/starts-with? (name g) "p")])}
{:id :macro/destructure-map :form (let [{:keys [a b] :or {b 5} :as all} {:a 1}] [a b all])}
{:id :macro/destructure-seq :form (let [[a b & r :as all] (list 1 2 3 4)] [a b r all])}
{:id :macro/destructure-kwargs :form ((fn [& {:keys [a b]}] [a b]) :a 1 :b 2)}
{:id :macro/destructure-kwargs-trailing-map :form ((fn [& {:keys [a b]}] [a b]) :a 1 {:b 2})}
{:id :macro/destructure-nested :form (let [{[x y] :p {:keys [z]} :q} {:p [1 2] :q {:z 3}}] [x y z])}
{:id :macro/destructure-strs-syms :form (let [{:strs [a] :syms [b]} {"a" 1 (quote b) 2}] [a b])}
{:id :macro/destructure-namespaced :form (let [{:keys [x/a] :x/keys [b]} {:x/a 1 :x/b 2}] [a b])}
