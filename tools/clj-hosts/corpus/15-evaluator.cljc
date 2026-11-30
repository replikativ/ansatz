;; Evaluator probes for CljCore (modules/clj-core/doc/clj-core-design.md §7.3). S2 adds items 3, 7, 8 and 9:
;; forward references, recur positions, overlapping arities and apply, catch and finally; S3
;; items 2, 4, 5, 6 and 16: interning, redefinition, binding, with-redefs, hash-order consistency.
;; Probe format: see ../README.md.

{:section "7.3 forward references" :predict :S}
{:id :ev/forward-ref-rejected :form (fn [] probe-ev-undeclared)}
{:id :ev/use-before-def-in-form :form (do probe-ev-later (def probe-ev-later 1))}
{:id :ev/def-self-ref :setup [(def probe-ev-self (fn [] probe-ev-self))] :form (= probe-ev-self (probe-ev-self))}
{:id :ev/def-self-ref-inline :form (let [v (def probe-ev-self2 (fn [] probe-ev-self2))] (identical? @v (@v)))}
{:id :ev/declare-then-define :setup [(declare probe-ev-callee) (defn probe-ev-caller [] (probe-ev-callee)) (defn probe-ev-callee [] :callee)] :form (probe-ev-caller)}
{:id :ev/def-in-fn-interned :setup [(defn probe-ev-definer [] (def probe-ev-defined 7))] :form [(probe-ev-definer) probe-ev-defined]}

{:section "7.3 recur positions" :predict :S}
{:id :ev/recur-in-catch :form (loop [i 0] (try (throw (ex-info "x" {})) (catch #?(:clj Exception :cljs :default) e (if (< i 3) (recur (inc i)) i))))}
{:id :ev/recur-in-finally :form (loop [i 0] (try i (finally (when (< i 3) (recur (inc i))))))}
{:id :ev/loop-in-catch :form (try (throw (ex-info "x" {})) (catch #?(:clj Exception :cljs :default) e (loop [i 0] (if (< i 3) (recur (inc i)) i))))}
{:id :ev/loop-in-try-body :form (try (loop [i 0] (if (< i 3) (recur (inc i)) i)) (finally nil))}
{:id :ev/recur-through-letfn :form (letfn [(f [n acc] (if (zero? n) acc (recur (dec n) (conj acc n))))] (f 3 []))}
{:id :ev/recur-letfn-member :form (letfn [(f [n] (if (pos? n) (g (dec n)) :f)) (g [n] (if (pos? n) (recur (dec n)) :g))] [(f 3) (f 0)])}
{:id :ev/loop-sequential-bindings :form (loop [a 1 b a] (if (< b 3) (recur (inc a) (+ a b)) [a b]))}
{:id :ev/loop-shadow :form (let [x 10] (loop [x 1 y x] [x y]))}
{:id :ev/recur-in-nested-fn :form (loop [i 0] ((fn [j] (if (< j 3) (recur (inc j)) j)) i))}
{:id :ev/recur-in-let-init :form (loop [i 0] (let [j (recur 1)] j))}
{:id :ev/recur-in-if-test :form (loop [i 0] (if (recur 1) 1 2))}
{:id :ev/recur-in-recur-arg :form (loop [i 0] (recur (recur 1)))}
{:id :ev/recur-arity-of-fn :form ((fn ([] (recur 1)) ([x] x)))}
{:id :ev/recur-variadic-rest-as-seq :form ((fn [n & xs] (if (pos? n) (recur (dec n) (cons n xs)) xs)) 3)}

{:section "7.3 arities and apply" :predict :S}
{:id :ev/fixed-preferred :form (let [f (fn ([x] [:fixed x]) ([x & r] [:var x r]))] [(f 1) (f 1 2)])}
{:id :ev/variadic-zero-fixed :form (let [f (fn ([] :none) ([& r] [:var r]))] [(f) (f 1)])}
{:id :ev/fixed-above-variadic :form (fn ([x y] 1) ([x & r] 2))}
{:id :ev/two-variadic :form #?(:clj (fn ([& a] 1) ([x & r] 2)) :cljs :not-compiled)
 :note "cljs only warns, then emits a switch with two default clauses: node refuses the whole namespace, so the cljs form is a placeholder"}
{:id :ev/same-arity :form (fn ([x] 1) ([y] 2))}
{:id :ev/apply-0 :form (apply + [])}
{:id :ev/apply-1 :form (apply + 1 [])}
{:id :ev/apply-many :form (apply + 1 2 [3 4])}
{:id :ev/apply-list :form (apply list 1 2 [3])}
{:id :ev/apply-variadic-rest :form (apply (fn [a & r] [a r]) 1 [2 3])}
{:id :ev/apply-fixed :form (apply (fn [a b] [a b]) [1 2])}
{:id :ev/apply-arity-error :form (apply (fn [a] a) [1 2])}
{:id :ev/apply-five :form (apply vector 1 2 3 4 [5 6])}
{:id :ev/apply-nil :form (apply vector nil)}
{:id :ev/apply-var :form (apply #'+ 1 [2])}

{:section "7.3 catch and finally" :predict :S}
{:id :ev/catch-second-clause :form (try (throw (ex-info "x" {})) (catch #?(:clj ArithmeticException :cljs js/TypeError) e :first) (catch #?(:clj clojure.lang.ExceptionInfo :cljs ExceptionInfo) e :second))}
{:id :ev/catch-by-kind :form #?(:clj (try (inc 9223372036854775807) (catch IllegalArgumentException e :iae) (catch ArithmeticException e :arith))
                                :cljs (try (inc 1) (catch :default e :x)))}
{:id :ev/catch-binds-exception :form (try (throw (ex-info "m" {:k 2})) (catch #?(:clj clojure.lang.ExceptionInfo :cljs ExceptionInfo) e [(ex-message e) (ex-data e)]))}
{:id :ev/no-matching-catch :form (try (throw (ex-info "x" {:k 1})) (catch #?(:clj ArithmeticException :cljs js/TypeError) e :arith))}
{:id :ev/throw-in-handler-with-finally :form (try (try (throw (ex-info "a" {})) (catch #?(:clj Exception :cljs :default) e (throw (ex-info "b" {}))) (finally :ignored)) (catch #?(:clj Exception :cljs :default) e (ex-message e)))}
{:id :ev/finally-value-discarded :form (try (throw (ex-info "a" {})) (catch #?(:clj Exception :cljs :default) e :caught) (finally :fin))}
{:id :ev/throw-in-finally-replaces-value :form (try (try 1 (finally (throw (ex-info "fin" {})))) (catch #?(:clj Exception :cljs :default) e (ex-message e)))}
{:id :ev/throw-in-finally-replaces-throw :form (try (try (throw (ex-info "body" {})) (finally (throw (ex-info "fin" {})))) (catch #?(:clj Exception :cljs :default) e (ex-message e)))}
{:id :ev/uncaught-through-finally :form (try (throw (ex-info "x" {:k 1})) (finally 2))}
{:id :ev/catch-arity-exception :form (try ((fn [x] x)) (catch #?(:clj clojure.lang.ArityException :cljs :default) e :arity))}

{:section "7.3 vars, binding and redefinition" :predict :S}
{:id :ev/def-in-fn-bound-later :setup [(defn probe-ev-g [] (def probe-ev-h 1))]
 :form [(bound? #'probe-ev-h) (do (probe-ev-g) (bound? #'probe-ev-h))]}
{:id :ev/redefine-callee-in-activation :setup [(defn probe-ev-c [] 1)]
 :form (let [a (probe-ev-c)] (defn probe-ev-c [] 2) [a (probe-ev-c)])}
{:id :ev/redefine-callee-via-caller :setup [(defn probe-ev-c2 [] 1) (defn probe-ev-c2-caller [] (probe-ev-c2))]
 :form (let [a (probe-ev-c2-caller)] (def probe-ev-c2 (fn [] 2)) [a (probe-ev-c2-caller)])}
{:id :ev/binding-throw-through :setup [(def ^:dynamic *probe-ev-d* 1) (defn probe-ev-read [] *probe-ev-d*)]
 :form (try (binding [*probe-ev-d* 2] (throw (ex-info "x" {}))) (catch #?(:clj Exception :cljs :default) _ (probe-ev-read)))}
{:id :ev/binding-nested-same-var :form (binding [*probe-ev-d* 2] [(probe-ev-read) (binding [*probe-ev-d* 3] (probe-ev-read)) (probe-ev-read)])}
{:id :ev/set-after-inner-binding :form (binding [*probe-ev-d* 2] (binding [*probe-ev-d* 3] (set! *probe-ev-d* 4)) (probe-ev-read))}
{:id :ev/set-returns-value :form (binding [*probe-ev-d* 2] [(set! *probe-ev-d* 5) (probe-ev-read)])}
{:id :ev/binding-in-loop :form (loop [i 0 acc []] (if (< i 3) (recur (inc i) (conj acc (binding [*probe-ev-d* i] (probe-ev-read)))) acc))}
{:id :ev/with-redefs-restored-after-throw :setup [(defn probe-ev-r [] :orig)]
 :form [(try (with-redefs [probe-ev-r (fn [] :redef)] (throw (ex-info (str (probe-ev-r)) {}))) (catch #?(:clj Exception :cljs :default) e (ex-message e))) (probe-ev-r)]}
{:id :ev/with-redefs-value :form [(with-redefs [probe-ev-r (fn [] :redef)] (probe-ev-r)) (probe-ev-r)]}
{:id :ev/alter-var-root :setup [(def probe-ev-n 1)] :form [(alter-var-root #'probe-ev-n + 10) probe-ev-n]}
{:id :ev/alter-var-root-in-binding :form (binding [*probe-ev-d* 7] [(alter-var-root #'*probe-ev-d* inc) (probe-ev-read)])}

{:section "7.3 hash-order consistency" :predict :S}
{:id :ev/hord-same-seq-twice :form (let [m (into {} (map (fn [k] [k k]) (range 20)))] (= (vec (seq m)) (vec (seq m))))}
{:id :ev/hord-equal-maps-built-apart :form (let [m1 (into {} (map (fn [k] [k 1]) (range 20))) m2 (into {} (map (fn [k] [(- 19 k) 1]) (range 20)))] [(= m1 m2) (= (seq m1) (seq m2))])}
{:id :ev/hord-equal-sets-built-apart :form (let [s1 (into #{} (range 20)) s2 (into #{} (map (fn [k] (- 19 k)) (range 20)))] [(= s1 s2) (= (seq s1) (seq s2))])}
{:id :ev/hord-keys-vals-align :form (let [m (into {} (map (fn [k] [k (* 2 k)]) (range 20)))] (= (vec (map (fn [k] (* 2 k)) (keys m))) (vec (vals m))))}
