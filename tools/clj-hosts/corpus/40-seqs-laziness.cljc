;; §3.4 Seqs and laziness — meaning, realization granularity (chunking), rest/next, exceptions
;; from realization.

{:section "3.4 lazy seq meaning for pure thunks" :predict :S}
{:id :lazy/basic :form [(take 3 (iterate inc 0)) (take 3 (repeat :a)) (take 5 (cycle [1 2])) (nth (iterate inc 0) 1000) (take 3 (drop 5 (range)))]}
{:id :lazy/lazy-seq-fn :form (letfn [(nat [n] (lazy-seq (cons n (nat (inc n)))))] (take 3 (nat 0)))}
{:id :lazy/unrealized :form (let [c (atom 0) s (map (fn [x] (swap! c inc) x) (range 10))] [@c (realized? s)])}
{:id :lazy/realized-after-first :form (let [s (map inc [1 2 3])] (first s) (realized? s))}
{:id :lazy/empty-lazy :form [(seq (lazy-seq nil)) (empty? (lazy-seq nil)) (= () (lazy-seq nil)) (realized? (lazy-seq nil))]}
{:id :lazy/count-long-range :form [(count (range 1000000)) (reduce + (range 10000))]}
{:id :lazy/infinite-result :note "the normalizer cuts a seq at 1000 elements" :form (map inc (range))}
{:id :lazy/range-float-step :form [(range 0 1 0.25) (range 0.5 3) (range 5 0 -2) (take 3 (range 0 10 0))]}
{:id :lazy/transducers :form [(into [] (comp (filter odd?) (map inc)) (range 10)) (transduce (map inc) + [1 2]) (sequence (map inc) [1 2]) (eduction (map inc) [1 2])]}
{:id :lazy/reduced :form (reduce (fn [a x] (if (> x 2) (reduced a) (+ a x))) 0 (range 10))}
{:id :lazy/partition :form [(partition 2 [1 2 3]) (partition-all 2 [1 2 3]) (partition 2 1 [1 2 3]) (partition-by odd? [1 3 2 4 5])]}
{:id :lazy/dedupe-distinct :form [(dedupe [1 1 2 1]) (distinct [1 2 1 3])]}

{:section "3.4 realization granularity (chunking)" :predict :U}
{:id :chunk/range-100 :form (let [c (atom 0)] (first (map (fn [x] (swap! c inc) x) (range 100))) @c)}
{:id :chunk/range-infinite :form (let [c (atom 0)] (first (map (fn [x] (swap! c inc) x) (range))) @c)}
{:id :chunk/vector :form (let [c (atom 0)] (first (map (fn [x] (swap! c inc) x) (vec (range 100)))) @c)}
{:id :chunk/list :form (let [c (atom 0)] (first (map (fn [x] (swap! c inc) x) (apply list (range 100)))) @c)}
{:id :chunk/iterate :form (let [c (atom 0)] (first (map (fn [x] (swap! c inc) x) (iterate inc 0))) @c)}
{:id :chunk/filter :form (let [c (atom 0)] (first (filter (fn [x] (swap! c inc) true) (range 100))) @c)}
{:id :chunk/take-1 :note "the report's §11 probe" :form (let [c (atom 0)] (doall (take 1 (map (fn [x] (swap! c inc) x) (range 100)))) @c)}
{:id :chunk/mapcat :form (let [c (atom 0)] (first (mapcat (fn [x] (swap! c inc) [x]) (range 100))) @c)}
{:id :chunk/sequence-xform :form (let [c (atom 0)] (first (sequence (map (fn [x] (swap! c inc) x)) (range 100))) @c)}
{:id :chunk/keep :form (let [c (atom 0)] (first (keep (fn [x] (swap! c inc) x) (range 100))) @c)}
{:id :chunk/for :form (let [c (atom 0)] (first (for [x (range 100)] (do (swap! c inc) x))) @c)}
{:id :chunk/set :form (let [c (atom 0)] (first (map (fn [x] (swap! c inc) x) (set (range 100)))) @c)}
{:id :chunk/map-two-colls :form (let [c (atom 0)] (first (map (fn [x y] (swap! c inc) x) (range 100) (range 100))) @c)}
{:id :chunk/output-trace :form (first (map (fn [x] (print x "") x) (range 40)))}
{:id :chunk/some :form (let [c (atom 0)] [(some (fn [x] (swap! c inc) (when (= x 3) x)) (range 100)) @c])}

{:section "3.4 rest/next and empty-seq types" :predict :S}
{:id :seqty/rest-next :form [(rest [1]) (next [1]) (rest nil) (next nil) (rest []) (rest (quote (1)))]}
{:id :seqty/list?-of-rest :predict :U :form [(list? (rest [1])) (list? (rest [1 2])) (seq? (rest [1 2])) (list? (rest (range 1))) (list? (rest (map inc [1])))]}
{:id :seqty/empty :form [(seq ()) (seq []) (seq "") (seq {}) (seq nil) (empty? ()) (empty? nil)]}
{:id :seqty/cons-conj :form [(cons 1 nil) (list? (cons 1 nil)) (seq? (cons 1 [2])) (conj nil 1) (list? (conj nil 1)) (conj (quote (1)) 2) (into () [1 2 3])]}
{:id :seqty/drop-to-nothing :predict :U :form [(drop 5 [1 2]) (list? (drop 5 [1 2])) (drop 5 (quote (1 2))) (take 0 [1])]}
{:id :seqty/seq-types :predict :U :form (mapv (fn [x] [(seq? x) (list? x) (sequential? x) (coll? x) (counted? x)]) [(rest [1 2]) (map inc [1]) (range 3) (seq [1]) (cons 1 nil) (list 1) (seq {:a 1}) (keys {:a 1})])}
{:id :seqty/keys-vals-empty :form [(keys {}) (vals {}) (keys nil) (keys {:a 1})]}

{:section "3.4 exceptions from lazy realization" :predict :S}
{:id :lazyex/escapes-try :form (let [s (try (map (fn [x] (throw (ex-info "boom" {:x x}))) [1]) (catch #?(:clj Exception :cljs :default) _ :caught))] (try (doall s) (catch #?(:clj Exception :cljs :default) e [:later (ex-message e) (ex-data e)])))}
{:id :lazyex/returned-throws-on-realize :form (map (fn [x] (throw (ex-info "late" {:x x}))) [1])}
{:id :lazyex/second-realization :predict nil :form (let [c (atom 0) s (lazy-seq (swap! c inc) (throw (ex-info "once?" {})))] [(try (doall s) (catch #?(:clj Exception :cljs :default) _ :first)) (try (doall s) (catch #?(:clj Exception :cljs :default) _ :second)) @c])}
{:id :lazyex/realized-once :form (let [c (atom 0) s (lazy-seq (swap! c inc) [1])] (doall s) (doall s) @c)}

{:section "3.4 stack depth" :predict :U}
{:id :stack/depth-1000 :form ((fn f [n] (if (zero? n) 0 (inc (f (dec n))))) 1000)}
{:id :stack/depth-100000 :form ((fn f [n] (if (zero? n) 0 (inc (f (dec n))))) 100000)}
{:id :stack/nested-lazy :form (first (reduce (fn [acc x] (map inc acc)) [0] (range 5000)))}
