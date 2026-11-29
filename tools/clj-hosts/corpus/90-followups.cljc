;; M0 follow-up probes: non-BMP strings (against CljM's BMP guard), Long/MIN_VALUE edge
;; arithmetic, keyword/symbol constructor edge cases, function-object identity for closure-free
;; fn*, and whether equal hash maps/sets iterate identically regardless of insertion history.

{:section "F1 non-BMP strings (CljM answers only on BMP strings)" :predict :S}
{:id :nb/count-emoji :form (count "😀")}
{:id :nb/count-mixed :form (count "a😀b")}
{:id :nb/subs-mid :note "splits the surrogate pair: a lone high surrogate" :form (subs "a😀b" 1 2)}
{:id :nb/seq-emoji :predict :H :form (seq "😀")}
{:id :nb/nth-emoji :predict :H :form (nth "😀" 0)}
{:id :nb/length-method :form #?(:clj (.length "😀") :cljs (.-length "😀"))}
{:id :nb/upper-case :form (clojure.string/upper-case "😀")}
{:id :nb/upper-case-mixed :form (clojure.string/upper-case "a😀b")}
{:id :nb/str :form (str "😀")}
{:id :nb/str-roundtrip :form (= (str "😀") "😀")}
{:id :nb/count-seq-vs-count :form [(count (seq "a😀b")) (count (vec "a😀b"))]}

{:section "F2 Long/MIN_VALUE (cljs: the literal reads as a double)" :predict :H}
{:id :minval/quot-lit :form (quot -9223372036854775808 -1)}
{:id :minval/quot-local :form (let [x -9223372036854775808] (quot x -1))}
{:id :minval/quot-boxed :form ((fn [x y] (quot x y)) (identity -9223372036854775808) (identity -1))}
{:id :minval/rem-lit :form (rem -9223372036854775808 -1)}
{:id :minval/rem-boxed :form ((fn [x y] (rem x y)) (identity -9223372036854775808) (identity -1))}
{:id :minval/mod-lit :form (mod -9223372036854775808 -1)}
{:id :minval/negate :form (- -9223372036854775808)}
{:id :minval/negate-boxed :form ((fn [x] (- x)) (identity -9223372036854775808))}
{:id :minval/unchecked-negate :form (unchecked-negate -9223372036854775808)}
{:id :minval/mul-neg1 :form (* -9223372036854775808 -1)}
{:id :minval/mul-neg1-boxed :form ((fn [x y] (* x y)) (identity -9223372036854775808) (identity -1))}
{:id :minval/abs :form (abs -9223372036854775808)}
{:id :minval/sym :predict nil :form #?(:clj (= Long/MIN_VALUE -9223372036854775808) :cljs (= js/Number.MIN_SAFE_INTEGER -9007199254740991))}

{:section "F3 keyword and symbol constructors" :predict nil}
{:id :kwedge/keyword-nil :form (keyword nil)}
{:id :kwedge/keyword-empty :form (keyword "")}
{:id :kwedge/keyword-empty-name :form [(name (keyword "")) (namespace (keyword ""))]}
{:id :kwedge/keyword-nil-ns :form (keyword nil "a")}
{:id :kwedge/keyword-nil-ns-eq :form [(= (keyword nil "a") :a) (namespace (keyword nil "a"))]}
{:id :kwedge/keyword-empty-ns :form [(keyword "" "a") (namespace (keyword "" "a")) (= (keyword "" "a") :a)]}
{:id :kwedge/symbol-nil-ns :form (symbol nil "a")}
{:id :kwedge/symbol-nil-ns-eq :form [(= (symbol nil "a") (quote a)) (namespace (symbol nil "a"))]}
{:id :kwedge/name-qualified :form (name :a/b)}
{:id :kwedge/namespace-simple :form (namespace :a)}
{:id :kwedge/name-nil :form (name nil)}
{:id :kwedge/namespace-nil :form (namespace nil)}

{:section "F4 function-object reuse for closure-free fn*" :predict :U}
{:id :fnid/inner-closure-free :form (let [f (fn [] (fn [] 1))] (identical? (f) (f)))}
{:id :fnid/inner-closure-free-eq :form (let [f (fn [] (fn [] 1))] (= (f) (f)))}
{:id :fnid/two-literals :form (identical? (fn [] 1) (fn [] 1))}
{:id :fnid/closures-equal :form (let [mk (fn [x] (fn [] x))] (= (mk 1) (mk 1)))}
{:id :fnid/mapv-collected :form (let [fs (mapv (fn [_] (fn [] 1)) (range 3))] (apply = fs))}
{:id :fnid/mapv-collected-identical :form (let [fs (mapv (fn [_] (fn [] 1)) (range 3))] (identical? (nth fs 0) (nth fs 1)))}
{:id :fnid/loop-collected :form (loop [i 0 acc []] (if (< i 3) (recur (inc i) (conj acc (fn [] 1))) (apply = acc)))}
{:id :fnid/same-binding :predict :S :form (let [f (fn [] 1)] (= f f))}

{:section "F5 hash-order consistency (one host, one run)" :predict :U}
{:id :hord/same-map-twice :form (let [m (into {} (map vector (range 20) (range 20)))] (= (seq m) (seq m)))}
{:id :hord/array-map-2 :note "array maps: insertion order" :form (let [m1 {:a 1 :b 2} m2 {:b 2 :a 1}] [(= m1 m2) (= (keys m1) (keys m2))])}
{:id :hord/hash-map-fn-3 :note "hash-map builds a hash map even when small"
 :form (let [m1 (hash-map :a 1 :b 2 :c 3) m2 (hash-map :c 3 :b 2 :a 1)] [(= m1 m2) (= (keys m1) (keys m2))])}
{:id :hord/hash-map-fn-vs-into-3 :form (let [m1 (hash-map :a 1 :b 2 :c 3) m2 (into {} [[:a 1] [:b 2] [:c 3]])] [(= m1 m2) (= (keys m1) (keys m2))])}
{:id :hord/kw-8 :form (let [ks (map #(keyword (str "k" %)) (range 8)) m1 (into {} (map (fn [k] [k 1]) ks)) m2 (into {} (map (fn [k] [k 1]) (reverse ks)))] [(= m1 m2) (= (keys m1) (keys m2))])}
{:id :hord/kw-9 :form (let [ks (map #(keyword (str "k" %)) (range 9)) m1 (into {} (map (fn [k] [k 1]) ks)) m2 (into {} (map (fn [k] [k 1]) (reverse ks)))] [(= m1 m2) (= (keys m1) (keys m2))])}
{:id :hord/kw-20 :form (let [ks (map #(keyword (str "k" %)) (range 20)) m1 (into {} (map (fn [k] [k 1]) ks)) m2 (into {} (map (fn [k] [k 1]) (reverse ks)))] [(= m1 m2) (= (keys m1) (keys m2))])}
{:id :hord/kw-64 :form (let [ks (map #(keyword (str "k" %)) (range 64)) m1 (into {} (map (fn [k] [k 1]) ks)) m2 (into {} (map (fn [k] [k 1]) (reverse ks)))] [(= m1 m2) (= (keys m1) (keys m2))])}
{:id :hord/kw-65 :form (let [ks (map #(keyword (str "k" %)) (range 65)) m1 (into {} (map (fn [k] [k 1]) ks)) m2 (into {} (map (fn [k] [k 1]) (reverse ks)))] [(= m1 m2) (= (keys m1) (keys m2))])}
{:id :hord/kw-70 :form (let [ks (map #(keyword (str "k" %)) (range 70)) m1 (into {} (map (fn [k] [k 1]) ks)) m2 (into {} (map (fn [k] [k 1]) (reverse ks)))] [(= m1 m2) (= (keys m1) (keys m2))])}
{:id :hord/kw-20-shuffled :note "a fixed permutation, not just reversal"
 :form (let [ks (map #(keyword (str "k" %)) (range 20)) p (concat (take-nth 2 ks) (take-nth 2 (rest ks))) m1 (into {} (map (fn [k] [k 1]) ks)) m2 (into {} (map (fn [k] [k 1]) p))] [(= m1 m2) (= (keys m1) (keys m2))])}
{:id :hord/kw-20-reduce-vs-into :note "persistent assoc vs transient build"
 :form (let [ks (map #(keyword (str "k" %)) (range 20)) m1 (into {} (map (fn [k] [k 1]) ks)) m2 (reduce (fn [m k] (assoc m k 1)) {} ks)] [(= m1 m2) (= (keys m1) (keys m2))])}
{:id :hord/int-20 :form (let [ks (range 20) m1 (into {} (map (fn [k] [k 1]) ks)) m2 (into {} (map (fn [k] [k 1]) (reverse ks)))] [(= m1 m2) (= (keys m1) (keys m2))])}
{:id :hord/int-100 :form (let [ks (range 100) m1 (into {} (map (fn [k] [k 1]) ks)) m2 (into {} (map (fn [k] [k 1]) (reverse ks)))] [(= m1 m2) (= (keys m1) (keys m2))])}
{:id :hord/str-20 :form (let [ks (map str (range 20)) m1 (into {} (map (fn [k] [k 1]) ks)) m2 (into {} (map (fn [k] [k 1]) (reverse ks)))] [(= m1 m2) (= (keys m1) (keys m2))])}
{:id :hord/str-collision-20 :note "\"Aa\" and \"BB\" share String.hashCode, so the same hasheq on every host"
 :form (let [ks (concat ["Aa" "BB"] (map str (range 18))) m1 (into {} (map (fn [k] [k 1]) ks)) m2 (into {} (map (fn [k] [k 1]) (reverse ks)))] [(= (hash "Aa") (hash "BB")) (= m1 m2) (= (keys m1) (keys m2))])}
{:id :hord/int-mod-collision-20 :note "cljs hashes an integer n to n mod 2147483647: 0 and 2147483647 collide there"
 :form (let [ks (concat [0 2147483647] (range 1 19)) m1 (into {} (map (fn [k] [k 1]) ks)) m2 (into {} (map (fn [k] [k 1]) (reverse ks)))] [(= (hash 0) (hash 2147483647)) (= m1 m2) (= (keys m1) (keys m2))])}
{:id :hord/assoc-dissoc-3 :form (let [m (into {} (map (fn [k] [k 1]) [:a :b :c]))] (= (seq (dissoc (assoc m :k 1) :k)) (seq m)))}
{:id :hord/assoc-dissoc-8 :form (let [m (into {} (map (fn [k] [(keyword (str "k" k)) 1]) (range 8)))] (= (seq (dissoc (assoc m :k 1) :k)) (seq m)))}
{:id :hord/assoc-dissoc-8-int :form (let [m (into {} (map (fn [k] [k 1]) (range 8)))] (= (seq (dissoc (assoc m 100 1) 100)) (seq m)))}
{:id :hord/assoc-dissoc-20 :form (let [m (into {} (map (fn [k] [(keyword (str "k" k)) 1]) (range 20)))] (= (seq (dissoc (assoc m :k 1) :k)) (seq m)))}
{:id :hord/assoc-dissoc-64 :form (let [m (into {} (map (fn [k] [(keyword (str "k" k)) 1]) (range 64)))] (= (seq (dissoc (assoc m :k 1) :k)) (seq m)))}
{:id :hord/assoc-dissoc-int-20 :form (let [m (into {} (map vector (range 20) (range 20)))] (= (seq (dissoc (assoc m 100 1) 100)) (seq m)))}
{:id :hord/assoc-dissoc-str-collision :form (let [m (into {} (map (fn [k] [k 1]) (concat ["Aa"] (map str (range 18)))))] (= (seq (dissoc (assoc m "BB" 1) "BB")) (seq m)))}
{:id :hord/dissoc-array-map-order :note "dissoc of a small array map keeps the others' order"
 :form (let [m {:a 1 :b 2 :c 3}] [(vec (keys (dissoc m :a))) (vec (keys (assoc (dissoc m :a) :a 1)))])}
{:id :hord/set-kw-20 :form (let [ks (map #(keyword (str "k" %)) (range 20)) s1 (into #{} ks) s2 (into #{} (reverse ks))] [(= s1 s2) (= (seq s1) (seq s2))])}
{:id :hord/set-kw-3-hash-set :form (let [s1 (hash-set :a :b :c) s2 (hash-set :c :b :a)] [(= s1 s2) (= (seq s1) (seq s2))])}
{:id :hord/set-kw-8-into :note "cljs backs a set of at most 8 elements with an array map"
 :form (let [ks (map #(keyword (str "k" %)) (range 8)) s1 (into #{} ks) s2 (into #{} (reverse ks))] [(= s1 s2) (= (seq s1) (seq s2))])}
{:id :hord/set-kw-9-into :form (let [ks (map #(keyword (str "k" %)) (range 9)) s1 (into #{} ks) s2 (into #{} (reverse ks))] [(= s1 s2) (= (seq s1) (seq s2))])}
{:id :hord/set-int-8-disj :form (let [s (into #{} [7 3 5 1])] [(vec (disj (conj s 100) 100)) (vec s)])}
{:id :hord/set-kw-70 :form (let [ks (map #(keyword (str "k" %)) (range 70)) s1 (into #{} ks) s2 (into #{} (reverse ks))] [(= s1 s2) (= (seq s1) (seq s2))])}
{:id :hord/set-int-20 :form (let [ks (range 20) s1 (into #{} ks) s2 (into #{} (reverse ks))] [(= s1 s2) (= (seq s1) (seq s2))])}
{:id :hord/set-str-collision :form (let [ks (concat ["Aa" "BB"] (map str (range 18))) s1 (into #{} ks) s2 (into #{} (reverse ks))] [(= s1 s2) (= (seq s1) (seq s2))])}
{:id :hord/set-int-mod-collision :form (let [ks (concat [0 2147483647] (range 1 19)) s1 (into #{} ks) s2 (into #{} (reverse ks))] [(= s1 s2) (= (seq s1) (seq s2))])}
{:id :hord/set-conj-disj :form (let [s (into #{} (range 20))] (= (seq (disj (conj s 100) 100)) (seq s)))}
{:id :hord/set-conj-disj-collision :form (let [s (into #{} (concat ["Aa"] (map str (range 18))))] (= (seq (disj (conj s "BB") "BB")) (seq s)))}
