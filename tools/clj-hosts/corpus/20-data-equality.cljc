;; §3.2 Data, equality and hashing — =, identical?, hash, map promotion and iteration order,
;; sorted collections, metadata, records.

{:section "3.2 = on collections" :predict :S}
{:id :eq/vec-list :form [(= [1 2] (quote (1 2))) (= [1 2] (seq [1 2])) (= [1 2] (range 1 3)) (= [] ()) (= [] nil) (= () nil)]}
{:id :eq/vec-set-map :form [(= [1] #{1}) (= {} []) (= #{} []) (= {:a 1} [[:a 1]]) (= (seq {:a 1}) [[:a 1]])]}
{:id :eq/map-order-free :form [(= {:a 1 :b 2} {:b 2 :a 1}) (= (array-map :a 1 :b 2) (hash-map :b 2 :a 1)) (= {:a 1} (sorted-map :a 1))]}
{:id :eq/set-sorted :form [(= #{1 2} (sorted-set 2 1)) (= (sorted-set 1 2) #{2 1})]}
{:id :eq/map-entry-vector :form [(= (first {:a 1}) [:a 1]) (vector? (first {:a 1})) (key (first {:a 1})) (val (first {:a 1}))]}
{:id :eq/nested :form (= {:a [1 {:b #{2}}]} {:a (list 1 {:b #{2}})})}
{:id :eq/string-vs-seq :form [(= "ab" (seq "ab")) (= "ab" [\a \b])]}
{:id :eq/keyword-symbol-string :form [(= :a (quote a)) (= :a "a") (= (quote a) "a") (= :a (keyword "a")) (= (quote a/b) (symbol "a" "b"))]}
{:id :eq/record-vs-map :setup [(defrecord ProbeR [a b])]
 :form [(= (->ProbeR 1 2) {:a 1 :b 2}) (= {:a 1 :b 2} (->ProbeR 1 2)) (= (->ProbeR 1 2) (->ProbeR 1 2)) (map? (->ProbeR 1 2)) (record? (->ProbeR 1 2))]}
{:id :eq/fn-identity :form (let [f (fn [] 1)] [(= f f) (= (fn [] 1) (fn [] 1))])}

{:section "3.2 = on numbers" :predict :H}
{:id :eq/long-double :form [(= 1 1.0) (== 1 1.0) (= 0 0.0) (= 0.0 -0.0) (== 0.0 -0.0)]}
{:id :eq/long-bigint :form [(= 1 1N) (== 1 1N) (= 1N 1.0)]}
{:id :eq/ratio-double :form [(= 1/2 0.5) (== 1/2 0.5) (= 2/2 1)]}
{:id :eq/decimal :form [(= 1.5M 1.5) (== 1.5M 1.5) (= 1.50M 1.5M) (== 1.50M 1.5M)]}
{:id :eq/in-collections :form [(= [1] [1.0]) (= {:a 1} {:a 1.0}) (= #{1} #{1.0}) (contains? #{1} 1.0) (get {1 :a} 1.0) (get {1.0 :a} 1) (contains? {1N :a} 1)]}
{:id :eq/distinct-mixed :form (distinct [1 1.0 1N 2])}
{:id :eq/frequencies-mixed :form (frequencies [1 1.0 1N])}

{:section "3.2 NaN" :predict :U}
{:id :nan/literal :form (= ##NaN ##NaN)}
{:id :nan/same-local-primitive :note "a let-bound literal is a primitive double local on the JVM" :form (let [x ##NaN] (= x x))}
{:id :nan/same-local-boxed :form (let [x (identity ##NaN)] (= x x))}
{:id :nan/numeric-eq :form (let [x (identity ##NaN)] (== x x))}
{:id :nan/in-collections :form (let [n (identity ##NaN)] [(= [n] [n]) (contains? #{n} n) (get {n 1} n) (= #{n} #{n})])}
{:id :nan/fresh-collections :form [(= [##NaN] [##NaN]) (count (into #{} [##NaN ##NaN])) (count (conj #{} (Math/sqrt -1) (Math/sqrt -1)))]}
{:id :nan/identical :form [(identical? ##NaN ##NaN) (let [x (identity ##NaN)] (identical? x x))]}
{:id :nan/compare :form [(< ##NaN 1) (> ##NaN 1) (max 1 ##NaN) (max ##NaN 1) (min ##NaN 1)]}

{:section "3.2 identical? on data" :predict :U}
{:id :ident/keywords :form [(identical? :a :a) (identical? (keyword "a") :a) (identical? :a/b (keyword "a" "b"))]}
{:id :ident/symbols :form [(identical? (quote a) (quote a)) (identical? (symbol "a") (symbol "a"))]}
{:id :ident/small-long :note "JVM caches boxed Longs in [-128,127]" :form [(identical? (inc 126) (inc 126)) (identical? (inc 127) (inc 127)) (identical? (identity 1000) (identity 1000))]}
{:id :ident/strings :form [(identical? "ab" "ab") (identical? (str "a" "b") "ab")]}
{:id :ident/empty-colls :form [(identical? [] []) (identical? {} {}) (identical? () ()) (identical? #{} #{}) (identical? (vec nil) [])]}
{:id :ident/literal-vectors :form (identical? [1] [1])}
{:id :ident/atom-cas-equal-value :form (let [a (atom [1])] [(compare-and-set! a [1] [2]) @a])}
{:id :ident/fn :predict :S :form (let [f inc] [(identical? f inc) (identical? (fn []) (fn []))])}

{:section "3.2 hash" :predict :H}
{:id :hash/scalars :form [(hash nil) (hash true) (hash false) (hash 0) (hash 1) (hash -1) (hash 1.5) (hash 0.0) (hash -0.0)]}
{:id :hash/long-big :form [(hash 9007199254740993) (hash 4294967296) (hash 2147483648)]}
{:id :hash/double-integral :form [(hash 1.0) (hash 2.0) (= (hash 1) (hash 1.0))]}
{:id :hash/nan-inf :form [(hash ##NaN) (hash ##Inf) (hash ##-Inf)]}
{:id :hash/bigint-ratio :form [(hash 1N) (= (hash 1) (hash 1N)) (hash 1/2)]}
{:id :hash/strings :form [(hash "") (hash "a") (hash "abc") (hash "😀")]}
{:id :hash/keywords-symbols :form [(hash :a) (hash :a/b) (hash (quote a)) (hash (quote a/b))]}
{:id :hash/char :form (hash \a)}
{:id :hash/colls :form [(hash []) (hash ()) (hash {}) (hash #{}) (hash [1 2]) (hash (quote (1 2))) (hash {:a 1}) (hash #{1}) (hash (range 3))]}
{:id :hash/seq-vector-consistent :predict :S :form [(= (hash [1 2]) (hash (quote (1 2))) (hash (seq [1 2])) (hash (range 1 3))) (= (hash {:a 1}) (hash (sorted-map :a 1))) (= (hash #{1 2}) (hash (sorted-set 1 2)))]}
{:id :hash/meta-ignored :predict :S :form (= (hash (with-meta [1] {:a 1})) (hash [1]))}
{:id :hash/unordered-coll-fns :form [(hash-ordered-coll [1 2]) (hash-unordered-coll #{1 2}) (mix-collection-hash 1 1)]}
{:id :hash/murmur-equal :predict nil :form [(= (hash [1 2]) (hash-ordered-coll [1 2])) (= (hash #{1 2}) (hash-unordered-coll [2 1]))]}

{:section "3.2 insertion order of small maps (<= 8 entries)" :predict :S}
{:id :order/kw-map-into-8 :form (vec (keys (into {} (map (fn [i] [(keyword (str "k" i)) i]) (range 8)))))}
{:id :order/int-map-into-8 :form (vec (keys (into {} (map (fn [i] [i i]) (range 100 108)))))}
{:id :order/map-type-small :form #?(:clj (instance? clojure.lang.PersistentArrayMap {:a 1}) :cljs (instance? PersistentArrayMap {:a 1}))}
{:id :order/array-map-fn-9 :predict nil :form (vec (keys (array-map :i 9 :h 8 :g 7 :f 6 :e 5 :d 4 :c 3 :b 2 :a 1)))}

{:section "3.2 array-map -> hash-map promotion (9-64 keyword keys; Clojure 1.13 alphas)" :predict :H}
{:id :order/kw-map-into-9 :form (vec (keys (into {} (map (fn [i] [(keyword (str "k" i)) i]) (range 9)))))}
{:id :order/kw-map-into-64 :form (vec (keys (into {} (map (fn [i] [(keyword (str "k" i)) i]) (range 64)))))}
{:id :order/kw-map-assoc-9 :form (vec (keys (reduce (fn [m i] (assoc m (keyword (str "k" i)) i)) {} (range 9))))}
{:id :order/kw-map-zipmap-9 :form (vec (keys (zipmap (map keyword "abcdefghi") (range))))}
{:id :order/kw-map-zipmap-10 :note "the report's §11 probe" :form (vec (keys (zipmap (map keyword "abcdefghij") (range))))}
{:id :order/kw-map-zipmap-10-fixed :note "the §11 probe as intended: (keyword \\a) is nil on the JVM, so build the keywords from strings" :form (vec (keys (zipmap (map (comp keyword str) "abcdefghij") (range))))}
{:id :order/kw-map-literal-9 :form (vec (keys {:a 1 :b 2 :c 3 :d 4 :e 5 :f 6 :g 7 :h 8 :i 9}))}
{:id :order/kw-map-literal-12 :form (vec (keys {:l 12 :k 11 :j 10 :i 9 :h 8 :g 7 :f 6 :e 5 :d 4 :c 3 :b 2 :a 1}))}
{:id :order/array-map-fn-9-assoc :form (vec (keys (assoc (array-map :i 9 :h 8 :g 7 :f 6 :e 5 :d 4 :c 3 :b 2 :a 1) :z 0)))}
{:id :order/kw-map-64-then-string :form (vec (keys (assoc (into {} (map (fn [i] [(keyword (str "k" i)) i]) (range 20))) "s" 0)))}
{:id :order/kw-map-dissoc-to-8 :form (vec (keys (dissoc (into {} (map (fn [i] [(keyword (str "k" i)) i]) (range 9))) :k0)))}
{:id :order/kw-map-9-seq-first :form (first (into {} (map (fn [i] [(keyword (str "k" i)) i]) (range 9))))}
{:id :order/kw-map-9-str :form (str (into {} (map (fn [i] [(keyword (str "k" i)) i]) (range 9))))}
{:id :order/map-type-kw-20 :form (let [m (into {} (map (fn [i] [(keyword (str "k" i)) i]) (range 20)))] #?(:clj (instance? clojure.lang.PersistentArrayMap m) :cljs (instance? PersistentArrayMap m)))}
{:id :order/transient-bash-kw :note "bashing a transient in place: the return value of assoc! is ignored"
 :form (let [t (transient {})] (dotimes [i 10] (assoc! t (keyword (str "k" i)) i)) (count (persistent! t)))}

{:section "3.2 hash iteration order" :predict :U}
{:id :order/kw-map-into-65 :form (vec (keys (into {} (map (fn [i] [(keyword (str "k" i)) i]) (range 65)))))}
{:id :order/kw-hash-map-fn-9 :form (vec (keys (hash-map :a 1 :b 2 :c 3 :d 4 :e 5 :f 6 :g 7 :h 8 :i 9)))}
{:id :order/kw-hash-map-fn-2 :form (vec (keys (hash-map :a 1 :b 2)))}
{:id :order/int-map-into-9 :form (vec (keys (into {} (map (fn [i] [i i]) (range 100 109)))))}
{:id :order/int-map-into-64 :form (vec (keys (into {} (map (fn [i] [i i]) (range 100 164)))))}
{:id :order/int-map-into-65 :form (vec (keys (into {} (map (fn [i] [i i]) (range 100 165)))))}
{:id :order/str-map-into-9 :form (vec (keys (into {} (map (fn [i] [(str "k" i) i]) (range 9)))))}
{:id :order/str-map-into-65 :form (vec (keys (into {} (map (fn [i] [(str "k" i) i]) (range 65)))))}
{:id :order/transient-bash-int :form (let [t (transient {})] (dotimes [i 10] (assoc! t i i)) (count (persistent! t)))}
{:id :order/set-small :form [(vec #{:c :b :a}) (vec (into #{} [:c :b :a])) (vec (set (range 10))) (first #{:a :b})]}
{:id :order/set-ints-40 :form (vec (set (range 40)))}
{:id :order/set-strings :form (vec (set ["b" "a" "c" "d"]))}
{:id :order/map-hash-of-strings :form (vec (keys (zipmap ["b" "a" "c" "d" "e" "f" "g" "h" "i" "j"] (range))))}

{:section "3.2 sorted collections and compare" :predict :S}
{:id :sorted/map-set :form [(sorted-map :b 1 :a 2 :c 3) (vec (sorted-set 3 1 2)) (vec (keys (sorted-map-by > 1 :a 3 :c 2 :b)))]}
{:id :sorted/subseq :form [(vec (subseq (sorted-set 1 2 3 4 5) > 2)) (vec (rsubseq (sorted-set 1 2 3 4 5) < 4))]}
{:id :sorted/mixed-types :predict :H :form (sorted-map 1 :a "b" :c)}
{:id :sorted/sort-numbers :form [(sort [3 1.5 2]) (sort > [1 3 2]) (sort-by - [1 3 2]) (sort [nil 1 0])]}
{:id :sorted/sort-keywords :form (sort [:b :a/b :a :c/a :b/a])}
{:id :sorted/sort-vectors :form (sort [[2] [1 1] [1 0] []])}
{:id :sorted/sort-strings :form (sort ["b" "B" "a" "" "ab"])}
{:id :sorted/compare-sign :form (mapv (fn [[a b]] (compare a b)) [[1 2] [2 1] [1 1] [nil 1] [1 nil] [nil nil] [:a :b] [[1 2] [1 3]] [[1 2] [1]] [true false]])}
{:id :sorted/compare-magnitude :predict nil :form [(compare "a" "abc") (compare "B" "a") (compare "abc" "abd") (compare :a :c) (compare (quote a) (quote d)) (compare [1 2] [1])]}
{:id :sorted/compare-mixed :predict :H :form [(compare 1 1.0) (compare 1 2.5) (compare 2.5 1)]}
{:id :sorted/compare-ratio :predict :H :form (compare 1/2 0.5)}
{:id :sorted/compare-incomparable :predict :H :form (compare 1 "a")}
{:id :sorted/compare-kw-sym :predict :H :form (compare :a (quote a))}
{:id :sorted/sort-stable :form (sort-by first [[1 :a] [0 :b] [1 :c] [0 :d]])}
{:id :sorted/comparator-bool :form (sort (fn [a b] (< a b)) [3 1 2])}

{:section "3.2 metadata" :predict :S}
{:id :meta/with-meta :form [(meta (with-meta [1] {:a 1})) (= (with-meta [1] {:a 1}) [1])]}
{:id :meta/reader-literal :form (meta ^:x [1])}
{:id :meta/quoted-list :predict nil :note "the JVM reader attaches :line/:column to lists" :form (meta (quote (1 2)))}
{:id :meta/preserved :form [(meta (conj (with-meta [] {:a 1}) 2)) (meta (assoc (with-meta {} {:a 1}) :b 2)) (meta (into (with-meta [] {:a 1}) [1])) (meta (empty (with-meta [1] {:a 1})))]}
{:id :meta/dropped :form [(meta (seq (with-meta [1] {:a 1}))) (meta (map inc (with-meta [1] {:a 1}))) (meta (vec (with-meta (list 1) {:a 1})))]}
{:id :meta/vary :form (meta (vary-meta (with-meta {} {:a 1}) assoc :b 2))}
{:id :meta/fn :form [(meta (fn [] 1)) (meta (with-meta (fn [] 1) {:a 1})) ((with-meta (fn [] 1) {:a 1}))]}
{:id :meta/fn-with-meta-type :predict nil :form (fn? (with-meta (fn [] 1) {:a 1}))}
{:id :meta/on-number :form (with-meta 1 {:a 1})}
{:id :meta/symbol-keyword :form [(meta (with-meta (quote s) {:a 1})) (instance? #?(:clj clojure.lang.IObj :cljs IWithMeta) :k)]}

{:section "3.2 records" :predict :S}
{:id :rec/basics :form (let [r (->ProbeR 1 2)] [(:a r) (get r :b) (count r) (vec (keys r)) (contains? r :a)])}
{:id :rec/assoc-extra :form (let [r (assoc (->ProbeR 1 2) :c 3)] [(record? r) (:c r) (vec (keys r))])}
{:id :rec/dissoc-field :form (let [r (dissoc (->ProbeR 1 2) :a)] [(record? r) (map? r) r])}
{:id :rec/map-ctor :form [(map->ProbeR {:a 1}) (map->ProbeR {:a 1 :z 2})]}
{:id :rec/equality-same-type :form [(= (->ProbeR 1 2) (->ProbeR 1 2)) (= (->ProbeR 1 2) (map->ProbeR {:a 1 :b 2}))]}
{:id :rec/hash-vs-map :predict nil :form (= (hash (->ProbeR 1 2)) (hash {:a 1 :b 2}))}
{:id :rec/printed :predict nil :form (pr-str (->ProbeR 1 2))}
