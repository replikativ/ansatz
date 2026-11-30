;; CljCore S4b probes (modules/clj-core/doc/clj-core-design.md §10, "Laziness (S4b)"): how much
;; each operation forces, chunking per source and per transformation, infinite sources, exceptions
;; and re-forcing, dynamic bindings at realization, the memo states seen by realized?, and the
;; demand of =, hash, str, conj and apply. Effects are counted with an atom; sources that are not
;; chunked use a list. Probe format: see ../README.md. Hosts only for now (not in model-corpus.edn).

{:section "S4b: how much an operation forces" :predict :S}
{:id :lzf/create-forces-nothing
 :setup [(defn probe-lz-counted [c xs] (map (fn [x] (swap! c inc) x) xs))]
 :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] @c)}
{:id :lzf/seq-forces-one :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] (seq s) @c)}
{:id :lzf/first-forces-one :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] (first s) @c)}
{:id :lzf/rest-forces-one :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] (rest s) @c)}
{:id :lzf/next-forces-two :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] (next s) @c)}
{:id :lzf/empty?-forces-one :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] (empty? s) @c)}
{:id :lzf/second-forces-two :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] (second s) @c)}
{:id :lzf/nth-1 :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3 4))] (nth s 1) @c)}
{:id :lzf/nth-out-of-range :form (let [c (atom 0) s (probe-lz-counted c (list 1 2))] [(nth s 5 :nf) @c])}
{:id :lzf/count-forces-all :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] (count s) @c)}
{:id :lzf/doall :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] [(doall s) @c])}
{:id :lzf/dorun :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] [(dorun s) @c])}
{:id :lzf/doall-n :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3 4))] (doall 1 s) @c)}
{:id :lzf/dorun-n :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3 4))] (dorun 2 s) @c)}
{:id :lzf/destructure-2 :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3 4))] (let [[a b] s] [a b @c]))}
{:id :lzf/destructure-rest :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3 4))] (let [[a & r] s] [a @c]))}
{:id :lzf/last :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] [(last s) @c])}
{:id :lzf/cons-onto-lazy :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] (cons 0 s) @c)}
{:id :lzf/conj-onto-lazy :predict :H :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] (conj s 0) @c)}
{:id :lzf/seq?-forces-nothing :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] [(seq? s) (sequential? s) (coll? s) (counted? s) (list? s) @c])}
{:id :lzf/reduce-early :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3 4))] [(reduce (fn [a x] (if (= x 2) (reduced a) (+ a x))) 0 s) @c])}
{:id :lzf/into-vector :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] [(into [] s) @c])}
{:id :lzf/take-2 :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3 4))] [(vec (take 2 s)) @c])}
{:id :lzf/drop-2-unforced :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3 4))] (drop 2 s) @c)}
{:id :lzf/drop-2-seq :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3 4))] (seq (drop 2 s)) @c)}
{:id :lzf/take-while :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3 4))] [(vec (take-while #(< % 2) s)) @c])}
{:id :lzf/concat-unforced :form (let [c (atom 0) s (probe-lz-counted c (list 1 2))] (concat s [3]) @c)}
{:id :lzf/concat-first :form (let [c (atom 0) s (probe-lz-counted c (list 1 2))] (first (concat s [3])) @c)}
{:id :lzf/lazy-seq-body-unforced :form (let [c (atom 0) s (lazy-seq (swap! c inc) [1])] @c)}
{:id :lzf/lazy-seq-realized-once :form (let [c (atom 0) s (lazy-seq (swap! c inc) [1 2])] (seq s) (first s) (rest s) (count s) @c)}

{:section "S4b: demand of =, hash, str and apply" :predict :U}
{:id :lzd/eq-lazy-left :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] [(= s [9 9 9]) @c])}
{:id :lzd/eq-vector-left :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] [(= [9 9 9] s) @c])}
{:id :lzd/eq-list-left :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] [(= (list 9 9 9) s) @c])}
{:id :lzd/eq-lazy-lazy :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3)) t (probe-lz-counted c (list 1 5 3))] [(= s t) @c])}
{:id :lzd/eq-prefix-equal :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] [(= [1 2] s) @c])}
{:id :lzd/eq-shorter-lazy :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] [(= s [1 2]) @c])}
{:id :lzd/eq-infinite-left :form (= (range) [0 1])}
{:id :lzd/eq-infinite-iterate-left :form (= (iterate inc 0) (list 0 1))}
{:id :lzd/hash-forces-all :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] (hash s) @c)}
{:id :lzd/str-forces-all :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] (str s) @c)}
{:id :lzd/pr-str-forces-all :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] (pr-str s) @c)}
{:id :lzd/apply-variadic :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3 4))] [(apply (fn [& r] (first r)) s) @c])}
{:id :lzd/apply-fixed :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3 4))] [(apply (fn [a b c d] a) s) @c])}
{:id :lzd/apply-mixed :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3 4 5 6))] [(apply (fn [a & r] a) s) @c])}
{:id :lzd/vec-of-map :form (let [c (atom 0) s (probe-lz-counted c (list 1 2 3))] [(vec s) @c])}

{:section "S4b: realized? and the memo states" :predict :S}
{:id :lzr/fresh :form (realized? (lazy-seq [1]))}
{:id :lzr/after-seq :form (let [s (lazy-seq [1])] (seq s) (realized? s))}
{:id :lzr/rest-of-map-cell :form (let [s (map inc (list 1 2))] (seq s) [(realized? s) (realized? (rest s))])}
{:id :lzr/inner-unwrapped :predict :H :form (let [inner (lazy-seq [1]) outer (lazy-seq inner)] (seq outer) [(realized? outer) (realized? inner)])}
{:id :lzr/inside-own-thunk :form (let [p (volatile! nil) s (lazy-seq (vreset! p (realized? @p)) [1])] (vreset! p s) (seq s) @p)}
{:id :lzr/after-throw :form (let [s (lazy-seq (throw (ex-info "x" {})))] (try (seq s) (catch #?(:clj Exception :cljs :default) _ nil)) (realized? s))}
{:id :lzr/iterate-head :form (realized? (iterate inc 0))}
{:id :lzr/iterate-rest :form (realized? (rest (iterate inc 0)))}
{:id :lzr/cycle :form (realized? (cycle [1 2]))}
{:id :lzr/cycle-rest :form (realized? (rest (cycle [1 2])))}
{:id :lzr/repeat :predict :H :form (realized? (repeat 1))}
{:id :lzr/range :predict :H :form (realized? (range 3))}
{:id :lzr/cons-cell :predict :H :form (realized? (cons 1 (lazy-seq nil)))}
{:id :lzr/empty-lazy :form (let [s (lazy-seq nil)] [(realized? s) (seq s) (realized? s)])}

{:section "S4b: exceptions at realization and re-forcing" :predict :H}
{:id :lzx/caught-at-force :form (try (doall (map (fn [x] (throw (ex-info "f" {:x x}))) [1])) (catch #?(:clj Exception :cljs :default) e [:caught (ex-data e)]))}
{:id :lzx/not-caught-at-creation :form (let [s (try (map (fn [x] (throw (ex-info "c" {}))) (list 1)) (catch #?(:clj Exception :cljs :default) _ :caught))] (try (first s) (catch #?(:clj Exception :cljs :default) _ :later)))}
{:id :lzx/throw-mid-chunk :form (let [c (atom 0) s (map (fn [x] (swap! c inc) (if (= x 3) (throw (ex-info "m" {})) x)) (vec (range 10)))] [(try (first s) (catch #?(:clj Exception :cljs :default) _ :t)) @c])}
{:id :lzx/throw-second-cell :form (let [c (atom 0) s (map (fn [x] (swap! c inc) (if (= x 2) (throw (ex-info "m" {})) x)) (list 1 2 3))] [(first s) (try (second s) (catch #?(:clj Exception :cljs :default) _ :t)) @c])}
{:id :lzx/reforce-closing-over-local :form (let [c (atom 0) s (lazy-seq (if (= 1 (swap! c inc)) (throw (ex-info "once" {})) [:ok]))] [(try (seq s) (catch #?(:clj Exception :cljs :default) _ :first)) (try (seq s) (catch #?(:clj Exception :cljs :default) _ :second)) @c])}
{:id :lzx/reforce-closed-thunk
 :setup [(def probe-lz-rc (atom 0))
         (def probe-lz-rs (lazy-seq (if (= 1 (swap! probe-lz-rc inc)) (throw (ex-info "once" {})) [:ok])))]
 :form [(try (seq probe-lz-rs) (catch #?(:clj Exception :cljs :default) _ :first)) (try (vec probe-lz-rs) (catch #?(:clj Exception :cljs :default) _ :second)) @probe-lz-rc]}
{:id :lzx/reforce-map-cell :form (let [c (atom 0) s (map (fn [x] (if (= 1 (swap! c inc)) (throw (ex-info "once" {})) x)) (list 7))] [(try (first s) (catch #?(:clj Exception :cljs :default) _ :first)) (try (first s) (catch #?(:clj Exception :cljs :default) _ :second)) @c])}
{:id :lzx/non-seqable-result :form (let [s (lazy-seq 1)] [(try (seq s) (catch #?(:clj Exception :cljs :default) _ :first)) (try (seq s) (catch #?(:clj Exception :cljs :default) _ :second)) (realized? s)])}
{:id :lzx/throw-at-observation :form (map (fn [x] (if (= x 2) (throw (ex-info "obs" {:x x})) x)) (list 0 1 2))}
{:id :lzx/finally-runs-before-force :form (let [l (atom []) s (try (map (fn [x] (swap! l conj [:elem x]) x) (list 1)) (finally (swap! l conj :finally)))] (doall s) @l)}

{:section "S4b: dynamic bindings and vars at realization" :predict :S}
{:id :lzb/forced-inside-binding
 :setup [(def ^:dynamic *probe-lz-d* 1)]
 :form (binding [*probe-lz-d* 2] (vec (map (fn [_] *probe-lz-d*) (list 1 2))))}
{:id :lzb/created-outside-forced-inside :form (let [s (map (fn [_] *probe-lz-d*) (list 1 2))] (binding [*probe-lz-d* 2] (vec s)))}
{:id :lzb/created-inside-forced-outside :form (let [s (binding [*probe-lz-d* 2] (map (fn [_] *probe-lz-d*) (list 1 2)))] (vec s))}
{:id :lzb/partial-unchunked :form (let [s (map (fn [_] *probe-lz-d*) (list 1 2))] [(binding [*probe-lz-d* 2] (first s)) (vec s)])}
{:id :lzb/partial-chunked :form (let [s (map (fn [_] *probe-lz-d*) [1 2])] [(binding [*probe-lz-d* 2] (first s)) (vec s)])}
{:id :lzb/set!-in-thunk :form (binding [*probe-lz-d* 1] (dorun (map (fn [x] (set! *probe-lz-d* x)) (list 5))) *probe-lz-d*)}
{:id :lzb/var-redef-between :setup [(defn probe-lz-g [x] (* 10 x))]
 :form (let [s (map (fn [x] (probe-lz-g x)) (list 1 2))] (first s) (alter-var-root #'probe-lz-g (fn [_] (fn [x] (* 100 x)))) (vec s))}
{:id :lzb/atom-read-at-force :form (let [a (atom 1) s (map (fn [_] @a) (list 1 2))] (first s) (reset! a 2) (vec s))}

{:section "S4b: chunking by source" :predict :U}
{:id :chs/vector-33 :form (let [c (atom 0) s (probe-lz-counted c (vec (range 40)))] (nth s 32) @c)}
{:id :chs/vector-tail :form (let [c (atom 0) s (probe-lz-counted c (vec (range 40)))] (nth s 33) @c)}
{:id :chs/rest-vector :form (let [c (atom 0) s (probe-lz-counted c (rest (vec (range 100))))] (first s) @c)}
{:id :chs/next-vector :form (let [c (atom 0) s (probe-lz-counted c (next (vec (range 100))))] (first s) @c)}
{:id :chs/drop-vector :form (let [c (atom 0) s (probe-lz-counted c (drop 5 (vec (range 100))))] (first s) @c)}
{:id :chs/nthnext-vector :form (let [c (atom 0) s (probe-lz-counted c (nthnext (vec (range 100)) 5))] (first s) @c)}
{:id :chs/subvec :form (let [c (atom 0) s (probe-lz-counted c (subvec (vec (range 100)) 5))] (first s) @c)}
{:id :chs/rest-range :form (let [c (atom 0) s (probe-lz-counted c (rest (range 100)))] (first s) @c)}
{:id :chs/drop-range :form (let [c (atom 0) s (probe-lz-counted c (drop 5 (range 100)))] (first s) @c)}
{:id :chs/range-start-step :form (let [c (atom 0) s (probe-lz-counted c (range 3 100 2))] (first s) @c)}
{:id :chs/range-double :form (let [c (atom 0) s (probe-lz-counted c (range 0.5 100))] (first s) @c)}
{:id :chs/rest-range-double :form (let [c (atom 0) s (probe-lz-counted c (rest (range 0.5 100)))] (first s) @c)}
{:id :chs/string :form (let [c (atom 0) s (probe-lz-counted c "abcdefghijklmnopqrstuvwxyzabcdefghijklmn")] (first s) @c)}
{:id :chs/array-map :form (let [c (atom 0) s (probe-lz-counted c {:a 1 :b 2 :c 3})] (first s) @c)}
{:id :chs/hash-map :form (let [c (atom 0) s (probe-lz-counted c (zipmap (range 40) (range 40)))] (first s) @c)}
{:id :chs/repeat-n :form (let [c (atom 0) s (probe-lz-counted c (repeat 40 1))] (first s) @c)}
{:id :chs/repeat-inf :form (let [c (atom 0) s (probe-lz-counted c (repeat 1))] (first s) @c)}
{:id :chs/cycle :form (let [c (atom 0) s (probe-lz-counted c (cycle (vec (range 40))))] (first s) @c)}
{:id :chs/keys :form (let [c (atom 0) s (probe-lz-counted c (keys {:a 1 :b 2}))] (first s) @c)}
{:id :chs/rest-args :form (let [c (atom 0) s ((fn [& r] (probe-lz-counted c r)) 1 2 3)] (first s) @c)}
{:id :chs/seq-of-vector-chunked? :form [(chunked-seq? (seq [1 2])) (chunked-seq? (rest [1 2])) (chunked-seq? (seq (list 1))) (chunked-seq? (range 3)) (chunked-seq? (seq (subvec [1 2 3] 1)))]}
{:id :chs/chunked?-infinite-range :predict :H :form (chunked-seq? (range))}
{:id :chs/chunked?-of-map :form [(chunked-seq? (seq (map inc [1 2]))) (chunked-seq? (seq (map inc (list 1 2)))) (chunked-seq? (map inc [1 2]))]}

{:section "S4b: chunking through transformations" :predict :U}
{:id :cht/map-map :form (let [c (atom 0) s (probe-lz-counted c (probe-lz-counted c (range 100)))] (first s) @c)}
{:id :cht/filter-sparse :form (let [c (atom 0) s (filter (fn [x] (swap! c inc) (> x 40)) (range 100))] (first s) @c)}
{:id :cht/filter-none :form (let [c (atom 0) s (filter (fn [x] (swap! c inc) false) (range 100))] [(seq s) @c])}
{:id :cht/remove :form (let [c (atom 0) s (remove (fn [x] (swap! c inc) false) (range 100))] (first s) @c)}
{:id :cht/keep-indexed :form (let [c (atom 0) s (keep-indexed (fn [i x] (swap! c inc) x) (range 100))] (first s) @c)}
{:id :cht/map-indexed :form (let [c (atom 0) s (map-indexed (fn [i x] (swap! c inc) x) (range 100))] (first s) @c)}
{:id :cht/concat-chunked :form (let [c (atom 0) s (probe-lz-counted c (concat (range 100) [1]))] (first s) @c)}
{:id :cht/lazy-cat :form (let [c (atom 0) s (lazy-cat (probe-lz-counted c (range 100)) [1])] (first s) @c)}
{:id :cht/take-then-map :form (let [c (atom 0) s (probe-lz-counted c (take 50 (range 100)))] (first s) @c)}
{:id :cht/drop-then-map :form (let [c (atom 0) s (probe-lz-counted c (drop 1 (probe-lz-counted c (range 100))))] (first s) @c)}
{:id :cht/take-while-map :form (let [c (atom 0) s (take-while (fn [_] true) (probe-lz-counted c (range 100)))] (first s) @c)}
{:id :cht/partition :form (let [c (atom 0) s (partition 2 (probe-lz-counted c (range 100)))] (first s) @c)}
{:id :cht/interleave :form (let [c (atom 0) s (interleave (probe-lz-counted c (range 100)) (range 100))] (first s) @c)}
{:id :cht/distinct :form (let [c (atom 0) s (distinct (probe-lz-counted c (range 100)))] (first s) @c)}
{:id :cht/for-when :form (let [c (atom 0) s (for [x (range 100) :when (do (swap! c inc) (odd? x))] x)] (first s) @c)}
{:id :cht/for-nested :form (let [c (atom 0) s (for [x (range 3) y (range 100)] (do (swap! c inc) [x y]))] (first s) @c)}
{:id :cht/nth-32 :form (let [c (atom 0) s (probe-lz-counted c (range 100))] (nth s 32) @c)}
{:id :cht/second-chunk-via-rest :form (let [c (atom 0) s (probe-lz-counted c (range 100))] (first (drop 32 s)) @c)}
{:id :cht/reduce-early-chunked :form (let [c (atom 0) s (probe-lz-counted c (range 100))] [(reduce (fn [a x] (if (= x 2) (reduced a) (+ a x))) 0 s) @c])}
{:id :cht/some-chunked :form (let [c (atom 0) s (probe-lz-counted c (range 100))] [(some #(when (= % 40) %) s) @c])}
{:id :cht/list?-of-cells :predict :H :form [(list? (seq (map inc (list 1 2)))) (list? (seq (map inc [1 2]))) (list? (rest (seq (map inc (list 1 2))))) (list? (seq (filter odd? (list 1 2 3))))]}

{:section "S4b: infinite sources" :predict :S}
{:id :inf/take-range :form (take 5 (range))}
{:id :inf/nth-range :form (nth (range) 100)}
{:id :inf/filter-range :form (first (filter #(> % 1000) (range)))}
{:id :inf/take-iterate-drop :form (take 3 (drop 10 (iterate inc 0)))}
{:id :inf/take-cycle :form (take 5 (cycle [1 2 3]))}
{:id :inf/take-repeat :form (take 2 (repeat :x))}
{:id :inf/lazy-cat-range :form (take 4 (lazy-cat [:a] (range)))}
{:id :inf/map-two-infinite :form (take 3 (map + (range) (iterate inc 10)))}
{:id :inf/fib :form (letfn [(fib [a b] (lazy-seq (cons a (fib b (+ a b)))))] (nth (fib 0 1) 50))}
{:id :inf/repeatedly :form (let [c (atom 0)] [(vec (take 3 (repeatedly (fn [] (swap! c inc))))) @c])}
{:id :inf/count-take-range :form (count (take 100000 (range)))}
{:id :inf/iterate-calls-nth :form (let [c (atom 0) s (iterate (fn [x] (swap! c inc) (inc x)) 0)] [(nth s 5) @c])}
{:id :inf/iterate-calls-first :form (let [c (atom 0) s (iterate (fn [x] (swap! c inc) (inc x)) 0)] [(first s) @c])}
{:id :inf/iterate-calls-rest :form (let [c (atom 0) s (iterate (fn [x] (swap! c inc) (inc x)) 0)] (rest s) @c)}
{:id :inf/iterate-calls-next :form (let [c (atom 0) s (iterate (fn [x] (swap! c inc) (inc x)) 0)] (next s) @c)}
{:id :inf/iterate-calls-rest-rest :form (let [c (atom 0) s (iterate (fn [x] (swap! c inc) (inc x)) 0)] (rest (rest s)) @c)}
{:id :inf/iterate-memo :form (let [c (atom 0) s (iterate (fn [x] (swap! c inc) (inc x)) 0)] (nth s 3) (nth s 3) @c)}
{:id :inf/cycle-seqs-at-creation :form (let [c (atom 0) s (cycle (probe-lz-counted c (list 1 2)))] @c)}
{:id :inf/cycle-memo :form (let [c (atom 0) s (cycle (probe-lz-counted c (list 1 2)))] (nth s 5) @c)}
{:id :inf/iterate-throws-later :form (let [s (iterate (fn [x] (if (= x 2) (throw (ex-info "it" {})) (inc x))) 0)] [(nth s 2) (try (nth s 3) (catch #?(:clj Exception :cljs :default) _ :t))])}
{:id :inf/range-zero-step :form (take 3 (range 1 5 0))}

{:section "S4b: re-entrant forcing (bounded)" :predict :U}
{:id :lzre/bounded-self-force
 :setup [(def probe-lz-rec (atom 0))
         (def probe-lz-self (lazy-seq (if (< (swap! probe-lz-rec inc) 3) (cons @probe-lz-rec (seq probe-lz-self)) [:base])))]
 :form [(vec probe-lz-self) @probe-lz-rec]}

{:section "S4b: two threads force one lazy seq (JVM hosts)" :predict :U}
{:id :lzc/two-futures-force-once
 :form #?(:clj (let [c (atom 0) s (lazy-seq (swap! c inc) (Thread/sleep 50) [1]) f1 (future (doall s)) f2 (future (doall s))] [@f1 @f2 @c])
          :cljs :no-threads)}
