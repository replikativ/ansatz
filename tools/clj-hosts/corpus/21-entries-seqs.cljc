;; CljCore S4 probes (modules/clj-core/doc/clj-core-design.md §8, S4): map entries as values
;; (D15, Q14), the kinds of sequences (Cons cells, lazy seqs), the js hosts' small-set order,
;; -0 on the js hosts and macros that expand to nil or false. Probe format: see ../README.md.

{:section "S4: map entries"}
{:id :s4e/key-first :form (key (first {:a 1}))}
{:id :s4e/val-first :form (val (first {:a 1}))}
{:id :s4e/entry-q-first :form (map-entry? (first {:a 1}))}
{:id :s4e/entry-q-vector :form (map-entry? [:a 1])}
{:id :s4e/entry-q-nil :form (map-entry? nil)}
{:id :s4e/entry-q-seq-of-map :form (map-entry? (first (seq {:a 1 :b 2})))}
{:id :s4e/key-vector-throws :form (key [1 2])}
{:id :s4e/val-nil-throws :form (val nil)}
{:id :s4e/find-map :form (find {:a 1 :b 2} :b)}
{:id :s4e/find-map-absent :form (find {:a 1} :z)}
{:id :s4e/find-map-nil-val :form (val (find {:a nil} :a))}
{:id :s4e/find-nil :form (find nil :a)}
{:id :s4e/find-vector :form (find [5 6] 1)}
{:id :s4e/find-vector-out :form (find [5 6] 2)}
{:id :s4e/find-vector-neg :form (find [5 6] -1)}
{:id :s4e/find-entry-q :form (map-entry? (find {:a 1} :a))}
{:id :s4e/find-vector-key :form (key (find [5 6] 0))}
{:id :s4e/find-stored-key :form (key (find {[1] :a} '(1)))
 :note "the stored key, not the given one (RT.find; cljs IFind)"}
{:id :s4e/find-set :form (find #{1} 1)}
{:id :s4e/find-big-map :form (val (find (zipmap (range 10) (range 10)) 7))}
{:id :s4e/key-closure-val :form (key (first {:f inc}))}
{:id :s4e/keys-closure-vals :form (vec (keys {:f inc :g dec}))}
{:id :s4e/map-key :form (vec (map key {:a 1 :b 2}))}
{:id :s4e/map-val :form (vec (map val {:a 1 :b 2}))}
{:id :s4e/entry-vector-q :form (vector? (first {:a 1}))}
{:id :s4e/entry-conj :form (conj (first {:a 1}) 2)}
{:id :s4e/entry-conj-q :form (map-entry? (conj (first {:a 1}) 2))}
{:id :s4e/entry-assoc :form (assoc (first {:a 1}) 1 :x)}
{:id :s4e/entry-assoc-q :form (map-entry? (assoc (first {:a 1}) 1 :x))}
{:id :s4e/entry-eq :form (= (first {:a 1}) [:a 1])}
{:id :s4e/entry-invoke :form ((first {:a 1}) 0)}
{:id :s4e/entry-count :form (count (first {:a 1}))}
{:id :s4e/entry-nth :form (nth (first {:a 1}) 1)}
{:id :s4e/entry-get :form (get (first {:a 1}) 0)}
{:id :s4e/entry-destructure :form (let [[k v] (first {:a 1})] [k v])}
{:id :s4e/entry-into-map :form (into {} [(first {:a 1}) (first {:b 2})])}
{:id :s4e/entry-seq :form (seq (first {:a 1}))}

{:section "S4: empty"}
{:id :s4e/empty-entry :form (empty (first {:a 1}))}
{:id :s4e/empty-vector :form (empty [1 2])}
{:id :s4e/empty-list :form (empty '(1))}
{:id :s4e/empty-map :form (empty {:a 1})}
{:id :s4e/empty-set :form (empty #{1})}
{:id :s4e/empty-vector-seq :form (empty (seq [1 2]))}
{:id :s4e/empty-lazy :form (empty (map inc [1]))}
{:id :s4e/empty-cons :form (empty (cons 1 [2]))}
{:id :s4e/empty-string :form (empty "ab")}
{:id :s4e/empty-nil :form (empty nil)}
{:id :s4e/empty-number :form (empty 1)}
{:id :s4e/empty-fn :form (empty inc)}

{:section "S4: Cons cells"}
{:id :s4s/cons-list-q :form (list? (cons 1 '(2)))}
{:id :s4s/cons-nil-list-q :form (list? (cons 1 nil))}
{:id :s4s/cons-vector-list-q :form (list? (cons 1 [2]))}
{:id :s4s/cons-seq-q :form (seq? (cons 1 [2]))}
{:id :s4s/cons-on-list :form (cons 1 '(2))}
{:id :s4s/cons-on-vector :form (cons 1 [2])}
{:id :s4s/cons-on-empty-vector :form (cons 1 [])}
{:id :s4s/seq-of-cons :form (seq (cons 1 '(2)))}
{:id :s4s/rest-cons-list :form (rest (cons 1 '(2)))}
{:id :s4s/next-cons-list :form (next (cons 1 '(2 3)))}
{:id :s4s/rest-cons-vector :form (rest (cons 1 [2 3]))}
{:id :s4s/next-cons-vector :form (next (cons 1 [2 3]))}
{:id :s4s/rest-cons-lazy :form (rest (cons 1 (map inc [0])))}
{:id :s4s/rest-cons-empty-list :form (rest (cons 1 ()))}
{:id :s4s/rest-cons-empty-vector :form (rest (cons 1 []))}
{:id :s4s/next-cons-single :form (next (cons 1 '()))}
{:id :s4s/rest-rest-cons2 :form (rest (rest (cons 1 (cons 2 '(3)))))}
{:id :s4s/rest-cons2 :form (rest (cons 1 (cons 2 '(3))))}
{:id :s4s/conj-seq :form (conj (seq [1 2]) 0)}
{:id :s4s/rest-conj-seq :form (rest (conj (seq [1 2]) 0))}
{:id :s4s/conj-lazy :form (conj (map inc [0 1]) 1)}
{:id :s4s/rest-conj-lazy :form (rest (conj (map inc [0 1]) 1))}
{:id :s4s/rest-conj-list :form (rest (conj '(1 2) 0))}
{:id :s4s/apply-rest-cons :form (apply (fn [& r] [r (list? r)]) (cons 1 '(2)))}
{:id :s4s/recursive-build :form (letfn [(f [n] (if (zero? n) nil (cons n (f (dec n)))))] (let [s (f 3)] [s (rest s) (rest (rest s)) (list? (rest (rest s)))]))}

{:section "S4: lazy seqs"}
{:id :s4s/lazy-itself :form (map inc [0 1])}
{:id :s4s/lazy-list-q :form (list? (map inc [0 1]))}
{:id :s4s/seq-lazy :form (seq (map inc [0 1]))}
{:id :s4s/seq-lazy-list-q :form (list? (seq (map inc [0 1])))}
{:id :s4s/seq-lazy-chunked-list-q :form (list? (seq (map inc (vec (range 40)))))}
{:id :s4s/next-lazy :form (next (map inc [0 1]))}
{:id :s4s/rest-lazy :form (rest (map inc [0 1]))}
{:id :s4s/rest-lazy-last :form (rest (map inc [0]))}
{:id :s4s/seq-filter :form (seq (filter odd? [1 2 3]))}
{:id :s4s/lazy-empty :form (map inc [])}
{:id :s4s/seq-lazy-empty :form (seq (map inc []))}
{:id :s4s/destructure-lazy-rest :form (let [[a & r] (map inc [1 2 3])] [a r])}
{:id :s4s/destructure-vector-rest :form (let [[a & r] [1 2 3]] [a r])}
{:id :s4s/apply-lazy :form (apply + (map inc [1 2 3]))}
{:id :s4s/apply-lazy-rest-list-q :form (apply (fn [& r] (list? r)) (map inc [1 2]))}
{:id :s4s/seq-keys :form (seq (keys {:a 1 :b 2}))}
{:id :s4s/rest-keys :form (rest (keys {:a 1 :b 2}))}
{:id :s4s/keys-list-q :form (list? (keys {:a 1 :b 2}))}

{:section "S4: small sets on the js hosts"}
{:id :s4s/set-conj-order-ab :form (vec (conj #{:a} :b))}
{:id :s4s/set-conj-order-ba :form (vec (conj #{:b} :a))}
{:id :s4s/set-literal-order :form (vec #{:x :y :z})}
{:id :s4s/set-literal-computed-order :form (vec #{(keyword "p") :q :r})}
{:id :s4s/set-reduce :form (reduce + #{1 2 3})}
{:id :s4s/set-first-single :form (first #{:a})}
{:id :s4s/set-nested-constant :form (vec (first [#{:u :v :w}]))}
{:id :s4s/set-quoted :form (vec '#{:u :v :w})}

{:section "S4: -0 on the js hosts"}
{:id :s4n/neg-zero :form (- 0)}
{:id :s4n/mul-zero-neg :form (* 0 -1)}
{:id :s4n/mul-neg-zero :form (* -2 0)}
{:id :s4n/mul-zero-zero :form (* 0 0)}
{:id :s4n/sub-zero :form (- 0 0)}
{:id :s4n/neg-zero-eq :form (= (- 0) 0)}

{:section "S4: macros that expand to nil or false"}
{:id :s4m/cond-empty :form (cond)}
{:id :s4m/cond-no-match :form (cond false 1)}
{:id :s4m/or-empty :form (or)}
{:id :s4m/and-false :form (and false)}
{:id :s4m/when-false :form (when false 1)}
{:id :s4m/cond-fn :form ((fn [a b] (cond (< a b) a (> a b) b :else 0)) 1 2)}
