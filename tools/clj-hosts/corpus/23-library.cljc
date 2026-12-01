;; CljCore library additions (modules/clj-core/doc/clj-core-design.md §11, D26): transients
;; (copy on write; a stale transient is no claim), multimethods (dispatch by =; hierarchies are no
;; claim), float?/double?. Probe format: see ../README.md. In model-corpus.edn since D26.

{:section "D26: transients" :predict :S}
{:id :trn/conj-chain :form (persistent! (conj! (conj! (conj! (transient []) 1) 2) 3))}
{:id :trn/reduce-conj :form (persistent! (reduce conj! (transient []) (range 40)))}
{:id :trn/assoc-kvs :form (persistent! (assoc! (transient {}) :a 1 :b 2 :c 3))}
{:id :trn/assoc-vector :form (persistent! (assoc! (transient [1 2 3]) 1 :x 3 :y))}
{:id :trn/assoc-grow :form (let [m (persistent! (reduce (fn [t i] (assoc! t i (* i i))) (transient {}) (range 20)))] [(count m) (get m 7) (get m 19)])}
{:id :trn/dissoc :form (persistent! (dissoc! (transient {:a 1 :b 2 :c 3}) :a :c))}
{:id :trn/disj :form (persistent! (disj! (transient #{1 2 3}) 1 3))}
{:id :trn/pop :form [(persistent! (pop! (transient [1 2 3]))) (persistent! (pop! (pop! (transient [1 2]))))]}
{:id :trn/pop-empty :predict :H :form (pop! (transient []))}
{:id :trn/conj-arities :form [(persistent! (conj!)) (let [t (transient [1])] (identical? t (conj! t)))]}
{:id :trn/set-conj :form (persistent! (conj! (conj! (transient #{}) 1) 1))}
{:id :trn/map-conj-entry :form (persistent! (conj! (transient {}) [:a 1]))}
{:id :trn/persistent-twice :form (let [t (transient [])] (persistent! t) (persistent! t))}
{:id :trn/after-persistent-assoc :form (let [t (transient {})] (persistent! t) (assoc! t :a 1))}
{:id :trn/after-persistent-caught :form (let [t (transient [])] (persistent! t) (try (conj! t 1) (catch #?(:clj Exception :cljs js/Error) _ :exception) #?(:clj (catch Throwable _ :error))))}
{:id :trn/stale-vector :predict :H :form (let [t (transient [])] (conj! t 1) (count (persistent! t)))}
{:id :trn/stale-map :predict :H :form (let [t (transient {})] (assoc! t :a 1) (persistent! t))}
{:id :trn/of-list :predict :H :form (transient (list 1 2))}
{:id :trn/of-nil :predict :H :form (transient nil)}
{:id :trn/not-a-coll :form [(vector? (transient [])) (map? (transient {})) (coll? (transient []))]}
{:id :trn/persistent-of-vector :form (persistent! [1 2])}
{:id :trn/into-like :form (let [t (reduce (fn [t x] (conj! t (* 2 x))) (transient #{}) [1 2 3 2])] (persistent! t))}

{:section "D26: multimethods" :predict :S}
{:id :mm/dispatch-default-option
 :setup [(defmulti probe-mm-d :kind :default :none)
         (defmethod probe-mm-d :circle [x] [:circle (:r x)])
         (defmethod probe-mm-d :none [x] :other)]
 :form [(probe-mm-d {:kind :circle :r 2}) (probe-mm-d {:kind :square}) (probe-mm-d {})]}
{:id :mm/dispatch-values
 :setup [(defmulti probe-mm-v (fn [a b] [a b]))
         (defmethod probe-mm-v [:x :y] [a b] :xy)
         (defmethod probe-mm-v [1 2] [a b] (+ a b))
         (defmethod probe-mm-v nil [a b] :never)
         (defmethod probe-mm-v :default [a b] :dflt)]
 :form [(probe-mm-v :x :y) (probe-mm-v 1 2) (probe-mm-v 2 1) (probe-mm-v "a" "b")]}
{:id :mm/string-and-nil
 :setup [(defmulti probe-mm-s identity)
         (defmethod probe-mm-s "a" [_] :str)
         (defmethod probe-mm-s nil [_] :nil)
         (defmethod probe-mm-s 1 [_] :one)]
 :form [(probe-mm-s "a") (probe-mm-s nil) (probe-mm-s 1)]}
{:id :mm/no-method-caught :form (try (probe-mm-s 2) (catch #?(:clj IllegalArgumentException :cljs :default) _ :no-method))}
{:id :mm/no-method :form (probe-mm-s :b)}
{:id :mm/namespaced-exact
 :setup [(defmulti probe-mm-n identity) (defmethod probe-mm-n :probe-mm/a [_] :a) (defmethod probe-mm-n :default [_] :dflt)]
 :form (probe-mm-n :probe-mm/a)}
{:id :mm/namespaced-default :form (probe-mm-n :probe-mm/b)}
{:id :mm/redefine-keeps-methods
 :setup [(defmulti probe-mm-r identity) (defmethod probe-mm-r 1 [_] :one) (defmulti probe-mm-r inc)]
 :form [(probe-mm-r 1) (count (methods probe-mm-r))]}
{:id :mm/defmulti-value :setup [(defmulti probe-mm-x identity)] :form [(var? (defmulti probe-mm-x identity)) (nil? (defmulti probe-mm-x identity))]}
{:id :mm/methods :form [(count (methods probe-mm-v)) (contains? (methods probe-mm-v) [1 2]) ((get (methods probe-mm-s) "a") "a")]}
{:id :mm/get-method :form [((get-method probe-mm-s nil) nil) (nil? (get-method probe-mm-s :zz)) ((get-method probe-mm-v [9 9]) 9 9)]}
{:id :mm/method-replaced :setup [(defmulti probe-mm-p identity) (defmethod probe-mm-p 1 [_] :first) (defmethod probe-mm-p 1 [_] :second)]
 :form (probe-mm-p 1)}
{:id :mm/variadic-method :setup [(defmulti probe-mm-a (fn [& xs] (count xs))) (defmethod probe-mm-a 0 [] :none) (defmethod probe-mm-a :default [& xs] (vec xs))]
 :form [(probe-mm-a) (probe-mm-a 1 2) (apply probe-mm-a [3 4 5])]}
{:id :mm/fn? :predict :H :form [(fn? probe-mm-s) (ifn? probe-mm-s)]}
{:id :mm/higher-order :form (mapv probe-mm-s ["a" nil 1])}
{:id :mm/defmethod-on-fn :predict :H :form (defmethod inc 1 [_] 2)}

{:section "D26: float? and double?" :predict :H}
{:id :flt/on-integers :form [(float? 1) (double? 7) (float? 0) (double? -3)]}
{:id :flt/on-other :form [(float? nil) (float? :k) (double? "a") (float? [1.5]) (double? nil)]}
{:id :flt/on-doubles :form [(float? 1.5) (double? 2.25) (float? -0.5)]}
