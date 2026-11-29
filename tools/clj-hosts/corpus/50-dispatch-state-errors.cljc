;; §3.5 Dispatch, state and errors — protocols, multimethods, atoms, transients, refs,
;; exceptions and built-in errors.

{:section "3.5 protocols and multimethods" :predict :S}
{:id :proto/extend :setup [(defprotocol ProbeP (pp [x]))
                           (extend-protocol ProbeP nil (pp [_] :nil) #?(:clj String :cljs string) (pp [_] :string) #?(:clj clojure.lang.IPersistentVector :cljs PersistentVector) (pp [_] :vector))]
 :form [(pp nil) (pp "a") (pp [1]) (satisfies? ProbeP "a") (satisfies? ProbeP 1)]}
{:id :proto/no-impl :form (pp 1)}
{:id :proto/default :predict :H :setup [(defprotocol ProbeQ (pq [x])) (extend-protocol ProbeQ #?(:clj Object :cljs default) (pq [_] :default))] :form [(pq 1) (pq :k) (pq nil)]}
{:id :proto/record-impl :setup [(defrecord ProbeS [v] ProbeP (pp [this] [:s v]))] :form [(pp (->ProbeS 1)) (satisfies? ProbeP (->ProbeS 1))]}
{:id :proto/reify :form (pp (reify ProbeP (pp [_] :reified)))}
{:id :proto/deftype :setup [(deftype ProbeT [a] ProbeP (pp [_] [:t a]))] :form [(pp (ProbeT. 1)) (.-a (ProbeT. 2))]}
{:id :multi/dispatch :setup [(defmulti probe-mm (fn [x] (:t x)))
                             (defmethod probe-mm :a [_] :got-a)
                             (defmethod probe-mm :default [_] :dflt)]
 :form [(probe-mm {:t :a}) (probe-mm {:t :b})]}
{:id :multi/no-method :setup [(defmulti probe-mm2 identity) (defmethod probe-mm2 1 [_] :one)] :form (probe-mm2 2)}
{:id :multi/hierarchy :form (let [h (-> (make-hierarchy) (derive :probe/child :probe/parent) (derive :probe/grandchild :probe/child))]
                              [(isa? h :probe/grandchild :probe/parent) (parents h :probe/child) (ancestors h :probe/grandchild) (descendants h :probe/parent)])}
{:id :multi/hierarchy-dispatch :setup [(derive :probe/sq :probe/shape) (defmulti probe-area identity) (defmethod probe-area :probe/shape [_] :shape)] :form (probe-area :probe/sq)}
{:id :multi/prefer :setup [(defmulti probe-pref identity) (derive :probe/x :probe/p1) (derive :probe/x :probe/p2)
                           (defmethod probe-pref :probe/p1 [_] :p1) (defmethod probe-pref :probe/p2 [_] :p2)]
 :form (probe-pref :probe/x)}
{:id :multi/methods-count :form (count (methods probe-mm))}

{:section "3.5 atoms, volatiles, transients" :predict :S}
{:id :state/atom :form (let [a (atom 1)] [(swap! a inc) (reset! a 5) @a (compare-and-set! a 5 6) @a (swap-vals! a inc) (reset-vals! a 0)])}
{:id :state/atom-validator :form (let [a (atom 1 :validator pos?)] [(try (reset! a -1) (catch #?(:clj Exception :cljs :default) e :rejected)) @a])}
{:id :state/atom-watch :form (let [a (atom 1) l (atom [])] (add-watch a :w (fn [k r o n] (swap! l conj [o n]))) (swap! a inc) (reset! a 10) @l)}
{:id :state/volatile :form (let [v (volatile! 1)] (vswap! v inc) [@v (volatile? v)])}
{:id :state/transient :form [(persistent! (conj! (transient []) 1)) (persistent! (assoc! (transient {}) :a 1)) (persistent! (disj! (transient #{1 2}) 1))]}
{:id :state/transient-after-persistent :form (let [t (transient [])] (persistent! t) (conj! t 1))}
{:id :state/delay :form (let [c (atom 0) d (delay (swap! c inc) :v)] [(realized? d) @d @d @c (realized? d)])}
{:id :state/ref :predict :H :form (let [r (ref 1)] (dosync (alter r inc)) @r)}
{:id :state/agent :predict :H :form (let [a (agent 1)] (send a inc) (await a) @a)}
{:id :state/future :predict :H :form @(future (+ 1 2))}
{:id :state/promise :predict nil :form (let [p (promise)] (deliver p 1) @p)}
{:id :state/locking :predict :H :form (locking :probe-lock 1)}

{:section "3.5 exceptions" :predict nil}
{:id :ex/ex-info-fns :predict :S :form (let [e (ex-info "m" {:a 1} (ex-info "cause" {:b 2}))] [(ex-message e) (ex-data e) (ex-message (ex-cause e)) (ex-data (ex-cause e))])}
{:id :ex/ex-info-nil-data :form (ex-data (ex-info "m" nil))}
{:id :ex/ex-info-message-nil :form (ex-message (ex-info nil {}))}
{:id :ex/throw-non-throwable :predict :H :form (throw 1)}
{:id :ex/throw-string :predict :H :form (throw "s")}
{:id :ex/catch-all :predict :S :form (try (/ 1 (identity 0)) (catch #?(:clj Throwable :cljs :default) _ :caught))}
{:id :ex/catch-specific-class :predict :H :form (try (nth [] 1) (catch #?(:clj IndexOutOfBoundsException :cljs js/Error) _ :caught))}
{:id :ex/assert :form (assert (= 1 2) "nope")}
{:id :ex/assert-caught-by-exception :form (try (assert false) (catch #?(:clj Exception :cljs :default) _ :caught-as-exception))}
{:id :ex/ex-message-non-ex :form (ex-message 1)}
{:id :ex/throwable-to-map :predict nil :form (let [m (Throwable->map (ex-info "m" {:a 1}))] [(:cause m) (:data m)])}

{:section "3.5 built-in errors (claim level: throws)" :predict :S :note "the report: a shared semantics can claim 'throws' but not which class"}
{:id :err/nth-vector :form (nth [1] 5)}
{:id :err/nth-list :form (nth (quote (1)) 5)}
{:id :err/nth-string :form (nth "ab" 5)}
{:id :err/nth-map :form (nth {:a 1} 0)}
{:id :err/nth-nil :predict :S :form [(nth nil 1) (nth [1] 5 :nf) (get [1] 5)]}
{:id :err/vector-as-fn :form ([1 2] 5)}
{:id :err/pop-empty :form (pop [])}
{:id :err/pop-empty-list :form (pop ())}
{:id :err/peek-empty :predict :S :form [(peek []) (peek ())]}
{:id :err/first-of-number :form (first 1)}
{:id :err/count-number :form (count 1)}
{:id :err/seq-keyword :form (seq :a)}
{:id :err/assoc-vector-oob :form (assoc [1] 5 1)}
{:id :err/assoc-vector-at-count :predict :S :form (assoc [1 2] 2 3)}
{:id :err/conj-map-bad-pair :form (conj {} [:a])}
{:id :err/hash-map-odd :form (hash-map :a)}
{:id :err/subvec-bad :form (subvec [1 2 3] 2 1)}
{:id :err/call-nil :form (nil 1)}
{:id :err/call-string :form ("a" 1)}
{:id :err/call-number :form (1 2)}
{:id :err/name-nil :form (name nil)}
{:id :err/keyword-on-string :predict :S :form [(:a "abc") (get "abc" :a) (get 1 :a) (:a nil)]}
{:id :err/contains-list :form (contains? (quote (1)) 0)}
{:id :err/contains-string :form (contains? "ab" 1)}
{:id :err/get-string-index :form (get "abc" 1)}
{:id :err/get-vector-float-index :form [(get [1 2] 1.5) (nth [1 2] 1.5)]}
{:id :err/reduce-empty-no-init :predict :S :form [(reduce + []) (reduce max [1])]}
{:id :err/reduce-empty-max :form (reduce max [])}
{:id :err/apply-non-seq :form (apply + 1)}
{:id :err/deref-nil :form (deref nil)}
{:id :err/disj-on-vector :form (disj [1] 1)}
{:id :err/dissoc-vector :form (dissoc [1] 0)}
{:id :err/merge-non-map :form (merge {:a 1} [:b 2])}
{:id :err/into-map-bad :form (into {} [1 2])}

{:section "library changes between Clojure 1.12 and 1.13 (found by the contract rows)" :predict nil}
{:id :lib/merge-map-then-vector :form (merge {:a 1} [:b 2])}
{:id :lib/merge-vector-first :form (merge [1] [2 3])}
{:id :lib/merge-nil-keyword :form (merge nil :a)}
{:id :lib/select-keys-non-map :form (select-keys 3 [:a])}
{:id :lib/select-keys-vector :form (select-keys [10 20 30] [0 2])}
{:id :lib/bigdec-long :form [(bigdec 1) (pr-str (bigdec 1)) (bigdec 1.5)]}
