;; Review probes for CljCore (modules/clj-core/doc/clj-core-design.md §10, "Review findings"): each section
;; demonstrates a suspected gap or wrong claim of the model, or a host fact a design decision
;; rests on. Probe format: see ../README.md.

{:section "review: primitive type hints" :predict :H}
{:id :rev/hint-double-param :form ((fn [^double x] x) 1)}
{:id :rev/hint-long-param-double :form #?(:clj ((fn [^long x] x) 1.5) :cljs :not-compiled)
 :note "a ^long parameter truncates a double argument on the JVM compiler"}
{:id :rev/hint-long-param-char :form #?(:clj ((fn [^long x] x) \a) :cljs :not-compiled)}
{:id :rev/hint-long-param-string :form ((fn [^long x] x) "a")}
{:id :rev/hint-return-long :form #?(:clj ((fn ^long [x] x) 1.5) :cljs :not-compiled)}
{:id :rev/hint-defn-double :setup [(defn probe-rev-hinted [^double x] x)] :form (probe-rev-hinted 2)}
{:id :rev/hint-object-tag :form ((fn [^String x] x) 1)
 :note "control: a non-primitive tag is only a hint"}

{:section "review: ^:const" :predict :H}
{:id :rev/const-redef :setup [(def ^:const probe-rev-k 1) (defn probe-rev-kf [] probe-rev-k) (def probe-rev-k 2)]
 :form (probe-rev-kf)}

{:section "review: evaluated metadata" :predict :S}
{:id :rev/vector-meta-throws :form ^{:k (throw (ex-info "meta" {}))} [1 2]}
{:id :rev/fn-meta-throws :form (let [f ^{:k (throw (ex-info "meta" {}))} (fn [] 1)] (f))}
{:id :rev/def-meta-throws :form (def ^{:k (throw (ex-info "meta" {}))} probe-rev-m 1)}

{:section "review: throw nil" :predict :H}
{:id :rev/throw-nil-cce :form (try (throw nil) (catch #?(:clj ClassCastException :cljs :default) e :caught))}
{:id :rev/throw-nil-exception :form (try (throw nil) (catch #?(:clj Exception :cljs :default) e :caught))}

{:section "review: indices outside int range" :predict :H}
{:id :rev/get-vec-2p32 :form (get [1 2] 4294967296)}
{:id :rev/invoke-vec-2p32 :form ([1 2] 4294967296)}
{:id :rev/assoc-vec-2p32 :form (assoc [1 2] 4294967296 :x)}
{:id :rev/nth3-vec-2p32 :form (nth [1 2] 4294967296 :d)}
{:id :rev/get-vec-neg :form (get [:a :b] -4294967295)}
{:id :rev/get3-vec-2p32 :form (get [1 2] 4294967297 :d)}

{:section "review: rest parameter via apply" :predict :S}
{:id :rev/apply-rest-list :form (apply (fn [& r] r) '(1 2))}
{:id :rev/apply-rest-list? :form (apply (fn [& r] (list? r)) '(1 2))}
{:id :rev/apply-rest-tail-list? :form (apply (fn [a & r] (list? r)) '(1 2 3))}
{:id :rev/apply-rest-vector-list? :form (apply (fn [& r] (list? r)) [1 2])
 :note "control: a vector's seq is not a list"}
{:id :rev/call-rest-list? :form ((fn [& r] (list? r)) 1 2)
 :note "control: a direct call passes an array seq"}

{:section "review: keys, vals, map entries on non-maps" :predict :H}
{:id :rev/keys-of-pairs :form (vec (keys [[1 2]]))}
{:id :rev/vals-of-pairs :form (vec (vals [[1 2]]))}
{:id :rev/keys-of-entries :form (vec (keys [(first {:a 1})]))}
{:id :rev/key-of-vector :form (key [1 2])}
{:id :rev/map-entry?-of-first :form [(map-entry? (first {:a 1})) (map-entry? [1 2])]}

{:section "review: dynamic vars and binding" :predict :H}
{:id :rev/redef-clears-dynamic :setup [(def ^:dynamic probe-rev-dyn 1) (def probe-rev-dyn 2)]
 :form (binding [probe-rev-dyn 3] probe-rev-dyn)}
{:id :rev/binding-duplicate-var :setup [(def ^:dynamic probe-rev-dd 0)]
 :form [(binding [probe-rev-dd 1 probe-rev-dd 2] probe-rev-dd) probe-rev-dd]}
{:id :rev/binding-parallel :setup [(def ^:dynamic probe-rev-pa 1) (def ^:dynamic probe-rev-pb 0)]
 :form (binding [probe-rev-pa 10 probe-rev-pb probe-rev-pa] [probe-rev-pa probe-rev-pb])}

{:section "review: laziness and late binding" :predict :S}
{:id :rev/lazy-sees-redefinition :setup [(defn probe-rev-h [x] x)]
 :form (let [s (map #(probe-rev-h %) [1 2])]
         (alter-var-root #'probe-rev-h (constantly (fn [x] (* 10 x))))
         (vec s))
 :note "an eager map would give [1 2]: S3's quiet must make var reads inside it no claim"}
