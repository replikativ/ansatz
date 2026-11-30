;; CljCore S2: the prelude (doc/clj-core-design.md §1.4). The clojure.core functions the model
;; covers, as Clojure source over the primitive table, loaded by the front end into the vars
;; clojure.core/… (ansatz.clj-core.front, prelude mode: `(prim* :op args…)` is a primitive).
;;
;; Each function keeps clojure.core's arities, so a call at an arity Clojure does not have
;; throws ArityException as on the JVM; an arity or a case the model leaves out is
;; `(prim* :noClaim)`, never a guess. Calls of these functions at an arity where the JVM
;; inlines them become the primitive directly (front end); these definitions serve the other
;; arities and first-class uses ((apply + xs), (#'inc 1), (mapv inc v)).
;; Not here, so a use is no claim: laziness (map, filter, …; S3 realizes them under `quiet`),
;; state (atoms; S3), printing (M2), hashing, sorted collections, strings beyond str.

(defn reduce1 [f val coll]
  (loop [acc val s (prim* :seq coll)]
    (if s (recur (f acc (prim* :first s)) (prim* :next s)) acc)))

;; ── numbers ─────────────────────────────────────────────────────────────────────────────────

(defn + ([] 0) ([x] (prim* :num x)) ([x y] (prim* :add x y)) ([x y & more] (reduce1 + (prim* :add x y) more)))
(defn * ([] 1) ([x] (prim* :num x)) ([x y] (prim* :mul x y)) ([x y & more] (reduce1 * (prim* :mul x y) more)))
(defn - ([x] (prim* :neg x)) ([x y] (prim* :sub x y)) ([x y & more] (reduce1 - (prim* :sub x y) more)))
(defn inc [x] (prim* :inc x))
(defn dec [x] (prim* :dec x))
(defn zero? [x] (prim* :zeroQ x))
(defn pos? [x] (prim* :posQ x))
(defn neg? [x] (prim* :negQ x))
(defn num [x] (prim* :num x))

(defn < ([x] true) ([x y] (prim* :lt x y))
  ([x y & more] (if (prim* :lt x y)
                  (if (prim* :next more) (recur y (prim* :first more) (prim* :next more)) (prim* :lt y (prim* :first more)))
                  false)))
(defn > ([x] true) ([x y] (prim* :gt x y))
  ([x y & more] (if (prim* :gt x y)
                  (if (prim* :next more) (recur y (prim* :first more) (prim* :next more)) (prim* :gt y (prim* :first more)))
                  false)))
(defn <= ([x] true) ([x y] (prim* :le x y))
  ([x y & more] (if (prim* :le x y)
                  (if (prim* :next more) (recur y (prim* :first more) (prim* :next more)) (prim* :le y (prim* :first more)))
                  false)))
(defn >= ([x] true) ([x y] (prim* :ge x y))
  ([x y & more] (if (prim* :ge x y)
                  (if (prim* :next more) (recur y (prim* :first more) (prim* :next more)) (prim* :ge y (prim* :first more)))
                  false)))
(defn == ([x] true) ([x y] (prim* :numEq x y))
  ([x y & more] (if (prim* :numEq x y)
                  (if (prim* :next more) (recur y (prim* :first more) (prim* :next more)) (prim* :numEq y (prim* :first more)))
                  false)))

;; ── equality, identity, truthiness, types ───────────────────────────────────────────────────

(defn = ([x] true) ([x y] (prim* :eq x y))
  ([x y & more] (if (prim* :eq x y)
                  (if (prim* :next more) (recur y (prim* :first more) (prim* :next more)) (prim* :eq y (prim* :first more)))
                  false)))
(defn not= ([x] false) ([x y] (prim* :not (prim* :eq x y))) ([x y & more] (prim* :not (apply = x y more))))
(defn identical? [x y] (prim* :identical x y))
(defn not [x] (prim* :not x))
(defn boolean [x] (prim* :boolean x))
(defn identity [x] x)
(defn nil? [x] (prim* :nilQ x))
(defn some? [x] (prim* :not (prim* :nilQ x)))
(defn true? [x] (prim* :identical x true))
(defn false? [x] (prim* :identical x false))
(defn fn? [x] (prim* :fnQ x))
(defn var? [v] (prim* :varQ v))
(defn seq? [x] (prim* :seqQ x))
(defn vector? [x] (prim* :vectorQ x))
(defn map? [x] (prim* :mapQ x))
(defn set? [x] (prim* :setQ x))
(defn list? [x] (prim* :listQ x))
(defn coll? [x] (prim* :collQ x))
(defn string? [x] (prim* :stringQ x))
(defn keyword? [x] (prim* :keywordQ x))
(defn symbol? [x] (prim* :symbolQ x))
(defn number? [x] (prim* :numberQ x))
(defn int? [x] (prim* :intQ x))
(defn boolean? [x] (prim* :booleanQ x))

;; ── collections ─────────────────────────────────────────────────────────────────────────────

(defn count [coll] (prim* :count coll))
(defn nth ([coll index] (prim* :nth coll index)) ([coll index not-found] (prim* :nth3 coll index not-found)))
(defn get ([map key] (prim* :get map key)) ([map key not-found] (prim* :get3 map key not-found)))
(defn seq [coll] (prim* :seq coll))
(defn first [coll] (prim* :first coll))
(defn rest [coll] (prim* :rest coll))
(defn next [coll] (prim* :next coll))
(defn second [x] (prim* :first (prim* :next x)))
(defn nnext [x] (prim* :next (prim* :next x)))
(defn cons [x seq] (prim* :cons x seq))
(defn empty? [coll] (prim* :not (prim* :seq coll)))
(defn conj
  ([] [])
  ([coll] coll)
  ([coll x] (prim* :conj coll x))
  ([coll x & xs] (if xs (recur (prim* :conj coll x) (prim* :first xs) (prim* :next xs)) (prim* :conj coll x))))
(defn assoc
  ([map key val] (prim* :assoc map key val))
  ([map key val & kvs]
   (let [ret (prim* :assoc map key val)]
     (if kvs
       (if (prim* :next kvs)
         (recur ret (prim* :first kvs) (prim* :first (prim* :next kvs)) (prim* :next (prim* :next kvs)))
         (prim* :noClaim))
       ret))))
(defn vector [& args] (prim* :vecOf args))
(defn list [& items] (prim* :listOf items))
(defn vec [coll] (prim* :vecOf (prim* :seq coll)))
(defn str [& xs] (prim* :strAll xs))
(defn range
  ([] (prim* :noClaim))
  ([end] (prim* :range 0 end 1))
  ([start end] (prim* :range start end 1))
  ([start end step] (prim* :range start end step)))
(defn last [s] (if (prim* :next s) (recur (prim* :next s)) (prim* :first s)))
(defn reduce
  ([f coll] (let [s (prim* :seq coll)] (if s (reduce1 f (prim* :first s) (prim* :next s)) (f))))
  ([f val coll] (reduce1 f val coll)))
(defn mapv
  ([f coll] (loop [s (prim* :seq coll) acc []]
              (if s (recur (prim* :next s) (prim* :conj acc (f (prim* :first s)))) acc)))
  ([f c1 c2] (prim* :noClaim))
  ([f c1 c2 c3] (prim* :noClaim))
  ([f c1 c2 c3 & colls] (prim* :noClaim)))
(defn into
  ([] [])
  ([to] to)
  ([to from] (reduce1 conj to from))
  ([to xform from] (prim* :noClaim)))

;; ── functions ───────────────────────────────────────────────────────────────────────────────

(defn spread [arglist]
  (if (prim* :nilQ arglist)
    nil
    (if (prim* :nilQ (prim* :next arglist))
      (prim* :seq (prim* :first arglist))
      (prim* :cons (prim* :first arglist) (spread (prim* :next arglist))))))

(defn apply
  ([f args] (prim* :apply f (prim* :seq args)))
  ([f x args] (prim* :apply f (prim* :cons x args)))
  ([f x y args] (prim* :apply f (prim* :cons x (prim* :cons y args))))
  ([f x y z args] (prim* :apply f (prim* :cons x (prim* :cons y (prim* :cons z args)))))
  ([f a b c d & args] (prim* :apply f (prim* :cons a (prim* :cons b (prim* :cons c (prim* :cons d (spread args))))))))

(defn deref ([ref] (prim* :deref ref)) ([ref timeout-ms timeout-val] (prim* :noClaim)))

;; ── exceptions ──────────────────────────────────────────────────────────────────────────────

(defn ex-info ([msg map] (prim* :exInfo msg map nil)) ([msg map cause] (prim* :exInfo msg map cause)))
(defn ex-data [ex] (prim* :exData ex))
(defn ex-message [ex] (prim* :exMessage ex))

;; ── not modelled yet: state (S3) and output (M2) ────────────────────────────────────────────

(defn atom [& args] (prim* :noClaim))
(defn swap! [& args] (prim* :noClaim))
(defn reset! [& args] (prim* :noClaim))
(defn volatile! [& args] (prim* :noClaim))
(defn vreset! [& args] (prim* :noClaim))
(defn println [& args] (prim* :noClaim))
(defn print [& args] (prim* :noClaim))
(defn prn [& args] (prim* :noClaim))
(defn pr [& args] (prim* :noClaim))
(defn newline [& args] (prim* :noClaim))
