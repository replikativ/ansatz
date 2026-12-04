(ns ansatz.codegen.value
  "Runtime values of kernel data: type descriptors and a codec between kernel terms and the
   values compiled code computes with.

   A descriptor is a small vector read off a closed kernel type:
     [:nat] [:int] [:float] [:bool] [:string]
     [:list d] [:option d] [:prod d1 d2]
     [:struct tn ctor-sym [[field-kw d] …]]       a registered (a/structure or malli) record
     [:inductive tn [{:name :cidx :fields [d …] :rep} …]]   a non-parametric inductive
     [:rec tn]                                    a recursive occurrence of an enclosing tn
     [:unknown printed-type]

   `kernel->runtime` decodes a kernel term to the value the compiled code would hold for it, by
   the same constructor representation codegen emits (`ansatz.codegen/constructor-rep`):
   records, tagged vectors, enums, nil-punned Option, cons lists. `runtime->kernel` encodes a
   runtime value as a closed kernel term with explicit type arguments (`List.cons Nat x xs`).
   Both walk a list spine with a loop, so a long list costs no stack.

   Two normalisers drive the decoder:
     `whnf-normalizer`  kernel evaluation (whnf at every descent, as malli's decode-val): the
                        differential lane compares the compiled function with this.
     `data-normalizer`  no evaluation: the term must already be data — constructors, literals,
                        numerals, `let`s of data and references to nullary constants whose
                        runtime value is registered. A closed nullary definition of this shape
                        gets its runtime value decoded instead of compiled (Lean compiles closed
                        terms as initializers; a large literal compiled as one JVM method
                        exceeds the 64 KB method limit and the compiler's stack)."
  (:require [clojure.string :as str]
            [ansatz.codegen :as codegen]
            [ansatz.codegen.lean-runtime :as rt]
            [ansatz.codegen.native :as native]
            [ansatz.codegen.numeric :as numeric]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.expr :as e]
            [ansatz.kernel.level :as lvl]
            [ansatz.kernel.name :as name]
            [ansatz.surface.ingest :as ingest])
  (:import [ansatz.kernel ConstantInfo TypeChecker]))

;; ── Kernel types → descriptors ───────────────────────────────────────────────────────────

(defn- head-name [ty]
  (let [h (e/get-app-fn ty)]
    (when (e/const? h) (name/->string (e/const-name h)))))

(defn- pi-domains
  "The binder types of a non-dependent Π telescope, nil if a later one depends on an earlier."
  [ty]
  (loop [t ty acc []]
    (if (e/forall? t)
      (when-not (e/has-loose-bvars? (e/forall-type t))
        (recur (e/forall-body t) (conj acc (e/forall-type t))))
      acc)))

(declare type-desc*)

(defn- struct-desc
  "A registered, non-parametric structure: field names from the registry, field descriptors
   from the constructor's type."
  [environment tn sinfo seen]
  (when-let [^ConstantInfo ci (env/lookup environment (name/from-string (str tn ".mk")))]
    (let [field-types (pi-domains (.type ci))]
      (when (and field-types (= (count field-types) (count (:fields sinfo)))
                 (zero? (.numParams ci)))
        [:struct tn (:ctor-sym sinfo)
         (mapv (fn [f t] [(keyword f) (type-desc* environment t seen)])
               (:fields sinfo) field-types)]))))

(def ^:private builtin-types
  #{"Nat" "Int" "Float" "Bool" "String" "Char" "List" "Option" "Prod" "Array" "ByteArray"})

(defn- inductive-desc
  "A non-parametric, non-indexed inductive in `Type` whose constructors run by the generic
   representation (tagged vector, enum, field vector or trivial structure), with closed,
   non-dependent field types. nil otherwise."
  [environment tn seen]
  (when-let [^ConstantInfo ind (env/lookup environment (name/from-string tn))]
    (when (and (.isInduct ind) (not (builtin-types tn))
               (zero? (.numParams ind)) (zero? (.numIndices ind))
               (empty? (.levelParams ind))
               ;; a type of values: not a proposition (whose proofs erase)
               (let [t (.type ind)] (and (e/sort? t) (not (lvl/level-zero? (e/sort-level t)))))
               (not (native/native-inductive tn))
               (not (contains? native/native-structures tn)))
      (let [seen (conj seen tn)
            ctors (mapv (fn [cn]
                          (let [^ConstantInfo ci (env/lookup environment cn)
                                fts (pi-domains (.type ci))]
                            (when (and fts (= (count fts) (.numFields ci))
                                       (not (codegen/lowered-constructor? (name/->string cn))))
                              {:name (name/->string cn) :cidx (.cidx ci)
                               :fields (mapv #(type-desc* environment % seen) fts)
                               :rep (codegen/constructor-rep environment ci)})))
                        (.ctors ind))]
        (when (every? some? ctors)
          [:inductive tn ctors])))))

(defn- type-desc* [environment ty seen]
  (if (e/has-loose-bvars? ty)
    [:unknown (e/->string ty)]
    (let [args (e/get-app-args ty)
          hn (head-name ty)
          sinfo (get @ingest/structure-registry hn)]
      (cond
        (and (empty? args) (#{"Nat" "Int" "Float" "Bool" "String"} hn))
        [(keyword (str/lower-case hn))]
        (and (= "List" hn) (= 1 (count args))) [:list (type-desc* environment (first args) seen)]
        (and (= "Option" hn) (= 1 (count args))) [:option (type-desc* environment (first args) seen)]
        (and (= "Prod" hn) (= 2 (count args)))
        [:prod (type-desc* environment (first args) seen) (type-desc* environment (second args) seen)]
        (and hn (empty? args) (seen hn)) [:rec hn]
        (and sinfo (empty? args))
        (or (struct-desc environment hn sinfo (conj seen hn)) [:unknown hn])
        (and hn (empty? args))
        (or (inductive-desc environment hn seen) [:unknown hn])
        :else [:unknown (e/->string ty)]))))

(defn type-desc
  "A descriptor for a closed kernel type, or [:unknown <printed type>]."
  [environment ty]
  (type-desc* environment ty #{}))

(defn- walk-desc
  "Does `pred` hold for every node of descriptor `d` (not entering [:rec])?"
  [pred d]
  (and (pred d)
       (case (first d)
         (:list :option) (walk-desc pred (second d))
         :prod (and (walk-desc pred (nth d 1)) (walk-desc pred (nth d 2)))
         :struct (every? (comp #(walk-desc pred %) second) (nth d 3))
         :inductive (every? (fn [c] (every? #(walk-desc pred %) (:fields c))) (nth d 2))
         true)))

(defn known?
  "Is every part of `d` described (no :unknown)?"
  [d]
  (walk-desc #(not= :unknown (first %)) d))

(defn codec?
  "Does the kernel codec carry every part of `d`? Float is described but not carried: the
   kernel does not evaluate Float arithmetic."
  [d]
  (walk-desc #(not (#{:unknown :float} (first %))) d))

(defn signature
  "{:params [desc …] :ret desc} of a defined kernel constant, read from its type. Implicit and
   instance binders make a polymorphic signature, whose descriptors then contain :unknown."
  [environment kname]
  (let [ci (env/lookup! environment (name/from-string (str kname)))]
    (loop [t (.type ^ConstantInfo ci) ps []]
      (if (e/forall? t)
        (recur (e/forall-body t) (conj ps (type-desc environment (e/forall-type t))))
        {:params ps :ret (type-desc environment t)}))))

(defn defs-of
  "The recursive definitions [:rec tn] may refer to inside `d`: tn → its descriptor."
  ([d] (defs-of {} d))
  ([defs d]
   (case (first d)
     (:list :option) (defs-of defs (second d))
     :prod (-> defs (defs-of (nth d 1)) (defs-of (nth d 2)))
     :struct (reduce (fn [m [_ fd]] (defs-of m fd)) (assoc defs (second d) d) (nth d 3))
     :inductive (reduce (fn [m c] (reduce defs-of m (:fields c))) (assoc defs (second d) d) (nth d 2))
     defs)))

;; ── Constructor values (codegen's representation, built from runtime fields) ─────────────

(defn ctor-value
  "The runtime value of constructor `c` ({:cidx :rep}) applied to runtime `fields`."
  [{:keys [cidx rep]} fields]
  (case (:kind rep)
    :native-inductive (throw (ex-info "codec: native inductive constructor" {:rep rep}))
    :native-structure ((:ctor (:rep rep)) fields)
    :map (let [optional (:optional rep #{})]
           (into (array-map)
                 (keep (fn [[f v]] (when-not (and (nil? v) (optional f)) [(keyword f) v])))
                 (map vector (:fields rep) fields)))
    :record (apply @(requiring-resolve (:ctor-sym rep)) fields)
    :tagged (into [cidx] fields)
    :enum (when-not (zero? cidx) cidx)
    :vector (vec fields)))

(defn struct-value
  "The runtime record of struct descriptor `d` from its field values in declared order."
  [d fields]
  (let [[_ sname ctor-sym fds] d]
    (if ctor-sym
      (apply @(requiring-resolve ctor-sym) fields)
      ;; a malli record omits an optional key whose value is `none` (nil)
      (let [optional (get-in @ingest/structure-registry [sname :optional] #{})]
        (into (array-map)
              (keep (fn [[[k _] v]] (when-not (and (nil? v) (optional (subs (str k) 1))) [k v])))
              (map vector fds fields))))))

(defn runtime-ctor
  "Which constructor of inductive descriptor `d` built runtime value `v`, and its fields:
   [ctor fields], or nil when `v` is not a value of `d`."
  [d v]
  (let [ctors (nth d 2)
        kinds (set (map (comp :kind :rep) ctors))]
    (cond
      (:tagged kinds)
      (when (and (vector? v) (seq v))
        (when-let [c (some #(when (= (:cidx %) (first v)) %) ctors)]
          (when (= (count (:fields c)) (dec (count v))) [c (subvec v 1)])))
      (:native-structure kinds) [(first ctors) [v]]
      (nil? v) (when-let [c (some #(when (and (zero? (:cidx %)) (= :enum (:kind (:rep %)))) %) ctors)]
                 [c []])
      (integer? v) (when-let [c (some #(when (and (== (:cidx %) v) (= :enum (:kind (:rep %)))) %) ctors)]
                     [c []])
      (vector? v) (when-let [c (some #(when (= :vector (:kind (:rep %))) %) ctors)]
                    (when (= (count (:fields c)) (count v)) [c v]))
      :else nil)))

;; ── Kernel → runtime ─────────────────────────────────────────────────────────────────────

(defn- undecodable [why x & [data]]
  (throw (ex-info (str "codec: undecodable kernel value (" why ")")
                  (merge {:kind ::undecodable :value (e/->string x)} data))))

(defn- runtime-nat [^java.math.BigInteger v]
  ;; as codegen emits a Nat literal: a long when it fits, else the BigInteger
  (if (< (.bitLength v) 63) (.longValue v) v))

(defn- const-name-str [h]
  (when (e/const? h) (name/->string (e/const-name h))))

(defn- head-args
  "[head-name args] of an application spine, without vector allocation for a constant."
  [x]
  (if (e/const? x)
    [(const-name-str x) []]
    (let [[h as] (e/get-app-fn-args x)] [(const-name-str h) as])))

(defrecord RuntimeValue [v])

(defn whnf-normalizer
  "Kernel evaluation: whnf at every descent (`fuel` steps for the TypeChecker)."
  [environment & {:keys [fuel] :or {fuel 200000000}}]
  (let [tc (doto (TypeChecker. environment) (.setFuel (long fuel)))
        red (.getReducer tc)]
    (fn [x] (.whnf red x))))

(def ^:private numeral-heads #{"OfNat.ofNat" "Neg.neg" "Nat.succ" "Int.ofNat" "Int.negSucc"})

(defn data-normalizer
  "No evaluation: a term is data when it is a literal or a constructor application, a numeral
   (`OfNat.ofNat`, `Neg.neg`, reduced by whnf), or a nullary constant whose runtime value is
   registered (its value is used, as compiled code would read its var). Anything else is
   undecodable, and the definition compiles as code."
  [environment]
  (let [whnf (whnf-normalizer environment :fuel 100000)]
    (fn [x]
      (cond
        (or (e/lit-nat? x) (e/lit-str? x)) x
        :else
        (let [h (e/get-app-fn x)
              hn (const-name-str h)
              ^ConstantInfo ci (when hn (env/lookup environment (e/const-name h)))]
          (cond
            (nil? ci) (undecodable "not data" x)
            (.isCtor ci) x
            (numeral-heads hn) (whnf x)
            (and (e/const? x) (:value? (get @ingest/arity-registry hn)))
            (let [sym (:sym (get @ingest/arity-registry hn))
                  var (when sym (resolve sym))]
              (if var (->RuntimeValue @var) (undecodable "nullary constant without a runtime value" x)))
            :else (undecodable "not data" x)))))))

(defn kernel->runtime
  "Decode kernel term `x` of descriptor `d` to its runtime value. `norm` brings a term to a
   constructor or literal head (`whnf-normalizer` or `data-normalizer`). Data `let`s are decoded
   once and their bound variables read back as runtime values. Throws ex-info with
   :kind ::undecodable when `x` is not a value the codec carries."
  ([environment norm d x] (kernel->runtime environment norm d x []))
  ([environment norm d x benv]
   (let [defs (defs-of d)
         desc-cache (java.util.HashMap.)
         let-desc (fn [ty] (or (.get desc-cache ty)
                               (let [ld (type-desc environment ty)]
                                 (.put desc-cache ty ld) ld)))]
     (letfn [(resolve-d [d] (if (= :rec (first d))
                              (or (defs (second d)) (throw (ex-info "codec: unbound [:rec]" {:desc d})))
                              d))
             ;; peel lets, read bound variables, normalise: [:expr x benv] or [:value v]
             (head [x benv]
               (loop [x x benv benv]
                 (cond
                   (e/mdata? x) (recur (e/mdata-expr x) benv)
                   (e/let? x)
                   (let [ld (let-desc (e/let-type x))]
                     (when-not (codec? ld) (undecodable "let of a non-data type" x))
                     (recur (e/let-body x) (conj benv (dec* ld (e/let-value x) benv))))
                   (e/bvar? x)
                   (let [i (e/bvar-idx x)]
                     (if (< i (count benv))
                       [:value (nth benv (- (count benv) 1 i))]
                       (undecodable "loose bound variable" x)))
                   :else
                   (let [y (norm x)]
                     (cond (instance? RuntimeValue y) [:value (:v y)]
                           (or (e/let? y) (e/mdata? y)) (recur y benv)
                           :else [:expr y benv])))))
             (dec* [d x benv]
               (let [d (resolve-d d)]
                 (if (= :list (first d))
                   (dec-list (second d) x benv)
                   (let [[k y benv] (head x benv)]
                     (if (= :value k) y (dec-node d y benv))))))
             (dec-list [ed x benv]
               (loop [x x benv benv acc (transient [])]
                 (let [[k y benv'] (head x benv)]
                   (if (= :value k)
                     (prepend (persistent! acc) y)
                     (let [[hn as] (head-args y)]
                       (cond
                         (= "List.nil" hn) (prepend (persistent! acc) nil)
                         (and (= "List.cons" hn) (= 3 (count as)))
                         (recur (nth as 2) benv' (conj! acc (dec* ed (nth as 1) benv')))
                         :else (undecodable "not a List constructor" y)))))))
             (prepend [elems tail]
               (let [base (if (or (nil? tail) (list? tail)) tail (apply list tail))]
                 (reduce (fn [l x] (conj l x)) base (rseq elems))))
             (dec-nat [y benv]
               (cond (e/lit-nat? y) (runtime-nat (e/lit-nat-val y))
                     :else (let [[hn as] (head-args y)]
                             (cond (= "Nat.zero" hn) 0
                                   (and (= "Nat.succ" hn) (= 1 (count as))) (inc' (dec* [:nat] (first as) benv))
                                   :else (undecodable "not a Nat" y)))))
             (dec-node [d y benv]
               (let [[hn as] (head-args y)
                     field (fn [fd i] (dec* fd (nth as i) benv))]
                 (case (first d)
                   :nat (dec-nat y benv)
                   :int (cond (and (= "Int.ofNat" hn) (= 1 (count as))) (field [:nat] 0)
                              (and (= "Int.negSucc" hn) (= 1 (count as)))
                              (numeric/neg-succ (field [:nat] 0))
                              :else (undecodable "not an Int" y))
                   :bool (case hn "Bool.true" true "Bool.false" false (undecodable "not a Bool" y))
                   :string (if (e/lit-str? y) (e/lit-str-val y) (undecodable "not a String literal" y))
                   :option (cond (and (= "Option.none" hn) (= 1 (count as))) nil
                                 (and (= "Option.some" hn) (= 2 (count as))) (rt/some-of (field (second d) 1))
                                 :else (undecodable "not an Option" y))
                   :prod (if (and (= "Prod.mk" hn) (= 4 (count as))
                                  (not (codegen/lowered-constructor? "Prod.mk")))
                           [(field (nth d 1) 2) (field (nth d 2) 3)]
                           (undecodable "not a Prod" y))
                   :struct (let [fds (nth d 3)]
                             (if (and (= (str (second d) ".mk") hn) (= (count fds) (count as)))
                               (struct-value d (map-indexed (fn [i [_ fd]] (field fd i)) fds))
                               (undecodable (str "not a " (second d)) y)))
                   :inductive (let [c (some #(when (= hn (:name %)) %) (nth d 2))]
                                (if (and c (= (count (:fields c)) (count as)))
                                  (ctor-value c (map-indexed (fn [i fd] (field fd i)) (:fields c)))
                                  (undecodable (str "not a " (second d)) y)))
                   (undecodable (str "no codec for " (pr-str d)) y))))]
       (dec* d x benv)))))

(defn closed-data-value
  "The runtime value of a closed nullary definition `body : ty` when `body` is data (see
   `data-normalizer`) of a type the codec carries: {:value v}. nil otherwise — the definition
   is then compiled as code."
  [environment ty body]
  (let [d (type-desc environment ty)]
    (when (and (codec? d) (not (e/has-loose-bvars? body)))
      (try {:value (kernel->runtime environment (data-normalizer environment) d body)}
           (catch clojure.lang.ExceptionInfo ex
             (when-not (= ::undecodable (:kind (ex-data ex))) (throw ex)))))))

;; ── Runtime → kernel ─────────────────────────────────────────────────────────────────────

(defn- kconst
  ([n] (e/const' (name/from-string n) []))
  ([n levels] (e/const' (name/from-string n) levels)))

(defn desc->type
  "The kernel type a descriptor describes."
  [d]
  (case (first d)
    :nat (kconst "Nat") :int (kconst "Int") :float (kconst "Float")
    :bool (kconst "Bool") :string (kconst "String")
    :list (e/app (kconst "List" [lvl/zero]) (desc->type (second d)))
    :option (e/app (kconst "Option" [lvl/zero]) (desc->type (second d)))
    :prod (e/app* (kconst "Prod" [lvl/zero lvl/zero]) (desc->type (nth d 1)) (desc->type (nth d 2)))
    (:struct :inductive :rec) (kconst (second d))
    (throw (ex-info "codec: no kernel type for descriptor" {:desc d}))))

(defn- unencodable [why d v]
  (throw (ex-info (str "codec: unencodable runtime value (" why ")")
                  {:kind ::unencodable :desc d :value v})))

(defn runtime->kernel
  "Encode runtime value `v` of descriptor `d` as a closed kernel term, type arguments explicit
   (`List.cons Nat 1 (List.nil Nat)`). The inverse of `kernel->runtime`."
  [d v]
  (let [defs (defs-of d)]
    (letfn [(enc [d v]
              (let [d (if (= :rec (first d)) (defs (second d)) d)]
                (case (first d)
                  :nat (if (and (integer? v) (not (neg? v)))
                         (e/lit-nat (biginteger v))
                         (unencodable "not a Nat" d v))
                  :int (if (integer? v)
                         (if (neg? v)
                           (e/app (kconst "Int.negSucc") (e/lit-nat (biginteger (- (- v) 1))))
                           (e/app (kconst "Int.ofNat") (e/lit-nat (biginteger v))))
                         (unencodable "not an Int" d v))
                  :bool (if (boolean? v) (kconst (if v "Bool.true" "Bool.false")) (unencodable "not a Bool" d v))
                  :string (if (string? v) (e/lit-str v) (unencodable "not a String" d v))
                  :list (let [ed (second d)
                              et (desc->type ed)
                              cons-c (kconst "List.cons" [lvl/zero])]
                          (when-not (or (nil? v) (sequential? v)) (unencodable "not a List" d v))
                          (reduce (fn [acc x] (e/app* cons-c et (enc ed x) acc))
                                  (e/app (kconst "List.nil" [lvl/zero]) et)
                                  (reverse v)))
                  :option (let [ed (second d) et (desc->type ed)]
                            (if (nil? v)
                              (e/app (kconst "Option.none" [lvl/zero]) et)
                              (e/app* (kconst "Option.some" [lvl/zero]) et (enc ed (rt/some-val v)))))
                  :prod (if (and (sequential? v) (= 2 (count v)))
                          (e/app* (kconst "Prod.mk" [lvl/zero lvl/zero])
                                  (desc->type (nth d 1)) (desc->type (nth d 2))
                                  (enc (nth d 1) (first v)) (enc (nth d 2) (second v)))
                          (unencodable "not a pair" d v))
                  :struct (if (map? v)
                            (reduce (fn [acc [k fd]] (e/app acc (enc fd (get v k))))
                                    (kconst (str (second d) ".mk")) (nth d 3))
                            (unencodable (str "not a " (second d)) d v))
                  :inductive (if-let [[c fields] (runtime-ctor d v)]
                               (reduce e/app (kconst (:name c)) (map enc (:fields c) fields))
                               (unencodable (str "not a " (second d)) d v))
                  (unencodable "no codec for the type" d v))))]
      (enc d v))))

(defn encode
  "The closed kernel term of runtime value `v` at type `ty`: a kernel type Expr or the name of
   a non-parametric type (\"World\"). A surface form may contain the result where a term is
   expected (an Expr elaborates as itself), e.g. a definition body or a theorem statement:
     (a/define-verified 'w0 [] 'World (value/encode (a/env) \"World\" world))"
  [environment ty v]
  (let [ty (if (string? ty) (e/const' (name/from-string ty) []) ty)
        d (type-desc environment ty)]
    (when-not (codec? d)
      (throw (ex-info "codec: the type has no kernel codec" {:kind ::unencodable :desc d})))
    (runtime->kernel d v)))

;; ── Structural equality of runtime values ────────────────────────────────────────────────

(defn same?
  "Do runtime values `a` and `b` of descriptor `d` denote the same kernel value? Integers
   across Long/BigInt, lists by element (nil = the empty list), Option through its box,
   records by field and inductives by constructor and fields."
  [d a b]
  (let [defs (defs-of d)]
    (letfn [(same [d a b]
              (let [d (if (= :rec (first d)) (defs (second d)) d)]
                (case (first d)
                  (:nat :int) (and (integer? a) (integer? b) (== a b))
                  :float (and (instance? Double a) (instance? Double b)
                              (or (and (Double/isNaN a) (Double/isNaN b)) (== a b)))
                  :list (and (or (nil? a) (sequential? a)) (or (nil? b) (sequential? b))
                             (loop [xs (seq a) ys (seq b)]
                               (cond (and (nil? xs) (nil? ys)) true
                                     (or (nil? xs) (nil? ys)) false
                                     (same (second d) (first xs) (first ys)) (recur (next xs) (next ys))
                                     :else false)))
                  :option (if (or (nil? a) (nil? b))
                            (and (nil? a) (nil? b))
                            (same (second d) (rt/some-val a) (rt/some-val b)))
                  :prod (and (sequential? a) (sequential? b) (= 2 (count a) (count b))
                             (same (nth d 1) (first a) (first b))
                             (same (nth d 2) (second a) (second b)))
                  :struct (and (map? a) (map? b)
                               (every? (fn [[k fd]] (same fd (get a k) (get b k))) (nth d 3)))
                  :inductive (let [[ca fa] (runtime-ctor d a) [cb fb] (runtime-ctor d b)]
                               (and ca cb (= (:name ca) (:name cb))
                                    (every? true? (map same (:fields ca) fa fb))))
                  (= a b))))]
      (same d a b))))
