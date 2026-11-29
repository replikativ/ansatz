;; Lean 4 v4.33.1 (55f80e10a3): Elab/Inductive.lean elabCtors;
;; Elab/MutualInductive.lean elabHeaders, withInductiveLocalDecls, elabInductiveViews.
(ns ansatz.elab.inductive
  "Surface inductive headers and constructors, elaborated before kernel construction."
  (:require [clojure.walk :as walk]
            [ansatz.kernel.expr :as e]
            [ansatz.kernel.name :as name]
            [ansatz.surface.elaborate :as term]))

(defn- surface-form [form]
  ;; Preserve the older inductive spelling of arrows and Nat `le`, and its
  ;; string-valued programmatic type input. All terms use the common elaborator.
  (walk/postwalk
   (fn [x]
     (if (seq? x)
       (cond
         (and (= 'Type (first x)) (= 2 (count x)))
         (symbol (str "Type.{" (second x) "}"))
         (and (= 'Sort (first x)) (= 2 (count x)) (symbol? (second x)) (not= 'zero (second x)))
         (symbol (str "Sort.{" (second x) "}"))
         (= '-> (first x)) (cons '=> (rest x))
         (and (= 'le (first x)) (= 3 (count x))) (cons '<= (rest x))
         (= '(nil) x) nil
         :else x)
       x))
   (if (string? form) (read-string form) form)))

(defn- telescope [type syms]
  (loop [type type syms syms acc []]
    (if (empty? syms)
      [acc type]
      (recur (e/forall-body type) (rest syms)
             (conj acc {:name (str (first syms)) :sym (first syms)
                        :compiled-type (e/forall-type type)})))))

(defn- binder-info [sym]
  (let [m (meta sym)]
    (cond (:inst m) :inst-implicit (:implicit m) :implicit (:strict m) :strict-implicit :else :default)))

(defn- with-binder-infos [type syms]
  (if (and (seq syms) (e/forall? type))
    (e/forall' (e/forall-name type) (e/forall-type type)
               (with-binder-infos (e/forall-body type) (rest syms)) (binder-info (first syms)))
    type))

(defn elab-headers [environment param-pairs index-pairs result-level]
  (let [pairs (into param-pairs index-pairs)
        form (list 'forall (vec (mapcat (fn [[s t]] [s (surface-form t)]) pairs))
                   (e/sort' result-level))
        type (term/elaborate-in-context environment {} form nil {:type-position true})
        ;; the header binders' kinds (symbol metadata) are part of the family local too, so a
        ;; recursive occurrence `(R x)` elaborates against `R {α} …`
        type (with-binder-infos type (map first pairs))
        [params rest-type] (telescope type (map first param-pairs))
        [indices _] (telescope rest-type (map first index-pairs))]
    ;; Lean elabHeadersAux preserves the family's explicit binders. elabCtors'
    ;; withExplicitToImplicit changes the constructor parameters, not the family.
    {:params params :indices indices :type type}))

(defn- open-params [type params]
  (loop [type type ps params lctx {} ids []]
    (if (empty? ps)
      {:lctx lctx :ids ids}
      (let [id (inc (count ids)) p (first ps)]
        (recur (e/instantiate1 (e/forall-body type) (e/fvar id)) (rest ps)
               (assoc lctx id {:name (name/binder (:name p)) :type (e/forall-type type) :tag :local})
               (conj ids id))))))

(defn- check-param-occs
  "Lean elabCtors.checkParamOccs: unify and canonicalize every recursive parameter."
  [est expr family-fvar params]
  (letfn [(visit [expr]
            (let [[head args] (e/get-app-fn-args expr)]
              (if (= head family-fvar)
                (do
                  (doseq [[param arg] (map vector params args)]
                    (when-not (term/unify-subterms! est param arg)
                      (throw (ex-info "Mismatched inductive type parameter"
                                      {:parameter param :argument arg}))))
                  (when (< (count args) (count params))
                    (throw (ex-info "Missing inductive type parameter" {:expression expr})))
                  (reduce e/app head (concat params (drop (count params) args))))
                (case (e/tag expr)
                  :app (e/app (visit (e/app-fn expr)) (visit (e/app-arg expr)))
                  :forall (e/forall' (e/forall-name expr) (visit (e/forall-type expr))
                                     (visit (e/forall-body expr)) (e/forall-info expr))
                  :lam (e/lam (e/lam-name expr) (visit (e/lam-type expr))
                              (visit (e/lam-body expr)) (e/lam-info expr))
                  :let (e/update-let expr (visit (e/let-type expr))
                                     (visit (e/let-value expr)) (visit (e/let-body expr)))
                  :mdata (e/mdata (e/mdata-data expr) (visit (e/mdata-expr expr)))
                  :proj (e/proj (e/proj-type-name expr) (e/proj-idx expr)
                                (visit (e/proj-struct expr)))
                  expr))))]
    (visit expr)))

(defn elab-ctors
  "Elaborate the constructors of family `k` of a (mutual) block: `families` is a vector of
   {:name :type :self-const} sharing `params`; every family is a local while elaborating
   (Lean withInductiveLocalDecls) and becomes its constant afterwards."
  ([environment family header ctors-spec self-const]
   (elab-ctors environment [{:name family :type (:type header) :self-const self-const :header header}] 0 ctors-spec))
  ([environment families k ctors-spec]
   (let [{:keys [header] family :name self-const :self-const} (nth families k)
         {:keys [params type]} header
         {:keys [lctx ids]} (open-params type params)
         family-ids (mapv #(+ (inc (count ids)) %) (range (count families)))
         lctx (reduce (fn [lctx [fid f]] (assoc lctx fid {:name (name/binder (:name f)) :type (:type f) :tag :local}))
                      lctx (map vector family-ids families))
         family-id (nth family-ids k)
         n-indices (count (:indices header))]
     (mapv
      (fn [i [cname fields-spec return-indices]]
        (when-not (= n-indices (count return-indices))
          (throw (ex-info "Constructor result must supply every family index"
                          {:constructor cname :expected n-indices :indices return-indices})))
        (let [field-pairs (vec (partition 2 fields-spec))
              ;; Default results refer to the original locals even when a field
              ;; shadows a header name (Lean uses mkAppN indFVar params).
              result (apply list (e/fvar family-id)
                            (concat (map e/fvar ids) (map surface-form return-indices)))
              ;; Lean elabCtors checks the result and synthesizes holes while
              ;; constructor locals are live, before mkForallFVars abstracts.
              check-params (fn [est x]
                             (reduce (fn [x fid] (check-param-occs est x (e/fvar fid) (mapv e/fvar ids)))
                                     x family-ids))
              type (term/elaborate-binders-in-context
                    environment lctx
                    (mapv (fn [[s t]] [s (surface-form t)]) field-pairs) result
                    {:check-result check-params :check-binder-type check-params})
              type (reduce (fn [type [fid f]] (e/instantiate1 (e/abstract1 type fid) (:self-const f)))
                           type (map vector family-ids families))
              type (e/abstract-many type ids)
              [fields result] (telescope type (map first field-pairs))
              [head args] (e/get-app-fn-args result)
              n-fields (count fields)]
          (when-not (and (= head self-const)
                         (= (count args) (+ (count params) n-indices))
                         (= (take (count params) args)
                            (map #(e/bvar (+ n-fields (- (count params) % 1)))
                                 (range (count params)))))
            (throw (ex-info "Invalid constructor result or parameter occurrence" {:constructor cname})))
          {:name (if (nil? cname) "nil" (str cname)) :sym cname :idx i
           :full-name (str family "." (if (nil? cname) "nil" cname))
           :fields (mapv #(-> % (assoc :type (:compiled-type %)) (dissoc :compiled-type)) fields)
           :compiled-return-indices (vec (drop (count params) args))}))
      (range) ctors-spec))))

(defn elab-inductive [environment family param-pairs index-pairs ctors-spec result-level self-const]
  (let [header (elab-headers environment param-pairs index-pairs result-level)]
    (assoc header :ctors (elab-ctors environment family header ctors-spec self-const))))

(defn- check-headers
  "Lean MutualInductive.lean checkHeaders (forallTelescopeCompatible over the parameters): every
   header of a block has the first one's parameter names, binder kinds and types."
  [specs headers]
  (let [[s0 h0] [(first specs) (first headers)]]
    (doseq [[s h] (rest (map vector specs headers))
            [p0 p] (map vector (:params h0) (:params h))]
      (let [fail (fn [msg] (throw (ex-info (str "Invalid mutually inductive types: " msg)
                                           {:inductive (:name s) :preceding (:name s0) :parameter (:name p)})))]
        (when-not (= (binder-info (:sym p0)) (binder-info (:sym p)))
          (fail (str "Binder annotations for parameter `" (:name p) "` must match")))
        (when-not (= (:name p0) (:name p))
          (fail (str "Parameter names `" (:name p) "` and `" (:name p0) "` differ but were expected to match")))
        ;; (the binders before it agree, so their de Bruijn indices do)
        (when-not (= (:compiled-type p0) (:compiled-type p))
          (fail (str "Parameter `" (:name p) "` has type " (e/->string (:compiled-type p))
                     " but is expected to have type " (e/->string (:compiled-type p0)))))))))

(defn elab-mutual
  "Lean elabInductiveViews for a block (one or several types) sharing `param-pairs`: `specs` is a
   vector of {:name :index-pairs :ctors-spec :result-level :self-const}, each optionally with its
   own `:param-pairs` (a `mutual` member writes its parameters; they must agree with the first
   member's, Lean checkHeaders); returns per family {:params :indices :type :ctors}."
  [environment param-pairs specs]
  (let [headers (mapv (fn [{:keys [index-pairs result-level] :as spec}]
                        (elab-headers environment (or (:param-pairs spec) param-pairs) index-pairs result-level))
                      specs)
        _ (check-headers specs headers)
        families (mapv (fn [spec header] {:name (:name spec) :type (:type header)
                                          :self-const (:self-const spec) :header header})
                       specs headers)]
    (mapv (fn [k spec header]
            (assoc header :ctors (elab-ctors environment families k (:ctors-spec spec))))
          (range) specs headers)))
