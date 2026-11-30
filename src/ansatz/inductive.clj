;; Inductive type definitions compatible with Lean 4's kernel.
;;
;; The surface elaborates the header and constructors into Lean's `inductive_decl`; the kernel's
;; add_inductive (ansatz.kernel.AddInductive, a port of Lean's src/kernel/inductive.cpp) generates
;; and checks the inductive, constructors and recursors. The auxiliary constructions — casesOn,
;; recOn, below/brecOn, noConfusionType, noConfusion — are built above the kernel, as in Lean.
;;
;; Usage:
;;   (define-inductive env "Color" [] [['red []] ['green []] ['blue []]])
;;   (define-inductive env "MyList" '[α Type] [['nil []] ['cons [['head 'α] ['tail '(MyList α)]]]])

(ns ansatz.inductive
  "Define inductive types compatible with Lean 4's kernel."
  (:require [ansatz.kernel.expr :as e]
            [ansatz.elab.inductive :as elab]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.name :as name]
            [ansatz.kernel.level :as lvl]
            [ansatz.kernel.tc :as tc]
            [ansatz.meta.constructions.cases-on :as cases-on]
            [ansatz.meta.constructions.rec-on :as rec-on]
            [ansatz.meta.constructions.brec-on :as brec-on]
            [ansatz.meta.constructions.ctor-idx :as ctor-idx]
            [ansatz.meta.constructions.ctor-elim :as ctor-elim]
            [ansatz.meta.constructions.no-confusion :as no-confusion]
            [ansatz.meta.constructions.util :as u]
            [ansatz.meta.constructions.indpred-below :as indpred-below])
  (:import [ansatz.kernel ConstantInfo]))

(def ^:private kernel-fuel
  "Fuel for admitting one declaration (the kernel's default per-declaration budget)."
  5000000)

(defn occurs-in?
  "Check if the inductive name occurs in an expression."
  [expr induct-name]
  (cond
    (e/const? expr) (= (e/const-name expr) induct-name)
    (e/app? expr) (or (occurs-in? (e/app-fn expr) induct-name)
                      (occurs-in? (e/app-arg expr) induct-name))
    (e/forall? expr) (or (occurs-in? (e/forall-type expr) induct-name)
                         (occurs-in? (e/forall-body expr) induct-name))
    (e/lam? expr) (or (occurs-in? (e/lam-type expr) induct-name)
                      (occurs-in? (e/lam-body expr) induct-name))
    :else false))

;; ============================================================
;; Phase 1: Core declarations
;; ============================================================

(defn binder-info
  "The binder kind a DSL binder symbol carries as metadata: ^:implicit `{x}`, ^:inst `[x]`,
   ^:strict `⦃x⦄`; otherwise explicit."
  [sym]
  (let [m (meta sym)]
    (cond (:inst m) :inst-implicit
          (:implicit m) :implicit
          (:strict m) :strict-implicit
          :else :default)))

(defn- build-inductive-type
  "Build: ∀ (p1:T1) ... (pn:Tn) (i1:I1) ... (ik:Ik) → Sort result_level
   indices is a vec of {:name :compiled-type} (empty for non-indexed types)."
  [params indices result-level]
  (let [body (e/sort' result-level)
        ;; Wrap index foralls (innermost first)
        body (loop [i (dec (count indices)) body body]
               (if (< i 0) body
                   (recur (dec i) (e/forall' (:name (nth indices i))
                                             (:compiled-type (nth indices i))
                                             body (binder-info (:sym (nth indices i)))))))]
    ;; Lean Elab/MutualInductive.lean elabHeadersAux preserves the header binders.
    ;; Explicit family parameters become implicit only in constructor types.
    (loop [i (dec (count params)) body body]
      (if (< i 0) body
          (recur (dec i) (e/forall' (:name (nth params i)) (:compiled-type (nth params i))
                                    body (binder-info (:sym (nth params i)))))))))

(defn- build-constructor-type
  "Build: ∀ (p1:T1) ... (pn:Tn) (f1:F1) ... (fm:Fm) → I p1...pn idx1...idxk
   field-types must be compiled at depth = n_params + field_index.
   return-indices are compiled Expr for the constructor's specific index values,
   at depth n-params + n-fields (in scope of params + fields)."
  [params fields ind-name ind-lvls return-indices]
  (let [n-params (count params)
        n-fields (count fields)
        n-total (+ n-params n-fields)
        ;; Return type: I p1...pn idx1...idxk at depth n-total
        return-type (reduce (fn [acc i]
                              (e/app acc (e/bvar (- n-total i 1))))
                            (e/const' ind-name ind-lvls)
                            (range n-params))
        ;; Apply index expressions
        return-type (reduce (fn [acc idx-expr] (e/app acc idx-expr))
                            return-type return-indices)]
    ;; Wrap fields (inner binders), right-to-left
    (loop [i (dec n-fields) body return-type]
      (if (< i 0)
        ;; Wrap params (outer binders): Elab/Inductive.lean withExplicitToImplicit — an explicit
        ;; parameter is implicit in the constructor, an instance or strict-implicit one stays
        (loop [i (dec n-params) body body]
          (if (< i 0) body
              (recur (dec i) (e/forall' (:name (nth params i))
                                        (:compiled-type (nth params i))
                                        body (let [b (binder-info (:sym (nth params i)))]
                                               (if (= b :default) :implicit b))))))
        (recur (dec i) (e/forall' (:name (nth fields i))
                                  (:type (nth fields i))
                                  body (binder-info (:sym (nth fields i)))))))))

(defn- type-level-param [form]
  (when (and (sequential? form) (= 'Type (first form)) (= 2 (count form)) (symbol? (second form)))
    (name/from-string (str (second form)))))

(defonce ^:private provisional-counter (atom 0))

(defn- default-result-level
  "The header's own universe: Type, or above the `(Type u)` universes of its parameters."
  [level-param-names]
  (if (empty? level-param-names)
    (lvl/succ lvl/zero)
    (reduce lvl/level-max (map #(lvl/succ (lvl/param %)) level-param-names))))

(defn- level-of-form
  "A universe level written in a DSL sort: a name or a natural number."
  [x]
  (cond (and (integer? x) (>= x 0)) (lvl/from-nat x)
        (and (symbol? x) (nil? (namespace x))) (lvl/param (name/from-string (str x)))
        :else (throw (ex-info (str "unsupported universe level " (pr-str x)) {:level x}))))

(defn- explicit-result-level
  "The level of an explicit result sort `:in`: Prop, Type, (Type u), (Sort u) with u a name or a
   natural number."
  [form]
  (cond
    (= 'Prop form) lvl/zero
    (= 'Type form) (lvl/succ lvl/zero)
    (and (seq? form) (= 2 (count form)) (= 'Type (first form))) (lvl/succ (level-of-form (second form)))
    (and (seq? form) (= 2 (count form)) (= 'Sort (first form))) (level-of-form (second form))
    :else (throw (ex-info (str "unsupported result sort " (pr-str form)) {:in form}))))

(defn- level-params-of
  "The universe parameters occurring in `x`, in order of first occurrence."
  [x]
  (let [out (volatile! [])
        add (fn add [l]
              (cond
                (lvl/param? l) (when-not (some #{(lvl/param-name l)} @out) (vswap! out conj (lvl/param-name l)))
                (lvl/succ? l) (add (lvl/succ-pred l))
                (lvl/max? l) (do (add (lvl/max-lhs l)) (add (lvl/max-rhs l)))
                (lvl/imax? l) (do (add (lvl/imax-lhs l)) (add (lvl/imax-rhs l)))))]
    (letfn [(walk [x]
              (case (e/tag x)
                :sort (add (e/sort-level x))
                :const (run! add (e/const-levels x))
                :app (do (walk (e/app-fn x)) (walk (e/app-arg x)))
                :lam (do (walk (e/lam-type x)) (walk (e/lam-body x)))
                :forall (do (walk (e/forall-type x)) (walk (e/forall-body x)))
                :let (do (walk (e/let-type x)) (walk (e/let-value x)) (walk (e/let-body x)))
                :mdata (walk (e/mdata-expr x))
                :proj (walk (e/proj-struct x))
                nil))]
      (walk x))
    @out))

(defn- with-family-levels
  "`x` with every occurrence of a family constant of the block at the declaration's universe
   parameters."
  [x family? levels]
  (letfn [(walk [x]
            (case (e/tag x)
              :const (if (family? (e/const-name x)) (e/const' (e/const-name x) levels) x)
              :app (e/app (walk (e/app-fn x)) (walk (e/app-arg x)))
              :lam (e/lam (e/lam-name x) (walk (e/lam-type x)) (walk (e/lam-body x)) (e/lam-info x))
              :forall (e/forall' (e/forall-name x) (walk (e/forall-type x)) (walk (e/forall-body x)) (e/forall-info x))
              :let (e/update-let x (walk (e/let-type x)) (walk (e/let-value x)) (walk (e/let-body x)))
              :mdata (e/mdata (e/mdata-data x) (walk (e/mdata-expr x)))
              :proj (e/proj (e/proj-type-name x) (e/proj-idx x) (walk (e/proj-struct x)))
              x))]
    (walk x)))

(defn- level-atoms
  "Lean accLevel's traversal of a normalized level: its `base + k` atoms, through max and imax
   (both operands of an imax count, as Lean visits them)."
  [l]
  (letfn [(go [l k]
              (cond
                (lvl/succ? l) (go (lvl/succ-pred l) (inc k))
                (lvl/max? l) (concat (go (lvl/max-lhs l) k) (go (lvl/max-rhs l) k))
                (lvl/imax? l) (concat (go (lvl/imax-lhs l) k) (go (lvl/imax-rhs l) k))
                :else [[l k]]))]
    (go (lvl/simplify l) 0)))

(defn- add-offset [l k] (reduce (fn [l _] (lvl/succ l)) l (range k)))

(defn- with-family-axioms
  "`env` with every family of the block as a provisional constant, only to read off the types of
   the constructor fields (Lean has them as the local `indFVars` meanwhile)."
  [env ind-levels families]
  (reduce (fn [env {:keys [ind-name type]}] (env/add-constant env (env/mk-axiom ind-name (vec ind-levels) type)))
          env families))

(defn- infer-result-level
  "Lean Elab/MutualInductive.lean inferResultingUniverse for the block (`families`, a vector of
   {:ind-name :type :ctor-types}, sharing one result universe). `Prop` when the block is a Prop
   candidate (isPropCandidate: at most one constructor per type and one somewhere, at least one
   field, every field a proof not mentioning a type of the block). Otherwise every field level's
   atom `b + k` is a constraint on the result (accLevel; the result level itself, met by a
   recursive field, imposes nothing): with the result `Type ?r` forced by a nested occurrence
   (`nested?`), `?r ≥ b + k - 1` (and `?r ≥ b` when `k = 0`, Lean's universe bump) and the
   result is `?r + 1`; otherwise the result is the least level above 1 and every atom.
   Returns {:level :r-1}."
  [env ind-levels families n-params provisional nested?]
  (let [ctx (u/context (with-family-axioms env ind-levels families))
        ctor-types (mapcat :ctor-types families)
        fields (mapv (fn [t] (let [[xs _] (u/forall-telescope ctx t)] (subvec xs n-params))) ctor-types)
        family? (set (map :ind-name families))
        occurs? (fn [x] (some family? (u/fold-constants conj [] x)))
        field-level (fn [f] (u/get-level ctx (u/infer-type ctx f)))
        prop-candidate? (and (= 1 (reduce max 0 (map (comp count :ctor-types) families)))
                             (some seq fields)
                             (every? (fn [f] (and (lvl/level-zero? (lvl/simplify (field-level f)))
                                                  (not (occurs? (u/infer-type ctx f)))))
                                     (apply concat fields)))
        atoms (->> (apply concat fields)
                   (mapcat #(level-atoms (field-level %)))
                   (remove (fn [[b _]] (and (lvl/param? b) (= provisional (lvl/param-name b))))))]
    (cond
      prop-candidate? {:level lvl/zero}
      nested? (let [r (lvl/simplify (reduce (fn [acc [b k]] (lvl/level-max acc (add-offset b (max 0 (dec k)))))
                                            lvl/zero atoms))]
                {:level (lvl/succ r) :r-1 r})
      :else {:level (lvl/simplify (reduce (fn [acc [b k]] (lvl/level-max acc (add-offset b k)))
                                          (lvl/succ lvl/zero) atoms))})))

(defn- fixed-index-mask
  "Lean computeFixedIndexBitMask for one type of the block: per index, whether it is fixed — in
   every constructor the binder at that position is the index of its result, and every
   occurrence of a type of the block in a field passes that same index."
  [ctx family? ctor-types n-params n-indices]
  (let [arity (+ n-params n-indices)]
    (reduce
     (fn [mask t]
       (let [[xs result] (u/forall-telescope ctx t)
             rargs (vec (e/get-app-args result))
             mask (reduce (fn [mask i]
                            (if (and (< i (count xs)) (= (nth xs i) (nth rargs i))) mask (assoc mask i false)))
                          mask (range n-params arity))
             ;; Lean forEachWhere: at an application of a type of the block inspect its
             ;; argument vector and stop; elsewhere visit every child
             occurrences (fn occ [x]
                           (let [[h as] (e/get-app-fn-args x)]
                             (if (and (e/const? h) (family? (e/const-name h)))
                               [(vec as)]
                               (case (e/tag x)
                                 :app (concat (occ (e/app-fn x)) (occ (e/app-arg x)))
                                 :forall (concat (occ (e/forall-type x)) (occ (e/forall-body x)))
                                 :lam (concat (occ (e/lam-type x)) (occ (e/lam-body x)))
                                 :let (concat (occ (e/let-type x)) (occ (e/let-value x)) (occ (e/let-body x)))
                                 :mdata (occ (e/mdata-expr x))
                                 :proj (occ (e/proj-struct x))
                                 nil))))]
         (reduce (fn [mask as]
                   ;; (an index missing from an occurrence is not fixed)
                   (reduce (fn [mask i]
                             (if (and (< i (count as)) (= (nth as i) (nth rargs i))) mask (assoc mask i false)))
                           mask (range n-params arity)))
                 mask (mapcat #(occurrences (u/infer-type ctx %)) (subvec xs n-params)))))
     (vec (repeat arity true)) ctor-types)))

(defn- fixed-index-prefix
  "Lean Elab/MutualInductive.lean fixedIndicesToParams for the block (`families`, a vector of
   {:ind-name :type :ctor-types :n-indices}): how many leading indices become parameters — an
   index fixed in every type of the block (computeFixedIndexBitMask) whose binder type agrees in
   every type and constructor (isDomainDefEq)."
  [env ind-levels families n-params]
  (if (some #(zero? (:n-indices %)) families)
    0
    (let [ctx (u/context (with-family-axioms env ind-levels families))
          family? (set (map :ind-name families))
          masks (mapv (fn [{:keys [ctor-types n-indices]}]
                        (fixed-index-mask ctx family? ctor-types n-params n-indices))
                      families)
          fixed (count (take-while (fn [i] (every? #(and (< i (count %)) (nth % i)) masks))
                                   (iterate inc n-params)))
          ;; isDomainDefEq: each candidate's binder type, at the first type's locals
          [xs _] (u/forall-telescope ctx (:type (first families)) (+ n-params fixed))
          others (concat (map :type (rest families)) (mapcat :ctor-types families))]
      (loop [i n-params]
        (if (or (= i (+ n-params fixed))
                (not (every? (fn [t]
                               (let [t (u/whnf ctx (u/instantiate-forall ctx t (subvec xs 0 i)))]
                                 (and (e/forall? t)
                                      (tc/is-def-eq @ctx (e/forall-type t) (u/infer-type ctx (nth xs i))))))
                             others)))
          (- i n-params)
          (recur (inc i)))))))

(defn- block-name-conflicts!
  "Lean checkNoInductiveNameConflicts: the types and constructors of the block have distinct names."
  [views]
  (reduce (fn [seen [n type?]]
            (when-let [prev-type? (get seen n)]
              (throw (ex-info (str "Cannot define "
                                   (cond (and prev-type? type?) "multiple inductive types"
                                         (or prev-type? type?) "an inductive type and a constructor"
                                         :else "multiple constructors")
                                   " with the same name `" n "`")
                              {:name n})))
            (assoc seen n type?))
          {}
          (mapcat (fn [{:keys [name ctors]}]
                    (cons [name true] (map (fn [[c]] [(str name "." (if (nil? c) "nil" c)) false]) ctors)))
                  views)))

(defn define-inductives
  "Lean Elab/MutualInductive.lean mkInductiveDecl and mkAuxConstructions for the views of one
   `inductive`/`structure` command (one view) or of a `mutual … end` block (several): ONE kernel
   inductive_decl, then every type's auxiliary constructions. A view is

     {:name \"T\" :params params-spec :ctors ctors-spec   ; as define-inductive's arguments
      :in sort :indices [i I …] :class? bool :projections [\"T.f\" …]}

   The block's types share their parameters (Lean checkNumParams / checkHeaders: the same number,
   names, binder kinds and types) and one result universe: explicit (`:in`, equal in every view
   that gives one) or inferred (inferResultingUniverse over the whole block). A fixed prefix of
   indices common to every type becomes parameters (fixedIndicesToParams). Options:
   :no-confusion? (default true), :promote-indices? (default true). A class cannot be a member of
   a block of several types (checkClass). Returns env; also published to the global env."
  [env views & {:keys [no-confusion? promote-indices?] :or {no-confusion? true promote-indices? true}}]
  (when (empty? views)
    (throw (ex-info "Unexpected empty inductive declaration" {:views views})))
  (let [v0 (first views)
        names (mapv :name views)
        ;; Lean elabHeaders: checkClass, checkNumParams
        _ (when (> (count views) 1)
            (when (some :class? views)
              (throw (ex-info "Invalid mutually inductive type: Mutually inductive classes are not supported"
                              {:inductive names})))
            (doseq [v (rest views)]
              (when-not (= (count (:params v)) (count (:params v0)))
                (throw (ex-info (str "Invalid mutually inductive types: `" (:name v) "` has "
                                     (quot (count (:params v)) 2) " parameter(s), but the preceding type `"
                                     (:name v0) "` has " (quot (count (:params v0)) 2))
                                {:inductive names})))))
        _ (block-name-conflicts! views)
        _ (doseq [n names]
            (when (env/lookup env (name/from-string n))
              (throw (ex-info (str "inductive " n ": already declared") {:inductive n}))))
        param-pairs (vec (partition 2 (:params v0)))
        n-params (count param-pairs)
        ind-names (mapv name/from-string names)
        family? (set ind-names)
        ;; the universes the parameters name: the families' levels while elaborating
        ind-level-levels (mapv lvl/param (distinct (keep (fn [[_ t]] (type-level-param t)) param-pairs)))
        ;; The result sort: explicit (`:in`; Lean checkHeaders: one sort for the block), or
        ;; inferred after the constructors are elaborated (inferResultingUniverse), meanwhile
        ;; `Type ?r` with a provisional level parameter standing for Lean's result-level
        ;; metavariable (so nested occurrences such as `List T` unify).
        explicit (reduce (fn [acc v]
                           (if-let [in (:in v)]
                             (let [l (explicit-result-level in)]
                               (when (and acc (not (lvl/level= (:level acc) l)))
                                 (throw (ex-info (str "Invalid mutually inductive types: The resulting type of this declaration "
                                                      (pr-str in) " differs from a preceding one " (pr-str (:in acc)))
                                                 {:inductive (:name v)})))
                               (or acc {:level l :in in}))
                             acc))
                         nil views)
        explicit-level (:level explicit)
        ;; a numeric name component: no DSL symbol spells it
        provisional (name/mk-num (name/from-string "_ansatz_result") (swap! provisional-counter inc))
        header-type (fn [{:keys [params indices]} level] (build-inductive-type params indices level))
        elaborate (fn [header-level]
                    (let [members (elab/elab-mutual
                                   env param-pairs
                                   (mapv (fn [v ind-name]
                                           {:name (:name v) :param-pairs (vec (partition 2 (:params v)))
                                            :index-pairs (vec (partition 2 (or (:indices v) [])))
                                            :ctors-spec (:ctors v) :result-level header-level
                                            :self-const (e/const' ind-name ind-level-levels)})
                                         views ind-names))
                          members (mapv (fn [{:keys [params ctors] :as m} ind-name]
                                          (assoc m :ind-name ind-name
                                                 :ctor-types (mapv (fn [ctor]
                                                                     (build-constructor-type params (:fields ctor) ind-name ind-level-levels
                                                                                             (:compiled-return-indices ctor)))
                                                                   ctors)))
                                        members ind-names)]
                      {:members members
                       ;; Lean fixedIndicesToParams, before universe inference: a fixed prefix of
                       ;; the indices becomes parameters, so its binders are no fields
                       :promoted (if promote-indices?
                                   (fixed-index-prefix env (map lvl/param-name ind-level-levels)
                                                       (mapv (fn [m] {:ind-name (:ind-name m)
                                                                      :type (header-type m header-level)
                                                                      :ctor-types (:ctor-types m)
                                                                      :n-indices (count (:indices m))})
                                                             members)
                                                       n-params)
                                   0)}))
        ;; A nested occurrence in a container of a fixed universe (`Wrap : Type → Type`) cannot
        ;; unify with the rigid provisional level, where Lean assigns its metavariable: then the
        ;; header's default universe (Type, or above the parameters' universes) is the result.
        [{:keys [members promoted]} result-level]
        (if explicit-level
          [(elaborate explicit-level) explicit-level]
          (let [attempt (try (elaborate (lvl/succ (lvl/param provisional)))
                             (catch clojure.lang.ExceptionInfo ex ex))]
            (if (instance? Exception attempt)
              (let [l0 (default-result-level (map lvl/param-name ind-level-levels))]
                [(try (elaborate l0) (catch Exception _ (throw attempt))) l0])
              (let [r-type (lvl/succ (lvl/param provisional))
                    nested? (some #(some #{provisional} (level-params-of %)) (mapcat :ctor-types (:members attempt)))
                    {:keys [level r-1]} (infer-result-level env (map lvl/param-name ind-level-levels)
                                                            (mapv #(assoc % :type (header-type % r-type)) (:members attempt))
                                                            (+ n-params (:promoted attempt))
                                                            provisional nested?)]
                [(cond-> attempt
                   nested? (update :members (fn [ms] (mapv (fn [m] (update m :ctor-types (fn [ts] (mapv #(e/instantiate-level-params % {provisional r-1}) ts))))
                                                           ms))))
                 level]))))
        ;; Lean sortDeclLevelParams: the headers' universes in order of occurrence, then the
        ;; remaining ones (from constructor fields) ordered by name
        ;; (an explicit result sort is part of the header, as Lean captures it there)
        header-levels (vec (remove #{provisional}
                                   (distinct (mapcat #(level-params-of (header-type % (or explicit-level lvl/zero))) members))))
        ind-levels (into header-levels
                         (sort-by str (remove (set (cons provisional header-levels))
                                              (distinct (concat (mapcat #(level-params-of (header-type % result-level)) members)
                                                                (mapcat level-params-of (mapcat :ctor-types members)))))))
        ind-level-levels (mapv lvl/param ind-levels)
        ;; Lean's inductive_decl: the headers and the constructor types. The kernel derives
        ;; everything else — metadata, positivity, nesting, the recursors and their rules.
        decl (env/mk-inductive-decl
              ind-levels (+ n-params promoted) false
              (mapv (fn [{:keys [ind-name ctors ctor-types] :as m}]
                      [ind-name (header-type m result-level)
                       (mapv (fn [ctor t] [(name/from-string (:full-name ctor))
                                           (with-family-levels t family? ind-level-levels)])
                             ctors ctor-types)])
                    members))
        what (if (= 1 (count names)) (str "inductive " (first names)) (str "mutual block " names))
        env (try (env/add-inductive env decl kernel-fuel)
                 (catch RuntimeException ex
                   (throw (ex-info (str what " rejected by the kernel: " (.getMessage ex))
                                   {:inductive (if (= 1 (count names)) (first names) names)} ex))))
        has? (fn [n] (some? (env/lookup env (name/from-string n))))
        ;; Lean Elab/MutualInductive.lean mkAuxConstructions (v4.36.0): every type's casesOn
        ;; (mkRecOn reuses it), recOn, ctorIdx, ctorElim, noConfusion and below, then every brecOn.
        ;; The checked recursors are consumed, including the kernel's nested motives.
        env (reduce (fn [env n]
                      (cond-> env
                        (has? "PUnit") (cases-on/mk-cases-on n)
                        true (rec-on/mk-rec-on n)
                        (has? "Nat") (ctor-idx/mk-ctor-idx n)
                        (has? "Nat") (ctor-elim/mk-ctor-elim n)
                        (and no-confusion? (has? "PUnit") (has? "Eq") (has? "HEq")) (no-confusion/mk-no-confusion n)
                        (and (has? "PUnit") (has? "Prod")) (brec-on/mk-below n)))
                    env names)
        env (if (and (has? "PUnit") (has? "Prod")) (reduce brec-on/mk-brec-on env names) env)
        ;; Lean elabInductiveViews: IndPredBelow.mkBelow for an inductive predicate block, unless
        ;; a class (MutualInductive.lean, `unless view0.isClass`)
        env (if (:class? v0) env (indpred-below/mk-below env (first names)))
        ;; a structure's projections are declared next: an auxiliary that took a
        ;; projection's name is a duplicate declaration (Lean's addDecl reports it)
        _ (when-let [[n taken] (first (for [v views p (:projections v) :when (env/lookup env (name/from-string p))] [(:name v) p]))]
            (throw (ex-info (str "Constant already declared: " taken)
                            {:inductive n :projection taken})))]
    ;; Update global env atom with the new env
    (reset! @(requiring-resolve 'ansatz.core/ansatz-env) env)
    (if (= 1 (count names))
      (let [num-nested (.numNested ^ConstantInfo (env/lookup env (first ind-names)))]
        (println "✓ inductive" (first names) "defined:"
                 (count (:ctors (first members))) "constructors, recursor"
                 (if (pos? num-nested) (str "(nested, num-nested=" num-nested ")") ", auxiliaries")))
      (println "✓ mutual inductive" names "defined"))
    env))

(defn define-inductive
  "Define an inductive type, adding kernel declarations to env.

   Args:
     env          - kernel Env
     ind-name-str - name, e.g. \"MyList\"
     params-spec  - flat vector [α Type β (Type u) ...]
                    Type forms: Type (fixed), (Type u) (polymorphic), Prop
     ctors-spec   - list of [ctor-name fields] or [ctor-name fields return-indices] entries
                    fields: flat vector [field-name field-type ...]
                    return-indices: vector of index expressions for this ctor's return type
     opts:
       :in              - explicit result sort: Prop, Type, (Type u), (Sort u) with u a name or a
                          natural number. Default: inferred from the constructor fields (Lean
                          inferResultingUniverse; a type with one constructor whose fields are
                          all proofs is a Prop, empty and fieldless types are Type)
       :indices         - flat vector [idx-name idx-type ...] for indexed families
       :promote-indices? - promote a fixed prefix of the indices to parameters (Lean's
                          inductive.autoPromoteIndices). Default true; a/inductive takes it
                          after :indices, e.g. `:indices [n Nat] :promote-indices? false`.
       Binder kinds: a parameter, index or field symbol with ^:implicit, ^:inst or ^:strict.
       :no-confusion?   - emit T.noConfusionType and T.noConfusion. Default true.
                          Set false to omit these auxiliaries explicitly.

   Adds: inductive, constructors, recursor, casesOn, recOn, optionally
   below/brecOn (for recursive types), noConfusionType and noConfusion. Returns env.
   A declaration the kernel rejects (positivity, universes, nesting, ...) throws ex-info
   {:inductive name} carrying the kernel's message, which names the constructor and argument.
   A block of one: see define-inductives."
  [env ind-name-str params-spec ctors-spec & {:keys [in indices no-confusion? promote-indices? class? projections]
                                              :or {no-confusion? true promote-indices? true}}]
  (define-inductives env [{:name ind-name-str :params params-spec :ctors ctors-spec :in in :indices indices
                           :class? class? :projections projections}]
    :no-confusion? no-confusion? :promote-indices? promote-indices?))

(defn define-mutual-inductive
  "Define a mutual block of inductive types sharing their parameters — the builder spelling of
   `(a/mutual (a/inductive …) …)` (Lean's `mutual … end`): ONE kernel declaration (a recursor per
   type with a motive for every type of the block), every type's auxiliary constructions, SizeOf
   and the injectivity theorems (ansatz.core/elab-inductive-views!).

   `specs` is a vector of [name ctors-spec & {:keys [indices in]}] (as define-inductive's). The
   result universe is the block's `:in` or inferred (Lean inferResultingUniverse). Builds on
   `env`, publishes to the global env and returns it."
  [env params-spec specs]
  (reset! @(requiring-resolve 'ansatz.core/ansatz-env) env)
  ((requiring-resolve 'ansatz.core/elab-inductive-views!)
   (mapv (fn [[n ctors & {:keys [indices in]}]]
           (cond-> {:kind :inductive :name n :params params-spec :ctors ctors}
             indices (assoc :indices indices)
             in (assoc :in in)))
         specs))
  @@(requiring-resolve 'ansatz.core/ansatz-env))
