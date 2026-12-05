;; Surface syntax — runtime elaboration with implicit argument insertion.
;; Binder types/scopes follow Lean checkout 55f80e10a3: Elab/Binders.lean
;; (elabBinderViews, elabLetDeclAux), Elab/Term/TermElabM.lean (elabType),
;; and Meta/Basic.lean (mkLetFVars).

(ns ansatz.surface.elaborate
  "Runtime elaboration: transforms surface s-expressions into fully explicit
   Ansatz terms by resolving names, inserting implicit arguments, inferring
   universe levels, and type-checking.

   This is THE elaborator: type-directed, locally nameless with fvar locals,
   with metavariables + instance synthesis.
   It backs `a/defn` bodies+signatures, `a/theorem` goals, proof terms, and tactic-arg
   elaboration. (The legacy bvar-only `term` builder it superseded has been retired.)

   Usage:
     (elaborate env '(forall [a Nat] (Eq a a)))
     ;; => fully explicit: (forall [a Nat] (@Eq.{1} Nat a a))

     (elaborate env '(lam [a Nat] (Eq.refl a))  expected-type)
     ;; => checks against expected-type, infers implicits"
  (:require [clojure.string]
            [clojure.walk :as walk]
            [ansatz.kernel.expr :as e]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.level :as lvl]
            [ansatz.kernel.name :as name]
            [ansatz.kernel.reduce :as red]
            [ansatz.kernel.tc :as tc]
            [ansatz.surface.subtype :as subtype]
            [ansatz.config :as config]
            [ansatz.codegen.native :as native]
            [ansatz.meta :as meta]
            [ansatz.meta.match.matcher-info :as matcher-info]
            [ansatz.surface.match :as match]
            [ansatz.surface.ingest :as ingest]
            [ansatz.surface.list-literal :as list-literal]
            [ansatz.surface.clj-obligations :as obligations]
            [ansatz.surface.diagnostics :as diagnostics]
            [ansatz.surface.pp :as pp])
  (:import [ansatz.kernel Env Expr]))

;; ============================================================
;; Elaboration state
;; ============================================================

(defn- elab-env [est]
  (if-let [r (:env-ref est)] @r (:env est)))

(defn- refresh-env [est]
  (let [environment (elab-env est)]
    (if (identical? environment (:env est)) est
        (assoc est :env environment :tc (tc/attach-lctx (tc/mk-tc-state environment)
                                                        (:lctx (:tc est)))))))

(defn- mk-elab-state
  "Create elaboration state with metavar tracking."
  ([^Env env]
   (mk-elab-state env {}))
  ([^Env env {:keys [next-id-start initial-meta-mctx collect-from-index holes-as-synthetic-opaque?]
              :as opts
              :or {next-id-start 1000000
                   initial-meta-mctx meta/empty-context
                   holes-as-synthetic-opaque? false}}]
   {:env env
    :tc (tc/mk-tc-state env)
    :next-id (atom next-id-start)  ;; high start to avoid collision with tc ids
    :meta-mctx (atom (meta/with-synthetic-opaque-assignment
                       initial-meta-mctx
                       holes-as-synthetic-opaque?))
    :collect-from-index (or collect-from-index (:mvar-counter initial-meta-mctx 0))
    :initial-level-mvar-ids (set (keys (:level-depth initial-meta-mctx)))
    :holes-as-synthetic-opaque? holes-as-synthetic-opaque?
    :scope {}                ;; symbol → {:fvar-id long :type Expr}
    :depth 0
    :env-ref (or (:env-ref opts) (atom env))
    :lean-matchers? (if (contains? opts :lean-matchers?)
                      (:lean-matchers? opts) config/*lean-matchers*)
    :matcher-prefix (or (:matcher-prefix opts) "_expr")
    :matcher-counter (or (:matcher-counter opts) (atom 0))
    :definition-body (:definition-body opts)
    :definition-ret (:definition-ret opts)
    ;; Clojure surface mode (ansatz.config/*clj-surface*), set only for a/defn bodies.
    :clj-surface? (:clj-surface? opts)
    ;; Lean `synthesizeSyntheticMVars (postpone := .yes)`: no default instances. The caller
    ;; (apply, rw) solves the term against the goal first, then applies them.
    :postpone-defaults? (:postpone-defaults? opts)}))

(defn- fresh-id! [est]
  (let [id (swap! (:next-id est) inc)]
    id))

(defn- expr-mvar-id
  "Return the elaboration mvar id represented by `expr`, accepting both the
   current real-mvar representation and the older fvar compatibility shape."
  [expr]
  (case (e/tag expr)
    :mvar (e/mvar-id expr)
    :fvar (e/fvar-id expr)
    nil))

(declare unify-levels! surface-lctx->meta surface-mvar-type meta-mvar-type
         infer-with-mvars whnf-with-mvars zonk zonk-level)

(defn- fresh-mvar!
  "Create a fresh expression metavariable with the given type. The mirrored
   compatibility context keeps lightweight metadata while declarations and
   assignments live in `:meta-mctx`."
  ([est type]
   (fresh-mvar! est type {}))
  ([est type {:keys [kind user-name inst-implicit?]
              :or {kind :natural}}]
   (let [id (fresh-id! est)]
     (swap! (:meta-mctx est)
            meta/add-expr-mvar-decl id
            type
            (surface-lctx->meta est (:lctx (:tc est)))
            (cond-> {:kind kind}
              user-name (assoc :user-name user-name)
              inst-implicit? (assoc :inst-implicit? true)))
     (when-let [ref (:ref est)]
       (swap! (:meta-mctx est) assoc-in [:decls id :ref] ref))
     (e/mvar id))))

(defn- mark-inst-implicit!
  [est mvar]
  (let [id (expr-mvar-id mvar)]
    (swap! (:meta-mctx est)
           #(-> %
                (meta/set-expr-mvar-kind id :synthetic)
                (meta/set-expr-mvar-inst-implicit id true)))))

(defn- fresh-level-mvar!
  "Create a fresh universe level metavariable.
   Returns a real Level.mvar; the compatibility context keeps a display name."
  [est]
  (let [id (fresh-id! est)]
    (swap! (:meta-mctx est) meta/add-level-mvar-decl id)
    (lvl/mvar id)))

(defn- solve-mvar!
  "Assign a solution to a metavariable. Returns true if successful.
   Also attempts to solve level metavars by inferring the type of the solution
   and unifying with the expected type."
  [est id solution]
  (when (meta/expr-decl @(:meta-mctx est) id)
    (if-let [assigned (meta/expr-assignment @(:meta-mctx est) id)]
      ;; Already solved — check consistency against the metacontext assignment.
      (= assigned solution)
      (do
        (swap! (:meta-mctx est)
               meta/checked-assign-expr id solution
               {:check-type? false
                :unification? true})
        ;; Try to solve level metavars: if the mvar's expected type is Sort ?u
        ;; and solution's type is Sort N, unify ?u = N
        (try
          (let [expected-type (surface-mvar-type est id)
                actual-type (infer-with-mvars est solution)
                expected-whnf (whnf-with-mvars est expected-type)
                actual-whnf (whnf-with-mvars est actual-type)]
            (when (and (e/sort? expected-whnf) (e/sort? actual-whnf))
              (unify-levels! est (e/sort-level expected-whnf) (e/sort-level actual-whnf))))
          (catch Exception _ nil))
        true))))

(defn- mvar-solution [est id]
  (meta/expr-assignment @(:meta-mctx est) id))

(defn- level-mvar-solution [est id]
  (meta/level-assignment @(:meta-mctx est) id))

(defn- solve-level-mvar!
  "Assign a solution to a level metavariable."
  [est id solution]
  (when (contains? (:level-depth @(:meta-mctx est)) id)
    (if (meta/level-assignment @(:meta-mctx est) id)
      true
      (do (swap! (:meta-mctx est)
                 meta/checked-assign-level id solution)
          true))))

;; ============================================================
;; Metavariable zonking (substitute solutions)
;; ============================================================

(defn- zonk-level
  "Substitute solved level metavariables in a level."
  [est l]
  (when l (meta/zonk-level @(:meta-mctx est) l)))

(defn- zonk
  "Substitute all solved metavariables in an expression."
  [est expr]
  (meta/zonk-expr @(:meta-mctx est) expr))

(defn- surface-lctx->meta
  "Instantiate solved metavariables inside a local context's declarations."
  [est lctx]
  (reduce-kv
   (fn [acc id decl]
     (assoc acc id
            (cond-> decl
              (:type decl) (update :type #(zonk est %))
              (:value decl) (update :value #(zonk est %)))))
   (red/empty-lctx)
   lctx))

(defn- meta-mvar-type
  "Return the metacontext-shaped type of expression mvar `id`, after zonking."
  [est id]
  (let [mctx @(:meta-mctx est)]
    (when-let [decl (meta/expr-decl mctx id)]
      (meta/zonk-expr mctx (:type decl)))))

(defn- surface-mvar-type
  "Return the zonked type of expression mvar `id`."
  [est id]
  (meta-mvar-type est id))

(defn- sync-meta-decls!
  "Keep the mirrored metacontext declarations readable after legacy zonking by
   instantiating assigned mvars in their types/local contexts."
  [est]
  (swap! (:meta-mctx est)
         (fn [mctx]
           ;; one memo per sync: the assignment is fixed while the declarations are rewritten
           (let [memo (java.util.IdentityHashMap.)]
             (reduce #(meta/instantiate-mvar-decl-mvars %1 %2 memo) mctx (keys (:decls mctx)))))))

(defn- unsolved-mvars [est]
  (let [mctx @(:meta-mctx est)]
    (->> (:decls mctx)
         (remove (fn [[id _]] (meta/expr-assigned-or-delayed? mctx id)))
         (sort-by (comp :index second))
         (mapv (fn [[id decl]]
                 [id (cond-> {:kind (:kind decl)
                              :index (:index decl)
                              :user-name (:user-name decl)}
                       (:inst-implicit? decl)
                       (assoc :inst-implicit true))])))))

(defn- unsolved-levels [est]
  (let [mctx @(:meta-mctx est)]
    (->> (:level-depth mctx)
         (remove (fn [[id _]] (meta/level-assignment mctx id)))
         (sort-by first)
         (mapv (fn [[id _]]
                 [id {:name (name/from-string (str "?u" id))}])))))

(declare elab-error! solve-instance-mvars!)

(defn- strict-finalize [est expr]
  (solve-instance-mvars! est)
  (swap! (:meta-mctx est) meta/with-synthetic-opaque-assignment false)
  (let [result (zonk est expr)
        unsolved (unsolved-mvars est)
        unsolved-levels (unsolved-levels est)]
    (when (seq unsolved)
      (let [diagnostic (or (diagnostics/first-instance-diagnostic (elab-env est) @(:meta-mctx est) (map first unsolved))
                           (diagnostics/mvar-diagnostic (elab-env est) @(:meta-mctx est) (ffirst unsolved)))]
        (elab-error! (:message diagnostic)
                     (merge diagnostic
                            {:count (count unsolved)
                             :mvars (mapv (fn [[id _]]
                                            {:id id :type (surface-mvar-type est id)})
                                          unsolved)}))))
    (when (seq unsolved-levels)
      (elab-error! "Unsolved universe level metavariables"
                   {:count (count unsolved-levels)
                    :names (mapv (fn [[_ m]] (:name m)) unsolved-levels)}))
    result))

(defn- collecting-finalize [est expr]
  (solve-instance-mvars! est)
  (let [result (zonk est expr)
        _ (sync-meta-decls! est)
        _ (swap! (:meta-mctx est) meta/with-synthetic-opaque-assignment false)
        start (:collect-from-index est 0)
        mctx @(:meta-mctx est)
        unsolved (mapv (fn [id]
                         (let [decl (meta/expr-decl mctx id)]
                           [id (cond-> {:kind (:kind decl)
                                        :index (:index decl)
                                        :user-name (:user-name decl)}
                                 (:inst-implicit? decl)
                                 (assoc :inst-implicit true))]))
                       (meta/fresh-result-mvar-ids mctx result start))
        old-levels (:initial-level-mvar-ids est #{})
        unsolved-levels (mapv (fn [id]
                                [id {:name (name/from-string (str "?u" id))}])
                              (meta/fresh-result-level-ids mctx result old-levels))]
    {:expr result
     :meta-mctx @(:meta-mctx est)
     :holes (mapv (fn [[id m]]
                    {:id id
                     :expr (e/mvar id)
                     :type (meta-mvar-type est id)
                     :kind (:kind m)
                     :user-name (:user-name m)
                     :inst-implicit? (boolean (:inst-implicit m))})
                  unsolved)
     :level-holes (mapv (fn [[id m]]
                          {:id id
                           :level (lvl/mvar id)
                           :name (:name m)})
                        unsolved-levels)}))

;; ============================================================
;; Level parsing (same as surface.term)
;; ============================================================

(defn- parse-level-token [s]
  (if-let [n (try (Long/parseLong (str s)) (catch NumberFormatException _ nil))]
    (lvl/from-nat n)
    (lvl/param (name/from-string (str s)))))

(defn- parse-levels
  "Parse universe levels from 'Foo.{1,2}'. Returns [base-name levels-or-nil]."
  [sym-str]
  (if-let [idx (clojure.string/index-of sym-str ".{")]
    (let [base (subs sym-str 0 idx)
          lvl-str (subs sym-str (+ idx 2) (dec (count sym-str)))
          parts (clojure.string/split lvl-str #"\s*,\s*")
          levels (mapv parse-level-token parts)]
      [base levels])
    [sym-str nil]))

;; ============================================================
;; Binder parsing (same as surface.term)
;; ============================================================

(defn- parse-binders [binder-vec]
  (let [tokens (remove (fn [t] (or (= (str t) ",") (= (str t) ":") (= (str t) ":-"))) binder-vec)]
    (loop [ts (seq tokens) result []]
      (if (or (nil? ts) (empty? ts))
        result
        (let [nam (first ts)
              typ (second ts)]
          (when (nil? typ)
            (throw (ex-info (str "Binder missing type for: " nam) {:name nam})))
          (recur (nnext ts) (conj result [nam typ])))))))

;; ============================================================
;; First-order unification
;; ============================================================

(defn- unify-levels!
  "Try to unify two levels, solving level metavars."
  [est l1 l2]
  (let [l1 (zonk-level est l1)
        l2 (zonk-level est l2)]
    (when-let [mctx (meta/is-level-def-eq @(:meta-mctx est) l1 l2)]
      (reset! (:meta-mctx est) mctx)
      true)))

(defn- unify!
  "First-order unification of two expressions, solving metavars in est.
   Returns true on success."
  [est a b]
  (sync-meta-decls! est)
  (let [a (zonk est a)
        b (zonk est b)
        ;; Lean's elabLetDeclAux checks in a live metavariable context. The
        ;; kernel defeq fallback must also see instantiated local let values.
        st (tc/attach-lctx (tc/mk-tc-state (elab-env est))
                           (surface-lctx->meta est (:lctx (:tc est))))]
    (when-let [mctx (meta/is-def-eq @(:meta-mctx est) st a b)]
      (reset! (:meta-mctx est) mctx)
      true)))

(defn- infer-with-mvars
  "Infer the type of an expression that may still mention elaboration mvars.

   Lean keeps elaboration metavariables in the metacontext consulted by
   Meta.inferType. We mirror that: expression holes are live `Expr.mvar` nodes,
   universe holes are live `Level.mvar` nodes, legacy fvar/level-param
   placeholders are still accepted, and the inferred type is translated back to
   the live surface shape."
  [est expr]
  (sync-meta-decls! est)
  (let [expr (zonk est expr)
        st (tc/attach-lctx (tc/mk-tc-state (elab-env est)) (:lctx (:tc est)))
        inferred (meta/infer-type @(:meta-mctx est) st expr)]
    (zonk est inferred)))

(defn- whnf-with-mvars
  "Weak-head normalize an elaborator expression through the metacontext."
  [est expr]
  (sync-meta-decls! est)
  (let [expr (zonk est expr)
        st (tc/attach-lctx (tc/mk-tc-state (elab-env est)) (:lctx (:tc est)))
        reduced (meta/whnf @(:meta-mctx est) st expr)]
    (zonk est reduced)))

;; ============================================================
;; Core elaboration
;; ============================================================

(declare elab-term elab-app elab-arith-at-type* arith-type)

(defn- elab-error! [msg data]
  (throw (ex-info (str "Elaboration error: " msg) (merge {:kind :elab-error} data))))

(defn clj-surface?
  "Is `est` elaborating a Clojure computational body (an a/defn body, outside types and
   propositions)? There, Clojure spellings keep clojure.core's meaning or are refused."
  [est]
  (boolean (and (:clj-surface? est) (not (:prop-ctx est)))))

(defn elab-refuse!
  "Refuse a Clojure form whose clojure.core meaning Ansatz cannot give, with a reason from
   `ingest/refusal-reasons`."
  ([reason form msg] (elab-refuse! reason form msg nil))
  ([reason form msg hint]
   (when-not (contains? ingest/refusal-reasons reason)
     (throw (ex-info (str "unknown refusal reason " reason) {:reason reason})))
   (throw (ex-info (str "Refused " (pr-str form) ": " msg (when hint (str "\n  hint: " hint)))
                   {:kind :clj/refused :reason reason :form form :hint hint}))))

(defn- elab-type
  "Elaborate against a fresh Sort, as Lean.Elab.Term.elabType does."
  [est form]
  (let [expected (e/sort' (fresh-level-mvar! est))
        expr (elab-term (assoc est :prop-ctx true) form)]
    (when-not (unify! est (infer-with-mvars est expr) expected)
      (elab-error! "Type expected" {:form form :inferred (infer-with-mvars est expr)}))
    (zonk est expr)))

(defn- realize-global-name!
  "Lean realizeGlobalName (ReservedNameAction.lean): a reserved name that does not exist yet
   (`f.eq_<i>`, `f.eq_def`, `f.eq_unfold`, a matcher's `m.eq_<i>`) is realized into the env this
   elaboration uses, and the additions are reported to the command running it
   (elab-eqns/*on-realized*). A failed realization leaves the name unknown."
  [est base-name]
  (when (re-find #"\.(eq_\d+|eq_def|eq_unfold|splitter)$" base-name)
    (when-let [{env' :env added :added}
               (try ((requiring-resolve 'ansatz.elab.eqns/realize-reserved-name*) (elab-env est) base-name)
                    (catch Exception _ nil))]
      (reset! (:env-ref est) env')
      (when-let [report @(requiring-resolve 'ansatz.elab.eqns/*on-realized*)]
        (report (mapv #(env/lookup! env' %) added)))
      (env/lookup env' (name/from-string base-name)))))

(defn- resolve-const
  "Resolve a constant name, creating level metavars if levels not provided. A reserved name is
   realized first (Lean realizeGlobalConstNoOverload)."
  [est base-name explicit-levels]
  (let [cname (name/from-string base-name)
        ci (or (env/lookup (elab-env est) cname)
               (realize-global-name! est base-name))]
    (when-not ci
      (elab-error! (str "Unknown constant: " base-name) {:name base-name}))
    (let [level-params (env/ci-level-params ci)
          levels (if explicit-levels
                   explicit-levels
                   ;; Create fresh level metavars for each param
                   (mapv (fn [_] (fresh-level-mvar! est)) level-params))]
      (when (not= (count levels) (count level-params))
        (elab-error! (str "Wrong number of universe levels for " base-name)
                     {:expected (count level-params) :actual (count levels)}))
      (e/const' cname levels))))

(defn- strip-at-prefix
  "If sym-str starts with @, return [true stripped] else [false sym-str]."
  [sym-str]
  (if (clojure.string/starts-with? sym-str "@")
    [true (subs sym-str 1)]
    [false sym-str]))

(defn- resolve-symbol
  "Resolve a symbol: check scope (bound vars) first, then env constants.
   Returns {:expr Expr :explicit? bool} — explicit? means no implicit insertion."
  [est sym]
  (let [sym-str (str sym)
        [explicit? sym-str] (strip-at-prefix sym-str)]
    ;; Bound variable? (:as-term carries a coercion — e.g. a Subtype-typed parameter
    ;; whose references elaborate as its .val, so refined params are usable directly)
    (if-let [{:keys [fvar-id as-term]}
             (or (get (:scope est) sym)
                 (when explicit? (get (:scope est) (symbol sym-str))))]
      {:expr (or as-term (e/fvar fvar-id)) :explicit? explicit?}
      ;; Special shortcuts
      (case sym-str
        "Prop" {:expr (e/sort' lvl/zero) :explicit? false}
        "Type" {:expr (e/sort' (lvl/succ lvl/zero)) :explicit? false}
        ;; Parse levels and resolve
        (let [[base-name explicit-levels] (parse-levels sym-str)]
          (cond
            (and (= base-name "Type") explicit-levels)
            {:expr (e/sort' (lvl/succ (first explicit-levels))) :explicit? false}
            (and (= base-name "Sort") explicit-levels)
            {:expr (e/sort' (first explicit-levels)) :explicit? false}
            :else
            {:expr (resolve-const est base-name explicit-levels)
             :explicit? explicit?}))))))

(defn- insert-implicits
  "Given a function expr and its type, insert metavariables for leading
   implicit/instance-implicit arguments. Returns [expr' type'] where
   type' is the remaining (non-implicit) type."
  ([est fn-expr fn-type] (insert-implicits est fn-expr fn-type false))
  ([est fn-expr fn-type trailing?]
  ;; Lean App.lean processStrictImplicitArg: a strict-implicit binder is filled only when an
  ;; explicit argument follows; with none left (`trailing?`) it stays a binder
   (loop [expr fn-expr
          ty (whnf-with-mvars est fn-type)]
     (if (and (e/forall? ty)
              (let [info (e/forall-info ty)]
                (or (= info :implicit)
                    (and (= info :strict-implicit) (not trailing?))
                    (= info :inst-implicit))))
       (let [binfo (e/forall-info ty)
             inst? (= binfo :inst-implicit)
             arg-mvar (fresh-mvar! est (e/forall-type ty)
                                   (cond-> {:kind (if inst? :synthetic :natural)}
                                     (e/forall-name ty) (assoc :user-name (e/forall-name ty))
                                     inst? (assoc :inst-implicit? true)))
              ;; Mark instance-implicit mvars so they can be solved by instance
              ;; synthesis (not just unification) before the final unsolved-check.
             _ (when inst? (mark-inst-implicit! est arg-mvar))
             expr' (e/app expr arg-mvar)
             ty' (whnf-with-mvars est (e/instantiate1 (e/forall-body ty) arg-mvar))]
         (recur expr' ty'))
       [expr ty]))))

(defn- type-head-name
  "Whnf the (zonked) type and return its head constant's name as a string (e.g. \"Nat\",
   \"Int\"), or nil if the head isn't a constant. Used for type-directed op selection."
  [est ty]
  (let [tw (whnf-with-mvars est ty)
        [h _] (e/get-app-fn-args tw)]
    (when (e/const? h) (name/->string (e/const-name h)))))

;; ============================================================
;; Type-directed arithmetic — Lean's `binop%` / `OfNat` elaboration
;; ============================================================
;; Lean elaborates `a * b` through the `binop%` elaborator: it walks the whole
;; arithmetic tree, computes the "max type" of the leaves, inserts coercions at the
;; leaves and emits the heterogeneous class operator `HMul.hMul α β γ inst a b`,
;; leaving `inst` to instance synthesis. Numeric literals carry no type of their own —
;; they become `OfNat.ofNat T n inst`, which is how `(2 : ℝ)` type-checks.
;; We mirror Lean/Elab/Extra.lean elabBinOp / toExprCore (Lean 4.33.1):
;; Nat and Int addition, subtraction and multiplication both use class operators.
;; Power and quotient/remainder retain the surface-specific concrete mappings.

(def ^:private hop-table
  "Surface op → [class method] for Lean's heterogeneous operator classes."
  {"+" ["HAdd" "HAdd.hAdd"] "-" ["HSub" "HSub.hSub"] "*" ["HMul" "HMul.hMul"]
   "quot" ["HDiv" "HDiv.hDiv"] "rem" ["HMod" "HMod.hMod"] "mod" ["HMod" "HMod.hMod"]
   "pow" ["HPow" "HPow.hPow"]})

(def ^:private explicit-arith
  "Explicit-type surface form → the `hop-table` / `ingest/arith-lift` op key. (No `rem` row: the
   `case` that dispatches these and the one for the operator spellings share a branch list, and
   `rem` already spells itself.)"
  {"add" "+" "sub" "-" "mul" "*" "div" "quot" "pow" "pow"})

(defn- bound-name?
  "Is this surface head already a local binding or an env constant? `add`/`mul`/… are ordinary
   identifiers — wandler's semiring surface defines several of them — so the explicit-type
   arithmetic forms must never shadow a name that actually resolves."
  [est sym]
  (boolean (or (contains? (:scope est) sym)
               (env/lookup (elab-env est) (name/from-string (str sym))))))

(defn- type-sort-level
  "The level `u` of a type `T : Sort (u+1)`, or a fresh level mvar when T's sort isn't
   concrete. EAGER on purpose: a mid-elaboration infer (e.g. under `Not`) cannot apply a
   const carrying an unsolved level-mvar, and in practice T's sort is concrete."
  [est T]
  (let [Ts (try (zonk est (infer-with-mvars est T)) (catch Exception _ nil))]
    (if (and Ts (e/sort? Ts) (lvl/succ? (e/sort-level Ts)))
      (lvl/succ-pred (e/sort-level Ts))
      ;; Lean getDecLevel (Meta/InferType decLevel?): an undetermined sort `Sort ?u` is
      ;; constrained to `Sort (?v+1)`, so `?v` is solved once `T` is. A level that stays
      ;; independent of T's left `OfNat.{?v} Nat 0` with `?v` unsolvable when T was a
      ;; metavariable (`Exists.intro 0`).
      (let [v (fresh-level-mvar! est)]
        (when Ts (unify! est Ts (e/sort' (lvl/succ v))))
        v))))

(defn- inst-mvar!
  "A fresh inst-implicit metavariable of type `goal` — solved by `solve-instance-mvars!`
   once elaboration has determined the goal (Lean's `synthInstance` postponement)."
  [est goal]
  (let [m (fresh-mvar! est goal {:kind :synthetic :inst-implicit? true})]
    (mark-inst-implicit! est m)
    m))

(defn- neg-numeral
  "A negative surface integer `v` before its position fixes a type. A kernel Nat literal is a
   natural number (Lean's `Literal.natVal : Nat`; `Expr.litNat` refuses a negative value), so
   the carrier is the Int value `Int.negSucc (-v - 1)`: the type Lean's default `Neg`
   instance gives `-n`. `num-lit-at-type` retypes it like a Nat literal."
  [v]
  (e/app (e/const' (name/from-string "Int.negSucc") []) (e/lit-nat (dec' (-' v)))))

(defn- neg-numeral-val
  "The value of a `neg-numeral` carrier, else nil."
  [x]
  (when (and (e/app? x) (e/lit-nat? (e/app-arg x)))
    (let [f (e/app-fn x)]
      (when (and (e/const? f) (= "Int.negSucc" (name/->string (e/const-name f))))
        (-' (inc' (e/lit-nat-val (e/app-arg x))))))))

(defn- numeral?
  "A surface integer whose type is still open: a Nat literal or a `neg-numeral` carrier."
  [x]
  (or (e/lit-nat? x) (some? (neg-numeral-val x))))

(defn- numeral-val [x]
  (if (e/lit-nat? x) (e/lit-nat-val x) (neg-numeral-val x)))

(defn- num-lit-at-type
  "Give a bare Nat literal the type `T` the surrounding arithmetic runs at (Lean's `OfNat`
   elaboration). Nat keeps the raw literal (it already has that type); Float uses its direct
   injection; every other type — Int included — gets `OfNat.ofNat T n ?inst`, which is how
   Lean states it, and matching Lean's spelling is what lets its lemmas apply: with
   `Int.ofNat 0` here instead, `Int.add_zero` did not match `a + 0` on `Int`. A negative
   numeral (`neg-numeral`) gets `Neg.neg (OfNat.ofNat T n)`. Non-literals pass through
   untouched."
  [est T tn x]
  (if (numeral? x)
    (let [v (numeral-val x)]
      (if (neg? v)
        ;; A negative surface integer is Lean's `-n`: `Neg.neg (OfNat.ofNat T n)`, never a raw
        ;; literal (a kernel Nat literal is a natural number). Over Nat there is no `Neg`.
        (do (when (= tn "Nat")
              (throw (ex-info (str "negative literal " v " cannot have type Nat")
                              {:kind :elab-error :literal v})))
            (let [u (type-sort-level est T)]
              (e/app* (e/const' (name/from-string "Neg.neg") [u]) T
                      (inst-mvar! est (e/app (e/const' (name/from-string "Neg") [u]) T))
                      (num-lit-at-type est T tn (e/lit-nat (-' v))))))
        (case tn
          "Nat" x
          "Float" (e/app (e/const' (name/from-string "Float.ofNat") []) x)
          (let [u (type-sort-level est T)
                goal (e/app* (e/const' (name/from-string "OfNat") [u]) T x)]
            (e/app* (e/const' (name/from-string "OfNat.ofNat") [u]) T x (inst-mvar! est goal))))))
    x))

(declare clj-surface?)

(defn- coerce-nat-to-int
  "Lean's binop% applyCoe (Elab/Extra.lean): a leaf whose type is Nat in an Int arithmetic tree
   is coerced, `↑n` = `@Nat.cast Int instNatCastInt n` (NatCast Int, Init/Data/Int/Basic.lean)."
  [est x]
  (if (and (not (numeral? x))
           (= "Nat" (type-head-name est (zonk est (infer-with-mvars est x)))))
    (e/app* (e/const' (name/from-string "Nat.cast") [lvl/zero])
            (e/const' (name/from-string "Int") [])
            (e/const' (name/from-string "instNatCastInt") [])
            x)
    x))

(defn- nat-sub-obligation
  "Clojure surface mode: a Nat subtraction spelled `-` is faithful only where it cannot go
   below 0. Mark it as an obligation `b ≤ a`, discharged once the body is elaborated
   (ansatz.surface.clj-obligations)."
  [est tn form expr]
  (if (and (= tn "Nat") (clj-surface? est))
    (obligations/mark-nat-sub form expr)
    expr))

(defn- refined->carrier
  "`x` read through `Subtype.val` when its type is a `Subtype B P` (a bounded record field),
   else `x`: arithmetic operates on the carrier."
  [est x]
  (if-let [sp (subtype/parts (whnf-with-mvars est (zonk est (infer-with-mvars est x))))]
    (subtype/val sp x)
    x))

(defn- elab-arith-operand
  "Propagate the selected carrier into arithmetic subtrees, as Lean's binop%
   toExpr does. An all-numeral subtree must not independently default to Nat."
  [est T tn form]
  (if (and (seq? form) (contains? #{'+ '- '*} (first form))
           (<= 3 (count form)))
    (let [form (if (> (count form) 3)
                 (reduce (fn [a b] (list (first form) a b)) (rest form))
                 form)
          r (elab-arith-at-type* est (case (str (first form)) "+" "add" "-" "sub" "*" "mul")
                                 T (rest form))]
      (if (= '- (first form)) (nat-sub-obligation est tn form r) r))
    (let [x (num-lit-at-type est T tn (refined->carrier est (elab-term est form)))]
      (if (= tn "Int") (coerce-nat-to-int est x) x))))

(defn- concrete-arith
  "A surface-specific concrete operation from `ingest/arith-lift` (power or division).
   Coerce operands to the carrier, except the Nat exponent of power."
  [est const T tn args pow?]
  (if (= tn "Nat")
    (elab-app est (symbol const) args)
    (let [coerce (fn [x] (elab-arith-operand est T tn x))
          [a b] args]
      (e/app* (e/const' (name/from-string const) [])
              (coerce a)
              (if pow? (elab-term est b) (coerce b))))))

(defn- elab-hop
  "`HOp.hOp.{u,v,w} α β γ ?inst a b` — the heterogeneous class operator with its instance
   synthesized immediately for Nat and postponed otherwise. `γ` is the result type
   (an `outParam`), so for the homogeneous case
   the three types coincide."
  [est cls method A B C & args]
  (let [u (type-sort-level est A)
        v (type-sort-level est B)
        w (type-sort-level est C)
        goal (e/app* (e/const' (name/from-string cls) [u v w]) A B C)
        ;; Lean/Elab/App.lean synthesizeAppInstMVars: solve a determined instance
        ;; before later dependent arguments need to reduce arithmetic in their types.
        ;; Nat's carrier is already known here; other carriers retain postponement.
        inst (when (= "Nat" (type-head-name est A))
               ((requiring-resolve 'ansatz.tactic.instance/synthesize*)
                (:tc est) (elab-env est)
                ((requiring-resolve 'ansatz.tactic.instance/index-for) (elab-env est)) goal 0))]
    (apply e/app* (e/const' (name/from-string method) [u v w])
           A B C (or inst (inst-mvar! est goal)) args)))

(defn- arith-leaves
  "The leaves of a nested arithmetic form — the operands that are not themselves
   applications of an arithmetic operator. Lean's binop% analysis works over this tree, so
   that the literal in `(+ x (* 2 y))` learns its type from `y` rather than defaulting."
  [sexpr]
  (if (and (seq? sexpr) (symbol? (first sexpr))
           (contains? hop-table (str (first sexpr)))
           (<= 3 (count sexpr)))
    (mapcat arith-leaves (rest sexpr))
    [sexpr]))

(defn- arith-type
  "The max type of an arithmetic tree, as Lean's binop% `analyze` computes it
   (Elab/Extra.lean): start from the expected type, then take the maximum of the leaf types
   over the coercion order. Ansatz implements the Nat < Int part of that order: a Nat leaf in a
   tree with an Int leaf, or under an Int expected type, makes the tree Int (the Nat leaves are
   coerced by `coerce-nat-to-int`). Other types keep the first typed leaf, as before. The leaf
   types read are those of the first typed leaf and of every symbol leaf (elaborating a symbol
   has no side effects). Returns [type-expr type-head-name mixed?], mixed? when a Nat leaf or a
   numeral-only tree was promoted to Int; nil when every leaf is a bare numeral and no Int is
   expected."
  ([est sexpr] (arith-type est sexpr nil))
  ([est sexpr expected]
   (let [leaf-type (fn [leaf]
                     (when-not (integer? leaf)
                       (try (let [ty (zonk est (infer-with-mvars est (elab-term est leaf)))
                                  ;; a refined leaf (a bounded record field) is its carrier
                                  ty (or (some-> (subtype/parts (whnf-with-mvars est ty)) first) ty)]
                              ;; A local carrier is a free variable, so it has no constant
                              ;; head name. It still determines the arithmetic type.
                              (when-not (e/mvar? ty) [ty (type-head-name est ty)]))
                            (catch Exception _ nil))))
         leaves (arith-leaves sexpr)
         first-typed (some leaf-type leaves)
         seed (when expected
                (let [d (zonk est expected)]
                  (when (and (not (e/mvar? d)) (= "Int" (type-head-name est d))) [d "Int"])))]
     (if (and first-typed (not= "Nat" (second first-typed)))
       first-typed
       ;; the first typed leaf is Nat (or none is typed): an Int elsewhere wins
       (let [int-leaf (when (= "Nat" (second first-typed))
                        (some #(let [t (leaf-type %)] (when (= "Int" (second t)) t))
                              (filter symbol? leaves)))]
         (cond
           int-leaf (conj int-leaf true)
           seed (conj seed true)
           :else first-typed))))))

(defn- sort-valued-domain?
  "Is a parameter type a Sort, or a function type ending in one (a predicate)?
   An unsolved metavariable is not: nothing is known about it yet."
  [est dom-type]
  (loop [t (whnf-with-mvars est (zonk est dom-type))]
    (cond
      (e/sort? t) true
      ;; the codomain is read as written: bodies under binders are not reduced
      (e/forall? t) (recur (e/forall-body t))
      :else false)))

(def ^:private ^:const mismatch-expr-chars 2000)

(defn- app-type-mismatch-message
  "Lean's Meta/Check.lean throwAppTypeMismatch (what Elab/App.lean ensureArgType reports):
   the argument, its type, the expected type and the application, with local hypotheses
   shown by name. Diagnostics only — computed after unification already failed; any
   failure while rendering falls back to Lean's short form, never changes acceptance."
  [est f arg arg-type expected]
  ;; Lean synthesizes pending instance arguments before it reports (synthesizeAppInstMVars),
  ;; so `(-3 : Int)` prints with its instance rather than a hole.
  (try (solve-instance-mvars! est) (catch Exception _ nil))
  (try
    (let [lctx (:lctx (:tc est))
          show (fn [x]
                 (let [x (reduce (fn [x [id decl]]
                                   (if (and (:name decl) (e/has-fvar-flag x))
                                     (e/instantiate1 (e/abstract1 x id)
                                                     (e/const' (name/from-string (str (:name decl))) []))
                                     x))
                                 (zonk est x) lctx)
                       s (pp/pp x)]
                   (str "\n  " (if (< mismatch-expr-chars (count s))
                                 (str (subs s 0 mismatch-expr-chars) " …")
                                 s))))]
      (str "Application type mismatch: The argument" (show arg)
           "\nhas type" (show arg-type)
           "\nbut is expected to have type" (show expected)
           "\nin the application" (show (e/app f arg))))
    (catch Exception _
      "Application type mismatch: The argument is not of the expected type")))

(defn- elab-app
  "Elaborate a function application, inserting implicit arguments."
  [est head-sexpr arg-sexprs]
  (let [;; Resolve head, checking for @-prefix
        {:keys [expr explicit?]}
        (if (symbol? head-sexpr)
          (resolve-symbol est head-sexpr)
          {:expr (elab-term est head-sexpr) :explicit? false})
        head-expr expr
        head-type (infer-with-mvars est head-expr)
        ;; Positional convention (matches sexp->ansatz / the prior a/defn bodies): when
        ;; the user supplies exactly the full binder count (implicits INCLUDED, e.g.
        ;; (List.cons Nat x xs) or (TRBTree.node Nat color l v r)), apply positionally —
        ;; i.e. treat like @-explicit (no implicit insertion). Fewer args ⇒ implicits are
        ;; inferred as usual (e.g. (List.cons x xs), (Eq n n)). Typed auxiliary
        ;; locals, including inductive family headers, follow the same convention.
        total-binders (loop [t head-type c 0]
                        (if (e/forall? t) (recur (e/forall-body t) (inc c)) c))
        explicit? (or explicit?
                      (and (or (e/const? head-expr) (e/fvar? head-expr))
                           (pos? (count arg-sexprs))
                           (= (count arg-sexprs) total-binders)))
        ;; Insert leading implicits (unless @-explicit or positional)
        [head-expr head-type] (if explicit?
                                [head-expr head-type]
                                (insert-implicits est head-expr head-type (empty? arg-sexprs)))]
    ;; Apply explicit arguments one at a time
    (loop [expr head-expr
           ty head-type
           args (seq arg-sexprs)]
      (if-not args
        ;; After all args applied, insert trailing implicits
        (if explicit?
          expr
          (first (insert-implicits est expr ty true)))
        (let [;; Insert implicit arguments before each explicit arg (unless @-explicit)
              [expr ty] (if explicit?
                          [expr ty]
                          (insert-implicits est expr ty))]
          (if (e/forall? ty)
            (let [dom-type (e/forall-type ty)
                  arg-sexpr (first args)
                  ;; Lean's `binop%` analyses the operand tree together with the EXPECTED type
                  ;; (Elab/Extra.lean): where no leaf carries one — `(+ 2 2)`, all numerals —
                  ;; the expected type decides the carrier. Without this the tree defaulted to
                  ;; Nat and `(= Int (+ 2 2) 4)` built `Eq Int (Nat.add 2 2) (4 : Int)`.
                  ;; With an Int parameter a Nat leaf is coerced, as binop% does with the
                  ;; expected type (`f (n - 1)` for `f : Int → …` is `f (↑n - 1)`).
                  at-expected (when (and (seq? arg-sexpr) (<= 3 (count arg-sexpr))
                                         (symbol? (first arg-sexpr))
                                         (contains? #{"+" "-" "*"} (str (first arg-sexpr))))
                                (let [d (zonk est dom-type)]
                                  (when (not (e/mvar? d))
                                    (let [[T tn mixed?] (arith-type est arg-sexpr d)]
                                      (cond
                                        (nil? T) (elab-arith-operand est d (type-head-name est d) arg-sexpr)
                                        mixed? (elab-arith-operand est T tn arg-sexpr)
                                        :else nil)))))
                  ;; Lean propagates the expected type into the argument; here only the part a
                  ;; comparison needs: a parameter of type Prop (or a predicate α → Prop, as
                  ;; for Exists) takes a proposition, any other parameter takes a value.
                  arg-est (if (sort-valued-domain? est dom-type)
                            (assoc est :prop-ctx true)
                            (dissoc est :prop-ctx))
                  arg-expr (or at-expected (elab-term arg-est arg-sexpr))
                  ;; A bare numeral takes the type the position expects — the same rule for a
                  ;; leaf: `(= Int a 0)` and `(le Real x 1)` put a literal where a carrier is
                  ;; expected, and it only ever worked when the carrier WAS Nat.
                  arg-expr (if (numeral? arg-expr)
                             (let [d (zonk est dom-type)]
                               (num-lit-at-type est d (type-head-name est d) arg-expr))
                             arg-expr)
                  ;; Unify arg type with expected domain
                  arg-type (infer-with-mvars est arg-expr)
                  ;; a refined value (`Subtype B P`, e.g. a bounded collection read from a
                  ;; record) where its carrier B is expected reads as `Subtype.val`
                  arg-expr (if (unify! est arg-type dom-type)
                             arg-expr
                             (let [sp (subtype/parts (whnf-with-mvars est (zonk est arg-type)))]
                               (if (and sp (unify! est (first sp) dom-type))
                                 (subtype/val sp arg-expr)
                                 (elab-error! (app-type-mismatch-message est expr arg-expr arg-type dom-type)
                                              {:fn head-sexpr :argument arg-sexpr
                                               :expected dom-type :inferred arg-type}))))]
              (let [expr' (e/app expr arg-expr)
                    body-inst (e/instantiate1 (e/forall-body ty) arg-expr)
                    ty' (whnf-with-mvars est body-inst)]
                (recur expr' ty' (next args))))
            (elab-error! "Too many arguments"
                         {:fn head-sexpr :remaining-args (vec args)
                          :type ty})))))))

(defn- elab-arith-at-type
  "`(mul T a b)` / `(add|sub|div T a b)` / `(pow T a n)` / `(neg T a)` — arithmetic whose
   carrier type is GIVEN rather than read off the operands, which is what a theorem statement
   needs (`(<= Real (mul Real (pow Real k n) e) e)`). Same two paths as the operator spellings:
   the concrete kernel op for the carriers `ingest/arith-lift` names, otherwise the
   heterogeneous class operator with its instance left to synthesis."
  [est hs T-form args]
  (elab-arith-at-type* est hs (elab-term est T-form) args))

(defn- elab-arith-at-type*
  "`elab-arith-at-type` with the carrier already elaborated."
  [est hs T args]
  (let [tn (type-head-name est T)]
    (if (= hs "neg")
      (let [u (type-sort-level est T)
            a (elab-arith-operand est T tn (first args))]
        (e/app* (e/const' (name/from-string "Neg.neg") [u]) T
                (inst-mvar! est (e/app (e/const' (name/from-string "Neg") [u]) T))
                a))
      (let [op (explicit-arith hs)]
        (if-let [const (get-in ingest/arith-lift [op tn])]
          (concrete-arith est const T tn args (= hs "pow"))
          (let [[cls method] (hop-table op)
                a (elab-arith-operand est T tn (first args))
                b (if (= hs "pow") (elab-term est (second args))
                      (elab-arith-operand est T tn (second args)))
                ;; `pow` is heterogeneous in its exponent: B is the exponent's own type (Nat
                ;; for the monoid power), and only there is a literal exponent already a Nat.
                B (if (= hs "pow") (zonk est (infer-with-mvars est b)) T)]
            (elab-hop est cls method T B T a b)))))))

(defn- elab-forall
  "Elaborate a forall expression with binders. Its binder types and body are
   types, so a comparison there is a proposition (see :prop-ctx)."
  [est binder-vec body-sexpr]
  (let [binders (parse-binders binder-vec)
        est (assoc est :prop-ctx true)]
    (letfn [(build [binders est]
              (if (empty? binders)
                (elab-type est body-sexpr)
                (let [[nam typ-sexpr] (first binders)
                      ;; Zonk the binder type so its solved level-mvars (`?u`) are substituted before
                      ;; it is stored into :scope / the tc :lctx. Lean instantiates mvars in binder
                      ;; types; without this the stored type keeps raw `?u`, and a later EAGER kernel
                      ;; infer of a sub-term in ARGUMENT position (elab-app) trips on the opaque `?u`
                      ;; ("Type mismatch in application") — the body position survives only because it
                      ;; reaches the final whole-term zonk. See [[elab-binder-zonk-bug]].
                      typ-expr (elab-type est typ-sexpr)
                      fvar-id (fresh-id! est)
                      fv (e/fvar fvar-id)
                      est' (-> est
                               (assoc-in [:scope nam] {:fvar-id fvar-id :type typ-expr})
                               (update :tc update :lctx red/lctx-add-local fvar-id (str nam) typ-expr))
                      body-expr (build (rest binders) est')
                      abs-body (e/abstract1 (meta/abstract-fvars body-expr [fvar-id]) fvar-id)]
                  (e/forall' (str nam) typ-expr abs-body :default))))]
      (build binders est))))

(defn- subtype-as-term
  "If `typ-expr` is a `Subtype B P`, the coercion term `Subtype.val B P fv` (the binder read through its
   carrier) — else nil. Used to auto-coerce a refined binder's references to the underlying value, the
   way a refined a/defn param already is (ansatz.core), so a predicate like `(<= 5 x)` / `(count s)` over
   a `Subtype`-refined element reads naturally. Lean-faithful: this is the `Subtype` → base coercion."
  [typ-expr fv]
  (let [[h args] (e/get-app-fn-args typ-expr)]
    (when (and (e/const? h) (= "Subtype" (name/->string (e/const-name h))) (= 2 (count args)))
      (e/app* (e/const' (name/from-string "Subtype.val") (vec (e/const-levels h)))
              (first args) (second args) fv))))

(defn- elab-lam
  "Elaborate a lambda expression with binders. When `(:coerce-refined-binders est)` is set (the data-
   pipeline SOAC context — wandler.surface.collections/compile-fn turns it on), a `Subtype`-typed binder
   gets an `:as-term` so its references auto-coerce to the carrier value; default off, so proofs and
   ordinary lambdas are unaffected."
  [est binder-vec body-sexpr]
  (let [binders (parse-binders binder-vec)
        coerce? (:coerce-refined-binders est)]
    (letfn [(build [binders est]
              (if (empty? binders)
                (elab-term est body-sexpr)
                (let [[nam typ-sexpr] (first binders)
                      ;; Zonk the binder type so its solved level-mvars (`?u`) are substituted before
                      ;; it is stored into :scope / the tc :lctx. Lean instantiates mvars in binder
                      ;; types; without this the stored type keeps raw `?u`, and a later EAGER kernel
                      ;; infer of a sub-term in ARGUMENT position (elab-app) trips on the opaque `?u`
                      ;; ("Type mismatch in application") — the body position survives only because it
                      ;; reaches the final whole-term zonk. See [[elab-binder-zonk-bug]].
                      typ-expr (elab-type est typ-sexpr)
                      fvar-id (fresh-id! est)
                      fv (e/fvar fvar-id)
                      as-term (when coerce? (subtype-as-term typ-expr fv))
                      est' (-> est
                               (assoc-in [:scope nam] (cond-> {:fvar-id fvar-id :type typ-expr}
                                                        as-term (assoc :as-term as-term)))
                               (update :tc update :lctx red/lctx-add-local fvar-id (str nam) typ-expr))
                      body-expr (build (rest binders) est')
                      abs-body (e/abstract1 (meta/abstract-fvars body-expr [fvar-id]) fvar-id)]
                  (e/lam (str nam) typ-expr abs-body :default))))]
      (build binders est))))

(defn- elab-let
  "Elaborate a let expression."
  [est binder-vec body-sexpr]
  (let [tokens (remove #(contains? #{":" ":-" "=" ","} (str %)) binder-vec)
        tokens-vec (vec tokens)]
    (when (not= 3 (count tokens-vec))
      (elab-error! "let binder expects [name type value]" {:binder binder-vec}))
    (let [nam (nth tokens-vec 0)
          typ-sexpr (nth tokens-vec 1)
          val-sexpr (nth tokens-vec 2)
          typ-expr (elab-type est typ-sexpr)
          val-expr (elab-term est val-sexpr)
          _ (when-not (unify! est (infer-with-mvars est val-expr) typ-expr)
              (elab-error! "let value type mismatch" {:binder binder-vec}))
          ;; instantiated before it enters the local context, which every later
          ;; unification zonks
          val-expr (zonk est val-expr)
          typ-expr (zonk est typ-expr)
          fvar-id (fresh-id! est)
          est' (-> est
                   (assoc-in [:scope nam] {:fvar-id fvar-id :type typ-expr})
                   (update :tc update :lctx red/lctx-add-let fvar-id (str nam) typ-expr val-expr))
          body-expr (elab-term est' body-sexpr)
          ;; Lean/Elab/Binders.lean elabLetDeclAux instantiates mvars before
          ;; Meta.mkLetFVars (Lean/Meta/Basic.lean) closes the let scope.
          abs-body (e/abstract1 (meta/abstract-fvars (zonk est' body-expr) [fvar-id]) fvar-id)]
      (e/let' (str nam) typ-expr val-expr abs-body))))

(defn sizeof-inst
  "Synthesize a SizeOf instance term for supported types: Nat, List of sized, and custom
   inductives with a derived `<T>._sizeOf_inst` (wf-derive-sizeof! in ansatz.core)."
  [env ty]
  (let [[h as] (e/get-app-fn-args ty)]
    (cond
      (and (e/const? h) (= "Nat" (name/->string (e/const-name h))) (empty? as))
      (e/const' (name/from-string "instSizeOfNat") [])
      (and (e/const? h) (= "List" (name/->string (e/const-name h))) (= 1 (count as)))
      (when-let [elt (sizeof-inst env (first as))]
        (e/app* (e/const' (name/from-string "List._sizeOf_inst") (vec (e/const-levels h)))
                (first as) elt))
      (and (e/const? h) (empty? as)
           (env/lookup env (name/mk-str (e/const-name h) "_sizeOf_inst")))
      (e/const' (name/mk-str (e/const-name h) "_sizeOf_inst") [])
      ;; any other instance the registry resolves (`SzOpt Nat` → `SzOpt._sizeOf_inst Nat
      ;; instSizeOfNat`); the zero-valued `instSizeOfDefault` does not make a type sized
      :else
      (when (and (e/const? h) (env/get-extension env :instances nil))
        (let [st (tc/mk-tc-state env)
              s (try (red/whnf env (tc/infer-type st ty) {}) (catch Exception _ nil))
              r (when (and s (e/sort? s))
                  (try ((requiring-resolve 'ansatz.tactic.instance/synthesize*)
                        st env ((requiring-resolve 'ansatz.tactic.instance/index-for) env)
                        (e/app (e/const' (name/from-string "SizeOf") [(e/sort-level s)]) ty) 0)
                       (catch clojure.lang.ExceptionInfo _ nil)))]
          (when (and r (not= "instSizeOfDefault" (str (e/const-name (e/get-app-fn r))))) r))))))

(defn- recur-form? [x]
  (and (seq? x) (symbol? (first x)) (= "recur" (name (first x)))))

(defn- elab-loop
  "Compile the common counting-loop shape
     (loop [i init, a0 i0, …] (if (== i 0) BASE (recur (dec i) s0 …)))
   to Nat.rec on the decreasing counter i, into the accumulator function space:
     ((Nat.rec (λ_:Nat. T0→…→R) (λ a0…. BASE) (λ k ih a0…. ih s0[i:=k+1] …) init) i0 …)
   The counter must be the first binding, recur's first arg (dec counter), and the test
   (== counter 0). Other loop shapes throw (→ use ^:partial for general loops)."
  [est binder-vec body]
  (let [pairs (vec (partition 2 binder-vec))
        bad (fn [msg] (elab-error!
                       (str "loop: " msg " — only the counting shape "
                            "(loop [i n …] (if (== i 0) base (recur (dec i) …))) is auto-compiled; "
                            "use ^:partial for general loops") {:body body}))
        _ (when (empty? pairs) (bad "needs a counter binding"))
        [ivar iinit] (first pairs)
        accs (vec (rest pairs))
        _ (when-not (and (seq? body) (symbol? (first body)) (= "if" (name (first body)))
                         (= 4 (count body))) (bad "body must be an if"))
        [_ test br-a br-b] body
        recur-br (cond (recur-form? br-b) br-b (recur-form? br-a) br-a :else (bad "no (recur …) branch"))
        base-br (if (identical? recur-br br-b) br-a br-b)
        rargs (vec (rest recur-br))
        dec-arg (first rargs)
        _ (when-not (and (seq? dec-arg) (symbol? (first dec-arg)) (= "dec" (name (first dec-arg)))
                         (= ivar (second dec-arg))) (bad "first recur arg must be (dec counter)"))
        _ (when-not (= (count rargs) (inc (count accs))) (bad "recur arity must match the bindings"))
        _ (when-not (and (seq? test) (symbol? (first test)) (= "==" (name (first test)))
                         (let [a (second test) b (nth test 2)]
                           (or (and (= a ivar) (= b 0)) (and (= a 0) (= b ivar)))))
            (bad "test must be (== counter 0)"))
        steps (vec (rest rargs))
        nat (e/const' (name/from-string "Nat") [])
        succ-of (fn [k] (e/app (e/const' (name/from-string "Nat.succ") []) k))
        iinit* (elab-term est iinit)
        acc-inits* (mapv (fn [[_ ini]] (elab-term est ini)) accs)
        acc-types (mapv (fn [a*] (zonk est (infer-with-mvars est a*))) acc-inits*)
        bind-accs (fn [est0]                          ; → [est' acc-fids]
                    (reduce (fn [[e ids] [[av _] at]]
                              (let [fid (fresh-id! e)]
                                [(-> e (assoc-in [:scope av] {:fvar-id fid :type at})
                                     (update :tc update :lctx red/lctx-add-local fid (str av) at))
                                 (conj ids fid)]))
                            [est0 []] (map vector accs acc-types)))
        wrap-acc-lams (fn [body0]                      ; λ a0 … . body0 (accs already abstracted)
                        (reduce (fn [b i] (e/lam (str (first (nth accs i))) (nth acc-types i) b :default))
                                body0 (reverse (range (count accs)))))
        ;; base : T0→…→R
        [est-b acc-fids-b] (bind-accs est)
        base* (elab-term est-b base-br)
        ret-type (zonk est-b (infer-with-mvars est-b base*))
        base-fn (wrap-acc-lams (e/abstract-many base* acc-fids-b))
        ;; arrow type + motive + universe
        arrow-type (reduce (fn [acc t] (e/forall' "_" t acc :default)) ret-type (reverse acc-types))
        u (let [s (zonk est (infer-with-mvars est arrow-type))]
            (if (e/sort? s) (e/sort-level s) (lvl/succ lvl/zero)))
        motive (e/lam "_" nat arrow-type :default)
        ;; step : λ k ih a0 … . ih s0[i:=succ k] …
        k-fid (fresh-id! est)
        ih-fid (fresh-id! est)
        i-fid (fresh-id! est)
        est-s0 (-> est (assoc-in [:scope ivar] {:fvar-id i-fid :type nat})
                   (update :tc update :lctx red/lctx-add-local i-fid (str ivar) nat))
        [est-s acc-fids-s] (bind-accs est-s0)
        succ-k (succ-of (e/fvar k-fid))
        steps* (mapv (fn [s] (let [s* (elab-term est-s s)]
                               (e/instantiate1 (e/abstract1 s* i-fid) succ-k)))
                     steps)
        step-body (reduce e/app (e/fvar ih-fid) steps*)
        step-abs (e/abstract-many step-body (into [k-fid ih-fid] acc-fids-s))
        step-fn (e/lam (str ivar) nat
                       (e/lam "ih" arrow-type (wrap-acc-lams step-abs) :default) :default)
        nat-rec (e/const' (name/from-string "Nat.rec") [u])]
    (reduce e/app (e/app* nat-rec motive base-fn step-fn iinit*) acc-inits*)))

(def ^:dynamic *bypass-registries-once*
  "When true, the NEXT elab-term seq dispatch skips the user registries (term + macro)
   and falls through to the built-in forms — then resets. The delegation primitive for
   extension authors (api/elab-base): a registered elaborator wrapping a built-in verb
   hands the non-special case back without re-entering itself."
  false)

(defn- registry-lookup
  "Look up a surface-form `head` symbol in `registry`. Direct hit first; if it misses AND `head` is
   namespace-qualified (including via a namespace ALIAS, e.g. `d/q` where `d` aliases `datahike.api`),
   retry under its resolved canonical var symbol (`datahike.api/q`). This lets an elaborator registered
   under a fully-qualified name fire on any alias of it — so a surface `(d/q …)` dispatches exactly like
   the fully-qualified `(datahike.api/q …)`. Resolution uses `*ns*` (the user ns at elaboration), so a
   bare/unqualified head is never resolved (it keeps its registered-vocabulary meaning)."
  [registry head]
  (or (get registry head)
      (when (namespace head)
        (when-let [v (try (resolve head) (catch Throwable _ nil))]
          (when (var? v) (get registry (symbol v)))))))

(defn- hole-symbol?
  "Lean-style placeholder syntax for the surface layer: `_`, `?_`, or any
   symbol whose name starts with `?`."
  [x]
  (and (symbol? x)
       (let [s (str x)]
         (or (= s "_")
             (= s "?_")
             (clojure.string/starts-with? s "?")))))

(defn- fresh-hole!
  "Create a term hole. Its type is itself a metavariable so later
   bidirectional constraints can determine it."
  [est hole-name]
  (if-let [id (when hole-name (get-in @(:meta-mctx est) [:user-names hole-name]))]
    (meta/zonk-expr @(:meta-mctx est) (e/mvar id))
    (let [u (fresh-level-mvar! est)
          type-hole (fresh-mvar! est (e/sort' u))
          kind (if (or hole-name (:holes-as-synthetic-opaque? est))
                 :syntheticOpaque
                 :natural)
          term-hole (fresh-mvar! est type-hole
                                 (cond-> {:kind kind}
                                   hole-name (assoc :user-name hole-name)))]
      term-hole)))

;; ============================================================
;; sorry — Lean's elabSorry (Elab/BuiltinNotation.lean) and mkLabeledSorry
;; (Meta/Sorry.lean): a unique, non-synthetic sorry
;;   sorryAx.{imax 1 u} (Lean.Name → α) false tag
;; where `tag` is a fresh name `_sorry._@.<module>._hyg.<n>` (mkFreshUserName of
;; SorryLabelView.encode {} — s-expressions carry no source range) written with
;; Lean's ToExpr Name. Being applied to a distinct tag, one sorry is never
;; definitionally equal to another.
;; ============================================================

(defonce ^:private sorry-scope (atom 0))

(defn- sorry-const [s] (e/const' (name/from-string s) []))

(defn- name->expr
  "Lean's `Name.toExprAux` for names with a numeric component (the `go` branch)."
  [^ansatz.kernel.Name n]
  (case (int (.tag n))
    0 (sorry-const "Lean.Name.anonymous")
    1 (e/app* (sorry-const "Lean.Name.str") (name->expr (.prefix n)) (e/lit-str (.str n)))
    2 (e/app* (sorry-const "Lean.Name.num") (name->expr (.prefix n))
              (let [lit (e/lit-nat (.num n))]
                (e/app* (e/const' (name/from-string "OfNat.ofNat") [lvl/zero]) (sorry-const "Nat") lit
                        (e/app* (sorry-const "instOfNatNat") lit))))))

(defn- elab-sorry [est]
  (let [u (fresh-level-mvar! est)
        alpha (fresh-mvar! est (e/sort' u))
        tag (name/mk-num (reduce (fn [n part] (name/mk-str n part))
                                 (name/mk-str (name/mk-str (name/anonymous) "_sorry") "_@")
                                 (concat (clojure.string/split (str (ns-name *ns*)) #"\.") ["_hyg"]))
                         (swap! sorry-scope inc))]
    (e/app* (e/const' (name/from-string "sorryAx") [(lvl/imax (lvl/succ lvl/zero) u)])
            (e/forall' (name/from-string "tag") (sorry-const "Lean.Name") alpha :default)
            (sorry-const "Bool.false")
            (name->expr tag))))

(defn- elab-pow-inferred
  "`(pow a n)` — a power whose carrier is the base's type, as Lean's `x ^ n`
   (rightact% HPow.hPow): the exponent keeps its own type (Nat, the Monoid npow),
   so only the base decides. An all-numeral base is a Nat."
  [est base-form exp-form]
  (let [numeral-tree? (fn numeral-tree? [f]
                        (or (integer? f)
                            (and (seq? f) (symbol? (first f))
                                 (contains? #{"+" "-" "*"} (str (first f)))
                                 (every? numeral-tree? (rest f)))))]
    (if (numeral-tree? base-form)
      (elab-arith-at-type* est "pow" (e/const' (name/from-string "Nat") []) [base-form exp-form])
      (let [b (elab-term est base-form)
            T (zonk est (infer-with-mvars est b))]
        (elab-arith-at-type* est "pow" T [b exp-form])))))

(defn- mixed-int-carrier
  "Lean's binrel% (Elab/Extra.lean): the operands of a relation are analysed together, so
   `(< n i)` with `n : Nat`, `i : Int` compares at Int with `n` coerced. Returns the Int type
   when the joint tree is Int only by that coercion, else nil (the per-operand carrier rules
   apply unchanged)."
  [est a-form b-form]
  (let [[T tn mixed?] (arith-type est (list '+ a-form b-form))]
    (when (and mixed? (= tn "Int")) T)))

(defn- elab-prop-comparison
  "A 2-arg comparison where a proposition is being elaborated (:prop-ctx):
   `(<= a b)` → `LE.le T ?inst a b`, `(== a b)` → `Eq T a b`, with the carrier
   T read off the operands, as Lean's binrel% does. The carrier comes from an
   operand that is not all numerals; the other operand is elaborated at it as
   an argument of the relation, so its numerals take that type."
  [est hs sexpr]
  (let [[a-form b-form] (case hs (">" ">=" "≥") [(nth sexpr 2) (nth sexpr 1)]
                              [(nth sexpr 1) (nth sexpr 2)])
        ;; operands are values, not propositions
        vest (dissoc est :prop-ctx)
        numeral-tree? (fn numeral-tree? [f]
                        (or (integer? f)
                            (and (seq? f) (symbol? (first f))
                                 (contains? #{"+" "-" "*"} (str (first f)))
                                 (every? numeral-tree? (rest f)))))
        carrier-of (fn [x] (zonk est (infer-with-mvars est x)))
        mixed (mixed-int-carrier vest a-form b-form)
        [T a b] (cond
                  mixed [mixed (elab-arith-operand vest mixed "Int" a-form)
                         (elab-arith-operand vest mixed "Int" b-form)]
                  (not (numeral-tree? a-form))
                  (let [a0 (elab-term vest a-form)] [(carrier-of a0) a0 b-form])
                  (not (numeral-tree? b-form))
                  (let [b0 (elab-term vest b-form)] [(carrier-of b0) a-form b0])
                  :else [(e/const' (name/from-string "Nat") []) a-form b-form])
        ;; binop%: an all-numeral operand tree (`(* 0 0)`) takes the carrier too, rather
        ;; than defaulting to Nat on its own (which left `Nat.mul 0 0 ≤ 2 * a` over Int)
        at-carrier (fn [x] (if (and (seq? x) (numeral-tree? x))
                             (elab-arith-operand vest T (type-head-name est T) x)
                             x))
        rel (case hs "==" 'Eq ("<" ">") 'lt 'le)]
    (elab-term est (list rel T (at-carrier a) (at-carrier b)))))

(defn- elab-if-branches
  "Elaborate the branches of `if` form `sexpr`. Their type is the declared
   result type when the `if` is the definition body (as for `match`), else the
   type of the first branch that is not a bare Nat literal. A literal branch
   takes that type as Lean's OfNat does, so `(if c i 0)` with `i : Int` is an
   Int conditional. The branches of a definition-body `if` are in that
   position too. Returns [then else type]."
  [est sexpr t-form e-form]
  (let [declared (when (and (:definition-ret est) (= sexpr (:definition-body est)))
                   (:definition-ret est))
        at (fn [form] (if declared (assoc est :definition-body form) est))
        t0 (elab-term (at t-form) t-form)
        e0 (elab-term (at e-form) e-form)
        T (or declared (infer-with-mvars est (if (numeral? t0) e0 t0)))
        tn (type-head-name est T)]
    [(num-lit-at-type est T tn t0) (num-lit-at-type est T tn e0) T]))

(defn- comparison-carrier
  "The carrier of a 2-arg comparison: the head constant of the type of the
   first operand that is not a numeral (a numeral takes the other operand's
   type); when both are numerals, \"Int\" if one is negative (Lean's default
   `Neg` instance), else \"Nat\"."
  [est a0 b0]
  (or (some (fn [x]
              (when-not (numeral? x)
                (let [t (zonk est (infer-with-mvars est x))
                      [th _] (when t (e/get-app-fn-args t))]
                  (when (and th (e/const? th))
                    (name/->string (e/const-name th))))))
            [a0 b0])
      (if (some neg-numeral-val [a0 b0]) "Int" "Nat")))

(defn- bool-type [] (e/const' (name/from-string "Bool") []))

(defn- explicit-test-hint
  "The explicit test to write instead of a non-Bool test of type `ty`."
  [est ty]
  (case (try (type-head-name est ty) (catch Exception _ nil))
    "Option" "test for a value with (some? o) or (nil? o), or bind it with (if-some [x o] then else)"
    "List" "test for elements with (seq xs) or (empty? xs)"
    ("Nat" "Int" "Float") (str "every number is truthy in Clojure, so the test is always true; "
                               "compare explicitly, e.g. (< 0 n) or (== n 0)")
    "compare explicitly, e.g. (< 0 n), (some? o) or (seq xs)"))

(defn- ensure-bool-test!
  "Clojure surface mode: a test must be a Bool. Unify its type with Bool, refusing with the
   type when that fails (Ansatz does not model Clojure's truthiness of other types), with a
   hint naming the explicit test for that type."
  [est form expr]
  (when (clj-surface? est)
    (let [ty (infer-with-mvars est expr)]
      (when-not (unify! est ty (bool-type))
        (elab-refuse! :non-bool-test form
                      (str "the test has type " (pp/pp (zonk est ty))
                           ", not Bool; Clojure would test its truthiness")
                      (explicit-test-hint est ty))))))

(defn- nil-at-type
  "The value of a missing else branch at type T: the empty List when T is a List, else a
   refusal (nil has no value at T)."
  [est form T]
  (let [Tw (whnf-with-mvars est (zonk est T))
        [h as] (e/get-app-fn-args Tw)]
    (if (and (e/const? h) (= "List" (name/->string (e/const-name h))) (= 1 (count as)))
      (e/app (e/const' (name/from-string "List.nil") (vec (e/const-levels h))) (first as))
      (elab-refuse! :nil-at-type form
                    (str "this branch yields nil, which has no value at " (pp/pp (zonk est T)))
                    "give an else branch (or :else clause)"))))

;; ── Nil checks that mean the same in Clojure and Lean ────────────────────────────────────
;; Ansatz keeps Lean's semantics and does not model Clojure's truthiness. A Clojure nil-check is
;; accepted only where it and a Lean construct mean the same (doc/clojure-contract.md):
;;   (if-some [x o] t e)        o : Option α           Option.elim o e (fun x => t)
;;   (if-let  [x o] t e)        α never nil/false       the same (truthiness = the none test)
;;   (if-let  [x b] t e)        b : Bool                (let [x b] (if x t e)), as in Clojure
;;   (some? o) / (nil? o)       o : Option α            Option.isSome o / Option.isNone o
;;   (seq xs) as a test         xs : List α             !xs.isEmpty
;;   (empty? xs)                xs : List α             xs.isEmpty
;;   (or o d)                   o : Option α, d : α     Option.getD o d   (α as for if-let)
;;   (not p)                    p : Bool                !p
;; "α never nil/false" is ansatz.codegen.native/runs-truthy?: there `some x` runs as x itself, so
;; Clojure's truthiness of the Option value is exactly its none test.

(defn- unqualified-head
  "The unqualified name of a list form's head symbol when it is not a local binder, else nil."
  [est form]
  (when (and (seq? form) (symbol? (first form)) (not (contains? (:scope est) (first form))))
    (symbol (name (first form)))))

(defn- option-type-arg
  "[α u] when `ty` is `Option.{u} α` after whnf, else nil."
  [est ty]
  (let [tw (whnf-with-mvars est (zonk est ty))
        [h as] (e/get-app-fn-args tw)]
    (when (and (e/const? h) (= "Option" (name/->string (e/const-name h))) (= 1 (count as)))
      [(first as) (first (e/const-levels h))])))

(defn- list-type-arg
  "[α u] when `ty` is `List.{u} α` after whnf, else nil."
  [est ty]
  (let [tw (whnf-with-mvars est (zonk est ty))
        [h as] (e/get-app-fn-args tw)]
    (when (and (e/const? h) (= "List" (name/->string (e/const-name h))) (= 1 (count as)))
      [(first as) (first (e/const-levels h))])))

(defn- runs-truthy?
  "Is every value of `α` a Clojure value other than nil and false at run time?"
  [est α]
  (native/runs-truthy? (elab-env est) #(whnf-with-mvars est (zonk est %)) (zonk est α)))

(defn- const* [s levels] (e/const' (name/from-string s) levels))

(defn- elab-list-emptiness
  "(empty? xs) → List.isEmpty xs; (seq xs) as a test → !(List.isEmpty xs)."
  [est form negate?]
  (when-not (= 2 (count form))
    (elab-error! (str (first form) " takes one argument") {:form form}))
  (let [xs (elab-term (dissoc est :test-position) (second form))
        ty (infer-with-mvars est xs)]
    (if-let [[α u] (list-type-arg est ty)]
      (let [empty (e/app* (const* "List.isEmpty" [u]) α xs)]
        (if negate? (e/app (const* "Bool.not" []) empty) empty))
      (elab-refuse! :not-a-list form
                    (str "the operand has type " (pp/pp (zonk est ty)) ", not a List")
                    (if (option-type-arg est ty)
                      "test an Option with (some? o) or (nil? o)"
                      "test the value explicitly, e.g. with a comparison")))))

(defn- elab-test
  "Elaborate the test of an if/cond (and the operands of an and/or/not in test position). In a
   Clojure body `(seq xs)` there means `!xs.isEmpty`; any other test must be a Bool. An and/or
   test passes test position on to its operands: its value is only tested, never used."
  [est form]
  (if (clj-surface? est)
    (let [h (unqualified-head est form)
          x (cond
              (and (= 'seq h) (= 2 (count form))) (elab-list-emptiness est form true)
              (contains? '#{and or} h) (elab-term (assoc est :test-position true) form)
              :else (elab-term (dissoc est :test-position) form))]
      (ensure-bool-test! est form x)
      x)
    (elab-term est form)))

(defn- elab-option-predicate
  "(some? o) → Option.isSome o, (nil? o) → Option.isNone o."
  [est form]
  (when-not (= 2 (count form))
    (elab-error! (str (first form) " takes one argument") {:form form}))
  (let [o (elab-term (dissoc est :test-position) (second form))
        ty (infer-with-mvars est o)]
    (if-let [[α u] (option-type-arg est ty)]
      (e/app* (const* (if (= 'some? (unqualified-head est form)) "Option.isSome" "Option.isNone") [u])
              α o)
      (elab-refuse! :not-optional form
                    (str "the operand has type " (pp/pp (zonk est ty))
                         ", not an Option: it is never nil, so Clojure's answer is constant")
                    (if (list-type-arg est ty)
                      "a List's nil is the empty list: test it with (empty? xs) or (seq xs)"
                      "declare the value as an (Option T) if it can be absent")))))

(defn- elab-not
  "(not p) on a Bool → Bool.not p. The operand is a test, so (not (seq xs)) is accepted."
  [est form]
  (when-not (= 2 (count form))
    (elab-error! "not takes one argument" {:form form}))
  (e/app (const* "Bool.not" []) (elab-test est (second form))))

(defn- elab-option-or
  "(or o d …) with o : Option α, α never nil/false at run time → Option.getD o (or d …)."
  [est sexpr o [α u] more]
  (when-not (runs-truthy? est α)
    (elab-refuse! :truthiness-differs sexpr
                  (str "the Option's values have type " (pp/pp (zonk est α))
                       ", which can run as nil or false: Clojure's or would test that value")
                  "(if-some [x o] x d) tests for nil only"))
  (let [d-form (if (next more) (cons 'or more) (first more))
        d (elab-term est d-form)
        d (num-lit-at-type est α (type-head-name est α) d)]
    (when-not (unify! est (infer-with-mvars est d) α)
      (elab-refuse! :non-bool-test sexpr
                    (str "the default has type " (pp/pp (zonk est (infer-with-mvars est d)))
                         ", not the Option's value type " (pp/pp (zonk est α)))
                    "write (if-some [x o] x d) with d of the value type"))
    (e/app* (const* "Option.getD" [u]) α o d)))

(def ^:private nil-check-binders '#{if-some when-some if-let when-let})

(declare elab-expansion)

(defn- elab-nil-check-binding
  "(if-some [x o] t e) / (when-some [x o] t) → Option.elim o e (fun x => t), with x : α in t
   (Lean's `if let some x := o then t else e`). if-let/when-let take the same term where α never
   runs as nil or false; on a Bool they are Clojure's own (let [x b] (if x t e))."
  [est sexpr]
  (let [head (unqualified-head est sexpr)
        when? (contains? '#{when-some when-let} head)
        let? (contains? '#{if-let when-let} head)
        [_ bv & body] sexpr
        _ (when-not (and (vector? bv) (= 2 (count bv)) (symbol? (first bv)))
            (elab-error! (str head " binds one symbol to one value: [x o]") {:form sexpr}))
        _ (when (and (not when?) (not (#{1 2} (count body))))
            (elab-error! (str head " takes a then branch and an optional else branch") {:form sexpr}))
        [x o-form] bv
        t-form (if when? (if (= 1 (count body)) (first body) (cons 'do body)) (first body))
        has-else? (and (not when?) (= 2 (count body)))
        e-form (when has-else? (second body))
        est (dissoc est :test-position)
        o (elab-term est o-form)
        oty (infer-with-mvars est o)
        opt (option-type-arg est oty)]
    (cond
      opt
      (let [[α u] opt
            _ (when (and let? (not (runs-truthy? est α)))
                (elab-refuse! :truthiness-differs sexpr
                              (str "the Option's values have type " (pp/pp (zonk est α))
                                   ", which can run as nil or false: Clojure's " head
                                   " would test that value, not only its presence")
                              (str (if when? "when-some" "if-some") " tests for nil only")))
            declared (when (and (:definition-ret est) (= sexpr (:definition-body est)))
                       (:definition-ret est))
            at (fn [est form] (if declared (assoc est :definition-body form) est))
            α (zonk est α)
            fid (fresh-id! est)
            est-x (-> est
                      (assoc-in [:scope x] {:fvar-id fid :type α})
                      (update :tc update :lctx red/lctx-add-local fid (str x) α))
            t0 (elab-term (at est-x t-form) t-form)
            e0 (when has-else? (elab-term (at est e-form) e-form))
            T (zonk est (or declared (infer-with-mvars est-x (if (and e0 (numeral? t0)) e0 t0))))
            ;; the then branch's type is inferred with x in scope: an `if` there types as
            ;; `(fun _ => R) test`, which names x until it is beta-reduced. The motive is outside
            ;; x's scope, so reduce, and refuse a result type that really depends on x.
            mentions-x? #(e/has-loose-bvars? (e/abstract1 % fid))
            T (if (mentions-x? T) (zonk est (whnf-with-mvars est-x T)) T)
            _ (when (mentions-x? T)
                (elab-error! (str "the result type of " head " depends on its bound value " x)
                             {:form sexpr :type (e/->string T)}))
            tn (type-head-name est T)
            t1 (num-lit-at-type est-x T tn t0)
            e1 (if has-else? (num-lit-at-type est T tn e0) (nil-at-type est sexpr T))
            T-sort (infer-with-mvars est T)
            v (if (e/sort? T-sort) (e/sort-level T-sort) (lvl/succ lvl/zero))
            body (e/abstract1 (meta/abstract-fvars (zonk est-x t1) [fid]) fid)]
        (e/app* (const* "Option.elim" [u v]) α T o e1 (e/lam (str x) α body :default)))

      (and let? (unify! est oty (bool-type)))
      (elab-expansion est sexpr
                      (list 'let [x o] (if has-else? (list 'if x t-form e-form) (list 'if x t-form))))

      :else
      (elab-refuse! :not-optional sexpr
                    (str "the value has type " (pp/pp (zonk est oty))
                         ", not an Option: it is never nil, so " head " always binds it")
                    (if (list-type-arg est oty)
                      "a List's nil is the empty list: test it with (seq xs), bind it with let"
                      "bind it with let; declare an (Option T) if it can be absent")))))

(defn- type-operand?
  "Does `form` elaborate to a type (its type is a Sort)? Decides whether `(< T a b)` is the
   typed Prop form or a chained comparison."
  [est form]
  (try (let [x (elab-term est form)]
         (e/sort? (whnf-with-mvars est (infer-with-mvars est x))))
       (catch Exception _ false)))

(declare elab-bool-comparison)

(defn- elab-clj-comparison
  "Clojure surface mode, a comparison that is not binary: `(< a)` is true, `(< a b c …)` chains
   pairwise with Bool.and (Clojure's meaning for pure operands). Returns nil when the form is
   the typed Prop form `(< T a b)` or binary."
  [est head sexpr]
  (let [operands (rest sexpr)]
    (cond
      (= 1 (count operands)) (e/const' (name/from-string "Bool.true") [])
      (and (>= (count operands) 3) (not (type-operand? est (first operands))))
      (reduce (fn [acc x] (e/app* (e/const' (name/from-string "Bool.and") []) acc x))
              (map (fn [[a b]] (elab-bool-comparison est (str head) (list head a b)))
                   (partition 2 1 operands)))
      :else nil)))

(defn- float-c [n] (e/const' (name/from-string n) []))

(defn- float-divmod
  "Clojure's quot / rem / mod on doubles (clojure.lang.Numbers quotient and remainder,
   clojure.core/mod), which are NOT real division: quot truncates toward zero, rem is
   a - b·quot, and mod is rem adjusted to the divisor's sign. Lean has Float.floor/Float.ceil
   (Init/Data/Float/Float.lean) and a Bool-valued Float.lt, so:
     quot a b = let q := a / b; if q < 0 then ceil q else floor q
     rem  a b = a - b * quot a b
     mod  a b = let m := rem a b; if m == 0 || ((0 < a) == (0 < b)) then m else m + b
   (the conditionals are Bool.rec, as an elaborated `if` over a Bool test)"
  [op a b]
  (let [F (float-c "Float")
        zero (e/app (float-c "Float.ofNat") (e/lit-nat 0))
        app2 (fn [f x y] (e/app* (float-c f) x y))
        ;; Bool.rec (motive, false-case, true-case, test), as the elaborated `if` is
        cond* (fn cond* ([c x y] (cond* F c x y))
                ([T c x y] (e/app* (e/const' (name/from-string "Bool.rec") [(lvl/succ lvl/zero)])
                                   (e/lam "_" (float-c "Bool") T :default) y x c)))
        quot (fn [a b]
               (e/let' "q" F (app2 "Float.div" a b)
                       (cond* (app2 "Float.lt" (e/bvar 0) zero)
                              (e/app (float-c "Float.ceil") (e/bvar 0))
                              (e/app (float-c "Float.floor") (e/bvar 0)))))
        rem (fn [a b] (app2 "Float.sub" a (app2 "Float.mul" b (quot a b))))]
    (case op
      "quot" (quot a b)
      "rem" (rem a b)
      "mod" (let [pos (fn [x] (app2 "Float.lt" zero x))
                  same-sign (cond* (float-c "Bool") (pos (e/lift a 1 0)) (pos (e/lift b 1 0))
                                   (e/app (float-c "Bool.not") (pos (e/lift b 1 0))))]
              (e/let' "m" F (rem a b)
                      (cond* (app2 "Bool.or" (app2 "Float.beq" (e/bvar 0) zero) same-sign)
                             (e/bvar 0)
                             (app2 "Float.add" (e/bvar 0) (e/lift b 1 0))))))))

(defn- elab-bool-comparison
  "Computational comparisons. Equality follows Init/Prelude.lean's decEq/decide
   through the registered dictionary; order retains the native Nat/Int/Float encoding."
  [est hs sexpr]
  (let [[rel a-form b-form] (case hs
                              "<"  [:lt (nth sexpr 1) (nth sexpr 2)]
                              ("==" "=") [:eq (nth sexpr 1) (nth sexpr 2)]
                              ("<=" "≤") [:le (nth sexpr 1) (nth sexpr 2)]
                              (">") [:lt (nth sexpr 2) (nth sexpr 1)]
                              (">=" "≥") [:le (nth sexpr 2) (nth sexpr 1)])
        _ (when (and (clj-surface? est) (= rel :eq) (or (nil? a-form) (nil? b-form)))
            (elab-refuse! :nil-vs-empty sexpr
                          "nil is the empty List here, and Clojure's (= () nil) is false"
                          "use (empty? xs) or (seq xs)"))
        mixed (mixed-int-carrier est a-form b-form)
        a0 (if mixed (elab-arith-operand est mixed "Int" a-form) (elab-term est a-form))
        b0 (if mixed (elab-arith-operand est mixed "Int" b-form) (elab-term est b-form))
        tn (comparison-carrier est a0 b0)
        _ (when (and (clj-surface? est) (= hs "=") (= tn "Float")
                     (or (numeral? a0) (numeral? b0)))
            (elab-refuse! :float-int-equality sexpr
                          "Clojure's = compares a double and an integer as unequal" "use =="))
        ;; an Int literal is `Int.ofNat k` or `Int.negSucc k` (k natural); a negative numeral
        ;; already is the latter
        coerce (fn [x] (cond
                         (e/lit-nat? x)
                         (case tn
                           "Int"   (e/app (e/const' (name/from-string "Int.ofNat") []) x)
                           "Float" (e/app (e/const' (name/from-string "Float.ofNat") []) x)
                           x)
                         (neg-numeral-val x)
                         (case tn
                           "Int" x
                           ("Nat" "Float") (num-lit-at-type est (e/const' (name/from-string tn) []) tn x)
                           x)
                         :else x))
        a (coerce a0) b (coerce b0)
        bool-op (fn [op] (e/app* (e/const' (name/from-string op) []) a b))
        decide (fn [propc decc]
                 (e/app* (e/const' (name/from-string "Decidable.decide") [])
                         (e/app* (e/const' (name/from-string propc) []) a b)
                         (e/app* (e/const' (name/from-string decc) []) a b)))
        ;; Init/Prelude.lean: decEq and Decidable.decide. Synthesize the
        ;; dictionary at the full operand type (including type parameters).
        decide-eq (fn []
                    (let [T (zonk est (infer-with-mvars est a))
                          sort (zonk est (infer-with-mvars est T))
                          u (e/sort-level sort)
                          inst (inst-mvar! est
                                           (e/app (e/const' (name/from-string "DecidableEq") [u]) T))]
                      (e/app* (e/const' (name/from-string "Decidable.decide") [])
                              (e/app* (e/const' (name/from-string "Eq") [u]) T a b)
                              (e/app* inst a b))))]
    (if-let [cmp-handler (get @ingest/comparison-registry tn)]
      ;; Registered surface encodings own their operand representation.
      (cmp-handler est rel a0 b0)
      (if (and (= rel :eq) (not= tn "Float"))
        (decide-eq)
        (case tn
          "Int"   (case rel :lt (decide "Int.lt" "Int.decLt") :le (decide "Int.le" "Int.decLe"))
          ;; Float.lt / Float.le are Bool-valued (Init/Data/Float/Float.lean): no decide
          "Float" (case rel :lt (bool-op "Float.lt") :le (bool-op "Float.le") :eq
                        (let [u (type-sort-level est (infer-with-mvars est a))
                              T (infer-with-mvars est a)
                              inst (inst-mvar! est (e/app (e/const' (name/from-string "BEq") [u]) T))]
                          (e/app* (e/const' (name/from-string "BEq.beq") [u]) T inst a b)))
          "String" (elab-error! "String comparison: only == is supported" {:rel rel})
          (bool-op (case rel :lt "Nat.blt" :le "Nat.ble")))))))

(defn- elab-expansion
  "Elaborate the macroexpansion of `sexpr`. A definition body keeps its position (and so its
   declared type) through the expansion, as Lean elaborates a macro's expansion against the
   expected type of the original syntax."
  [est sexpr expanded]
  (elab-term (cond-> est (= sexpr (:definition-body est)) (assoc :definition-body expanded))
             expanded))

(def ^:private optional-value-marker
  "Head of `(marker T v)`: elaborate v at an optional position of type T = `Option α`."
  'ansatz.surface.elaborate/at-optional)

(defn- optional-branches
  "A control form whose value lands at an optional position, rewritten so each branch value is
   elaborated there (an `Option` passes through, an α value becomes `some`, nil is `none`);
   nil when `v` is not such a form. A branch Clojure leaves out (`when`, a one-armed `if`, a
   `cond` without a catch-all) is nil, which at an optional position is `none`."
  [T v]
  (let [m (fn [x] (list optional-value-marker T x))
        [head & args] v]
    (case (str head)
      "if" (when (<= 2 (count args) 3)
             (let [[c a b] args] (list 'if c (m a) (m b))))
      "if-not" (when (<= 2 (count args) 3)
                 (let [[c a b] args] (list 'if c (m b) (m a))))
      "when" (let [[c & body] args] (list 'if c (m (cons 'do body)) (m nil)))
      "when-not" (let [[c & body] args] (list 'if c (m nil) (m (cons 'do body))))
      "do" (when (= 1 (count args)) (m (first args)))
      "let" (let [[bs & body] args]
              (when (= 1 (count body)) (list 'let bs (m (first body)))))
      ("if-some" "if-let") (when (<= 2 (count args) 3)
                             (let [[bs a b] args] (list head bs (m a) (m b))))
      ("when-some" "when-let") (let [[bs & body] args]
                                 (list (symbol (str "if-" (subs (str head) 5))) bs
                                       (m (cons 'do body)) (m nil)))
      "cond" (when (even? (count args))
               (let [clauses (partition 2 args)
                     else? (some (fn [[t _]] (keyword? t)) clauses)]
                 (cons 'cond (concat (mapcat (fn [[t x]] [t (m x)]) clauses)
                                     (when-not else? [:else (m nil)])))))
      nil)))

(declare check-expected! solve-instance-mvars!)

(defn- elab-at-type
  "Elaborate `v` with `T` as its expected type. An empty vector literal at `List X` is
   `List.nil X`: the literal alone carries no element type."
  [est T v]
  (let [[h args] (e/get-app-fn-args (whnf-with-mvars est T))]
    (if (and (vector? v) (empty? v) (e/const? h) (= "List" (name/->string (e/const-name h))))
      (e/app (e/const' (name/from-string "List.nil") (vec (e/const-levels h))) (first args))
      (elab-term (assoc est :definition-body v :definition-ret T) v))))

(defn- decides-true?
  "Whether `prop` (decidable by construction) holds, by evaluating its decision."
  [est prop inst]
  ;; a numeral's OfNat/Neg instances may still be pending; the decision needs them
  (solve-instance-mvars! est)
  (let [b (whnf-with-mvars est (zonk est (subtype/decide prop inst)))]
    (and (e/const? b) (= "Bool.true" (name/->string (e/const-name b))))))

(defn- refined-literal?
  "Whether `v` is a literal a refinement can be decided on at elaboration time."
  [v]
  (or (vector? v) (integer? v) (string? v)))

(defn- refined-literal
  "A literal `v` (refined-literal?) at `Subtype B P`: the value with a proof by evaluation when
   P holds of it, else nil."
  [est sp v]
  (let [[B P] sp
        l (elab-at-type est B v)
        prop (subtype/prop-at P l)
        inst (or (subtype/decidable prop)
                 (elab-error! (str "No decision for the refinement " (e/->string prop)) {:form v}))]
    (when (decides-true? est prop inst)
      (subtype/mk sp l (subtype/decide-proof prop inst)))))

(defn- checked
  "A runtime check from ansatz.surface.subtype, or an error when the refinement has no decision."
  [x form]
  (or x (elab-error! "No runtime check for this refinement: its predicate has no decision"
                     {:form form})))

(defn- elab-refined-value
  "Elaborate `v` where `T` = `Subtype B P` is required (a bounded collection field). A literal
   that satisfies P carries a proof by evaluation; a value of type T passes through. A computed
   B cannot: nothing proves the bound, and a check could only throw where it fails."
  [est T sp v]
  (if (refined-literal? v)
    (or (refined-literal est sp v)
        (elab-error! (str "The literal " (pr-str v) " does not satisfy " (e/->string T))
                     {:form v :expected T}))
    (let [x (elab-term (assoc est :definition-body v :definition-ret T) v)
          xt (infer-with-mvars est x)]
      (cond
        (unify! est xt T) x
        (unify! est xt (first sp))
        (elab-error! (str "A computed value at the bounded type " (e/->string T)
                          " has no proof of its bound. Make the key optional (a value outside"
                          " the bound is then absent), pass a bounded input value through, or"
                          " write a literal.")
                     {:form v :expected T})
        :else (elab-error! "Type mismatch" {:form v :expected T :inferred xt})))))

(defn- option-of-refined
  "The parts of `Subtype B P` when `xt` is `Option (Subtype B P)` with B unifying with `elt`."
  [est xt elt]
  (let [[h args] (e/get-app-fn-args (whnf-with-mvars est (zonk est xt)))]
    (when (and (e/const? h) (= "Option" (name/->string (e/const-name h))) (= 1 (count args)))
      (let [sp (subtype/parts (whnf-with-mvars est (first args)))]
        (when (and sp (unify! est (first sp) elt)) sp)))))

(defn- option-map-val
  "`Option.map Subtype.val x`: an optional refined value read as its carrier."
  [est xt elt x]
  (let [[B P levels :as sp] (option-of-refined est xt elt)
        S (e/app* (e/const' (name/from-string "Subtype") levels) B P)]
    (e/app* (e/const' (name/from-string "Option.map") [lvl/zero lvl/zero]) S B
            (e/lam "x" S (subtype/val sp (e/bvar 0)) :default)
            x)))

(defn- elab-optional-value
  "Elaborate `v` where an `Option α` (`T`) is expected, as a malli record's optional field: nil
   is `none`; a literal is `some` of the literal at α; a control form is elaborated with each
   branch here (optional-branches); any other form is elaborated once at α and is used as it is
   when its type is T (an optional key read from the input passes through) or wrapped in
   `some` when its type is α."
  [est T v]
  (let [elt (first (e/get-app-args T))
        sp (subtype/parts (whnf-with-mvars est elt))
        some-of (fn [x] (e/app* (e/const' (name/from-string "Option.some") [lvl/zero]) elt x))
        at (fn [form ty] (elab-at-type est ty form))
        rewritten (when (and (seq? v) (symbol? (first v)) (not (contains? (:scope est) (first v))))
                    (optional-branches T v))]
    (cond
      (nil? v) (e/app (e/const' (name/from-string "Option.none") [lvl/zero]) elt)
      ;; a collection literal outside its bound is absent, as a computed one is; a scalar
      ;; literal outside its bound is a mistake
      (and sp (refined-literal? v))
      (if-let [x (refined-literal est sp v)]
        (some-of x)
        (if (vector? v)
          (e/app (e/const' (name/from-string "Option.none") [lvl/zero]) elt)
          (elab-error! (str "The literal " (pr-str v) " does not satisfy " (e/->string elt))
                       {:form v :expected elt})))
      (or (map? v) (vector? v) (number? v) (string? v) (boolean? v) (char? v)) (some-of (at v elt))
      rewritten (at rewritten T)
      :else
      (let [[B] sp
            ;; a refined position elaborates its value at the carrier, where arithmetic and
            ;; literals have their meaning
            x (at v (or B elt))
            xt (infer-with-mvars est x)
            xsp (subtype/parts (whnf-with-mvars est (zonk est xt)))]
        (cond (unify! est xt T) x
              (unify! est xt elt) (some-of x)
              ;; another refinement of the same carrier: checked like the carrier
              (and xsp sp (unify! est (first xsp) B)) (checked (subtype/checked-option sp (subtype/val xsp x)) v)
              ;; a refined value at an unrefined field: its carrier
              (and xsp (not sp) (unify! est (first xsp) elt)) (some-of (subtype/val xsp x))
              ;; a computed collection at a bounded optional field is checked at runtime:
              ;; outside the bound it is absent, as a record mapper drops an empty array
              (and sp (unify! est xt B)) (checked (subtype/checked-option sp x) v)
              (and sp (unify! est xt (e/app (e/const' (name/from-string "Option") [lvl/zero]) B)))
              (checked (subtype/checked-bind sp x) v)
              ;; an optional refined value at an unrefined optional field: Option.map Subtype.val
              (option-of-refined est xt elt) (option-map-val est xt elt x)
              :else (elab-error! (str "A value at an optional position has type " (e/->string (zonk est xt))
                                      "; it must be " (e/->string (zonk est elt)) " or "
                                      (e/->string (zonk est T)))
                                 {:form v}))))))

(defn- elab-map-literal
  "A map literal {:k v …} at a malli [:map …] record type: the record's constructor applied
   to its fields in declared order. The record type comes from the literal's position (the
   definition's return type, a branch of it, or an enclosing record's field), as a numeral's
   type does. Each value is elaborated in its field's position, so nested records nest.
   A required field must be given. An optional field (an `Option`) that is absent or nil is
   `none`; any other value is `some v`. A key the record does not declare is refused."
  [est sexpr]
  (let [expected (when (and (:definition-ret est) (= sexpr (:definition-body est)))
                   (whnf-with-mvars est (zonk est (:definition-ret est))))
        [th _] (when expected (e/get-app-fn-args expected))
        tn (when (and th (e/const? th)) (name/->string (e/const-name th)))
        sinfo (when tn (get @ingest/structure-registry tn))]
    (when-not (:map? sinfo)
      (elab-error! (str "A map literal is a malli [:map …] record, and its position gives no record type"
                        (when tn (str " (the expected type is " tn ")")))
                   {:form sexpr :expected (some-> expected e/->string)}))
    (let [fields (:fields sinfo)
          optional (:optional sinfo #{})
          given (into {} (map (fn [[k v]] [(subs (str k) 1) v])) sexpr)
          unknown (remove (set fields) (keys given))
          mk-name (name/from-string (str tn ".mk"))
          ^ansatz.kernel.ConstantInfo mk (env/lookup (elab-env est) mk-name)
          field-types (loop [ty (.type mk) acc []]
                        (if (e/forall? ty) (recur (e/forall-body ty) (conj acc (e/forall-type ty))) acc))]
      (when (seq unknown)
        (elab-error! (str "A map literal names keys its record does not declare: "
                          (pr-str (mapv keyword unknown)))
                     {:form sexpr :record tn :fields fields}))
      (reduce
       (fn [acc [f T]]
         (let [v (get given f)
               opt? (contains? optional f)
               elab-at (fn [form ty] (elab-term (assoc est :definition-body form :definition-ret ty) form))]
           (e/app acc
                  (cond
                    ;; absent in, absent out: an optional key read from the input passes through
                    opt? (elab-optional-value est T v)
                    (not (contains? given f))
                    (elab-error! (str "A map literal leaves out the required key " (keyword f))
                                 {:form sexpr :record tn})
                    :else (let [Tw (whnf-with-mvars est T)]
                            (if-let [sp (subtype/parts Tw)]
                              (elab-refined-value est T sp v)
                              ;; a required [:maybe T] key: the key is there, its value optional
                              (if (= "Option" (some-> (e/get-app-fn Tw) (#(when (e/const? %) (name/->string (e/const-name %))))))
                                (elab-optional-value est T v)
                                (check-expected! est (elab-at-type est T v) T))))))))
       (e/const' mk-name [])
       (map vector fields field-types)))))

(defn- elab-term
  "Recursively elaborate an s-expression into a Ansatz Expr."
  [est sexpr]
  (let [est (refresh-env est)
        est (if-let [ranges (:syntax-ranges est)]
              (assoc est :ref {:forms (cons (delay sexpr) (get-in est [:ref :forms])) :ranges ranges})
              est)]
    (cond
    ;; an already-elaborated kernel Expr passes through — term elaborators (elab_rules)
    ;; splice Exprs into surface forms they hand back to elab (quotation with term holes)
      (instance? ansatz.kernel.Expr sexpr) sexpr
      (map? sexpr) (elab-map-literal est sexpr)
      (and (seq? sexpr) (= optional-value-marker (first sexpr)))
      (elab-optional-value est (second sexpr) (nth sexpr 2))
      ;; (the T e): Lean's (e : T), with the meaning a malli record field of type T gives its
      ;; value: at an Option, nil is none and a plain value is some (branch forms branch by
      ;; branch); at a bounded type a literal is proved and a value passes through; otherwise e
      ;; is elaborated in definition position at T, so a map literal or a numeral takes T.
      (and (seq? sexpr) (= 'the (first sexpr)) (not (bound-name? est 'the)))
      (let [[_ t v & more] sexpr]
        (when (or (= 2 (count sexpr)) (seq more))
          (elab-error! "(the T e) takes a type and a value" {:form sexpr}))
        (let [T (elab-term est t)
              Tw (whnf-with-mvars est (zonk est T))
              h (e/get-app-fn Tw)]
          (cond
            (and (e/const? h) (= "Option" (name/->string (e/const-name h))))
            (elab-optional-value est T v)
            (subtype/parts Tw) (elab-refined-value est T (subtype/parts Tw) v)
            :else
            (check-expected! est (elab-term (assoc est :definition-body v :definition-ret T) v) T))))
      ;; A numeral in definition position takes the declared type, as Lean elaborates `0`
      ;; against its expected type (OfNat): a match alternative or body `0` of an Int function.
      (integer? sexpr)
      (let [x (if (neg? sexpr) (neg-numeral sexpr) (e/lit-nat sexpr))
            T (when (= sexpr (:definition-body est)) (:definition-ret est))
            T (when T (zonk est T))
            tn (when (and T (not (e/mvar? T))) (type-head-name est T))]
        ;; at Nat a negative numeral is an error (num-lit-at-type refuses it)
        (if (and tn (or (not= tn "Nat") (neg? sexpr))) (num-lit-at-type est T tn x) x))
    ;; FLOAT literal: a Clojure double → OfScientific.ofScientific Float inst m s e
    ;; (m × 10^±e; BigDecimal's shortest round-trip repr). Float is the computable
    ;; carrier (native double); Real is for proofs, so a bare double means Float.
      (double? sexpr)
      (let [neg? (neg? sexpr)
            bd (java.math.BigDecimal. (Double/toString (Math/abs (double sexpr))))
            scale (.scale bd)
            mant (.unscaledValue bd)
            [sign expn] (if (>= scale 0) [true scale] [false (- scale)])
            FloatT (e/const' (name/from-string "Float") [])
            lit (e/app* (e/const' (name/from-string "OfScientific.ofScientific") [lvl/zero])
                        FloatT (e/const' (name/from-string "instOfScientificFloat") [])
                        (e/lit-nat mant)
                        (e/const' (name/from-string (if sign "Bool.true" "Bool.false")) [])
                        (e/lit-nat expn))]
        (if neg?
          (elab-error! "negative Float literals not yet supported (wrap as (sub Float 0.0 x))"
                       {:form sexpr})
          lit))
      (string? sexpr)  (e/lit-str sexpr)
      (boolean? sexpr) (e/const' (name/from-string (if sexpr "Bool.true" "Bool.false")) [])
      (nil? sexpr)     (elab-term est (symbol "List.nil"))  ;; bare nil = empty List

      (and (= 'sorry sexpr) (not (bound-name? est sexpr)))
      (elab-sorry est)

      (hole-symbol? sexpr)
      (fresh-hole! est (when-not (#{"_" "?_"} (str sexpr)) (name/from-string (subs (str sexpr) 1))))

      (symbol? sexpr)
    ;; A bare symbol in term position: insert its implicit/instance arguments
    ;; (as Lean does for any term, not only application heads) so e.g. List.nil
    ;; becomes List.nil.{?u} ?α rather than the under-applied bare constant.
      (if (and (contains? #{'+ '- '*} sexpr) (not (bound-name? est sexpr)))
        ;; Extra.toTree processes only syntactic binary notation as binop%; an
        ;; operator in value position is its class method with implicit arguments.
        (let [T (e/const' (name/from-string "Nat") [])
              [cls method] (hop-table (str sexpr))]
          (elab-hop est cls method T T T))
        (let [{:keys [expr explicit?]} (resolve-symbol est sexpr)]
          (if explicit?
            expr
            (first (insert-implicits est expr (infer-with-mvars est expr) true)))))

      (seq? sexpr)
      (let [head (first sexpr)
            bypass? *bypass-registries-once*
            _ (when bypass? (set! *bypass-registries-once* false))]
      ;; user-registered surface forms. Term elaborators first (lean4 elab_rules-shaped:
      ;; syntax → kernel Expr with elaborator access, for type-directed forms), then
      ;; macro elaborators (lean4 macro_rules-shaped: syntax → syntax, which re-elaborates) —
      ;; both compose with every surface feature. LEXICAL SCOPING: a LOCAL BINDER shadows the global
      ;; vocabulary — `(get (:scope est) head)` is checked first, so e.g. a binder named `dec`
      ;; (a DecidableEq instance) applied as `(dec a b)` resolves to the binder, NOT the registered
      ;; `dec` (clojure decrement) from the wandler collections vocabulary. (Before this, loading any
      ;; namespace that registered `dec`/`map`/`min`/… globally silently shadowed same-named binders.)
        (if-let [telab (and (symbol? head) (not bypass?)
                            (not (contains? (:scope est) head))
                            (registry-lookup @ingest/term-elaborator-registry head))]
          (telab est (vec (rest sexpr)))
          (if-let [expander (and (symbol? head) (not bypass?)
                                 (not (contains? (:scope est) head))
                                 (registry-lookup @ingest/elaborator-registry head))]
            (elab-term est (expander (rest sexpr)))
            (case (when (symbol? head) (str head))
              "forall" (let [[_ binder-vec & body-forms] sexpr]
                         (when (not= 1 (count body-forms))
                           (elab-error! "forall expects one body" {:forms body-forms}))
                         (elab-forall est binder-vec (first body-forms)))

              "lam"    (let [[_ binder-vec & body-forms] sexpr]
                         (when (not= 1 (count body-forms))
                           (elab-error! "lam expects one body" {:forms body-forms}))
                         (elab-lam est binder-vec (first body-forms)))

            ;; Non-dependent function type. `arrow` plus the idiomatic `=>` (THE function-type arrow
            ;; per clj-ingest; `->` is ALWAYS Clojure threading, never the arrow) and `→`, with N-ary
            ;; currying: (=> A B C) = A → B → C (right-associated). Each part elaborates in the same
            ;; scope (fvar-based — no de-Bruijn depth shift); `e/arrow` wraps `_ : A`. This brings the
            ;; a/theorem fvar elaborator in line with a/defn, which already accepts `=>` binders.
              ("arrow" "=>" "→")
              (let [parts (rest sexpr)]
                (when (< (count parts) 2)
                  (elab-error! "arrow / => expects at least two types" {:form sexpr}))
                (let [exprs (mapv #(elab-type est %) parts)]
                  (reduce (fn [b a] (e/arrow a b)) (last exprs) (reverse (butlast exprs)))))

              "Sort"   (let [[_ level-form] sexpr
                             level (cond
                                     (integer? level-form) (lvl/from-nat level-form)
                                     (= 'zero level-form) lvl/zero
                                     :else (elab-error! (str "Unsupported Sort level: " level-form)
                                                        {:level level-form}))]
                         (e/sort' level))

              "let"    (let [[_ binder-vec & body-forms] sexpr
                             toks (remove #(contains? #{":" ":-" "=" ","} (str %)) binder-vec)]
                   ;; ansatz typed surface let is a single [name type value] (3 tokens);
                   ;; Clojure's let (name/value pairs) is a macro → expand to let*.
                         (if (and (= 3 (count toks)) (= 1 (count body-forms)))
                           (elab-let est binder-vec (first body-forms))
                           (elab-expansion est sexpr (macroexpand-1 sexpr))))

              "app"    (let [[_ f a] sexpr]
                         (e/app (elab-term est f) (elab-term est a)))

              ("match" "match-as")
              (let [[_ scrut & forms] sexpr
                    ;; Only a match in return position inherits the enclosing result type.
                    est* (cond-> (assoc (dissoc est :declared-ret-type)
                                        :infer-fn infer-with-mvars
                                        :whnf-fn whnf-with-mvars
                                        :unify-fn unify!
                                        :zonk-fn zonk)
                           (and (:definition-ret est) (= sexpr (:definition-body est)))
                           (assoc :declared-ret-type (:definition-ret est)))]
                (if (= head 'match)
                  (match/compile-match est* elab-term scrut (match/flat-arms forms))
                  (let [[input result & branches] forms]
                    (when-not (seq branches)
                      (elab-error! "match-as expects input and result types and at least one branch"
                                   {:form sexpr}))
                    (let [input-type (elab-type est input)
                          result-type (elab-type est result)
                          discr (elab-term (assoc est :definition-body scrut :definition-ret input-type) scrut)
                          alts (mapv (fn [branch]
                                       (let [[ctor fields body] (match/explicit-arm branch)]
                                         [(if (seq fields) (cons ctor fields) ctor) body]))
                                     branches)]
                      (when-not (unify! est (infer-with-mvars est discr) input-type)
                        (elab-error! "match-as input type mismatch" {:scrutinee scrut :type input}))
                      (match/compile-match (assoc est* :declared-ret-type result-type)
                                           elab-term discr alts)))))

        ;; (=> A B) is handled by the unified arrow clause above (with currying + the → glyph).

        ;; Bool if-then-else → Bool.rec. The motive is the then-branch's type,
        ;; inferred directly (fvar context is present — no open/close needed).
        ;; if over a recognizable comparison lifts to its Prop + Decidable instance and emits
        ;; dite — the shape lean4's @[macro_inline] ite/dite reduce to (Decidable.casesOn),
        ;; whose branch binders CARRY the guard. Downstream this is what gives well-founded
        ;; decrease proofs their hypotheses with no special-casing. A non-comparison Bool
        ;; condition (variable, Bool-valued call) stays on Bool.rec.
              "if" (if (and (clj-surface? est) (= 3 (count sexpr)))
                     ;; (if c t) / when: the else branch is nil — the empty List at a List type,
                     ;; refused elsewhere. The then-branch is elaborated once and spliced back.
                     (let [[_ c t] sexpr
                           t0 (elab-term est t)
                           declared (when (and (:definition-ret est) (= sexpr (:definition-body est)))
                                      (:definition-ret est))
                           T (or declared (infer-with-mvars est t0))]
                       (elab-term est (list 'if c t0 (nil-at-type est sexpr T))))
                     (let [[_ c t e] sexpr
                           cmp (when (and (seq? c) (symbol? (first c)) (= 3 (count c)))
                                 (case (str (first c))
                                   "==" ["Eq" "Nat.decEq" false]
                                   "<"  ["lt" "Nat.decLt" false]
                                   ">"  ["lt" "Nat.decLt" true]
                                   ("<=" "≤") ["le" "Nat.decLe" false]
                                   (">=" "≥") ["le" "Nat.decLe" true]
                                   nil))
                           [a b] (when cmp (if (nth cmp 2) [(nth c 2) (nth c 1)] [(nth c 1) (nth c 2)]))
                           mixed (when cmp (mixed-int-carrier est a b))
                           a0 (when cmp (if mixed (elab-arith-operand est mixed "Int" a) (elab-term est a)))
                           b0 (when cmp (if mixed (elab-arith-operand est mixed "Int" b) (elab-term est b)))
                         ;; the carrier as for a Bool comparison: only Nat and Int lift to
                         ;; dite; any other carrier takes the Bool path below
                           carrier (when cmp (comparison-carrier est a0 b0))
                         ;; a literal operand takes Int as Lean's OfNat does
                           int-lit (fn [x] (num-lit-at-type est (e/const' (name/from-string "Int") []) "Int" x))]
                       (if (and cmp (contains? #{"Nat" "Int"} carrier))
                         (let [[prop-head dec-name _] cmp
                               int? (= carrier "Int")
                               a* (if int? (int-lit a0) a0)
                               b* (if int? (int-lit b0) b0)
                               dec-name (if int? (case prop-head "Eq" "Int.decEq" "lt" "Int.decLt" "le" "Int.decLe") dec-name)
                           ;; Build the Prop with the CONCRETE canonical instance
                           ;; (instLTNat/instLENat, Int.instLTInt/instLEInt), not via
                           ;; (lt Nat a b) — that path leaves an instance MVAR which the
                           ;; paired decLt/decLe (whose type mentions the canonical
                           ;; instance) cannot match under a strict mid-elaboration infer
                           ;; (e.g. as an argument of List.map, before the synthesis pass runs).
                               prop (if int?
                                      (case prop-head
                                        "Eq" (e/app* (e/const' (name/from-string "Eq") [(lvl/succ lvl/zero)])
                                                     (e/const' (name/from-string "Int") []) a* b*)
                                        "lt" (e/app* (e/const' (name/from-string "LT.lt") [lvl/zero])
                                                     (e/const' (name/from-string "Int") [])
                                                     (e/const' (name/from-string "Int.instLTInt") []) a* b*)
                                        "le" (e/app* (e/const' (name/from-string "LE.le") [lvl/zero])
                                                     (e/const' (name/from-string "Int") [])
                                                     (e/const' (name/from-string "Int.instLEInt") []) a* b*))
                                      (case prop-head
                                        "Eq" (elab-term est (list 'Eq 'Nat a b))
                                        "lt" (e/app* (e/const' (name/from-string "LT.lt") [lvl/zero])
                                                     (e/const' (name/from-string "Nat") [])
                                                     (e/const' (name/from-string "instLTNat") []) a* b*)
                                        "le" (e/app* (e/const' (name/from-string "LE.le") [lvl/zero])
                                                     (e/const' (name/from-string "Nat") [])
                                                     (e/const' (name/from-string "instLENat") []) a* b*)))
                               inst (e/app* (e/const' (name/from-string dec-name) []) a* b*)
                               [then-expr else-expr ret-type] (elab-if-branches est sexpr t e)
                               ret-sort (infer-with-mvars est ret-type)
                               u (if (e/sort? ret-sort) (e/sort-level ret-sort) (lvl/succ lvl/zero))
                               not-prop (e/app (e/const' (name/from-string "Not") []) prop)]
                           (e/app* (e/const' (name/from-string "dite") [u])
                                   ret-type prop inst
                                   (e/lam "h" prop (e/lift then-expr 1 0) :default)
                                   (e/lam "h" not-prop (e/lift else-expr 1 0) :default)))
                         (let [cond-expr (elab-test est c)
                               [then-expr else-expr ret-type] (elab-if-branches est sexpr t e)]
                           (e/app* (e/const' (name/from-string "Bool.rec") [(lvl/succ lvl/zero)])
                                   (e/lam "_" (e/const' (name/from-string "Bool") []) ret-type :default)
                                   else-expr then-expr cond-expr)))))

        ;; Prop-valued comparisons over an explicit type: (le T a b) / (lt T a b)
        ;; → LE.le.{?u} T ?inst a b — the instance + level resolve via synthesis.
              ("le" "lt") (let [[_ T a b] sexpr
                                cn  (if (= (str head) "le") "LE.le" "LT.lt")
                                icn (if (= (str head) "le") "LE" "LT")
                                T'  (elab-term est T)
                          ;; EAGER level: a mid-elaboration infer (e.g. as the argument of Not)
                          ;; cannot apply a const carrying an unsolved level-mvar. T's sort is
                          ;; concrete in practice (Nat/Int/custom : Sort 1 → u = 0); fall back
                          ;; to a level mvar only when it isn't.
                                u   (type-sort-level est T')
                          ;; A bare numeral compared AT T is a T-numeral: `(<= Real 0 x)` wants
                          ;; `OfNat.ofNat Real 0`, not a Nat literal (Lean's OfNat elaboration).
                                tn  (type-head-name est T')
                                a'  (num-lit-at-type est T' tn (elab-term est a))
                                b'  (num-lit-at-type est T' tn (elab-term est b))
                                inst (inst-mvar! est (e/app (e/const' (name/from-string icn) [u]) T'))]
                            (e/app* (e/const' (name/from-string cn) [u]) T' inst a' b'))

        ;; (= T a b) → Eq T a b (the theorem-statement equality form)
              "="
            ;; `=` is an alias for `==`: 2-arg `(= a b)` is the ordinary Clojure equality (a Bool
            ;; decision, type-directed on the operands — the most common filter); 4-arg `(= T a b)`
            ;; is the Prop `Eq` (for a/theorem goals). Both route through the `==` handler below.
            ;; In a Clojure body `=` keeps its own spelling where it differs from `==` (a Float
            ;; against an integer literal), and the non-binary forms chain.
              (cond
                (not (clj-surface? est)) (elab-term est (cons '== (rest sexpr)))
                (= 3 (count sexpr)) (elab-bool-comparison est "=" sexpr)
                :else (or (elab-clj-comparison est head sexpr)
                          (elab-term est (cons '== (rest sexpr)))))

        ;; Surface comparison glyphs: 3-arg → Prop (le/lt), 2-arg → Bool —
        ;; except where a proposition is being elaborated (:prop-ctx), where 2-arg is
        ;; the Prop with its carrier read off the operands (Lean's binrel%).
              ("<" "==" "<=" ">" ">=" "≤" "≥")
              (let [hs (str head)
                    chained (when (and (clj-surface? est) (not= 3 (count sexpr)))
                              (elab-clj-comparison est head sexpr))]
                (cond
                  chained chained

                  (and (= 3 (count sexpr)) (:prop-ctx est))
                  (elab-prop-comparison est hs sexpr)

                  (= 4 (count sexpr))
                  (let [[_ T a b] sexpr]
                    (if (= hs "==")
                      (elab-term est (list 'Eq T a b))     ; (== T a b) → Eq T a b (Prop)
                      (let [[a* b*] (case hs (">" ">=" "≥") [b a] [a b])
                            rel (case hs ("<" ">") "lt" "le")]
                        (elab-term est (list (symbol rel) T a* b*)))))
                  :else
                  (elab-bool-comparison est hs sexpr)))

        ;; Dependent if over a Prop condition → dite. The Decidable instance is an
        ;; inst-implicit mvar solved by synthesis (no comparison fallback needed); the
        ;; branch binders (proof of cond / ¬cond) are fvars abstracted back to lambdas.
              "dif" (let [[_ cond-form then-clause else-clause] sexpr
                          [tv tbody] then-clause
                          [ev ebody] else-clause
                          cond-expr (elab-term est cond-form)
                          dec-ty (e/app (e/const' (name/from-string "Decidable") []) cond-expr)
                          inst (fresh-mvar! est dec-ty {:kind :synthetic :inst-implicit? true})
                          _ (mark-inst-implicit! est inst)
                          mk-branch (fn [bv bty body]
                                      (let [fid (fresh-id! est)
                                            est' (-> est
                                                     (assoc-in [:scope bv] {:fvar-id fid :type bty})
                                                     (update :tc update :lctx red/lctx-add-local fid (str bv) bty))
                                            be (elab-term est' body)]
                                        [(e/lam (str bv) bty (e/abstract1 be fid) :default)
                                         (infer-with-mvars est' be)]))
                          [then-fn ret-type] (mk-branch tv cond-expr tbody)
                          not-cond (e/app (e/const' (name/from-string "Not") []) cond-expr)
                          [else-fn _] (mk-branch ev not-cond ebody)
                          ret-sort (infer-with-mvars est ret-type)
                          u (if (e/sort? ret-sort) (e/sort-level ret-sort) (lvl/succ lvl/zero))]
                      (e/app* (e/const' (name/from-string "dite") [u])
                              ret-type cond-expr inst then-fn else-fn))

        ;; Type-directed arithmetic — Lean's `binop%` (../lean4/src/Lean/Elab/Extra.lean):
        ;; analyse the operand tree for its max type, then emit the class operator.
        ;; Power and quotient/remainder have surface-specific concrete mappings.
        ;; n-ary folds left, as Lean's infixl ops do.
              ("+" "-" "*" "quot" "rem" "mod")
              (let [op (str head)
                    args (rest sexpr)]
                (cond
                  (> (count args) 2)
                  (let [folded (reduce (fn [a b] (list head a b)) args)]
                    ;; the folded tree stays in the definition-body position
                    (elab-term (cond-> est (= sexpr (:definition-body est)) (assoc :definition-body folded))
                               folded))

                  ;; unary minus `(- a)` is Lean's `-a`, Neg.neg at the operand's type (over
                  ;; Nat, which has no Neg, the surface partial subtraction is kept)
                  (and (= op "-") (= 1 (count args))
                       (let [[_ tn] (arith-type est (first args))] (and tn (not= tn "Nat"))))
                  (let [[T _] (arith-type est (first args))]
                    (elab-arith-at-type* est "neg" T args))

                  ;; Clojure's (+) is 0, (*) is 1, (+ x) and (* x) are x; (- x) at Nat has no value
                  (and (clj-surface? est) (empty? args) (#{"+" "*"} op))
                  (e/lit-nat (if (= op "+") 0 1))

                  (and (clj-surface? est) (= 1 (count args)) (#{"+" "*"} op))
                  (elab-term est (first args))

                  (and (clj-surface? est) (= 1 (count args)) (= op "-"))
                  (elab-refuse! :nat-negation sexpr "negation at Nat"
                                "declare the operand Int, or write (- 0 x) under a guard")

                  (< (count args) 2)
                  (if-let [const (get-in ingest/arith-lift [op "Nat"])]
                    (elab-app est (symbol const) args)
                    (let [T (e/const' (name/from-string "Nat") [])
                          [cls method] (hop-table op)]
                      ;; Preserve the surface's Nat partial applications, including `(- a)`,
                      ;; with the same class/instance spelling as a fully applied operator.
                      (apply elab-hop est cls method T T T
                             (map #(elab-arith-operand est T "Nat" %) args))))

                  :else
                  (let [expected (when (= sexpr (:definition-body est)) (:definition-ret est))
                        [T tn] (or (arith-type est sexpr expected)
                                   [(e/const' (name/from-string "Nat") []) "Nat"])]
                    (cond
                      (get-in ingest/arith-lift [op tn])
                      (concrete-arith est (get-in ingest/arith-lift [op tn]) T tn args false)

                      (and (= tn "Float") (#{"quot" "rem" "mod"} op))
                      (float-divmod op (elab-arith-operand est T tn (first args))
                                    (elab-arith-operand est T tn (second args)))

                      :else
                      (let [[cls method] (hop-table op)
                            r (elab-hop est cls method T T T
                                        (elab-arith-operand est T tn (first args))
                                        (elab-arith-operand est T tn (second args)))]
                        (if (= op "-") (nat-sub-obligation est tn sexpr r) r))))))

        ;; Explicit-type arithmetic — `(mul T a b)`, `(add/sub/div T a b)`, `(pow T a n)`,
        ;; `(neg T a)`: the spelling a theorem statement needs when the type cannot be read
        ;; off the operands, e.g. `(<= Real (mul Real (pow Real κ n) ε₀) ε₀)`. Same two paths
        ;; as above, with T given rather than inferred; `pow`'s exponent keeps its own type
        ;; (`HPow Real Nat Real` — the Monoid npow), which is why it is heterogeneous.
              ("add" "sub" "mul" "div" "pow" "neg")
              (let [hs (str head)
                    arity-ok? (if (= hs "neg") (= 3 (count sexpr)) (= 4 (count sexpr)))]
                (cond
                ;; `(pow a n)`: the base decides the carrier (Lean's rightact% HPow.hPow)
                  (and (= hs "pow") (= 3 (count sexpr)) (not (bound-name? est head)))
                  (elab-pow-inferred est (nth sexpr 1) (nth sexpr 2))

                  (or (not arity-ok?) (bound-name? est head))
                ;; not the `(op T a b)` shape, or the name resolves to something real —
                ;; an ordinary application (these are plain identifiers, not notation)
                  (elab-app est (first sexpr) (rest sexpr))

                  :else
                  (elab-arith-at-type est hs (nth sexpr 1) (drop 2 sexpr))))

        ;; do: one form is its value. Several forms are refused everywhere: the earlier forms
        ;; would only run for effects (assert, println), and dropping them silently changed the
        ;; meaning of the source.
              "do" (case (count sexpr)
                     1 (elab-refuse! :empty-do sexpr "(do) has no value")
                     2 (elab-term est (second sexpr))
                     (elab-refuse! :multi-form-body sexpr
                                   "the forms before the last would only run for effects"
                                   "keep only the value form; Ansatz bodies are pure"))

        ;; (sizeOf x) → SizeOf.sizeOf T inst x — the WF measure for data-typed params.
        ;; The argument's type is INFERRED (fvar scope carries it); the instance is
        ;; synthesized structurally (Nat, List of sized, derived custom instances).
              ;; Lean: `sizeOf x` is `@SizeOf.sizeOf α inst x` with the instance synthesized in
              ;; the local context (a local dictionary first), at the type's universe.
              "sizeOf"
              (let [x* (elab-term est (nth sexpr 1))
                    ty (zonk est (infer-with-mvars est x*))
                    ;; `SizeOf.{u} (α : Sort u)`: the full sort level of the argument's type
                    u (let [s (try (zonk est (infer-with-mvars est ty)) (catch Exception _ nil))]
                        (if (and s (e/sort? s)) (e/sort-level s) (lvl/succ (type-sort-level est ty))))
                    goal (e/app (e/const' (name/from-string "SizeOf") [u]) ty)
                    env (elab-env est)
                    synthesized (when (env/get-extension env :instances nil)
                                  (try ((requiring-resolve 'ansatz.tactic.instance/synthesize*)
                                        (:tc est) env ((requiring-resolve 'ansatz.tactic.instance/index-for) env) goal 0)
                                       (catch clojure.lang.ExceptionInfo _ nil)))
                    ;; the zero default yields to a named instance an older environment left
                    ;; unregistered (sizeof-inst finds `T._sizeOf_inst` by name)
                    inst (if (and synthesized
                                  (not= "instSizeOfDefault" (str (e/const-name (e/get-app-fn synthesized)))))
                           synthesized
                           (or (sizeof-inst env ty) synthesized))]
                (when-not inst
                  (elab-error! (str "sizeOf: no SizeOf instance for type " (e/->string ty)) {:form sexpr}))
                (e/app* (e/const' (name/from-string "SizeOf.sizeOf") [u]) ty inst x*))

        ;; Clojure loop/recur — the common counting-loop shape compiles to Nat.rec (see elab-loop).
              "loop" (if (> (count sexpr) 3)
                       (elab-refuse! :multi-form-body sexpr
                                     "a loop body with several forms" "keep only the value form")
                       (elab-loop est (second sexpr) (last sexpr)))

        ;; Clojure fn* (single arity) → lambda. parse-params reads the binders' metadata
        ;; types (^Nat / ^{:- T}); flatten to a [name type …] vec and reuse elab-lam.
            ;; "fn" handled natively (NOT clojure-macroexpanded): typed binders
            ;; ([x :- T] / [x T] / metadata) violate clojure.core/fn's spec
              ("fn" "fn*") (let [cls (rest sexpr)
                                 cls (if (symbol? (first cls)) (rest cls) cls)  ; skip optional self-name
                                 arities (if (vector? (first cls))
                                           [cls]   ; unwrapped surface (fn [params] body)
                                           (filter #(and (sequential? %) (vector? (first %))) cls))]
                             (when (not= 1 (count arities))
                               (elab-error! "fn: only single-arity lambdas elaborate to kernel terms" {:form sexpr}))
                             (let [[params & body] (first arities)
                                   body-form (if (> (count body) 1) (cons 'do body) (first body))
                                   pairs (ingest/parse-params params)
                                   binder-vec (vec (mapcat (fn [p] [(first p) (second p)]) pairs))]
                               (elab-lam est binder-vec body-form)))

        ;; cond is NOT macroexpanded (Clojure's :else isn't Bool); desugar natively to
        ;; nested if, with :else/:default/true as the catch-all.
              ;; Any keyword test is a catch-all (keywords are truthy), as `true` is.
              "cond" (letfn [(build [cs]
                               (if (empty? cs)
                                 (if (clj-surface? est)
                                   (elab-refuse! :nil-at-type sexpr
                                                 "no clause matched: Clojure's cond returns nil"
                                                 "end with an :else clause")
                                   (elab-error! "cond: no clause matched and no :else" {:form sexpr}))
                                 (let [[t e & more] cs]
                                   (if (or (keyword? t) (true? t))
                                     (elab-term est e)
                                     (let [te (elab-test est t)
                                           ee (elab-term est e)]
                                       (e/app* (e/const' (name/from-string "Bool.rec") [(lvl/succ lvl/zero)])
                                               (e/lam "_" (e/const' (name/from-string "Bool") [])
                                                      (infer-with-mvars est ee) :default)
                                               (build more) ee te))))))]
                       (build (rest sexpr)))

        ;; `and` / `or` are NOT macroexpanded (see ingest/no-expand-macros): Clojure expands
        ;; them to `(let [x c] (if x x d))`, which elaborates to a `Bool.rec` tree with the
        ;; discriminant DUPLICATED into the branch. That tree is not headed by `Bool.or` /
        ;; `Bool.and`, so Lean's entire Boolean simp set — `Bool.or_eq_true`,
        ;; `Bool.and_eq_true`, `Bool.or_eq_false_iff`, … , every one of which is stated about
        ;; the FUNCTION applications — has nothing to match, and simp is left structurally
        ;; unfolding the tree instead. Nesting multiplies it. Lean's `||`/`&&` are functions;
        ;; emit the same functions here so the standard lemmas apply, and the compiled output
        ;; is unchanged (ansatz.codegen lowers Bool.or/Bool.and straight back to Clojure's
        ;; `or`/`and`, short-circuiting included).
        ;;   (and) → true · (or) → false · (and x) → x · n-ary folds left, as Lean's infixl
        ;;   `&&`/`||` do (Bool.and/Bool.or are associative, so this only fixes the shape).
        ;; In a Clojure body, an and/or that is itself a test (elab-test marks it :test-position)
        ;; tests its operands too, so `(seq xs)` is accepted there; where its value is used, an
        ;; operand's value can be the result, so operands must be Bools. `(or o d)` with an
        ;; Option `o` is `Option.getD o d` where the Option's values never run as nil or false.
              ("and" "or") (let [or? (= "or" (str head))
                                 args (rest sexpr)
                                 op (name/from-string (if or? "Bool.or" "Bool.and"))
                                 test? (:test-position est)
                                 est (dissoc est :test-position)
                                 operand (fn [f] (if test?
                                                   (elab-test est f)
                                                   (let [x (elab-term est f)]
                                                     (ensure-bool-test! est f x)
                                                     x)))]
                             (cond
                             ;; No Bool.or/Bool.and in this env (a minimal test env): fall back
                             ;; to Clojure's expansion rather than failing to elaborate at all.
                               (nil? (env/lookup (elab-env est) op))
                               (elab-term est (macroexpand-1 sexpr))

                               (empty? args)
                               (e/const' (name/from-string (if or? "Bool.false" "Bool.true")) [])

                               (= 1 (count args))
                               (operand (first args))

                               :else
                               (let [x0 (when (and or? (not test?) (clj-surface? est))
                                          (elab-term est (first args)))
                                     opt (when x0 (option-type-arg est (infer-with-mvars est x0)))]
                                 (if opt
                                   (elab-option-or est sexpr x0 opt (rest args))
                                   (reduce (fn [acc f] (e/app* (e/const' op []) acc (operand f)))
                                           (if x0
                                             (do (ensure-bool-test! est (first args) x0) x0)
                                             (operand (first args)))
                                           (rest args))))))

        ;; `bif` — Lean's boolean-`if` notation, the escape to the `cond` CONSTANT
        ;; (cond.{u} {α : Type u} (c : Bool) (a b : α) : α). The surface `cond` is overloaded as
        ;; Clojure-style clause-cond (above), so a lemma statement that needs the literal `cond`
        ;; head — e.g. to state `lookup_insert : … = cond (k==k') (some v) (lookup k l)` so that
        ;; `cond_true`/`cond_false` fire by name — spells it `(bif c a b)`. α + the level are
        ;; inferred from `a` (mirrors Lean's `bif` elaborating the implicit motive).
              "bif" (let [[_ c-form a-form b-form] sexpr
                          c (elab-term est c-form)
                          a (elab-term est a-form)
                          b (elab-term est b-form)
                        ;; cond.{u} : {α : Sort u} → Bool → α → α → α. α (implicit, but passed
                        ;; positionally here) = type of `a`; the level param u = the level of α's
                        ;; OWN type (type-of(Option Nat) = Sort 1 ⟹ u = 1), i.e. sort-level of α's type.
                          α (infer-with-mvars est a)
                          αsort (whnf-with-mvars est (infer-with-mvars est α))
                          u (if (e/sort? αsort) (e/sort-level αsort) lvl/zero)]
                      (e/app* (e/const' (name/from-string "cond") [u]) α c a b))

        ;; Clojure let* : [name val name val …] with inferred types → nested let.
              "let*" (let [[_ bindings & body] sexpr]
                       (letfn [(build [ps est]
                                 (if (empty? ps)
                                   (let [bform (if (= 1 (count body)) (first body) (cons 'do body))]
                                     ;; Lean elabLetDeclAux elaborates the body against the
                                     ;; expected type of the whole let
                                     (elab-term (cond-> est (= sexpr (:definition-body est))
                                                        (assoc :definition-body bform))
                                                bform))
                                   (let [[nm vform] (first ps)
                                         ;; instantiated before it enters the local context,
                                         ;; which every later unification zonks
                                         vexpr (zonk est (elab-term est vform))
                                         vtype (zonk est (infer-with-mvars est vexpr))
                                         fid (fresh-id! est)
                                         est' (-> est
                                                  (assoc-in [:scope nm] {:fvar-id fid :type vtype})
                                                  (update :tc update :lctx
                                                          red/lctx-add-let fid (str nm) vtype vexpr))
                                         body-expr (build (rest ps) est')
                                       ;; elabLetDeclAux / mkLetFVars: instantiate solved
                                       ;; mvars before abstraction, delay unresolved ones.
                                         body-expr (meta/abstract-fvars (zonk est' body-expr) [fid])]
                                     (e/let' (str nm) vtype vexpr (e/abstract1 body-expr fid)))))]
                         (build (partition 2 bindings) est)))

        ;; Default: keyword projection / get / cons sugar, then macroexpand any
        ;; clojure macro (cond/->/and/or/…), otherwise application.
              (cond
          ;; (:malli/schema <form>) — a schema marker from the gradual-typing surface
          ;; (ansatz.malli signature-for): translate to the kernel type. requiring-resolve
          ;; is the optionality seam; the marker only ever appears when malli produced it.
                (= :malli/schema head)
                ((requiring-resolve 'ansatz.malli/schema->type-expr) (second sexpr))
          ;; (:field struct) → structure projection
                (keyword? head)
                (let [;; the full key, namespace kept: malli records name fields :ns/k
                      field-name (subs (str head) 1)
                      default? (= 3 (count sexpr))
                      struct-expr (elab-term est (second sexpr))
                      struct-type (whnf-with-mvars est (infer-with-mvars est struct-expr))
                      [th _] (e/get-app-fn-args struct-type)
                      tn (when (e/const? th) (name/->string (e/const-name th)))
                      reg (deref ingest/structure-registry)
                      sinfo (get reg tn)
                      fidx (when sinfo (first (keep-indexed (fn [i f] (when (= f field-name) i))
                                                            (:fields sinfo))))]
                  (cond
                    ;; an optional malli key is an Option field: the default is what an
                    ;; absent key reads as
                    (and fidx default? (contains? (:optional sinfo) field-name))
                    (let [proj (e/proj (name/from-string tn) fidx struct-expr)
                          dflt (nth sexpr 2)
                          elt (first (e/get-app-args
                                      (whnf-with-mvars est (infer-with-mvars est proj))))
                          sp (when elt (subtype/parts (whnf-with-mvars est elt)))]
                      ;; at a refined field a literal default carries its proof
                      (elab-term est (list 'Option.getD proj
                                           (if (and sp (refined-literal? dflt))
                                             (or (refined-literal est sp dflt)
                                                 (elab-error! (str "The default " (pr-str dflt)
                                                                   " does not satisfy " (e/->string elt))
                                                              {:form sexpr}))
                                             dflt))))
                    ;; a structure field is always present: a default is unreachable
                    fidx (e/proj (name/from-string tn) fidx struct-expr)
                    (and default? (clj-surface? est))
                    (elab-refuse! :get-default sexpr
                                  (str "the receiver (type " tn ") is not a structure, so the key may be "
                                       "absent and the default matters")
                                  "use get on an EDN Value, or a structure type")
                  ;; non-structure receiver: type-directed keyword access via the
                  ;; extension registry (e.g. dynamic-EDN Value → vget)
                    (get @ingest/keyword-access-registry tn)
                    ((get @ingest/keyword-access-registry tn) est head struct-expr)
                    :else (elab-error! (str "Unknown structure field: :" field-name
                                            (when tn (str " (receiver type " tn
                                                          " is not a registered structure and has"
                                                          " no keyword-access handler)")))
                                       {:field field-name :type tn})))
          ;; (get struct :field) → (:field struct); (get struct :field d) keeps d only where it
          ;; matters (the keyword case refuses a default on a non-structure receiver).
                (= (str head) "get")
                (let [[_ m k & more] sexpr]
                  (if (and (clj-surface? est) (not (keyword? k)))
                    (elab-refuse! :get-non-keyword sexpr "the key is not a keyword literal"
                                  "a structure field is (get r :field); an EDN Value has its own get")
                    (elab-term est (if (and (clj-surface? est) (seq more))
                                     (list k (elab-term est m) (first more))
                                     (list k m)))))
          ;; (cons x xs) → List.cons sugar (element type inferred)
                (= (str head) "cons") (elab-app est (symbol "List.cons") (rest sexpr))
          ;; (case x k1 v1 … default) → a bound scrutinee + nested type-directed ==
          ;; chain. Intercepted BEFORE clojure's macroexpansion: case* is a jump-table
          ;; encoding we never want to elaborate. A default is REQUIRED (totality).
                (= (str head) "case")
                (let [[_ scrut & clauses] sexpr]
                  (when (even? (count clauses))
                    (if (clj-surface? est)
                      (elab-refuse! :case-no-default sexpr "no default branch"
                                    "add a default as the last form")
                      (elab-error! "case in a verified body requires a default branch (odd clause count)"
                                   {:form sexpr})))
                  (let [g (gensym "case")
                        default (last clauses)
                        pairs (partition 2 (butlast clauses))]
                    (elab-term est
                               (list 'let [g scrut]
                                     (reduce (fn [acc [k v]] (list 'if (list '== g k) v acc))
                                             default (reverse pairs))))))
          ;; nil checks that mean the same in Clojure and Lean (see elab-nil-check-binding).
          ;; Outside a Clojure body the binders keep their macroexpansion.
                (contains? nil-check-binders (unqualified-head est sexpr))
                (if (clj-surface? est)
                  (elab-nil-check-binding est sexpr)
                  (elab-expansion est sexpr (macroexpand-1 sexpr)))
                (and (clj-surface? est) (contains? '#{some? nil?} (unqualified-head est sexpr)))
                (elab-option-predicate est sexpr)
                (and (clj-surface? est) (= 'empty? (unqualified-head est sexpr)))
                (elab-list-emptiness est sexpr false)
                (and (clj-surface? est) (= 'not (unqualified-head est sexpr)))
                (elab-not est sexpr)
          ;; (seq xs) reaches here only where its value is used (elab-test takes it as a test)
                (and (clj-surface? est) (= 'seq (unqualified-head est sexpr)))
                (elab-refuse! :seq-value sexpr
                              "Clojure's seq returns nil or a seq, neither a Bool nor the list"
                              "as an if/when/cond test (seq xs) is accepted; as a value write (not (empty? xs))")
                (and (symbol? head) (ingest/expand-macro? head))
                (elab-expansion est sexpr (macroexpand-1 sexpr))
                :else (elab-app est (first sexpr) (rest sexpr)))))))

    ;; vector literal = List literal: [a b c] → (cons a (cons b (cons c nil))).
    ;; Generalizes the bare-nil = List.nil rule above; the element type is
    ;; inferred through List.cons as usual ([] elaborates as List.nil ?α).
    ;; From 64 elements on, Lean's balanced let tree (Init/Data/List/Notation.lean).
      (vector? sexpr)
      (let [;; a large literal as a definition body at a declared `List T` becomes Lean's
            ;; balanced let tree at that type: each let value is solved (and instantiated)
            ;; before it enters the local context, which every later unification zonks.
            ;; Without a known element type the nested conses stay (an untyped let tree
            ;; would carry unsolved numerals through every unification).
            ;; At a declared `List T` (any size) each element is elaborated in a position of
            ;; type T, as a definition body is, so an element that needs its type from its
            ;; position (a map literal building a malli record) gets it.
            ret (when (= sexpr (:definition-body est))
                  (some->> (:definition-ret est) (zonk est)))
            list-ty (when (and ret (not (.hasMVar ^Expr ret))
                               (let [[h as] (e/get-app-fn-args ret)]
                                 (and (e/const? h) (= "List" (name/->string (e/const-name h)))
                                      (= 1 (count as)))))
                      ret)
            elem-ty (when list-ty (first (e/get-app-args list-ty)))
            elems (if (and elem-ty (some map? sexpr))
                    (mapv (fn [x] (if (map? x)
                                    (elab-term (assoc est :definition-body x :definition-ret elem-ty) x)
                                    x))
                          sexpr)
                    sexpr)]
        (elab-term est (cond
                         (and list-ty (>= (count elems) list-literal/split-threshold))
                         (list-literal/literal elems nil
                                               (fn [x acc] (list 'List.cons elem-ty x acc))
                                               (fn [y v body] (list 'let [y list-ty v] body)))
                         (and list-ty (some map? sexpr))
                         (reduce (fn [acc x] (list 'List.cons elem-ty x acc))
                                 (list 'List.nil elem-ty) (rseq elems))
                         :else
                         (reduce (fn [acc x] (list 'cons x acc)) nil (rseq elems)))))

      :else
      (elab-error! (str "Unsupported form: " (pr-str sexpr)) {:form sexpr}))))

;; ============================================================
;; Instance synthesis for unsolved inst-implicit metavariables
;; ============================================================

(defn- has-unsolved-mvar?
  "True if (zonked) expr still contains an unsolved elaboration mvar."
  [est expr]
  (let [mctx @(:meta-mctx est)]
    (letfn [(unsolved? [id]
              (when (meta/expr-decl mctx id)
                (not (meta/expr-assigned-or-delayed? mctx id))))
            (go [x]
                (when (instance? ansatz.kernel.Expr x)
                  (case (e/tag x)
                    :mvar (unsolved? (e/mvar-id x))
                    :fvar (unsolved? (e/fvar-id x))
                    :app (or (go (e/app-fn x)) (go (e/app-arg x)))
                    :lam (or (go (e/lam-type x)) (go (e/lam-body x)))
                    :forall (or (go (e/forall-type x)) (go (e/forall-body x)))
                    :let (or (go (e/let-type x)) (go (e/let-value x)) (go (e/let-body x)))
                    :proj (go (e/proj-struct x))
                    false)))]
      (boolean (go expr)))))

(defn- solve-instance-mvars!
  "Solve unsolved instance-implicit metavariables via the instance-synthesis
   engine (using the elaboration's fvar context, so goals mentioning local
   binders resolve). Loops to a fixpoint: solving one inst may determine another."
  [est]
  (let [synth* (requiring-resolve 'ansatz.tactic.instance/synthesize*)
        ;; the session's registry (Lean's @[instance] table from the store or the bundled Init
        ;; tier), NOT an index built by name-guessing over the env — that one never saw `OfNat`
        index ((requiring-resolve 'ansatz.tactic.instance/index-for) (elab-env est))]
    (loop []
      (let [mctx @(:meta-mctx est)
            pending (->> (:decls mctx)
                         (filter (fn [[id decl]]
                                   (and (:inst-implicit? decl)
                                        (not (meta/expr-assigned-or-delayed? mctx id)))))
                         (sort-by first)
                         vec)
            solved-any (atom false)]
        (doseq [[id _] pending]
          (let [goal (zonk est (surface-mvar-type est id))]
            ;; Only synthesize once the goal is fully determined (no unsolved mvars),
            ;; else we'd resolve against an under-specified class.
            (when-not (has-unsolved-mvar? est goal)
              (when-let [sol (try (synth* (:tc est) (elab-env est) index goal 0)
                                  (catch Throwable _ nil))]
                (solve-mvar! est id sol)
                ;; Unify the instance's concrete type with the goal so universe
                ;; levels shared with the class head (e.g. LE.le.{?u}) get solved
                ;; (solve-mvar! only propagates levels when both sides are Sorts).
                (try (unify! est (infer-with-mvars est sol) goal)
                     (catch Throwable _ nil))
                (reset! solved-any true)))))
        (when-not (or @solved-any (:postpone-defaults? est))
          ;; Lean.Elab.SyntheticMVars applies default instances only after ordinary
          ;; synthesis stalls, one at a time (then ordinary synthesis runs again), so a
          ;; known carrier is never discarded: `HDiv.hDiv a 2` with `a : Int` takes
          ;; instHDiv (priority 1000) before 2's `OfNat ?β` falls back to Nat (100).
          (sync-meta-decls! est)
          (let [st (assoc (tc/attach-lctx (tc/mk-tc-state (elab-env est))
                                          (surface-lctx->meta est (:lctx (:tc est))))
                          :next-id (:next-id est))]
            (when-let [mctx ((requiring-resolve 'ansatz.tactic.default-instance/synthesize-using-default)
                             @(:meta-mctx est) st (mapv first pending))]
              (reset! (:meta-mctx est) mctx)
              (reset! solved-any true))))
        (when @solved-any (recur))))))

;; ============================================================
;; Public API
;; ============================================================

;; ── Extension-author API (the stable surface behind ansatz.surface.api) ─────────────────
;; Term elaborators (ingest/term-elaborator-registry) receive the live elaboration state
;; `est` and use these — never elaborator internals.

(defn elab-subterm
  "Elaborate a surface form to a kernel Expr inside a term elaborator. The result may
   contain unsolved metavariable fvars; they resolve when the enclosing elaboration zonks."
  [est form]
  (elab-term est form))

(defn elab-base
  "Elaborate `form` with the user registries bypassed for ITS OWN head dispatch only
   (sub-forms dispatch normally) — the delegation primitive for elaborators that WRAP a
   built-in form (e.g. a narrowing `if`)."
  [est form]
  (binding [*bypass-registries-once* true]
    (elab-term est form)))

(defn with-local
  "Run `(f est' fvar-id)` with `sym` bound to a FRESH local of kernel type `ty` in the
   elaboration scope (and the typechecker lctx) — the primitive for NARROWING elaborators
   that rebind a variable at a refined type for one branch (e.g. Option unwrapping).
   Shadows any existing binding of `sym` for the dynamic extent of `f`."
  [est sym ty f]
  (let [fid (fresh-id! est)
        est' (-> est
                 (assoc-in [:scope (symbol sym)] {:fvar-id fid :type ty})
                 (update :tc update :lctx red/lctx-add-local fid (str sym) ty))]
    (f est' fid)))

(defn unify-subterms!
  "Try definitional unification in a live elaboration, assigning its metavariables."
  [est lhs rhs]
  (unify! est lhs rhs))

(defn subterm-type
  "The (whnf'd, zonked) TYPE of an elaborated subterm — for type-directed dispatch
   (e.g. count → vsize / Map.size / List.length depending on the collection type)."
  [est expr]
  (whnf-with-mvars est (infer-with-mvars est expr)))

(defn subterm-whnf
  "whnf a kernel type/term in the elaboration's typechecker context."
  [est expr]
  (whnf-with-mvars est expr))

(defn- attach-elab-lctx
  "Populate scope using Lean LocalContext.findFromUserName?; retain all locals
   for type checking, including inaccessible and shadowed declarations. The scope is the
   surface's: a local is reached by the symbol its user Name prints as."
  [est lctx]
  (let [lctx (red/with-user-names (red/ordered-lctx lctx))]
    (reduce (fn [est n]
              (if-let [decl (red/find-from-user-name? lctx n)]
                (assoc-in est [:scope (symbol (name/->string n))]
                          (cond-> {:fvar-id (:id decl) :type (:type decl)}
                            (:as-term decl) (assoc :as-term (:as-term decl))))
                est))
            (update-in est [:tc :lctx] into lctx)
            (distinct (remove name/anonymous? (map (comp :name val) lctx))))))

(defn- check-expected!
  "Lean's ensureHasType: the elaborated term against its expected type, with the coercion
   Ansatz implements (Nat → Int, `↑n`) when they differ. Returns the term."
  [est expr expected]
  (if-not expected
    expr
    (let [inferred (infer-with-mvars est expr)]
      (cond
        (unify! est inferred expected) expr
        ;; a refined value where its carrier is expected (a bounded input into an
        ;; unbounded field) reads as Subtype.val
        (when-let [sp (subtype/parts (whnf-with-mvars est (zonk est inferred)))]
          (unify! est (first sp) expected))
        (subtype/val (subtype/parts (whnf-with-mvars est (zonk est inferred))) expr)
        (and (= "Nat" (type-head-name est (zonk est inferred)))
             (= "Int" (type-head-name est (zonk est expected))))
        (coerce-nat-to-int est expr)
        :else
        (elab-error! "Type mismatch"
                     {:expected expected :inferred inferred})))))

(defn- finalize-elaboration
  [mode est expr]
  (case mode
    :strict (strict-finalize est expr)
    :collecting (collecting-finalize est expr)))

(defn- inline-local-matchers
  "Expression-only elaboration has no environment result to carry auxiliary
   matcher declarations. Inline just the matchers created by this elaboration,
   leaving imported matchers and their metadata in the caller's environment."
  [base-env result-env expr]
  (let [memo (java.util.IdentityHashMap.)]
    (letfn [(walk [x]
              (or (.get memo x)
                  (let [out
                        (case (e/tag x)
                          :const (let [n (e/const-name x)
                                       ci (when (and (nil? (env/lookup base-env n))
                                                     (matcher-info/is-matcher-core result-env n))
                                            (env/lookup result-env n))]
                                   (if ci
                                     (walk (e/instantiate-level-params
                                            (env/ci-value ci)
                                            (zipmap (env/ci-level-params ci) (e/const-levels x))))
                                     x))
                          :app (e/app (walk (e/app-fn x)) (walk (e/app-arg x)))
                          :lam (e/lam (e/lam-name x) (walk (e/lam-type x))
                                      (walk (e/lam-body x)) (e/lam-info x))
                          :forall (e/forall' (e/forall-name x) (walk (e/forall-type x))
                                             (walk (e/forall-body x)) (e/forall-info x))
                          :let (e/update-let x (walk (e/let-type x))
                                             (walk (e/let-value x)) (walk (e/let-body x)))
                          :proj (e/proj (e/proj-type-name x) (e/proj-idx x)
                                        (walk (e/proj-struct x)))
                          :mdata (e/mdata (e/mdata-data x) (walk (e/mdata-expr x)))
                          x)]
                    (.put memo x out)
                    out)))]
      (walk expr))))

(defn- elaborate*
  ([mode env lctx sexpr expected]
   (elaborate* mode env lctx sexpr expected {}))
  ([mode env lctx sexpr expected opts]
   (let [est (cond-> (assoc (mk-elab-state env opts) :syntax-ranges (delay (diagnostics/syntax-ranges sexpr)))
               lctx (attach-elab-lctx lctx)
               ;; elaborating a type: a signature's binder types, a theorem statement, or
               ;; anything whose expected type is a Sort (change/show targets)
               (or (:type-position opts)
                   (and expected (e/sort? expected)))
               (assoc :prop-ctx true))
         expr (if (:type-position opts) (elab-type est sexpr) (elab-term est sexpr))
         expr (check-expected! est expr expected)]
     (let [result (finalize-elaboration mode (refresh-env est) expr)
           result-env (elab-env est)]
       (cond
         (:return-env? opts) {:env result-env :expr result}
         (identical? env result-env) result
         (= mode :collecting)
         (walk/postwalk #(if (instance? Expr %)
                           (inline-local-matchers env result-env %)
                           %)
                        result)
         :else (inline-local-matchers env result-env result))))))

(defn elaborate
  "Elaborate an s-expression into a fully explicit Ansatz Expr.

   Resolves names, inserts implicit arguments as metavariables,
   infers universe levels, and zonks (substitutes solutions).

   Args:
     env         - kernel Env
     sexpr       - Clojure s-expression (quoted)
     expected    - optional expected type (for bidirectional checking)

   Returns the elaborated Expr.

   Examples:
     (elaborate env '(forall [a Nat] (Eq a a)))
     ;; Inserts implicit type arg for Eq, infers universe level
     ;; => fully explicit Ansatz term with no unsolved metavars

     (elaborate env 'Nat)
     ;; => (const Nat [])"
  ([env sexpr]
   (elaborate env sexpr nil))
  ([env sexpr expected]
   (elaborate* :strict env nil sexpr expected)))

(defn elaborate-collecting
  "Elaborate like `elaborate`, but return unsolved holes instead of failing.

   Returns:
     {:expr Expr-with-real-mvars
      :meta-mctx MetavarContext
      :holes [{:id :expr :type :inst-implicit?}]
      :level-holes [{:id :level :name}]}"
  ([env sexpr]
   (elaborate-collecting env sexpr nil))
  ([env sexpr expected]
   (elaborate-collecting env sexpr expected {}))
  ([env sexpr expected opts]
   (elaborate* :collecting env nil sexpr expected opts)))

(defn elaborate-in-context
  "Elaborate an s-expression with a local context from a proof state.
   Local hypotheses are available as symbols.

   lctx is a map {fvar-id → {:name Name :type Expr :tag :local/:let ...}}; a :name may also
   be spelled as a string or symbol (reduce/with-user-names).
   The hypothesis names become available as symbols in the surface syntax.

   Example:
     ;; Inside a proof with hypothesis 'a : Nat' (fvar-id 42):
     (elaborate-in-context env lctx '(Eq a a))
     ;; => (Eq.{1} Nat (fvar 42) (fvar 42))"
  ([env lctx sexpr]
   (elaborate-in-context env lctx sexpr nil))
  ([env lctx sexpr expected]
   (elaborate* :strict env lctx sexpr expected))
  ([env lctx sexpr expected opts]
   (elaborate* :strict env lctx sexpr expected opts)))

(defn elaborate-binders-in-context
  "Elaborate type binders and a resulting type with their locals live through
   checking and synthesis, then abstract the telescope once. Lean's
   Elab/Binders.lean elabBinders and Elab/Inductive.lean elabCtors staging."
  [environment lctx binder-pairs body-form {:keys [check-result check-binder-type]}]
  (let [est (-> (mk-elab-state environment)
                (attach-elab-lctx lctx)
                (assoc :prop-ctx true
                       :syntax-ranges (delay (diagnostics/syntax-ranges [binder-pairs body-form]))))]
    (letfn [(bind [est pairs locals]
              (if-let [[sym type-form] (first pairs)]
                (let [type (elab-type est type-form)]
                  (with-local est sym type
                    (fn [est id]
                      (bind est (next pairs) (conj locals {:id id :name (str sym) :type type})))))
                (let [body (elab-type est body-form)
                      body (if check-result (check-result est body) body)
                      ;; Unresolved binder holes must fail before parameter
                      ;; canonicalization can replace them, as in elabCtors.
                      body (strict-finalize (refresh-env est) body)
                      types (mapv (fn [{:keys [type]}]
                                    (let [type (zonk est type)]
                                      (if check-binder-type (check-binder-type est type) type)))
                                  locals)
                      ids (mapv :id locals)
                      body (e/abstract-many body ids)]
                  (reduce (fn [body i]
                            (e/forall' (:name (nth locals i))
                                       (e/abstract-many (nth types i) (subvec ids 0 i))
                                       body :default))
                          body (reverse (range (count locals)))))))]
      (let [expr (bind est binder-pairs [])]
        (inline-local-matchers environment (elab-env est) expr)))))

(defn elaborate-in-context-with-env
  "Elaborate with a local auxiliary-declaration environment, returning {:env :expr}.
   Lean's CoreM environment is carried only by the opted-in definition path."
  [environment lctx sexpr expected opts]
  (elaborate* :strict environment lctx sexpr expected
              (assoc opts :env-ref (or (:env-ref opts) (atom environment)) :return-env? true)))

(defn elaborate-in-context-collecting
  "Contextual variant of `elaborate-collecting`."
  ([env lctx sexpr]
   (elaborate-in-context-collecting env lctx sexpr nil))
  ([env lctx sexpr expected]
   (elaborate-in-context-collecting env lctx sexpr expected {}))
  ([env lctx sexpr expected opts]
   (elaborate* :collecting env lctx sexpr expected opts)))

(defn elaborate-check
  "Elaborate and verify: elaborate the s-expression, then verify the result
   type-checks via the kernel type checker."
  ([env sexpr]
   (let [result (elaborate env sexpr)
         st (tc/mk-tc-state env)]
     (tc/infer-type st result)  ;; will throw on type error
     result))
  ([env sexpr expected]
   (let [result (elaborate env sexpr expected)
         st (tc/mk-tc-state env)
         inferred (tc/infer-type st result)]
     (when expected
       (when-not (tc/is-def-eq st inferred expected)
         (elab-error! "Elaborated term doesn't match expected type"
                      {:expected expected :inferred inferred})))
     result)))
