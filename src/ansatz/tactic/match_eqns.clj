(ns ansatz.tactic.match-eqns
  "On-demand matcher equations and splitters, following Lean's MatchEqs.lean. Equations for
   later overlapping alternatives carry precedence hypotheses."
  (:require [ansatz.kernel.expr :as e]
            [ansatz.kernel.name :as name]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.level :as lvl]
            [ansatz.kernel.reduce :as red]
            [ansatz.kernel.tc :as tc]
            [ansatz.meta :as meta]
            [ansatz.meta.fvar-subst :as subst]
            [ansatz.meta.constructions.util :as u]
            [ansatz.meta.match.matcher-info :as mi]
            [ansatz.meta.match.match :as match]
            [ansatz.meta.match.simp-h :as simp-h]
            [ansatz.eqns :as eqns]
            [ansatz.matchers :as mtch]
            [ansatz.state :as state]
            [ansatz.simp-sources :as simp-sources]
            [ansatz.tactic.proof :as proof]
            [ansatz.tactic.basic :as basic]
            [ansatz.tactic.extract :as extract]))

(def ^:private fresh-counter (atom 70000000))
(defn- fresh-id [] (swap! fresh-counter inc))

(defn- open-foralls
  "Instantiate the first `n` Pi-binders of `ty` with fresh fvars. Returns [fvars body] where
   `fvars` is the vector of opened fvars (with their binder types) and `body` is the remaining type."
  [ty n]
  (loop [ty ty, i 0, fvars []]
    (if (or (>= i n) (not (e/forall? ty)))
      [fvars ty]
      (let [bt (e/forall-type ty)
            fid (fresh-id)
            fv (e/fvar fid)]
        (recur (e/instantiate1 (e/forall-body ty) fv) (inc i)
               (conj fvars [fid fv bt (e/forall-name ty) (e/forall-info ty)]))))))

(defn- count-foralls [ty]
  (loop [ty ty, n 0] (if (e/forall? ty) (recur (e/forall-body ty) (inc n)) n)))

;; A binder keeps the name and kind it was opened with (Lean's equation theorems quantify over
;; the matcher's own binders: `{α}`, `motive`, the pattern variables, `h_1` …).
(defn- close-foralls [body binders]
  (reduce (fn [b [fid _ bt n info]]
            (e/forall' (or n "x") bt (e/abstract1 b fid) (or info :default)))
          body (reverse binders)))

(defn- close-lambdas [body binders]
  (reduce (fn [b [fid _ bt n info]]
            (e/lam (or n "x") bt (e/abstract1 b fid) (or info :default)))
          body (reverse binders)))

(defn- open-lambdas [term n]
  (loop [term term, i 0, binders []]
    (if (= i n)
      [binders term]
      (if-not (e/lam? term)
        (throw (ex-info "matcher alternative has too few binders"
                        {:kind :match-splitter-error :expected n :actual i}))
        (let [fid (fresh-id)
              fv (e/fvar fid)]
          (recur (e/instantiate1 (e/lam-body term) fv) (inc i)
                 (conj binders [fid fv (e/lam-type term) (e/lam-name term) (e/lam-info term)])))))))

(defn- named-discr-refl [type]
  ;; AltTelescopes.forallAltTelescope supplies reflexivity for each `h : discr`
  ;; binder after specializing the matcher discriminant to this equation's pattern.
  (let [[h args] (e/get-app-fn-args type)
        n (when (e/const? h) (name/->string (e/const-name h)))]
    (case n
      "Eq" (e/app* (e/const' (name/from-string "Eq.refl") (e/const-levels h))
                   (nth args 0) (nth args 2))
      "HEq" (e/app* (e/const' (name/from-string "HEq.refl")
                              [(first (e/const-levels h))])
                    (nth args 2) (nth args 3))
      (throw (ex-info "matcher named discriminant is not an equality"
                      {:type type})))))

(def ^:private field-binder-name
  "The user name of a precedence guard's quantified fields (`∀ x…, ¬ (discrs = patterns)`):
   it marks those binders when a conditional equation is proved."
  (name/binder "x"))

(defn- precedence-guard
  "Lean MatchEqs.mkNotAlt, instantiated at the later arm's patterns. A guard says
   that no choice of the earlier arm's fields can make all discriminants equal."
  [environment scope current-patterns prior-alt prior-info]
  (let [[_ _ prior-type] prior-alt
        n (if (:unit-thunk prior-info) 1 (:num-fields prior-info))
        [opened result] (open-foralls prior-type n)
        fields (if (:unit-thunk prior-info) [] opened)
        [_ prior-patterns] (e/get-app-fn-args result)
        lctx (reduce (fn [lctx [id _ type]]
                       (red/lctx-add-local lctx id "x" type))
                     {} scope)
        field-decls (mapv (fn [[id _ type]] {:tag :local :id id :name field-binder-name :type type})
                          fields)]
    (simp-h/not-alt environment lctx current-patterns prior-patterns field-decls)))

(defn- split-candidate [ps eligible]
  (let [goal (proof/current-goal ps)
        [h args] (e/get-app-fn-args (:type goal))
        target (if (and (e/const? h)
                        (= "Eq" (name/->string (e/const-name h)))
                        (= 3 (count args)))
                 (nth args 1)
                 (:type goal))
        lctx (:lctx goal)]
    (some (fn [[id d]]
            (when (and (contains? eligible id)
                       (= :local (:tag d))
                       (not= target (e/abstract1 target id)))
              (let [ty (red/whnf (:env ps) (:type d) lctx)
                    h (e/get-app-fn ty)
                    ci (when (e/const? h) (env/lookup (:env ps) (e/const-name h)))]
                (when (and ci (.isInduct ci)) id))))
          (sort-by (comp - key) lctx))))

(defn- nat-pattern-depth [expr]
  (let [children (case (e/tag expr)
                   :app [(e/app-fn expr) (e/app-arg expr)]
                   :forall [(e/forall-type expr) (e/forall-body expr)]
                   :lam [(e/lam-type expr) (e/lam-body expr)]
                   :let [(e/let-type expr) (e/let-value expr) (e/let-body expr)]
                   :proj [(e/proj-struct expr)]
                   :mdata [(e/mdata-expr expr)]
                   [])
        [head args] (e/get-app-fn-args expr)
        succ-depth (when (and (e/const? head)
                              (= "Nat.succ" (name/->string (e/const-name head)))
                              (= 1 (count args)))
                     (inc (nat-pattern-depth (first args))))]
    (min 4 (apply max (or succ-depth 0)
                  (if (e/lit-nat? expr) (e/lit-nat-val expr) 0)
                  (map nat-pattern-depth children)))))

(defn- guard-eq-args [ty]
  (let [[h args] (e/get-app-fn-args ty)]
    (when (and (e/const? h) (= "Eq" (name/->string (e/const-name h)))
               (= 3 (count args)))
      args)))

(defn- match-guard-pattern [st field-ids pattern actual subst]
  (cond
    (and (e/fvar? pattern) (contains? field-ids (e/fvar-id pattern)))
    (let [id (e/fvar-id pattern)]
      (if-let [old (get subst id)]
        (when (tc/is-def-eq st old actual) subst)
        (assoc subst id actual)))
    :else
    (let [[ph pa] (e/get-app-fn-args pattern)
          [ah aa] (e/get-app-fn-args actual)]
      (if (and (e/const? ph) (e/const? ah)
               (= (e/const-name ph) (e/const-name ah))
               (= (count pa) (count aa)))
        (reduce (fn [s [p a]] (when s (match-guard-pattern st field-ids p a s)))
                subst (map vector pa aa))
        (when (tc/is-def-eq st pattern actual) subst)))))

(defn- close-by-guard [ps]
  ;; Solve the branch where an earlier arm would have matched. This is the
  ;; simple constructor-injection case of Lean Match.SolveOverlap: instantiate
  ;; the earlier arm's fields from the current constructor and apply its
  ;; precedence hypothesis to reflexive equalities.
  (let [goal (proof/current-goal ps)
        lctx (:lctx goal)
        st (tc/attach-lctx (tc/mk-tc-state (:env ps)) lctx)
        ctx (atom st)]
    (some
     (fn [[id d]]
       (try
         (let [[fields body]
               (loop [ty (:type d) fields []]
                 (if (and (e/forall? ty) (= field-binder-name (e/forall-name ty)))
                   (let [fid (fresh-id) fv (e/fvar fid)]
                     (recur (e/instantiate1 (e/forall-body ty) fv)
                            (conj fields [fid fv])))
                   [fields ty]))
               field-ids (set (map first fields))
               equations
               (loop [ty body acc []]
                 (if (e/forall? ty)
                   (if-let [args (guard-eq-args (e/forall-type ty))]
                     (recur (e/instantiate1 (e/forall-body ty) (e/fvar (fresh-id)))
                            (conj acc args))
                     nil)
                   (when (and (e/const? ty)
                              (= "False" (name/->string (e/const-name ty))))
                     acc)))
               subst (when (seq equations)
                       (reduce (fn [s [_ lhs rhs]]
                                 (when s (match-guard-pattern st field-ids rhs lhs s)))
                               {} equations))]
           (when (and subst (every? #(contains? subst (first %)) fields))
             (let [values (mapv #(get subst (first %)) fields)
                   guard-term (apply e/app* (e/fvar id) values)
                   false-term
                   (reduce (fn [term _]
                             (let [ty (tc/infer-type st term)
                                   [alpha lhs rhs] (guard-eq-args (e/forall-type ty))]
                               (when-not (tc/is-def-eq st lhs rhs)
                                 (throw (ex-info "guard equality is not reflexive" {})))
                               (e/app term (u/mk-eq-refl ctx lhs))))
                           guard-term equations)
                   target (:type goal)
                   proof-term (e/app* (e/const' (name/from-string "False.elim")
                                                [(u/get-level ctx target)])
                                      target false-term)]
               (basic/exact ps proof-term))))
         (catch Exception _ nil)))
     (sort-by (comp - key) lctx))))

(defn- prove-by-stuck-cases [env type names guard-names higher-guard? extra-budget]
  ;; Lean MatchEqs.proveCondEqThm repeatedly tries refl/contradiction, then
  ;; casesOnStuckLHS. This fallback follows that loop on the inductive locals
  ;; still present in the equality target; simp handles the resulting iota and
  ;; precedence-hypothesis reductions. Each proof is checked by the kernel.
  (let [[ps _] (proof/start-proof env type)
        ps (basic/intros ps names)
        ;; Only split original discriminants. Splitting fields introduced by
        ;; `cases` repeats the same Nat branch indefinitely.
        eligible (zipmap (keys (:lctx (proof/current-goal ps)))
                         (repeat extra-budget))
        run (requiring-resolve 'ansatz.core/run-tactic)
        ;; Bounds the case splits, not the goals: one split of an n-constructor
        ;; discriminant opens n goals (Lean's casesOnStuckLHS has no goal bound).
        splits (atom 0)
        close-guard (when (seq guard-names)
                      (cons 'first
                            ;; Like MatchEqs.proveCondEqThm's contradiction branch,
                            ;; a guard must close completely before we keep its state.
                            (map #(list 'and_then '(exfalso) (list 'apply %) '(all_goals (rfl)))
                                 guard-names)))]
    (letfn [(try-step [ps f]
              (try (f ps) (catch clojure.lang.ExceptionInfo _ ps)))
            (solve [ps depth eligible]
              (let [ps (try-step ps basic/rfl)
                    ps (if (seq (:goals ps)) (try-step ps basic/contradiction) ps)
                    ps (if (seq (:goals ps)) (or (close-by-guard ps) ps) ps)
                    ps (if (and (seq (:goals ps)) close-guard)
                         (try-step ps #(run % close-guard)) ps)
                    ;; With several precedence guards, the guards and cases
                    ;; suffice. `simp_all` eagerly unfolds the stuck matcher
                    ;; and can expand the proof search exponentially.
                    ps (if (and (seq (:goals ps))
                                (<= (count guard-names) 1)
                                (or (pos? depth) (not higher-guard?)))
                         (try-step ps #(run % '(simp_all))) ps)]
                (if (empty? (:goals ps))
                  ps
                  (if (>= depth 4)
                    ps
                    (if-let [fid (split-candidate ps eligible)]
                      (let [_ (when (> (swap! splits inc) 32)
                                (throw (ex-info "match-eqns: cases search exceeded 32 splits"
                                                {:kind :match-eqns-search-limit})))
                            before (set (keys (:lctx (proof/current-goal ps))))
                            budget (get eligible fid 0)]
                        (basic/all-goals
                         (basic/cases ps fid)
                         (fn [branch]
                           (let [added (when (pos? budget)
                                         (remove before (keys (:lctx (proof/current-goal branch)))))
                                 eligible (into eligible
                                                (map (fn [id] [id (dec budget)]) added))]
                             (solve branch (inc depth) eligible)))))
                      ps)))))]
      (let [ps (solve ps 0 eligible)]
        (when-not (proof/solved? ps)
          (throw (ex-info (str "Stuck after cases\n" (proof/format-goals ps))
                          {:kind :match-eqns-stuck-cases})))
        (extract/verify ps)
        (extract/extract ps)))))

(defn- prove-conditional-equation [env type binders guards]
  ;; Lean MatchEqs.proveCondEqThm tries reflexivity and contradiction, then
  ;; repeatedly splits stuck discriminants. The proof driver above follows
  ;; that shape and checks the extracted term with the kernel.
  (let [names (mapv #(str "x" %) (range (+ (count binders) (count guards))))
        guard-names (mapv #(symbol (nth names %))
                          (range (count binders) (+ (count binders) (count guards))))
        higher-guard? (some #(and (e/forall? %) (= field-binder-name (e/forall-name %))) guards)]
    (try (prove-by-stuck-cases env type names guard-names higher-guard?
                               (apply max 0 (map nat-pattern-depth guards)))
         (catch Exception e
           (throw (ex-info "match-eqns: could not prove conditional equation"
                           {:kind :match-eqns-proof-failure :type type}
                           e))))))

(defn matcher-alt-data
  "Telescope analysis of matcher `match-name` for the split tactic. Returns
     {:levels [..] :params [[id fv ty]..] :motive [id fv ty] :discr-types [ty..]
      :alts [{:patterns [..] :fields [..] :guards [..] :unit-thunk bool} ..]}.
   Patterns come from each alternative's motive application."
  [env match-name]
  (let [info (mtch/matcher-info env match-name)
        _ (when-not info (throw (ex-info "matcher-alt-data: no MatcherInfo" {:name match-name})))
        ci (env/lookup! env (name/from-string match-name))
        lvls (vec (.levelParams ci))
        {:keys [num-params num-discrs alts]} info
        num-alts (count alts)
        [tele _] (open-foralls (.type ci) (+ num-params 1 num-discrs num-alts))
        params (subvec tele 0 num-params)
        motive (nth tele num-params)
        discrs (subvec tele (+ num-params 1) (+ num-params 1 num-discrs))
        altfvs (subvec tele (+ num-params 1 num-discrs) (+ num-params 1 num-discrs num-alts))
        [_ motive-fv _] motive
        alt-data
        (mapv (fn [i [_ _ alt-ty]]
                (let [{:keys [num-fields num-overlaps unit-thunk]} (nth alts i)
                      n (+ num-fields num-overlaps (mi/get-num-discr-eqs info)
                           (if unit-thunk 1 0))
                      [opened alt-body] (open-foralls alt-ty n)
                      ys (subvec opened 0 (if unit-thunk 1 num-fields))
                      guards (if unit-thunk []
                                 (subvec opened num-fields (+ num-fields num-overlaps)))
                      named-eqs (subvec opened (+ num-fields num-overlaps
                                                  (if unit-thunk 1 0)))
                      [_ pat-args] (e/get-app-fn-args alt-body)]
                  {:pattern (first pat-args)        ; single-discriminant: one pattern
                   :patterns (vec pat-args)
                   :fields ys :guards guards :named-eqs named-eqs
                   :ys-types (mapv (fn [[_ _ ty]] ty) ys)
                   :unit-thunk unit-thunk}))
              (range num-alts) altfvs)]
    {:levels lvls
     :params params
     :motive motive
     :discr-types (mapv (fn [[_ _ ty]] ty) discrs)
     :discrs discrs
     :num-params num-params :num-discrs num-discrs
     :alts alt-data}))

(defn- expr-fvar-ids [x]
  (let [ids (volatile! #{})]
    (subst/map-expr-fvars (fn [id] (vswap! ids conj id) (e/fvar id)) x)
    @ids))

(defn- type-level
  "The level `l` with `ty : Sort l`."
  [st ty]
  (e/sort-level (red/whnf (:env st) (tc/infer-type st ty) (:lctx st))))

(defn realize-equations
  "`env` with matcher `match-name`'s equations realized (Lean MatchEqs.lean getEquationsFor:
   the splitter, eq_i, congr_eq_i, their equation inventory and the :match-eqns entry); `env`
   itself when it already holds them. Pure: the equations are added to the given env only.
   Non-overlapping matchers receive a transparent splitter alias."
  [env0 match-name]
  (if (get (env/get-extension env0 :match-eqns {}) match-name)
    env0
    (let [info (mtch/matcher-info env0 match-name)
          _ (when-not info (throw (ex-info "match-eqns: no MatcherInfo for matcher" {:name match-name})))
          ci (env/lookup! env0 (name/from-string match-name))
          lvls (vec (.levelParams ci))
          us (mapv #(lvl/param %) lvls)
          mconst (e/const' (name/from-string match-name) us)
          mtype (.type ci)
          {:keys [num-params num-discrs alts]} info
          num-alts (count alts)
        ;; Open the matcher telescope: params, motive, discrs, alts.
          [tele _] (open-foralls mtype (+ num-params 1 num-discrs num-alts))
          params (subvec tele 0 num-params)
          motive (nth tele num-params)
          discrs (subvec tele (+ num-params 1) (+ num-params 1 num-discrs))
          altfvs (subvec tele (+ num-params 1 num-discrs) (+ num-params 1 num-discrs num-alts))
          [_ motive-fv _] motive
        ;; Elimination universe: uElimPos picks which level param is the elim level (Prop if null).
          elim-lvl (if-let [p (:u-elim-pos info)] (lvl/param (nth lvls p)) lvl/zero)
          eq-base (str match-name ".eq_")
        ;; Build one equation per alt.
          results
          (map-indexed
           (fn [i [_ alt-fv alt-ty]]
             (let [{:keys [num-fields unit-thunk]} (nth alts i)
                   num-discr-eqs (mi/get-num-discr-eqs info)
                 ;; The named-discriminant equality binders follow the pattern fields.
                   n-fields (if unit-thunk 1 num-fields)
                   [opened alt-body] (open-foralls alt-ty (+ n-fields num-discr-eqs))
                   ys (subvec opened 0 n-fields)
                   named-eqs (subvec opened n-fields)
                 ;; alt conclusion = motive-fv patterns…  → extract the discriminant patterns.
                   [head pat-args] (e/get-app-fn-args alt-body)
                   patterns (vec pat-args)
                   discr-subst (into {} (map (fn [[id] pattern] [id pattern]) discrs patterns))
                   equation-alts (if (zero? num-discr-eqs)
                                   altfvs
                                   (mapv (fn [[_ _ type n info]]
                                           (let [id (fresh-id)]
                                             [id (e/fvar id) (subst/apply discr-subst type) n info]))
                                         altfvs))
                 ;; rhsArgs: a unit thunk is applied to Unit.unit; otherwise the field fvars.
                   unit-unit (e/const' (name/from-string "Unit.unit") [])
                   rhs-args (into (if unit-thunk [unit-unit] (mapv second ys))
                                  (mapv (fn [[_ _ type]]
                                          (named-discr-refl (subst/apply discr-subst type))) named-eqs))
                 ;; eq binders: params ++ motive ++ (ys, only for non-thunk) ++ alts.
                   ys-binders (if unit-thunk [] ys)
                   binders (vec (concat params [motive] ys-binders equation-alts))
                   binder-ids (mapv first binders)
                 ;; LHS: matcher params motive patterns alts   (discrs := patterns)
                   lhs (apply e/app* mconst
                              (concat (mapv second params) [motive-fv] patterns (mapv second equation-alts)))
                 ;; RHS: alt rhsArgs
                   rhs (apply e/app* (second (nth equation-alts i)) rhs-args)
                 ;; result type = motive patterns (the matcher's conclusion at this pattern)
                   res-ty (apply e/app* motive-fv patterns)
                   eq-ty-open (e/app* (e/const' (name/from-string "Eq") [elim-lvl]) res-ty lhs rhs)
                   guards (vec (keep (fn [j]
                                       (precedence-guard env0
                                                         (concat params [motive] discrs altfvs ys)
                                                         patterns (nth altfvs j) (nth alts j)))
                                     (mi/overlaps-overlapping (:overlaps info) i)))
                   eq-ty-open (reduce (fn [body guard] (e/arrow guard body))
                                      eq-ty-open (reverse guards))
                 ;; proof: Eq.refl res-ty rhs  (lhs ≡ rhs by iota on the concrete pattern)
                   proof-open (e/app* (e/const' (name/from-string "Eq.refl") [elim-lvl]) res-ty rhs)
                   eq-ty (close-foralls eq-ty-open binders)
                   eq-val (if (seq guards)
                            (prove-conditional-equation env0 eq-ty binders guards)
                            (close-lambdas proof-open binders))
                   eq-name (str eq-base (inc i))]
               {:name eq-name :type eq-ty :value eq-val
                ;; (a unit thunk quantifies no field and its alternative takes Unit.unit,
                ;; Lean AltTelescopes.lean)
                :congr (when (zero? num-discr-eqs)
                         {:patterns patterns :ys ys-binders :rhs-args rhs-args :guards guards :i i})}))
           altfvs)
        ;; Lean rebuilds a separate matcher when alternatives overlap. Otherwise
        ;; the splitter is a transparent alias of the original matcher.
          splitter-name (str match-name ".splitter")
          results (vec results)
          ;; MatchEqs.lean genMatchCongrEqns: `congr_eq_i : ∀ params motive discrs alts fields,
          ;; discrs = patterns → guards → HEq (matcher … discrs …) (h_i fields)`. Built for
          ;; independent, homogeneous discriminants (each discr's type closed over the params).
          congr-results
          ;; (best effort: a congruence equation that cannot be built leaves the ordinary
          ;; equations untouched; Lean realizes the two separately)
          (try
            (when (every? (fn [[_ _ ty]] (not-any? (set (map first discrs)) (expr-fvar-ids ty))) discrs)
              (vec
               (keep
                (fn [{:keys [name congr]}]
                  (when congr
                    (let [{:keys [patterns ys rhs-args guards i]} congr
                          st (tc/attach-lctx (tc/mk-tc-state env0)
                                             (reduce (fn [l [id _ ty n]] (red/lctx-add-local l id (or n "x") ty)) {}
                                                     (concat params [motive] discrs altfvs ys)))
                          same? (fn [a b] (tc/is-def-eq st (tc/infer-type st a) (tc/infer-type st b)))]
                      (when (every? true? (map (fn [[_ fv] p] (same? fv p)) discrs patterns))
                        (let [eqs (mapv (fn [[_ fv ty] p]
                                          (let [id (fresh-id) l (type-level st ty)]
                                            [id (e/fvar id) (e/app* (e/const' (name/from-string "Eq") [l]) ty fv p) "heq" :default]))
                                        discrs patterns)
                              guard-hyps (mapv (fn [g] (let [id (fresh-id)] [id (e/fvar id) g "h" :default])) guards)
                              app (fn [ds] (apply e/app* mconst (concat (mapv second params) [motive-fv] ds (mapv second altfvs))))
                              rhs (apply e/app* (second (nth altfvs i)) rhs-args)
                              heq (fn [ds] (let [t (apply e/app* motive-fv ds)]
                                             (e/app* (e/const' (name/from-string "HEq") [elim-lvl]) t (app ds)
                                                     (apply e/app* motive-fv patterns) rhs)))
                              eq-thm (apply e/app* (e/const' (name/from-string name) us)
                                            (concat (mapv second params) [motive-fv] (mapv second ys) (mapv second altfvs)
                                                    (mapv second guard-hyps)))
                              base (e/app* (e/const' (name/from-string "heq_of_eq") [elim-lvl])
                                           (apply e/app* motive-fv patterns) (app patterns) rhs eq-thm)
                            ;; eliminate the discriminants from the last to the first
                              proof (reduce
                                     (fn [inner k]
                                       (let [[xid xfv xty] (nth discrs k)
                                             p (nth patterns k)
                                             ds-k (fn [y] (vec (concat (subvec patterns 0 k) [y] (mapv second (subvec discrs (inc k))))))
                                             l (type-level st xty)
                                             yid (fresh-id) hid (fresh-id)
                                           ;; the body abstracts y, then sits under the h binder: lift by one
                                             motive-k (e/lam "y" xty (e/lam "h" (e/app* (e/const' (name/from-string "Eq") [l]) xty p (e/bvar 0))
                                                                            (e/lift (e/abstract1 (heq (ds-k (e/fvar yid))) yid) 1 0) :default)
                                                             :default)
                                             [_ hfv] (nth eqs k)]
                                         (e/app* (e/const' (name/from-string "Eq.rec") [lvl/zero l]) xty p motive-k inner xfv
                                                 (e/app* (e/const' (name/from-string "Eq.symm") [l]) xty xfv p hfv))))
                                     base (reverse (range (count discrs))))
                              binders (vec (concat params [motive] discrs altfvs ys eqs guard-hyps))]
                          {:name (str match-name ".congr_eq_" (inc i))
                           :type (close-foralls (heq (mapv second discrs)) binders)
                           :value (close-lambdas proof binders)})))))
                results)))
            (catch Exception ex
              (when (and (instance? ansatz.kernel.KernelAbort ex) (re-find #"interrupted" (str (ex-message ex))))
                (throw ex))
              nil))]
    ;; Install (idempotent): add the splitter def + each eq_i theorem to env0.
      (let [env env0]
        (let [[env splitter-info]
              (cond
                (env/lookup env (name/from-string splitter-name))
                [env (mi/get-matcher-info-core? env splitter-name)]

                (and (mi/non-overlapping? info)
                     (zero? (mi/get-num-discr-eqs info)))
                [(env/check-constant env (env/mk-def (name/from-string splitter-name)
                                                     lvls mtype mconst :hints :abbrev))
                 info]

                :else
                (let [{:keys [ctx input]} (match/input-from-matcher env match-name splitter-name)
                      res (match/mk-matcher ctx (assoc input :is-splitter (:overlaps info)))]
                  (when (seq (:counter-examples res))
                    (throw (ex-info "Splitter is not exhaustive"
                                    {:kind :match-splitter-error
                                     :matcher match-name
                                     :counter-examples (:counter-examples res)})))
                  [(:env res) (:info res)]))]
          (let [env (reduce (fn [env {:keys [name type value]}]
                              (if (env/lookup env (ansatz.kernel.name/from-string name))
                                env
                                (env/check-constant env (env/mk-thm (ansatz.kernel.name/from-string name)
                                                                    lvls type value))))
                            env results)
                       ;; congruence equations: checked after the equations they use. An
                       ;; existing declaration counts only if it is that theorem; one that fails
                       ;; to check is skipped (the ordinary equations do not depend on it)
                [env congr-names]
                (reduce (fn [[env names] {:keys [name type value]}]
                          (let [nm (ansatz.kernel.name/from-string name)]
                            (if-let [^ansatz.kernel.ConstantInfo old (env/lookup env nm)]
                                     ;; (its universes compared positionally with ours)
                              [env (cond-> names (and (.isThm old) (= (count (.levelParams old)) (count lvls))
                                                      (= (e/instantiate-level-params
                                                          (.type old) (zipmap (.levelParams old) (map lvl/param lvls)))
                                                         type))
                                           (conj name))]
                              (try [(env/check-constant env (env/mk-thm nm lvls type value)) (conj names name)]
                                   (catch Exception ex
                                            ;; an interrupted check is cancellation, not a skip
                                     (when (and (instance? ansatz.kernel.KernelAbort ex)
                                                (re-find #"interrupted" (str (ex-message ex))))
                                       (throw ex))
                                     [env names])))))
                        [env []] congr-results)]
                 ;; Make the equations available to simp by default (the matcher reduces in each
                 ;; split branch via eqᵢ — Lean's simpMatchTargetCore; we route it through simp's set).
            (let [env (reduce (fn [env {:keys [name]}]
                                (-> env
                                    (env/update-extension :simp-lemmas #{} conj name)
                                    (simp-sources/mark-local-registration name)))
                              env results)
                  names (mapv (comp name/from-string :name) results)
                  env (eqns/register-eqn-thms env match-name names [])]
              (env/update-extension env :match-eqns {} assoc match-name
                                    {:eqn-names (mapv :name results)
                                     :splitter-name splitter-name
                                     :splitter-info splitter-info
                                     :congr-eqn-names congr-names
                                     :info info :levels lvls}))))))))

(defn get-equations-for
  "Realize matcher `match-name`'s equations in the session env (realize-equations) and
   return its :match-eqns entry."
  [match-name]
  (or (get (env/get-extension @state/ansatz-env :match-eqns {}) match-name)
      (get (env/get-extension (swap! state/ansatz-env realize-equations match-name) :match-eqns {})
           match-name)))

;; ── split-matcher: applyMatchSplitter ──
;; The splitter is the eliminator. We do `by-cases`
;; (basic.clj by-cases) generalized to it: motive  λd. (Eq DiscrType discr d) → Goal  applied to the
;; discriminant + Eq.refl, one minor premise per alternative carrying `h : discr = patternᵢ`.

(defn- mk-tc [env lctx] (tc/attach-lctx (tc/mk-tc-state env) lctx))

(defn replace-subterm
  "Structurally replace every occurrence of `target` in `expr` with `repl`. `target` must have no
   loose bvars (a goal-context term, e.g. the matcher discriminant), so no index adjustment is needed."
  [expr target repl]
  (if (= expr target)
    repl
    (case (e/tag expr)
      :app (e/app (replace-subterm (e/app-fn expr) target repl)
                  (replace-subterm (e/app-arg expr) target repl))
      :lam (e/lam (e/lam-name expr) (replace-subterm (e/lam-type expr) target repl)
                  (replace-subterm (e/lam-body expr) target repl) (e/lam-info expr))
      :forall (e/forall' (e/forall-name expr) (replace-subterm (e/forall-type expr) target repl)
                         (replace-subterm (e/forall-body expr) target repl) (e/forall-info expr))
      :let (e/update-let expr (replace-subterm (e/let-type expr) target repl)
                         (replace-subterm (e/let-value expr) target repl)
                         (replace-subterm (e/let-body expr) target repl))
      :proj (e/proj (e/proj-type-name expr) (e/proj-idx expr)
                    (replace-subterm (e/proj-struct expr) target repl))
      :mdata (e/mdata (e/mdata-data expr) (replace-subterm (e/mdata-expr expr) target repl))
      expr)))

(defn- replace-matcher-discrs
  "Replace the discriminant slots of the selected matcher application together.
   Equal discriminant expressions still receive independent replacements, and
   occurrences elsewhere in the target are preserved (Lean Split.lean)."
  [target app args num-params num-discrs replacements]
  (let [start (inc num-params)
        new-args (reduce (fn [as i]
                           (assoc as (+ start i) (nth replacements i)))
                         args (range num-discrs))
        [head _] (e/get-app-fn-args app)]
    (replace-subterm target app (apply e/app* head new-args))))

(defn- heq-trans
  "Compose two HEq proofs using the kernel's HEq.rec. Bundled Init does not
   contain Lean's derived HEq.trans theorem."
  [u alpha a beta b gamma c h1 h2]
  (let [heq (fn [x y z w]
              (e/app* (e/const' (name/from-string "HEq") [u]) x y z w))
        beta-id (fresh-id)
        b-id (fresh-id)
        t-id (fresh-id)
        h2-id (fresh-id)
        beta-fv (e/fvar beta-id)
        b-fv (e/fvar b-id)
        motive (close-lambdas
                (e/arrow (heq beta-fv b-fv gamma c)
                         (heq alpha a gamma c))
                [[beta-id beta-fv (e/sort' u)]
                 [b-id b-fv beta-fv]
                 [t-id (e/fvar t-id) (heq alpha a beta-fv b-fv)]])
        refl-case (close-lambdas (e/fvar h2-id)
                                 [[h2-id (e/fvar h2-id) (heq alpha a gamma c)]])]
    (e/app* (e/const' (name/from-string "HEq.rec") [lvl/zero u])
            alpha a motive refl-case beta b h1 h2)))

(defn- transport-named-alts
  "Lean Split.withNewAltEqs: after changing matcher discriminants, replace each
   named equality binder `oldDiscr = pattern` with `newDiscr = pattern`. Its old
   uses are reconstructed using the generalization equality and Eq.trans."
  [target app args info new-discrs new-discr-types generalization-eqs general-heq?]
  (let [named-indices (vec (keep-indexed (fn [i h] (when h i)) (:discrs info)))
        n-named (count named-indices)
        np (:num-params info)
        nd (:num-discrs info)
        alt-start (+ np 1 nd)
        alts (mapv
              (fn [i alt]
                (let [n (nth (mi/alt-num-params info) i)
                      [opened body] (open-lambdas alt n)
                      field-count (- n n-named)
                      fields (subvec opened 0 field-count)
                      named (subvec opened field-count)
                      [new-named replacement]
                      (reduce (fn [[bs s] [[old-id _ old-type] discr-idx]]
                                (let [[eq-head eq-args] (e/get-app-fn-args old-type)
                                      eq-name (when (e/const? eq-head)
                                                (name/->string (e/const-name eq-head)))
                                      _ (when-not (contains? #{"Eq" "HEq"} eq-name)
                                          (throw (ex-info "named discriminant is not an equality"
                                                          {:kind :match-splitter-error :type old-type})))
                                      [alpha old-discr gamma pattern]
                                      (if (= "Eq" eq-name)
                                        [(nth eq-args 0) (nth eq-args 1) nil (nth eq-args 2)]
                                        eq-args)
                                      new-discr (nth new-discrs discr-idx)
                                      new-discr-type (nth new-discr-types discr-idx)
                                      eq-proof (nth generalization-eqs discr-idx)
                                      eq-proof-heq (if (nth general-heq? discr-idx)
                                                     eq-proof
                                                     (e/app* (e/const' (name/from-string "heq_of_eq")
                                                                       (e/const-levels eq-head))
                                                             alpha old-discr new-discr eq-proof))
                                      new-id (fresh-id)
                                      new-fv (e/fvar new-id)
                                      new-type (if (= "Eq" eq-name)
                                                 (e/app* eq-head alpha new-discr pattern)
                                                 (e/app* eq-head new-discr-type new-discr gamma pattern))
                                      old-proof (if (= "Eq" eq-name)
                                                  (e/app* (e/const' (name/from-string "Eq.trans")
                                                                    (e/const-levels eq-head))
                                                          alpha old-discr new-discr pattern eq-proof new-fv)
                                                  (heq-trans (first (e/const-levels eq-head))
                                                             alpha old-discr new-discr-type new-discr gamma pattern
                                                             eq-proof-heq new-fv))]
                                  [(conj bs [new-id new-fv new-type])
                                   (assoc s old-id old-proof)]))
                              [[] {}] (map vector named named-indices))]
                  (close-lambdas (subst/apply replacement body)
                                 (vec (concat fields new-named)))))
              (range (count (:alts info)))
              (subvec args alt-start (+ alt-start (count (:alts info)))))
        new-args (reduce (fn [as i] (assoc as (+ np 1 i) (nth new-discrs i)))
                         args (range nd))
        new-args (reduce (fn [as i] (assoc as (+ alt-start i) (nth alts i)))
                         new-args (range (count alts)))
        [head _] (e/get-app-fn-args app)]
    (replace-subterm target app (apply e/app* head new-args))))

(defn- unify-split-discr-eqs
  "Use the same equality simplification as `cases` on the splitter's branch
   equations. An impossible constructor equation closes its branch."
  [ps alt-infos]
  (let [unify-branch
        (fn [ps ids]
          (loop [ps ps, pending (seq ids)]
            (if-let [hid (first pending)]
              (let [goal (proof/current-goal ps)]
                (if-not (and goal (contains? (:lctx goal) hid))
                  (recur ps (next pending))
                  (let [result (try (basic/unify-eq ps hid)
                                    (catch clojure.lang.ExceptionInfo ex
                                      (if (= :tactic-error (:kind (ex-data ex)))
                                        {:ps ps :status :continue :num-new-eqs 0}
                                        (throw ex))))
                        ps (:ps result)]
                    (if (= :solved (:status result))
                      ps
                      (let [[ps new-ids]
                            (reduce (fn [[ps ids] _]
                                      ;; Lean Cases.unifyEqs? uses intro1, so
                                      ;; decomposed equations are hygienic too.
                                      (let [ps (basic/intro ps)
                                            g (proof/current-goal ps)
                                            new-id (last (keys (:lctx g)))
                                            ps (update ps :meta-mctx meta/set-expr-mvar-lctx
                                                       (:id g) (assoc-in (:lctx g) [new-id :inaccessible] true))]
                                        [ps (conj ids new-id)]))
                                    [ps []] (range (:num-new-eqs result)))]
                        (recur ps (concat new-ids (next pending))))))))
              ps)))
        alt-ids (set (map :goal alt-infos))
        siblings (vec (remove alt-ids (:goals ps)))
        ps (assoc ps :goals (vec (filter alt-ids (:goals ps))))]
    (loop [pending (vec (:goals ps)), done [], ps ps]
      (if-let [goal-id (first pending)]
        (let [alt (some #(when (= goal-id (:goal %)) %) alt-infos)
              ps1 (assoc ps :goals [goal-id])
              ps2 (unify-branch ps1 (concat (:named-eq-ids alt) (:h-ids alt)))]
          (recur (subvec pending 1) (into done (:goals ps2)) ps2))
        (assoc ps :goals (into (vec done) siblings))))))

(defn split-matcher
  "Split a matcher using its on-demand splitter. Overlapping
   alternatives receive the same precedence hypotheses as Lean's splitter."
  [ps tgt]
  (let [goal (proof/current-goal ps)
        _ (when-not goal (throw (ex-info "split-matcher: no goal" {:split-retry true})))
        head (:head tgt)
        match-name (name/->string (e/const-name head))
        args (vec (:args tgt))
        app (or (:app tgt) (apply e/app* head args))
        original-env @state/ansatz-env
        info (mtch/matcher-info original-env match-name)
        _ (when-not info
            (throw (ex-info "split-matcher: not a known matcher" {:split-retry true})))
        eqns (get-equations-for match-name)
        splitter-name (if (and (mi/non-overlapping? info)
                               (zero? (mi/get-num-discr-eqs info)))
                        match-name (:splitter-name eqns))
        ;; the session env has the matcher's equations and splitter; keep what this proof
        ;; realized (noConfusion auxiliaries, basic/unify-eq) in the meantime
        env (basic/carry-realized @state/ansatz-env ps)
        ps (assoc ps :env env)
        d (matcher-alt-data env splitter-name)
        np (:num-params d) nd (:num-discrs d)
        _ (when (< (count args) (+ np 1 nd (count (:alts d))))
            (throw (ex-info "split-matcher: matcher application not fully applied" {:split-retry true})))
        st (mk-tc env (:lctx goal))
        params-actual (subvec args 0 np)
        discrs (subvec args (+ np 1) (+ np 1 nd))
        telescope-subst (into {}
                              (concat (map (fn [[id] actual] [id actual])
                                           (:params d) params-actual)
                                      [[(first (:motive d)) (nth args np)]]
                                      (map (fn [[id] actual] [id actual])
                                           (:discrs d) discrs)))
        discr-types (mapv #(tc/infer-type st %) discrs)
        sort-level (fn [t] (let [s (try (red/whnf env (tc/infer-type st t) (:lctx goal)) (catch Throwable _ nil))]
                             (if (and s (e/sort? s)) (e/sort-level s) lvl/zero)))
        eq-lvls (mapv sort-level discr-types)
        [ps dfv-ids] (reduce (fn [[ps ids] _]
                               (let [[ps id] (proof/alloc-id ps)]
                                 [ps (conj ids id)]))
                             [ps []] discrs)
        dfvs (mapv e/fvar dfv-ids)
        [ps general-h-ids] (reduce (fn [[ps ids] _]
                                     (let [[ps id] (proof/alloc-id ps)]
                                       [ps (conj ids id)]))
                                   [ps []] discrs)
        general-hs (mapv e/fvar general-h-ids)
        motive-discr-types
        (mapv (fn [i ty]
                (reduce (fn [t [discr dfv]] (replace-subterm t discr dfv))
                        ty (map vector (subvec discrs 0 i) (subvec dfvs 0 i))))
              (range nd) discr-types)
        hetero? (mapv not= discr-types motive-discr-types)
        goal-lvl (sort-level (:type goal))         ; Goal : Prop → 0
        head-lvls (vec (e/const-levels head))
        u-elim-pos (:u-elim-pos info)
        us (if (and u-elim-pos (< u-elim-pos (count head-lvls)))
             (assoc head-lvls u-elim-pos goal-lvl) head-lvls)
        ;; one subgoal per alternative
        [ps alt-infos]
        (reduce
         (fn [[ps acc] alt]
           (let [opened (vec (concat (:fields alt) (:guards alt) (:named-eqs alt)))
                 [ps local-ids] (reduce (fn [[ps ids] _]
                                          (let [[ps id] (proof/alloc-id ps)]
                                            [ps (conj ids id)]))
                                        [ps []] opened)
                 local-subst (into telescope-subst
                                   (map (fn [[old] id] [old (e/fvar id)])
                                        opened local-ids))
                 ys-ids (subvec local-ids 0 (count (:fields alt)))
                 guard-end (+ (count (:fields alt)) (count (:guards alt)))
                 guard-ids (subvec local-ids (count (:fields alt)) guard-end)
                 named-eq-ids (subvec local-ids guard-end)
                 ys-types (mapv #(subst/apply local-subst (nth % 2)) (:fields alt))
                 guard-types (mapv #(subst/apply local-subst (nth % 2)) (:guards alt))
                 named-eq-types (mapv #(subst/apply local-subst (nth % 2)) (:named-eqs alt))
                 patterns (mapv #(subst/apply local-subst %) (:patterns alt))
                 pattern-types
                 (mapv (fn [i ty]
                         (reduce (fn [t [discr pattern]]
                                   (replace-subterm t discr pattern))
                                 ty (map vector (subvec discrs 0 i)
                                         (subvec patterns 0 i))))
                       (range nd) discr-types)
                 [ps h-ids] (reduce (fn [[ps ids] _]
                                      (let [[ps id] (proof/alloc-id ps)]
                                        [ps (conj ids id)]))
                                    [ps []] discrs)
                 h-types (mapv (fn [eq-lvl discr-type pattern-type discr pattern heq?]
                                 (if heq?
                                   (e/app* (e/const' (name/from-string "HEq") [eq-lvl])
                                           discr-type discr pattern-type pattern)
                                   (e/app* (e/const' (name/from-string "Eq") [eq-lvl])
                                           discr-type discr pattern)))
                               eq-lvls discr-types pattern-types discrs patterns hetero?)
                 lctx (reduce (fn [lc [id ty]] (assoc-in (red/lctx-add-local lc id "x" ty) [id :inaccessible] true))
                              (:lctx goal) (map vector ys-ids ys-types))
                 lctx (reduce (fn [lc [id ty]] (assoc-in (red/lctx-add-local lc id "notAlt" ty) [id :inaccessible] true))
                              lctx (map vector guard-ids guard-types))
                 lctx (reduce (fn [lc [id ty]] (assoc-in (red/lctx-add-local lc id "hDiscr" ty) [id :inaccessible] true))
                              lctx (map vector named-eq-ids named-eq-types))
                 lctx (reduce (fn [lc [id ty]] (assoc-in (red/lctx-add-local lc id "heq" ty) [id :inaccessible] true))
                              lctx (map vector h-ids h-types))
                 sg-type (if (pos? (mi/get-num-discr-eqs info))
                           (transport-named-alts (:type goal) app args info patterns
                                                 pattern-types (mapv e/fvar h-ids) hetero?)
                           (replace-matcher-discrs (:type goal) app args np nd patterns))
                 [ps sg-id] (proof/fresh-mvar-replacing ps sg-type lctx (:id goal))]
             [ps (conj acc {:patterns patterns :ys-ids ys-ids :ys-types ys-types
                            :guard-ids guard-ids :guard-types guard-types
                            :named-eq-ids named-eq-ids :named-eq-types named-eq-types
                            :h-ids h-ids :h-types h-types :goal sg-id})]))
         [ps []] (:alts d))
        motive-target (if (pos? (mi/get-num-discr-eqs info))
                        (transport-named-alts (:type goal) app args info dfvs
                                              motive-discr-types general-hs hetero?)
                        (replace-matcher-discrs (:type goal) app args np nd dfvs))
        motive-body (reduce (fn [t [hid eq-lvl discr-type motive-type discr dfv heq?]]
                              (let [eq-type (if heq?
                                              (e/app* (e/const' (name/from-string "HEq") [eq-lvl])
                                                      discr-type discr motive-type dfv)
                                              (e/app* (e/const' (name/from-string "Eq") [eq-lvl])
                                                      discr-type discr dfv))]
                                (e/forall' "h" eq-type (e/abstract1 t hid) :default)))
                            motive-target
                            (reverse (map vector general-h-ids eq-lvls discr-types motive-discr-types
                                          discrs dfvs hetero?)))
        motive (reduce (fn [body [id discr-type]]
                         (e/lam "d" discr-type (e/abstract1 body id) :default))
                       motive-body (reverse (map vector dfv-ids motive-discr-types)))]
    (-> (proof/assign-mvar ps (:id goal)
                           {:kind :split-matcher
                            :match-name splitter-name :us us
                            :params params-actual :discrs discrs :discr-types discr-types
                            :eq-lvls eq-lvls :hetero? hetero? :motive motive
                            :alts alt-infos})
        (proof/record-tactic :split-matcher discrs (:id goal))
        (unify-split-discr-eqs alt-infos))))
