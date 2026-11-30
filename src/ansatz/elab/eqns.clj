(ns ansatz.elab.eqns
  "Lean Elab/PreDefinition/Eqns.lean, mkEqnTypes/findMatchToSplit? (55f80e10a3).
   Split source matchers into leaf equation types before proving the equations."
  (:require [ansatz.kernel.expr :as e]
            [ansatz.kernel.env :as env]
            [ansatz.eqns :as inventory]
            [ansatz.kernel.level :as lvl]
            [ansatz.kernel.name :as name]
            [ansatz.kernel.tc :as tc]
            [ansatz.meta :as meta]
            [ansatz.meta.rec-ext :as rec-ext]
            [ansatz.meta.constructions.util :as u]
            [ansatz.meta.fvar-subst :as subst]
            [ansatz.meta.match.matcher-app :as matcher-app]
            [ansatz.meta.match.matcher-info :as mi]))

(def ^:dynamic *max-rec-depth* 512)

(defn- check-depth! [depth]
  (when (> depth *max-rec-depth*)
    (throw (ex-info "Tactic error: equation generation maxRecDepth exceeded"
                    {:kind :tactic-error :limit :max-rec-depth :max-rec-depth *max-rec-depth*}))))

(defn- children [x]
  (case (e/tag x)
    :app (let [[f args] (e/get-app-fn-args x)] (into [f] args))
    :lam [(e/lam-type x) (e/lam-body x)]
    :forall [(e/forall-type x) (e/forall-body x)]
    :let [(e/let-type x) (e/let-value x) (e/let-body x)]
    :mdata [(e/mdata-expr x)]
    :proj [(e/proj-struct x)]
    []))

(defn find-match-to-split?
  "Lean findMatchToSplit? with deepRecursiveSplit: find a closed matcher with a
   free-variable discriminant. Source recursive calls remain folded here, so
   their implementation recursors are never traversed."
  [environment expr _decl-names exception-set]
  (loop [todo [expr]]
    (when-let [x (peek todo)]
      (let [todo (pop todo)
            matcher (when-not (or (e/has-loose-bvars? x) (contains? exception-set x))
                      (matcher-app/match-matcher-app? environment x))]
        (cond
          (and matcher (some e/fvar? (:discrs matcher))) matcher
          (let [head (e/get-app-fn x)]
            (and (e/const? head) (= "WellFounded.fix" (name/->string (e/const-name head)))))
          (recur todo)
          :else (recur (into todo (reverse (children x)))))))))

(defn- simp-match [ctx expr depth]
  ;; mkEqnTypes's simpMatch? uses Meta.reduceMatcher? on constructor discriminants.
  ;; Reuse that reducer rather than unfolding ordinary definitions in a branch.
  (check-depth! depth)
  (let [visit #(simp-match ctx % (inc depth))
        x (case (e/tag expr)
            :app (let [[f args] (e/get-app-fn-args expr)] (u/app (visit f) (mapv visit args)))
            :let (visit (e/instantiate1 (e/let-body expr) (e/let-value expr)))
            :mdata (visit (e/mdata-expr expr))
            :proj (e/proj (e/proj-type-name expr) (e/proj-idx expr) (visit (e/proj-struct expr)))
            expr)]
    (if (e/has-loose-bvars? x) x
        (if-let [step ((requiring-resolve 'ansatz.tactic.simp/try-reduce-matcher) @ctx x)]
          (if (= x (:expr step)) x (simp-match ctx (:expr step) (inc depth)))
          x))))

(defn- specialize-binders [ctx binders discr ctor-app fields]
  (reduce
   (fn [[subst out] x]
     (if (= x discr)
       [subst (into out fields)]
       (let [decl (u/decl ctx x)
             type (u/replace-fvars (:type decl) subst)
             x' (if (= type (:type decl)) x
                    (u/local-decl-preserving-name ctx decl type))]
         [(cond-> subst (not= x x') (conj [x x'])) (conj out x')])))
   [[[discr ctor-app]] []] binders))

(defn mk-eqn-types
  "Lean mkEqnTypes: simplify constructor matches, recursively split a free
   discriminant, and save leaves. Indexed discriminants remain for the general
   dependent split tactic; the outer structural constructor pass handles indices."
  [ctx lhs rhs binders decl-names]
  (letfn [(go [lhs rhs binders depth]
              (check-depth! depth)
              (let [rhs (simp-match ctx rhs 0)]
                (loop [exceptions #{}]
                  (if-let [matcher (find-match-to-split? (:env @ctx) rhs decl-names exceptions)]
                    (let [discr (some (fn [x] (when (and (e/fvar? x) (some #{x} binders)) x))
                                      (:discrs matcher))
                          [head args] (when discr (e/get-app-fn-args (u/whnf ctx (u/infer-type ctx discr))))
                          ind (when (e/const? head) (env/lookup (:env @ctx) (e/const-name head)))]
                      (if-not (and ind (.isInduct ind) (zero? (.numIndices ind)))
                        (recur (conj exceptions (matcher-app/to-expr matcher)))
                        (let [params (subvec args 0 (.numParams ind))
                              levels (vec (e/const-levels head))]
                          (into []
                                (mapcat
                                 (fn [ctor-name]
                                   (let [ctor (env/lookup! (:env @ctx) ctor-name)
                                         type (u/instantiate-forall ctx (u/infer-type ctx (e/const' ctor-name levels)) params)
                                         [fields _] (u/forall-telescope ctx type (.numFields ctor))
                                         ctor-app (u/app (e/const' ctor-name levels) (concat params fields))
                                         [subst binders] (specialize-binders ctx binders discr ctor-app fields)]
                                     (go (u/replace-fvars lhs subst) (u/replace-fvars rhs subst)
                                         binders (inc depth)))))
                                (.ctors ind)))))
                    [{:lhs lhs :rhs rhs :binders binders}]))))]
    (go lhs rhs binders 0)))

;; ── Non-recursive definitions: Lean Elab/PreDefinition/Eqns.lean getEqnsFor? → mkEqns declName #[]
;; (backward.eqns.nonrecursive, default true, v4.36.0). The unfold equation `f xs = body` is split
;; at every matcher with a free-variable discriminant (findMatchToSplit? with empty declNames),
;; through the matcher's splitter (Meta/Tactic/Split.lean applyMatchSplitter: each alternative
;; brings its fields and its overlap hypotheses, Meta/Match/MatchEqs.lean; substDiscrEqs replaces
;; the discriminant by the pattern), and the matcher application is rewritten with its equation
;; `m.eq_i` (Split.lean simpMatchTargetCore). Each leaf is saved (saveEqn) as `f.eq_<i>`.

(defn- expand-rhs
  "Lean Eqns.lean expand: zeta-reduce `let`s and drop metadata at the head of the RHS."
  [x]
  (loop [x x]
    (case (e/tag x)
      :let (recur (e/instantiate1 (e/let-body x) (e/let-value x)))
      :mdata (recur (e/mdata-expr x))
      x)))

(defn- fvar-id-set [x]
  (let [ids (volatile! #{})]
    (subst/map-expr-fvars (fn [id] (vswap! ids conj id) (e/fvar id)) x)
    @ids))

(defn- replace-subterm
  "Every occurrence of the closed term `target` in `x` replaced by `repl`."
  [x target repl]
  (if (= x target)
    repl
    (case (e/tag x)
      :app (let [f (replace-subterm (e/app-fn x) target repl)
                 a (replace-subterm (e/app-arg x) target repl)]
             (if (and (identical? f (e/app-fn x)) (identical? a (e/app-arg x))) x (e/app f a)))
      :lam (e/lam (e/lam-name x) (replace-subterm (e/lam-type x) target repl)
                  (replace-subterm (e/lam-body x) target repl) (e/lam-info x))
      :forall (e/forall' (e/forall-name x) (replace-subterm (e/forall-type x) target repl)
                         (replace-subterm (e/forall-body x) target repl) (e/forall-info x))
      :let (e/update-let x (replace-subterm (e/let-type x) target repl)
                         (replace-subterm (e/let-value x) target repl)
                         (replace-subterm (e/let-body x) target repl))
      :proj (e/proj (e/proj-type-name x) (e/proj-idx x) (replace-subterm (e/proj-struct x) target repl))
      :mdata (e/mdata (e/mdata-data x) (replace-subterm (e/mdata-expr x) target repl))
      x)))

(defn- head-beta [x]
  (let [[f args] (e/get-app-fn-args x)]
    (if (and (e/lam? f) (seq args)) (u/beta f args) x)))

(defn- open-binders
  "Open the leading Pi-binders of `t`, instantiating the first ones with `actuals` (nil = a
   fresh local with the binder's name). Returns [opened-locals body]."
  [ctx t actuals]
  (reduce (fn [[locals t] a]
            (let [t (u/whnf ctx t)
                  _ (when-not (e/forall? t)
                      (throw (ex-info "nonrec equations: binder expected" {:type t})))
                  x (or a (u/local-decl ctx (e/forall-name t) (e/forall-type t) (e/forall-info t)))]
              [(cond-> locals (nil? a) (conj x)) (e/instantiate1 (e/forall-body t) x)]))
          [[] t] actuals))

(defn- open-arrows
  "Open every remaining Pi-binder of `t` before its conclusion as a fresh local."
  [ctx t]
  (loop [t t locals []]
    (if (e/forall? t)
      (let [x (u/local-decl ctx (e/forall-name t) (e/forall-type t) (e/forall-info t))]
        (recur (e/instantiate1 (e/forall-body t) x) (conj locals x)))
      [locals t])))

(defn- alternative
  "Alternative `i` of the matcher application `m`: its fields, overlap hypotheses, discriminant
   patterns, the RHS the application reduces to, and the proof of that equation (nil when it is
   definitional: an alternative without overlap hypotheses reduces by iota). Overlapping
   alternatives use the matcher's equation `m.eq_i` (MatchEqs.lean, the splitter's overlap
   hypotheses), realized into the context's env."
  [ctx {:keys [matcher-name matcher-levels params motive alternatives matcher-info]} i]
  (let [{:keys [num-fields unit-thunk]} (nth (:alts matcher-info) i)
        n-fields (if unit-thunk 0 num-fields)
        overlapping? (seq (mi/overlaps-overlapping (:overlaps matcher-info) i))]
    (if-not overlapping?
      (let [ci (env/lookup! (:env @ctx) matcher-name)
            t (e/instantiate-level-params (.type ci) (zipmap (vec (.levelParams ci)) matcher-levels))
            n-discrs (:num-discrs matcher-info)
            [_ t] (open-binders ctx t (concat params [motive] (repeat n-discrs nil)))
            [_ t] (open-binders ctx t (take i alternatives))
            alt-type (e/forall-type (u/whnf ctx t))
            [fields concl] (open-binders ctx alt-type (repeat (if unit-thunk 1 n-fields) nil))
            fields (if unit-thunk [] fields)
            unit (e/const' (name/from-string "Unit.unit") [])]
        {:fields fields :guards []
         :patterns (vec (e/get-app-args concl))
         :rhs (u/beta (nth alternatives i) (if unit-thunk [unit] fields))
         :proof nil})
      (let [realize (requiring-resolve 'ansatz.tactic.match-eqns/realize-equations)
            env' (realize (:env @ctx) (name/->string matcher-name))
            _ (u/set-env! ctx env')
            eq-name (name/from-string (nth (get-in (env/get-extension env' :match-eqns {})
                                                   [(name/->string matcher-name) :eqn-names])
                                           i))
            eq-ci (env/lookup! env' eq-name)
            t (e/instantiate-level-params (.type eq-ci) (zipmap (vec (.levelParams eq-ci)) matcher-levels))
            [_ t] (open-binders ctx t (concat params [motive]))
            [fields t] (open-binders ctx t (repeat n-fields nil))
            [_ t] (open-binders ctx t alternatives)
            [guards concl] (open-arrows ctx t)
            [_ eq-args] (e/get-app-fn-args concl)
            [_ lhs-args] (e/get-app-fn-args (nth eq-args 1))
            np (count params)]
        {:fields fields :guards guards
         :patterns (subvec (vec lhs-args) (inc np) (+ 1 np (:num-discrs matcher-info)))
         :rhs (head-beta (nth eq-args 2))
         :proof (u/app (e/const' eq-name matcher-levels)
                       (concat params [motive] fields alternatives guards))}))))

(defn- rebind
  "Apply the discriminant substitution `sigma` to the leaf's binders: Lean substDiscrEqs/substCore
   keeps the binders independent of an eliminated discriminant in place, after them the new
   fields and overlap hypotheses, and reintroduces the dependents last. A binder whose type
   changes is replaced by a fresh local of the substituted type. Returns [binders sigma']."
  [ctx binders fields guards sigma]
  (let [eliminated (set (keys sigma))
        kept (vec (remove #(contains? eliminated (e/fvar-id %)) binders))
        depends? (fn [deps x] (some deps (fvar-id-set (:type (u/decl ctx x)))))
        [independent dependent]
        (reduce (fn [[ind dep deps] x]
                  (if (depends? deps x)
                    [ind (conj dep x) (conj deps (e/fvar-id x))]
                    [(conj ind x) dep deps]))
                [[] [] eliminated] kept)
        fields (vec (remove #(contains? eliminated (e/fvar-id %)) fields))]
    (reduce (fn [[out sigma] x]
              (let [d (u/decl ctx x)
                    type (subst/apply sigma (:type d))]
                (if (= type (:type d))
                  [(conj out x) sigma]
                  (let [x' (u/local-decl-preserving-name ctx d type)]
                    [(conj out x') (assoc sigma (e/fvar-id x) x')]))))
            [[] sigma] (concat independent fields guards dependent))))

(defn- split-alternative
  "One subgoal of Split.splitMatch for alternative `i`, or nil when its discriminants cannot be
   substituted (Lean would generalize them; such a matcher is left unsplit)."
  [ctx {:keys [lhs rhs binders steps]} matcher i]
  (let [{:keys [fields guards patterns] alt-rhs :rhs proof :proof} (alternative ctx matcher i)
        field-ids (set (map e/fvar-id fields))
        binder-ids (set (map e/fvar-id binders))
        ;; Cases.unifyEqs on `discr = pattern`: a pattern variable is the discriminant itself;
        ;; otherwise the discriminant is replaced by the pattern
        sigma (reduce (fn [sigma [d p]]
                        (let [p (subst/apply sigma p)]
                          (cond
                            (nil? sigma) nil
                            (not (and (e/fvar? d) (contains? binder-ids (e/fvar-id d))
                                      (not (contains? sigma (e/fvar-id d))))) nil
                            (and (e/fvar? p) (contains? field-ids (e/fvar-id p))
                                 (not (contains? sigma (e/fvar-id p))))
                            (assoc sigma (e/fvar-id p) d)
                            (contains? (fvar-id-set p) (e/fvar-id d)) nil
                            :else (assoc sigma (e/fvar-id d) p))))
                      {} (map vector (:discrs matcher) patterns))]
    (when sigma
      (let [[binders sigma] (rebind ctx binders fields guards sigma)
            s #(subst/apply sigma %)
            app (s (u/app (e/const' (:matcher-name matcher) (:matcher-levels matcher))
                          (concat (:params matcher) [(:motive matcher)] (:discrs matcher)
                                  (:alternatives matcher))))
            before (s rhs)
            after (s alt-rhs)
            ;; an over-applied matcher: its extra arguments are applied to the alternative's
            ;; RHS and beta-reduced, as the rewritten target is (instantiateMVars/headBeta)
            extra (mapv s (:remaining matcher))
            rhs' (replace-subterm before (u/app app extra) (head-beta (u/app after extra)))]
        (when (not= rhs' before)
          {:lhs (s lhs) :rhs rhs' :binders binders :split? true
           :steps (cond-> (mapv (fn [step] (update-vals step s)) steps)
                    proof (conj {:app app :to after :proof (s proof) :before before}))})))))

(defn- nonrec-eqn-leaves
  "Lean mkEqnTypes with empty declNames: expandRHS?, simpMatch? on constructor discriminants,
   splitMatch? at the first matcher with a free-variable discriminant, saveEqn at the leaves."
  [ctx leaf]
  (letfn [(go [leaf depth]
              (check-depth! depth)
              (let [leaf (update leaf :rhs #(simp-match ctx (expand-rhs %) 0))]
                (loop [exceptions #{}]
                  (if-let [matcher (find-match-to-split? (:env @ctx) (:rhs leaf) [] exceptions)]
                    ;; Lean splitMatch?: a split that throws leaves this matcher unsplit
                    (let [alts (try (mapv #(split-alternative ctx leaf matcher %)
                                          (range (mi/num-alts (:matcher-info matcher))))
                                    (catch Exception _ nil))]
                      (if (and (seq alts) (every? some? alts))
                        (into [] (mapcat #(go % (inc depth))) alts)
                        (recur (conj exceptions (matcher-app/to-expr matcher)))))
                    [leaf]))))]
    (go leaf 0)))

(defn- leaf-theorem
  "saveEqn's statement `∀ binders, lhs = rhs` and its proof: `base` proves `lhs` equal to the
   original body at the leaf (by reflexivity: `lhs` unfolds definitionally to it, for a
   non-recursive definition); each matcher rewrite contributes `congrArg (fun z => C[z]) (m.eq_i …)`."
  [ctx {:keys [lhs rhs binders steps]} base]
  (let [alpha (u/infer-type ctx lhs)
        level (u/get-level ctx alpha)
        trans (fn [proof {:keys [app to before]} h]
                (let [z (u/local-decl ctx "z" (u/infer-type ctx app))
                      motive (u/mk-lambda-fvars ctx [z] (replace-subterm before app z))
                      za (u/infer-type ctx app)
                      congr (u/app (u/const' "congrArg" [(u/get-level ctx za) level])
                                   [za alpha app to motive h])]
                  (u/app (u/const' "Eq.trans" [level])
                         [alpha lhs before (replace-subterm before app to) proof congr])))
        proof (reduce (fn [p step] (trans p step (:proof step)))
                      (base ctx lhs) steps)]
    {:type (u/mk-forall-fvars ctx binders (u/app (u/const' "Eq" [level]) [alpha lhs rhs]))
     :value (u/mk-lambda-fvars ctx binders proof)}))

(defn split-equations
  "Lean Elab/PreDefinition/Eqns.lean mkEqns for `fn-name` whose unfold equation is
   `f xs = body` (`value` is `fun xs => body`): `f.eq_1 … f.eq_n`, one per leaf of splitting it at
   its matchers (mkEqnTypes). `base` (fn [ctx lhs] → proof of `lhs = body` at the leaf, up to
   definitional equality) starts each proof; nonrec-equations uses reflexivity, a well-founded
   definition its fixed-point equation. Returns {:env :names :leaves n}, or nil when no matcher
   splits and `always?` is false. Each theorem is kernel-checked."
  [environment fn-name value level-params {:keys [base always?]
                                           :or {base (fn [ctx lhs] (u/mk-eq-refl ctx lhs))}}]
  (let [ctx (u/context environment)
        lps (vec level-params)
        arity (loop [v value n 0] (if (e/lam? v) (recur (e/lam-body v) (inc n)) n))
        [xs body] (matcher-app/lambda-telescope ctx value arity)
        fconst (e/const' (name/from-string (str fn-name)) (mapv lvl/param lps))
        leaves (nonrec-eqn-leaves ctx {:lhs (u/app fconst xs) :rhs body :binders xs :steps []})]
    (when (or always? (some :split? leaves))
      (reduce (fn [{:keys [env names] :as acc} [i leaf]]
                (u/set-env! ctx env)
                (let [{:keys [type value]} (leaf-theorem ctx leaf base)
                      eq-name (name/from-string (str fn-name ".eq_" (inc i)))]
                  (assoc acc :env (env/check-constant env (env/mk-thm eq-name lps type value))
                         :names (conj names eq-name))))
              {:env (:env @ctx) :names [] :split? (boolean (some :split? leaves))}
              (map-indexed vector leaves)))))

(defn nonrec-equations
  "Lean getEqnsFor? for a non-recursive definition `fn-name` with value `value`
   (Elab/PreDefinition/Eqns.lean mkEqns declName #[]): `f.eq_1 … f.eq_n`, one per leaf of
   splitting the unfold equation at its matchers. Returns {:env :names}, or nil when no matcher
   splits (the caller keeps the single unfold equation `f.eq_1`). Each theorem is kernel-checked."
  [environment fn-name value & [level-params]]
  (split-equations environment fn-name value level-params {}))

;; ── Lazy realization (Lean Meta/Eqns.lean getEqnsFor?/alreadyGenerated?, realizeConst) ─────────
;; A non-recursive definition's equations are reserved names: addDecl creates none, and the first
;; request (simp [f], rw [f], grind [f], a use of `f.eq_<i>`) generates and registers them. Here
;; the request realizes them into the env it is given (the proof's), purely; they reach the
;; session env with the proof that uses them.

(defn mark-lazy-eqns
  "`env` recording that definition `n`'s equations are realized on request."
  [env n]
  (env/update-extension env :lazy-eqns #{} conj (name/->string (if (instance? ansatz.kernel.Name n) n (name/from-string (str n))))))

(defn lazy-eqns?
  [env n]
  (contains? (env/get-extension env :lazy-eqns #{})
             (name/->string (if (instance? ansatz.kernel.Name n) n (name/from-string (str n))))))

(defn should-generate-eqn-thms?
  "Lean Meta/Eqns.lean shouldGenerateEqnThms (with declFromEqLikeName's isSafeDefinition): a safe
   definition, not a matcher (MatchEqs.lean handles those), whose type is not a proposition. Any
   such definition in the env has equations on request, imported or not (getEqnsFor?)."
  [env n]
  (let [nm (if (instance? ansatz.kernel.Name n) n (name/from-string (str n)))
        ci ^ansatz.kernel.ConstantInfo (env/lookup env nm)]
    (boolean
     (and ci (.isDef ci) (zero? (.safety ci))
          (not (mi/is-matcher-core env (name/->string nm)))
          (not (meta/prop? (tc/mk-tc-state env) (.type ci)))))))

(defn eqns-realizable?
  "Whether `n`'s equations are realized on request: a definition this env realizes lazily (with
   its recorded :eqn-info when recursive), or any other definition shouldGenerateEqnThms? admits."
  [env n]
  (or (lazy-eqns? env n) (should-generate-eqn-thms? env n)))

;; ── Recursive definitions (Lean registerGetEqnsFn / registerGetUnfoldEqnFn) ──────────────────
;; Lean v4.36.0 creates no equation for a recursive definition either: Structural/Eqns.lean and
;; WF/Eqns.lean register getters (registerGetEqnsFn, registerGetUnfoldEqnFn) that build `f.eq_<i>`
;; and `f.eq_def` on request, from what the definition recorded (eqnInfoExt: the predefinition,
;; its recursion argument, …). Here a definition records its `:eqn-info` (data: the elaborated
;; body and what its compiler chose) and the compiler that produced it registers a generator for
;; that `:kind`; realization runs the generator on the requesting env.

(defonce ^:private eqn-generators
  ;; kind → {:eqns (fn [env n info] → {:env :added}) :unfold (fn [env n info] → {:env :added})}
  (atom {}))

(defn register-eqns-generator!
  "Lean registerGetEqnsFn/registerGetUnfoldEqnFn for definitions whose `:eqn-info` has `kind`.
   `:eqns` realizes the equations `f.eq_<i>` into the env it is given and registers their
   inventory (with any generation errors); `:unfold` realizes the unfold equation `f.eq_def`.
   Both return {:env env' :added [names of the declarations added]}."
  [kind {:keys [eqns unfold] :as fns}]
  (swap! eqn-generators assoc kind fns)
  kind)

(defn- name-str [n]
  (name/->string (if (instance? ansatz.kernel.Name n) n (name/from-string (str n)))))

(defn mark-eqn-info
  "`env` recording that recursive definition `n`'s equations are realized on request from `info`
   ({:kind k …}, read by the generator registered for k)."
  [env n info]
  (-> (mark-lazy-eqns env n)
      (env/update-extension :eqn-info {} assoc (name-str n) info)))

(defn eqn-info
  "The `:eqn-info` recorded for definition `n`, or nil."
  [env n]
  (get (env/get-extension env :eqn-info {}) (name-str n)))

(defn- generator [info]
  (or (get @eqn-generators (:kind info))
      (throw (ex-info "no equation generator registered" {:kind (:kind info)}))))

(defn- realize-recursive-eqns
  [environment nm info]
  (try
    ((:eqns (generator info)) environment nm info)
    (catch Exception ex
      {:env (inventory/register-eqn-thms
             environment nm []
             [(ex-info (str "failed to generate equational theorem for `" (name-str nm) "`\n" (ex-message ex))
                       {:kind :equation-generation-error :lemma (str (name-str nm) ".eq_1")} ex)])
       :added []})))

(defn- unfold-equation
  "Lean mkSimpleEqThm / mkEqns without a split: `f.eq_1 : ∀ xs, f xs = body`, by reflexivity."
  [environment fn-name value & [level-params]]
  (let [ctx (u/context environment)
        lps (vec level-params)
        arity (loop [v value n 0] (if (e/lam? v) (recur (e/lam-body v) (inc n)) n))
        [xs body] (matcher-app/lambda-telescope ctx value arity)
        lhs (u/app (e/const' (name/from-string (str fn-name)) (mapv lvl/param lps)) xs)
        alpha (u/infer-type ctx lhs)
        level (u/get-level ctx alpha)
        eq-name (name/from-string (str fn-name ".eq_1"))]
    {:env (env/check-constant environment
                              (env/mk-thm eq-name lps
                                          (u/mk-forall-fvars ctx xs (u/app (u/const' "Eq" [level]) [alpha lhs body]))
                                          (u/mk-lambda-fvars ctx xs (u/mk-eq-refl ctx lhs))))
     :names [eq-name]}))

(defn realize-eqns*
  "Realize definition `n`'s equations into `environment` (Lean getEqnsFor?): nothing when they are
   already registered or present (alreadyGenerated?: sequential `n.eq_1`, `n.eq_2`, …) or when `n`
   is not a lazily realized definition; otherwise the split equations (nonrec-equations) or, with
   no matcher to split, the unfold equation, registered as its inventory. Returns
   {:env env' :added [names of the declarations added]}. A generation failure is registered as
   the definition's equation error (get-eqns-for? reports it), as at definition time."
  [environment n]
  (let [nm (if (instance? ansatz.kernel.Name n) n (name/from-string (str n)))]
    (cond
      (not (eqns-realizable? environment nm)) {:env environment :added []}
      (some? (inventory/eqns-for environment nm)) {:env environment :added []}
      :else
      (if-let [existing (inventory/already-generated? environment nm)]
        {:env (inventory/register-eqn-thms environment nm existing []) :added []}
        (cond
          (eqn-info environment nm)
          (realize-recursive-eqns environment nm (eqn-info environment nm))
          ;; an imported recursive definition whose equations were not exported: Lean's structural
          ;; and WF getters build them from the definition's eqnInfoExt entry, which no export
          ;; carries; there is nothing to generate them from here
          (rec-ext/is-recursive-definition environment nm) {:env environment :added []}
          :else
          (let [ci (env/lookup! environment nm)
                lps (env/ci-level-params ci)
                value (.value ^ansatz.kernel.ConstantInfo ci)
                matchers-before (env/get-extension environment :match-eqns {})
                fn-name (name/->string nm)
              ;; Lean mkEqns: a matcher that cannot be split stays unsplit (splitMatch? tries the
              ;; next one), but an equation that cannot be proved is an error (mkEqnProof: "failed
              ;; to generate equational theorem"); there is no fallback to the unfold equation
                result (try (or (nonrec-equations environment fn-name value lps)
                                (unfold-equation environment fn-name value lps))
                            (catch Exception ex
                              {:error (ex-info (str "failed to generate equational theorem for `" fn-name "`\n"
                                                    (ex-message ex))
                                               {:kind :equation-generation-error
                                                :lemma (str fn-name ".eq_1")}
                                               ex)}))]
            (if-let [err (:error result)]
              {:env (inventory/register-eqn-thms environment nm [] [err]) :added []}
              (let [env' (:env result)
                    matchers (remove #(contains? matchers-before (key %)) (env/get-extension env' :match-eqns {}))
                    matcher-decls (mapcat (fn [[_ {:keys [eqn-names splitter-name congr-eqn-names]}]]
                                            (map name/from-string (concat eqn-names [splitter-name] congr-eqn-names)))
                                          matchers)]
                {:env (inventory/register-eqn-thms env' nm (:names result) [])
                 :added (vec (filter #(and (env/lookup env' %) (not (env/lookup environment %)))
                                     (concat matcher-decls (:names result))))}))))))))

(defn realize-eqns
  "`environment` with definition `n`'s equations realized (realize-eqns*)."
  [environment n]
  (:env (realize-eqns* environment n)))

(defn- simple-eq-thm
  "Lean mkSimpleEqThm: `name : ∀ xs, f xs = body` by reflexivity, for a non-recursive `f`."
  [environment fn-name value eq-name & [level-params]]
  (let [ctx (u/context environment)
        lps (vec level-params)
        arity (loop [v value n 0] (if (e/lam? v) (recur (e/lam-body v) (inc n)) n))
        [xs body] (matcher-app/lambda-telescope ctx value arity)
        lhs (u/app (e/const' (name/from-string (str fn-name)) (mapv lvl/param lps)) xs)
        alpha (u/infer-type ctx lhs)
        level (u/get-level ctx alpha)]
    (env/check-constant environment
                        (env/mk-thm eq-name lps
                                    (u/mk-forall-fvars ctx xs (u/app (u/const' "Eq" [level]) [alpha lhs body]))
                                    (u/mk-lambda-fvars ctx xs (u/mk-eq-refl ctx lhs))))))

(defn realize-unfold-eqn*
  "Lean getUnfoldEqnFor? declName nonRec: the unfold equation `f.eq_def` realized into
   `environment`: present already, or built by the recursive definition's generator; for a
   non-recursive definition only with `non-rec?` (mkSimpleEqThm, as the reserved-name action asks;
   the `unfold` tactic delta-reduces those instead). Returns {:env :added}; :added is empty when
   nothing was built."
  [environment n non-rec?]
  (let [nm (if (instance? ansatz.kernel.Name n) n (name/from-string (str n)))
        eq-def (name/mk-str nm "eq_def")
        none {:env environment :added []}]
    (cond
      (env/lookup environment eq-def) none
      (not (eqns-realizable? environment nm)) none
      :else
      (if-let [info (eqn-info environment nm)]
        (if-let [unfold (:unfold (generator info))]
          (unfold environment nm info)
          none)
        ;; an imported recursive definition without its exported `eq_def`: see realize-eqns*
        (if (and non-rec? (not (rec-ext/is-recursive-definition environment nm)))
          (let [ci (env/lookup! environment nm)]
            {:env (simple-eq-thm environment (name-str nm) (.value ^ansatz.kernel.ConstantInfo ci) eq-def
                                 (env/ci-level-params ci))
             :added [eq-def]})
          none)))))

(defn- funext-chain
  "`proof : ∀ xs, f xs = g xs` (as `(proof xs)` over the opened `xs`) turned into `f = g` by
   funext, innermost binder first (Lean getConstUnfoldEqnFor?: mkLambdaFVars, mkAppM funext)."
  [ctx xs proof]
  (reduce (fn [proof x]
            (let [h (u/mk-lambda-fvars ctx [x] proof)
                  ht (u/infer-type ctx h)
                  ;; ht = ∀ x, @Eq (β x) (f x) (g x)
                  [fv body] (let [fv (u/local-decl ctx (e/forall-name (u/whnf ctx ht)) (e/forall-type (u/whnf ctx ht)) :default)]
                              [fv (e/instantiate1 (e/forall-body (u/whnf ctx ht)) fv)])
                  [_ [bx fx gx]] (e/get-app-fn-args body)
                  alpha (u/infer-type ctx x)
                  beta (u/mk-lambda-fvars ctx [fv] bx)
                  f (u/mk-lambda-fvars ctx [fv] fx)
                  g (u/mk-lambda-fvars ctx [fv] gx)
                  ;; f/g are eta-expansions; take the function they apply when they are
                  [f g] (mapv (fn [l] (let [b (e/lam-body l)]
                                        (if (and (e/app? b) (= (e/app-arg b) (e/bvar 0))
                                                 (not (e/has-loose-bvars? (e/app-fn b))))
                                          (e/app-fn b) l)))
                              [f g])]
              (u/app (u/const' "funext" [(u/get-level ctx alpha) (u/get-level ctx bx)])
                     [alpha beta f g h])))
          proof (reverse xs)))

(defn realize-const-unfold-eqn*
  "Lean getConstUnfoldEqnFor? (Elab/PreDefinition/EqUnfold.lean): `f.eq_unfold : f = fun xs =>
   rhs`, from the unfold equation `f.eq_def : ∀ xs, f xs = rhs`, proved by reflexivity when the
   kernel accepts it and otherwise by funext over `f.eq_def`. (A well-founded definition of the
   fuel encoding spells its own unfold equation `f.eq_unfold`; its generator builds that.)
   Returns {:env :added}."
  [environment n]
  (let [nm (if (instance? ansatz.kernel.Name n) n (name/from-string (str n)))
        eq-unfold (name/mk-str nm "eq_unfold")]
    (if (env/lookup environment eq-unfold)
      {:env environment :added []}
      (let [{env1 :env added :added} (realize-unfold-eqn* environment nm true)
            eq-def (name/mk-str nm "eq_def")]
        (if-not (env/lookup env1 eq-def)
          {:env env1 :added added}
          (let [ctx (u/context env1)
                info ^ansatz.kernel.ConstantInfo (env/lookup! env1 eq-def)
                lps (env/ci-level-params info)
                [xs eqn] (u/forall-telescope ctx (.type info) (loop [t (.type info) k 0]
                                                                (if (e/forall? t) (recur (e/forall-body t) (inc k)) k)))
                [eq-head [alpha lhs rhs]] (e/get-app-fn-args eqn)
                f (e/get-app-fn lhs)
                level (first (e/const-levels eq-head))
                rhs-fn (u/mk-lambda-fvars ctx xs rhs)
                ftype (u/infer-type ctx f)
                flevel (u/get-level ctx ftype)
                type (u/app (u/const' "Eq" [flevel]) [ftype f rhs-fn])
                refl (u/app (u/const' "Eq.refl" [flevel]) [ftype f])
                env2 (try (env/check-constant env1 (env/mk-thm eq-unfold lps type refl))
                          (catch Exception _
                            (env/check-constant
                             env1 (env/mk-thm eq-unfold lps type
                                              (funext-chain ctx xs (u/app (e/const' eq-def (mapv lvl/param lps)) xs))))))]
            {:env env2 :added (conj (vec added) eq-unfold)}))))))

(def ^:dynamic *on-realized*
  "Where an elaboration's realized declarations go (Lean: realizeConst adds them to the CoreM
   environment of the command running the elaboration). Bound by the command — a tactic step, a
   theorem statement, a definition — to a fn of the added ConstantInfos; the elaborator realizes a
   reserved name into the env it elaborates in and reports the additions here. Unbound, an
   elaboration's realizations stay in its own env (`elaborate-in-context-with-env` returns it)."
  nil)

(defn add-realized-decls
  "`env` with the realized declarations `cis` it lacks (already checked where they were realized)."
  [env cis]
  (reduce (fn [env ^ansatz.kernel.ConstantInfo ci]
            (if (env/lookup env (.name ci)) env (env/add-constant env ci)))
          env cis))

(defn realize-reserved-name*
  "Lean's reserved-name actions for equation names (Meta/Eqns.lean, EqUnfold.lean, and
   Match/MatchEqs.lean for matchers), run when name resolution meets a reserved name that does
   not exist yet (ReservedNameAction.lean realizeGlobalName): `f.eq_<i>` → getEqnsFor? f,
   `f.eq_def` → getUnfoldEqnFor? f (nonRec := true), `f.eq_unfold` → getConstUnfoldEqnFor? f,
   `m.eq_<i>` / `m.splitter` of a matcher `m` → its equations. Only definitions whose equations
   this env realizes on request qualify. Returns {:env env' :added [names]} when `n` was realized
   (it is in env'), nil otherwise; a generation failure is recorded as the definition's equation
   error, and `n` stays unknown."
  [environment n]
  (let [s (str n)
        nm (name/from-string s)]
    (when-not (env/lookup environment nm)
      (when-let [[_ base suffix] (re-matches #"(.+)\.(eq_\d+|eq_def|eq_unfold|splitter)" s)]
        (let [base-nm (name/from-string base)
              result
              (cond
                (mi/is-matcher-core environment base)
                (when (re-matches #"eq_\d+|splitter" suffix)
                  (let [realize (requiring-resolve 'ansatz.tactic.match-eqns/realize-equations)
                        before (env/get-extension environment :match-eqns {})
                        env' (realize environment base)
                        {:keys [eqn-names splitter-name congr-eqn-names]} (get (env/get-extension env' :match-eqns {}) base)]
                    (when-not (contains? before base)
                      {:env env'
                       :added (vec (filter #(and (env/lookup env' %) (not (env/lookup environment %)))
                                           (map name/from-string (concat eqn-names [splitter-name] congr-eqn-names))))})))

                (not (eqns-realizable? environment base-nm)) nil
                (= suffix "eq_def") (realize-unfold-eqn* environment base-nm true)
                (= suffix "eq_unfold") (realize-const-unfold-eqn* environment base-nm)
                (re-matches #"eq_\d+" suffix) (realize-eqns* environment base-nm))]
          (when (and result (env/lookup (:env result) nm))
            result))))))

(defn- add-realized
  "`ps` with `result` ({:env :added}) of a realization: its env, and the added declarations
   recorded in `:realized-decls`, so a matcher split restarting from the session env carries
   them over."
  [ps {env' :env added :added}]
  (if (identical? env' (:env ps))
    ps
    (-> ps (assoc :env env') (update :realized-decls (fnil into []) added))))

(defn realize-requested
  "The proof state `ps` with the equations requested by `names` realized into its env: each name
   that is a lazily realized definition (Lean getEqnsFor?, e.g. a simp argument), or a reserved
   equation name that does not exist yet (`f.eq_<i>`, `f.eq_def`, `f.eq_unfold`, a matcher's
   `m.eq_<i>`; Lean realizeGlobalName → the reserved-name action, realize-reserved-name*). The new
   declarations go to `:realized-decls`, so a matcher split restarting from the session env
   carries them over."
  [ps names]
  (reduce (fn [ps n]
            (let [n (str n)
                  n (if (.startsWith ^String n "@") (subs n 1) n)
                  env (:env ps)]
              (cond
                (eqns-realizable? env n) (add-realized ps (realize-eqns* env n))
                (re-find #"\.(eq_\d+|eq_def|eq_unfold|splitter)$" n)
                (if-let [r (realize-reserved-name* env n)] (add-realized ps r) ps)
                :else ps)))
          ps (distinct names)))

(defn realize-unfold-requested
  "`ps` with the unfold equations `f.eq_def` of the recursive definitions named in `names`
   realized (Lean `unfold f` → Meta.unfold → getUnfoldEqnFor? f; a non-recursive definition is
   delta-reduced instead)."
  [ps names]
  (reduce (fn [ps n]
            (let [n (str n)]
              (if (and (lazy-eqns? (:env ps) n) (eqn-info (:env ps) n))
                (add-realized ps (realize-unfold-eqn* (:env ps) n false))
                ps)))
          ps (distinct names)))
