(ns ansatz.elab.structural
  "Lean/Elab/PreDefinition/Structural/BRecOn.lean: replace recursive applications
   using the `below` dictionary, transporting it through matcher alternatives."
  (:require [ansatz.kernel.expr :as e]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.name :as name]
            [ansatz.kernel.tc :as tc]
            [ansatz.meta.constructions.util :as u]
            [ansatz.meta.match.matcher-app :as matcher-app]
            [ansatz.meta.match.matcher-info :as mi]))

(defn- contains-self? [self-id expr]
  (case (e/tag expr)
    :fvar (= self-id (e/fvar-id expr))
    :app (or (contains-self? self-id (e/app-fn expr))
             (contains-self? self-id (e/app-arg expr)))
    :lam (or (contains-self? self-id (e/lam-type expr))
             (contains-self? self-id (e/lam-body expr)))
    :forall (or (contains-self? self-id (e/forall-type expr))
                (contains-self? self-id (e/forall-body expr)))
    :let (or (contains-self? self-id (e/let-type expr))
             (contains-self? self-id (e/let-value expr))
             (contains-self? self-id (e/let-body expr)))
    :proj (contains-self? self-id (e/proj-struct expr))
    :mdata (contains-self? self-id (e/mdata-expr expr))
    false))

(defn- self-call-args [self-id expr]
  (let [seen (java.util.IdentityHashMap.)
        calls (transient [])]
    (letfn [(visit [expr]
              (when (and (e/has-fvar-flag expr)
                         (nil? (.put seen expr true)))
                (case (e/tag expr)
                  :app (let [[head args] (e/get-app-fn-args expr)]
                         (if (and (e/fvar? head) (= self-id (e/fvar-id head)))
                           (do (conj! calls args) (doseq [arg args] (visit arg)))
                           (do (visit (e/app-fn expr)) (visit (e/app-arg expr)))))
                  :lam (do (visit (e/lam-type expr)) (visit (e/lam-body expr)))
                  :forall (do (visit (e/forall-type expr)) (visit (e/forall-body expr)))
                  :let (do (visit (e/let-type expr)) (visit (e/let-value expr))
                           (visit (e/let-body expr)))
                  :proj (visit (e/proj-struct expr))
                  :mdata (visit (e/mdata-expr expr))
                  nil)))]
      (visit expr))
    (persistent! calls)))

(defn- expr-fvar-ids [expr]
  (if-not (e/has-fvar-flag expr)
    #{}
    (case (e/tag expr)
      :fvar #{(e/fvar-id expr)}
      :app (into (expr-fvar-ids (e/app-fn expr)) (expr-fvar-ids (e/app-arg expr)))
      :lam (into (expr-fvar-ids (e/lam-type expr)) (expr-fvar-ids (e/lam-body expr)))
      :forall (into (expr-fvar-ids (e/forall-type expr)) (expr-fvar-ids (e/forall-body expr)))
      :let (into (expr-fvar-ids (e/let-type expr))
                 (concat (expr-fvar-ids (e/let-value expr))
                         (expr-fvar-ids (e/let-body expr))))
      :proj (expr-fvar-ids (e/proj-struct expr))
      :mdata (expr-fvar-ids (e/mdata-expr expr))
      #{})))

(defn- fixed-parameter-positions [ctx self-id xs body arity rec-pos index-positions]
  (let [calls (self-call-args self-id body)
        excluded (set (conj index-positions rec-pos))
        unchanged? (fn [i]
                     (every? (fn [args]
                               (and (< i (count args))
                                    (try (tc/is-def-eq @ctx (nth args i) (nth xs i))
                                         (catch Exception _ false))))
                             calls))
        initial (set (filter #(and (not (excluded %)) (unchanged? %)) (range arity)))]
    ;; Lean FixedParamPerms.erase: changing the major or an index also erases
    ;; every fixed parameter whose type depends on it, transitively.
    (loop [fixed initial]
      (let [varying-ids (set (map #(e/fvar-id (nth xs %))
                                  (remove fixed (range arity))))
            fixed' (set (remove (fn [i]
                                  (some varying-ids
                                        (expr-fvar-ids (u/infer-type ctx (nth xs i)))))
                                fixed))]
        (if (= fixed fixed') fixed (recur fixed'))))))

(def ^:private ^:dynamic *let-values*
  "fvar-id → value of the let-bound locals opened by replace-rec-apps (Lean keeps let
   declarations and zeta-reduces the recursive argument in toBelowAux)."
  {})

(defn- zeta
  "Lean zetaReduce on the recursive argument: substitute every let-bound local (also at
   application heads) and beta-reduce the head."
  [x]
  (let [x (loop [x x n (count *let-values*)]
            (let [x' (reduce (fn [x [id v]] (e/instantiate1 (e/abstract1 x id) v)) x *let-values*)]
              (if (or (= x' x) (neg? n)) x' (recur x' (dec n)))))
        [f args] (e/get-app-fn-args x)]
    (if (e/lam? f) (u/beta f args) x)))

(def ^:private ^:dynamic *motives*
  "The block's motives: a dictionary entry whose type is a motive application is a function
   RESULT, never searched for a recursive call (Lean searches the dictionary at fresh motive
   locals, BRecOn.lean toBelow)."
  #{})

(defn- to-below [ctx motive below target-args]
  (let [raw-type (u/infer-type ctx below)
        [raw-head raw-args] (e/get-app-fn-args raw-type)
        type (u/whnf ctx raw-type)
        [head args] (e/get-app-fn-args type)
        head-name (when (e/const? head) (str (e/const-name head)))]
    (cond
      (and (= raw-head motive) (= (count target-args) (count raw-args))
           (every? true? (map #(tc/is-def-eq @ctx %1 (zeta %2)) raw-args target-args)))
      below

      (contains? *motives* raw-head) nil

      (and (#{"PProd" "And"} head-name) (= 2 (count args)))
      (or (to-below ctx motive (e/proj (name/from-string head-name) 0 below) target-args)
          (to-below ctx motive (e/proj (name/from-string head-name) 1 below) target-args))

      ;; BRecOn.lean toBelowAux: a reflexive field's dictionary `(a : A) → PProd …` is
      ;; instantiated with the trailing arguments of the recursive argument (`k 0`)
      ;; (a candidate whose domain does not fit the arguments is a miss, not an error)
      (e/forall? type)
      (let [n (loop [t type n 0] (if (e/forall? t) (recur (e/forall-body t) (inc n)) n))
            arg-args (vec (e/get-app-args (zeta (peek target-args))))]
        (when (>= (count arg-args) n)
          (try (to-below ctx motive (u/app below (subvec arg-args (- (count arg-args) n))) target-args)
               (catch Exception _ nil))))

      :else nil)))

(defn- replace-rec-apps*
  "Lean replaceRecApps over the functions of a block: `selves` maps each function's temporary
   local to {:rec-pos :index-positions :arity :fixed-args :motive :proj}; a call is read from
   `below` at the callee's motive, and `:proj` (when present) selects the callee's component of
   a packed motive (BRecOn.lean toBelow's search through the PProdN packing)."
  [ctx environment selves below expr]
  (binding [*motives* (into *motives* (map :motive (vals selves)))]
    (letfn [(loop-expr [below expr]
              (if-not (some #(contains-self? % expr) (keys selves))
                expr
                (case (e/tag expr)
                  :app
                  (let [[head args] (e/get-app-fn-args expr)]
                    (if-let [{:keys [rec-pos index-positions arity fixed-args motive proj]}
                             (and (e/fvar? head) (get selves (e/fvar-id head)))]
                      (let [arg (nth args rec-pos nil)
                            _ (when-not (and arg (<= arity (count args)))
                                (throw (ex-info "Recursive call has too few arguments"
                                                {:rec-pos rec-pos :application expr})))
                            arg (loop-expr below arg)
                            index-args (mapv #(loop-expr below (nth args %)) index-positions)
                            value (to-below ctx motive below (conj index-args arg))]
                        (when-not value
                          (throw (ex-info "Cannot find recursive argument in below dictionary"
                                          {:kind :non-structural-recursion :argument arg
                                           :below-type (u/whnf ctx (u/infer-type ctx below))
                                           :motive motive})))
                        (doseq [[i fixed] fixed-args]
                          (when-not (tc/is-def-eq @ctx (nth args i) fixed)
                            (throw (ex-info "Recursive call changes an inductive parameter"
                                            {:kind :non-structural-recursion :position i}))))
                        (u/app (if proj (proj value) value)
                               (mapv #(loop-expr below %)
                                     (concat (keep-indexed (fn [i x]
                                                             (when (and (not= i rec-pos)
                                                                        (not (some #{i} index-positions))
                                                                        (not (contains? fixed-args i))) x))
                                                           (subvec args 0 arity))
                                             (subvec args arity)))))
                      (if-let [app (matcher-app/match-matcher-app? environment expr)]
                        (if-let [app' (matcher-app/add-arg? ctx app below)]
                          (let [counts (mi/alt-num-params (:matcher-info app'))
                                alts (mapv
                                      (fn [alt count]
                                        (let [[xs body] (matcher-app/lambda-telescope ctx alt (inc count))
                                              below-alt (peek xs)]
                                          (u/mk-lambda-fvars ctx xs (loop-expr below-alt body))))
                                      (:alternatives app') counts)]
                            (matcher-app/to-expr (assoc app' :alternatives alts)))
                          (u/app (loop-expr below head) (mapv #(loop-expr below %) args)))
                        (u/app (loop-expr below head) (mapv #(loop-expr below %) args)))))

                  :lam (let [type (loop-expr below (e/lam-type expr))
                             x (u/local-decl ctx (e/lam-name expr) type (e/lam-info expr))]
                         (u/mk-lambda-fvars ctx [x]
                                            (loop-expr below (e/instantiate1 (e/lam-body expr) x))))
                  :forall (let [type (loop-expr below (e/forall-type expr))
                                x (u/local-decl ctx (e/forall-name expr) type (e/forall-info expr))]
                            (u/mk-forall-fvars ctx [x]
                                               (loop-expr below (e/instantiate1 (e/forall-body expr) x))))
                  :proj (e/proj (e/proj-type-name expr) (e/proj-idx expr)
                                (loop-expr below (e/proj-struct expr)))
                  :let (let [type (loop-expr below (e/let-type expr))
                             value (loop-expr below (e/let-value expr))
                             x (u/local-decl ctx (e/let-name expr) type)
                             body (binding [*let-values* (assoc *let-values* (e/fvar-id x) value)]
                                    (loop-expr below (e/instantiate1 (e/let-body expr) x)))]
                         (e/update-let expr type value
                                       (e/abstract1 body (e/fvar-id x))))
                  :mdata (e/mdata (e/mdata-data expr) (loop-expr below (e/mdata-expr expr)))
                  (throw (ex-info "Unsupported recursive expression form"
                                  {:tag (e/tag expr)})))))]
      (loop-expr below expr))))

(defn replace-rec-apps
  "Lean replaceRecApps for one structurally recursive function. `self-id` is a
   temporary local, `below` has type `I.below motive major`, and `rec-pos` is
   the function argument chosen for structural recursion."
  [ctx environment self-id rec-pos index-positions arity fixed-args motive below expr]
  (replace-rec-apps* ctx environment
                     {self-id {:rec-pos rec-pos :index-positions index-positions :arity arity
                               :fixed-args fixed-args :motive motive}}
                     below expr))

(defn compile-recursive-match
  "Compile a recursive predefinition with `I.brecOn`. The source lambda has
   one local `self-id`, removed from the result. The matched argument occupies
   `rec-pos`; other varying arguments are carried by the brecOn motive."
  [environment source self-type self-id rec-pos arity]
  (let [ctx (u/context environment)
        [xs body] (matcher-app/lambda-telescope ctx source arity)
        _ (swap! (:next-id @ctx) max self-id)
        arg (nth xs rec-pos)
        arg-type (u/infer-type ctx arg)
        result-type (u/instantiate-forall ctx self-type xs)
        [head ind-args] (e/get-app-fn-args arg-type)
        ind-name (e/const-name head)
        ind-info (env/lookup! environment ind-name)
        num-params (.numParams ind-info)
        params (subvec ind-args 0 num-params)
        indices (subvec ind-args num-params)
        _ (when-not (and (every? e/fvar? indices)
                         (= (count indices) (count (distinct indices)))
                         (every? (set xs) indices))
            (throw (ex-info "Indexed recursive argument requires distinct parameter indices"
                            {:kind :unsupported-structural-indices :argument arg-type})))
        index-positions (mapv #(.indexOf ^java.util.List xs %) indices)
        ;; Lean FixedParams: arguments unchanged at every recursive call stay
        ;; outside the motive, except indices/major and their dependents.
        fixed-positions (fixed-parameter-positions ctx self-id xs body arity
                                                   rec-pos index-positions)
        ind-param-positions (set (keep-indexed (fn [i x]
                                                 (when (some #{x} params) i)) xs))
        _ (when-not (every? fixed-positions ind-param-positions)
            (throw (ex-info "Recursive call changes an inductive parameter"
                            {:kind :non-structural-recursion})))
        fixed-args (into {} (map (fn [i] [i (nth xs i)]) fixed-positions))
        varying (vec (keep-indexed (fn [i x]
                                     (when (and (not= i rec-pos)
                                                (not (some #{i} index-positions))
                                                (not (contains? fixed-args i))) x)) xs))
        levels (vec (e/const-levels head))
        motive-body (u/mk-forall-fvars ctx varying result-type)
        motive-level (u/get-level ctx motive-body)
        motive (u/mk-lambda-fvars ctx (conj indices arg) motive-body)
        ;; A nested or mutual type's brecOn takes one motive per type of its group (and per
        ;; nested occurrence): the recursion's own, and for the others, as Lean does for types
        ;; no function recurses on, `fun … => PUnit` with the functional `fun … => PUnit.unit`.
        rec-ci (env/lookup! environment (name/mk-str ind-name "rec"))
        n-motives (.numMotives rec-ci)
        own (.indexOf ^java.util.List (vec (.all ind-info)) ind-name)
        brec-head (u/app (e/const' (name/mk-str ind-name "brecOn") (into [motive-level] levels)) params)
        motive-types (let [[ms _] (u/forall-telescope ctx (u/infer-type ctx brec-head) n-motives)]
                       (mapv #(u/infer-type ctx %) ms))
        ;; Lean PProdN.pack on no components: True at universe zero, else PUnit
        prop? (ansatz.kernel.level/level-zero? motive-level)
        unit (if prop? (u/const' "True" []) (u/const' "PUnit" [motive-level]))
        motives (mapv (fn [i t] (if (= i own) motive
                                    (let [[ys _] (u/forall-telescope ctx t)] (u/mk-lambda-fvars ctx ys unit))))
                      (range n-motives) motive-types)
        below-type (u/app (e/const' (name/mk-str ind-name "below")
                                    (into [motive-level] levels))
                          (concat params motives indices [arg]))
        below (u/local-decl ctx "below" below-type)
        transformed (replace-rec-apps ctx environment self-id rec-pos index-positions arity fixed-args
                                      motive below body)
        functional (u/mk-lambda-fvars ctx (into (conj indices arg below) varying) transformed)
        ;; the functionals' types, once the motives and the major are supplied
        f-types (let [[fs _] (u/forall-telescope ctx (u/infer-type ctx (u/app brec-head (concat motives indices [arg]))) n-motives)]
                  (mapv #(u/infer-type ctx %) fs))
        functionals (mapv (fn [i t]
                            (if (= i own) functional
                                (let [[ys _] (u/forall-telescope ctx t)]
                                  (u/mk-lambda-fvars ctx ys (if prop? (u/const' "True.intro" [])
                                                                (u/const' "PUnit.unit" [motive-level]))))))
                          (range n-motives) f-types)
        value (u/app brec-head (concat motives indices [arg] functionals))
        value (u/app value varying)]
    (u/mk-lambda-fvars ctx xs value)))

(defn- block-name
  "The name of motive `j`'s `suffix` declaration (`below`/`brecOn`) of the block rooted at
   `all`: a type of the block, or the root's `suffix_k` for a nested auxiliary."
  [all j suffix]
  (if (< j (count all))
    (name/mk-str (nth all j) suffix)
    (name/mk-str (first all) (str suffix "_" (inc (- j (count all)))))))

(defn- pprod-n
  "Meta/PProdN.lean pack/mk/proj over `lvl`, the level of every component: `t₁ ×' (t₂ ×' t₃)`
   with no trailing unit (the identity for one component), `And`/`And.intro` when `lvl` is 0."
  [lvl]
  (let [prop? (ansatz.kernel.level/level-zero? lvl)
        [ty ctor nm] (if prop? ["And" "And.intro" "And"] ["PProd" "PProd.mk" "PProd"])
        lvls (if prop? [] [lvl lvl])]
    {:pack (fn pack [ts]
             (if (= 1 (count ts)) (first ts)
                 (u/app (u/const' ty lvls) [(first ts) (pack (rest ts))])))
     :mk (fn mk [ts xs]
           (if (= 1 (count xs)) (first xs)
               (let [rest-t (reduce (fn [acc t] (u/app (u/const' ty lvls) [t acc]))
                                    (last ts) (reverse (butlast (rest ts))))]
                 (u/app (u/const' ctor lvls) [(first ts) rest-t (first xs) (mk (rest ts) (rest xs))]))))
     :proj (fn [n i x]
             (let [x (nth (iterate #(e/proj (name/from-string nm) 1 %) x) i)]
               (if (< (inc i) n) (e/proj (name/from-string nm) 0 x) x)))}))

(defn compile-mutual-recursive-match
  "Lean Structural (mutual): compile the functions of a mutual block, each structurally
   recursive on one argument whose type is a type (or nested auxiliary) of one inductive
   group. Every function becomes its type's `brecOn` (or `brecOn_k`) applied to the SAME
   motives and functionals; a call to any function of the block is read from the `below`
   dictionary at the callee's motive. `fns` is a vector of {:source :self-type :self-id
   :rec-pos :arity}; every source mentions the block's functions as the locals :self-id.
   Returns the closed values, in order."
  [environment fns]
  (let [ctx (u/context environment)
        _ (swap! (:next-id @ctx) max (apply max (map :self-id fns)))
        opened (mapv (fn [{:keys [source self-type rec-pos arity] :as f}]
                       (let [[xs body] (matcher-app/lambda-telescope ctx source arity)
                             arg (nth xs rec-pos)
                             arg-type (u/whnf ctx (u/infer-type ctx arg))
                             [head ind-args] (e/get-app-fn-args arg-type)]
                         (when-not (e/const? head)
                           (throw (ex-info "Mutual structural recursion needs an inductive argument"
                                           {:kind :non-structural-recursion :argument arg-type})))
                         (assoc f :xs xs :body body :arg arg :arg-type arg-type :head head :ind-args ind-args
                                :result-type (u/instantiate-forall ctx self-type xs)
                                :varying (vec (keep-indexed (fn [i x] (when (not= i rec-pos) x)) xs)))))
                     fns)
        ;; the block: the first argument type that is a type of a group whose motives cover
        ;; every function's argument type (a nested auxiliary such as `List Rose` is covered
        ;; by `Rose`'s motives)
        motive-majors
        (fn [{:keys [head ind-args]}]
          (let [ind (env/lookup environment (e/const-name head))]
            (when (and ind (.isInduct ind) (zero? (.numIndices ind)))
              (let [root (first (.all ind))
                    root-ind (env/lookup! environment root)
                    np (.numParams root-ind)
                    rec (env/lookup! environment (name/mk-str root "rec"))
                    levels (vec (e/const-levels head))
                    rec-levels (cond->> levels (> (count (.levelParams rec)) (count levels)) (into [ansatz.kernel.level/zero]))
                    t (u/instantiate-forall ctx (e/instantiate-level-params (.type rec) (zipmap (.levelParams rec) rec-levels))
                                            (subvec ind-args 0 np))
                    [ms _] (u/forall-telescope ctx t (.numMotives rec))]
                {:root root :all (vec (.all root-ind)) :params (subvec ind-args 0 np) :levels levels
                 :majors (mapv (fn [m] (let [[ys _] (u/forall-telescope ctx (u/infer-type ctx m))]
                                         (u/infer-type ctx (peek ys))))
                               ms)}))))
        motive-of (fn [{:keys [majors]} f]
                    (first (keep-indexed (fn [j t] (when (tc/is-def-eq @ctx t (:arg-type f)) j)) majors)))
        block (some (fn [f] (when-let [b (motive-majors f)]
                              (when (every? #(motive-of b %) opened) b)))
                    opened)
        _ (when-not block
            (throw (ex-info "The functions of a mutual block must recurse over the types of one inductive group"
                            {:kind :non-structural-recursion :types (mapv :arg-type opened)})))
        {:keys [all params levels majors]} block
        n-motives (count majors)
        js (mapv #(motive-of block %) opened)
        motive-bodies (mapv (fn [{:keys [varying result-type]}] (u/mk-forall-fvars ctx varying result-type)) opened)
        motive-level (u/get-level ctx (first motive-bodies))
        _ (when-not (every? #(tc/is-def-eq @ctx (e/sort' motive-level) (e/sort' (u/get-level ctx %))) motive-bodies)
            (throw (ex-info "The functions of a mutual block must return types of one universe"
                            {:kind :non-structural-recursion})))
        ;; Lean Structural Positions: the functions recursing over one type share its motive,
        ;; the PProdN packing of their motives (BRecOn.lean mkBRecOnConst, packLambdas); a
        ;; function is its component of the brecOn (mkBRecOnApp, PProdN.proj)
        groups (reduce (fn [g [i j]] (update g j (fnil conj []) i)) (sorted-map) (map-indexed vector js))
        packing (pprod-n motive-level)
        _ (when (and (some #(< 1 (count %)) (vals groups))
                     (not (tc/is-def-eq @ctx (e/sort' motive-level)
                                        (u/infer-type ctx ((:pack packing) [(first motive-bodies) (first motive-bodies)])))))
            (throw (ex-info (str "failed to infer structural recursion: brecOn is type incorrect: the motive "
                                 "packing the functions over one type lives in a larger universe than "
                                 "their codomain (Lean packs them with PProd)")
                            {:kind :non-structural-recursion :level motive-level})))
        fn-motives (mapv (fn [f mb] (u/mk-lambda-fvars ctx [(:arg f)] mb)) opened motive-bodies)
        own-motive (into {} (map (fn [[j is]]
                                   (let [x (u/local-decl ctx "x" (:arg-type (nth opened (first is))))]
                                     [j (u/mk-lambda-fvars ctx [x] ((:pack packing) (mapv #(u/beta (fn-motives %) [x]) is)))]))
                                 groups))
        brec-head (fn [j] (u/app (e/const' (block-name all j "brecOn") (into [motive-level] levels)) params))
        prop? (ansatz.kernel.level/level-zero? motive-level)
        unit (if prop? (u/const' "True" []) (u/const' "PUnit" [motive-level]))
        motive-types (let [[ms _] (u/forall-telescope ctx (u/infer-type ctx (brec-head 0)) n-motives)]
                       (mapv #(u/infer-type ctx %) ms))
        motives (mapv (fn [j t] (or (own-motive j)
                                    (let [[ys _] (u/forall-telescope ctx t)] (u/mk-lambda-fvars ctx ys unit))))
                      (range n-motives) motive-types)
        position (fn [i] (let [is (get groups (nth js i))] [(count is) (.indexOf ^java.util.List is i)]))
        selves (into {} (map-indexed
                         (fn [i f]
                           (let [[n k] (position i)]
                             [(:self-id f) (cond-> {:rec-pos (:rec-pos f) :index-positions [] :arity (:arity f)
                                                    :fixed-args {} :motive (nth motives (nth js i))}
                                             (< 1 n) (assoc :proj #((:proj packing) n k %)))]))
                         opened))
        own-functional*
        (fn [selves]
          (let [below-of (fn [j x] (u/local-decl ctx "below" (u/app (e/const' (block-name all j "below") (into [motive-level] levels))
                                                                    (concat params motives [x]))))
                fn-functional (fn [j f]
                                (let [below (below-of j (:arg f))
                                      transformed (replace-rec-apps* ctx environment selves below (:body f))]
                                  (u/mk-lambda-fvars ctx (into [(:arg f) below] (:varying f)) transformed)))]
            (into {} (map (fn [[j is]]
                            (let [x (u/local-decl ctx "x" (:arg-type (nth opened (first is))))
                                  below (below-of j x)]
                              [j (u/mk-lambda-fvars ctx [x below]
                                                    ((:mk packing) (mapv #(u/beta (fn-motives %) [x]) is)
                                                                   (mapv #(u/beta (fn-functional j (nth opened %)) [x below]) is)))]))
                          groups))))
        own-functional (binding [*motives* (set motives)] (own-functional* selves))
        f-types (let [f0 (first opened)
                      [fs _] (u/forall-telescope ctx (u/infer-type ctx (u/app (brec-head (first js))
                                                                              (conj motives (:arg f0))))
                                                 n-motives)]
                  (mapv #(u/infer-type ctx %) fs))
        functionals (mapv (fn [j t]
                            (or (own-functional j)
                                (let [[ys _] (u/forall-telescope ctx t)]
                                  (u/mk-lambda-fvars ctx ys (if prop? (u/const' "True.intro" [])
                                                                (u/const' "PUnit.unit" [motive-level]))))))
                          (range n-motives) f-types)]
    (vec (map-indexed
          (fn [i f]
            (let [[n k] (position i)]
              (u/mk-lambda-fvars ctx (:xs f)
                                 (u/app ((:proj packing) n k (u/app (brec-head (nth js i)) (concat motives [(:arg f)] functionals)))
                                        (:varying f)))))
          opened))))
