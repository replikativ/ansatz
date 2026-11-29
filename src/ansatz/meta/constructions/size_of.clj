(ns ansatz.meta.constructions.size-of
  "Lean v4.36.0 Meta/SizeOf.lean: `mkSizeOfFn` (`T._sizeOf_1`; for a mutual or nested block one
   `root._sizeOf_i` per motive), `mkSizeOfInstances` (`T._sizeOf_inst` for each type of the block,
   registered as an instance) and `mkSizeOfSpecTheorem` (`C.sizeOf_spec`, by `Eq.refl`, or for a
   nested field through the auxiliary lemma `root._sizeOf_k_eq`). Nested containers supported:
   single, unindexed, non-reflexive (block-supported!).

   A field contributes `sizeOf field` through instance synthesis, with a local `[SizeOf p]`
   dictionary for every parameter `p` that is a type (mkLocalInstances); a recursive field
   contributes its induction hypothesis in `_sizeOf_1`; a higher-order field is ignored unless
   its domains are `Unit` (ignoreField). Lean's synthesis always succeeds through the low-priority
   `instSizeOfDefault`; an environment without it fails here before anything is installed. The
   result is a new env or an exception, never a partial one.

   A field type's inductive whose instance a smaller environment omits (the bundled Init tier
   has no `Option._sizeOf_inst` or `Bool._sizeOf_inst`) would otherwise resolve to the zero-valued
   default, where Lean's Init has the generated instance: such an inductive gets the same
   construction first (Lean generates those Init instances with this algorithm too)."
  (:require [ansatz.meta.constructions.util :as u]
            [ansatz.kernel.expr :as e]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.name :as name]
            [ansatz.kernel.level :as lvl]
            [ansatz.kernel.tc :as tc]
            [ansatz.tactic.instance :as inst]))

(def ^:private nat (u/const' "Nat" []))

(defn- size-of-class [ctx ty] (u/app (u/const' "SizeOf" [(u/get-level ctx ty)]) [ty]))

(defn- synthesize! [ctx goal]
  (let [env (:env @ctx)]
    (or (inst/synthesize* @ctx env (inst/index-for env) goal 0)
        (throw (ex-info (str "failed to synthesize " (e/->string goal))
                        {:kind :size-of :goal goal})))))

(defn- mk-size-of
  "mkAppM ``SizeOf.sizeOf #[x]."
  [ctx x]
  (let [ty (u/infer-type ctx x)]
    (u/app (u/const' "SizeOf.sizeOf" [(u/get-level ctx ty)])
           [ty (synthesize! ctx (size-of-class ctx ty)) x])))

(defn- mk-add
  "AppBuilder.mkAdd at Nat."
  [a b]
  (u/app (u/const' "HAdd.hAdd" [lvl/zero lvl/zero lvl/zero])
         [nat nat nat (u/app (u/const' "instHAdd" [lvl/zero]) [nat (u/const' "instAddNat" [])]) a b]))

(defn- scoped
  "Run `f` and drop the local declarations it opened (Lean's telescopes are scoped), so a
   temporary binder can never be found as a local instance afterwards."
  [ctx f]
  (let [saved (:lctx @ctx)]
    (try (f) (finally (swap! ctx assoc :lctx saved)))))

(defn- with-local-instances
  "mkLocalInstances: an instance-implicit `inst : ∀ ys, SizeOf (p ys)` for each parameter `p`
   whose (reduced) telescope ends in a type."
  [ctx params]
  (vec (keep (fn [p]
               (when-let [it (scoped ctx #(let [[ys _] (u/forall-telescope ctx (u/infer-type ctx p))
                                                t (u/app p ys)]
                                            (when (e/sort? (u/whnf ctx (u/infer-type ctx t)))
                                              (u/mk-forall-fvars ctx ys (size-of-class ctx t)))))]
                 (u/local-decl ctx "inst" it :inst-implicit)))
             params)))

(defn- ignore-field-type?
  "ignoreFieldType: a (reduced) function type is ignored unless it is an arrow from `Unit`
   (the domain compared syntactically, as `isConstOf ``Unit`) to a type not ignored."
  [ctx t]
  (let [t (u/whnf ctx t)]
    (if (e/forall? t)
      (if (and (not (e/has-loose-bvars? (e/forall-body t)))
               (= (e/forall-type t) (u/const' "Unit" [])))
        (recur ctx (e/forall-body t))
        true)
      false)))

(defn- ih-target
  "isInductiveHypothesis?: the major `x` when `fvar : … → motive … x` for a motive in `motives`."
  [ctx motives fvar]
  (scoped ctx #(let [[_ body] (u/forall-telescope ctx (u/infer-type ctx fvar))]
                 (when (and (e/app? body) (some #{(e/get-app-fn body)} motives))
                   (e/app-arg body)))))

(defn- rec-field-form-ih [ctx ih]
  (if (e/forall? (u/whnf ctx (u/infer-type ctx ih)))
    (recur ctx (e/app ih (u/const' "Unit.unit" [])))
    ih))

(defn- mk-size-of-fn
  "mkSizeOfFn: `decl-name := fun params insts indices major => T.rec.{1,us} params motives minors indices major`."
  [env rec-name decl-name]
  (let [ctx (u/context env)
        rec (env/lookup! env (name/from-string rec-name))
        np (.numParams rec) nm (.numMotives rec) nmin (.numMinors rec) ni (.numIndices rec)
        [xs _] (u/forall-telescope ctx (.type rec))
        params (subvec xs 0 np)
        motives (subvec xs np (+ np nm))
        minors (subvec xs (+ np nm) (+ np nm nmin))
        indices (subvec xs (+ np nm nmin) (+ np nm nmin ni))
        major (nth xs (+ np nm nmin ni))
        lps (vec (rest (.levelParams rec)))
        insts (with-local-instances ctx params)
        motives' (mapv (fn [m] (let [[ys _] (u/forall-telescope ctx (u/infer-type ctx m))]
                                 (u/mk-lambda-fvars ctx ys nat))) motives)
        val (u/app (u/const' rec-name (into [(lvl/succ lvl/zero)] (map lvl/param lps)))
                   (concat params motives'))
        [minors' _] (u/forall-telescope ctx (u/infer-type ctx val) nmin)
        minor-vals
        (mapv (fn [m m']
                ;; each minor's binders are its own: scoped, so a field of one constructor (a
                ;; `SizeOf Nat` dictionary) is never a local instance while building the next
                (scoped ctx (fn [] (let [[ys _] (u/forall-telescope ctx (u/infer-type ctx m))
                                         [ys' _] (u/forall-telescope ctx (u/infer-type ctx m') (count ys))
                      ;; Lean's inferType instantiates the motives with instantiateBetaRevRange:
                      ;; an induction hypothesis has type `Nat`, not `(fun … => Nat) …`
                                         _ (doseq [y ys']
                                             (swap! ctx update-in [:lctx (e/fvar-id y) :type]
                                                    #(let [[f as] (e/get-app-fn-args %)] (if (e/lam? f) (u/beta f as) %))))
                                         ihs (into {} (keep-indexed (fn [i y] (when-let [x (ih-target ctx motives y)]
                                                                                [(e/get-app-fn x) i])) ys))
                                         body (reduce (fn [acc [y y']]
                                                        (cond
                                                          (ih-target ctx motives y) acc
                                                          (ignore-field-type? ctx (u/infer-type ctx y)) acc
                                                          :else (mk-add acc (if-let [i (get ihs y)]
                                                                              (rec-field-form-ih ctx (nth ys' i))
                                                                              (mk-size-of ctx y')))))
                                                      (e/lit-nat 1) (map vector ys ys'))]
                                     (u/mk-lambda-fvars ctx ys' body)))))
              minors minors')
        _ (u/implicit! ctx (concat params indices))
        binders (vec (concat params insts indices [major]))]
    (u/add-definition env ctx decl-name lps binders nat
                      (u/app val (concat minor-vals indices [major])))))

(defn- mk-size-of-instance
  "mkSizeOfInstances for one type: `T._sizeOf_inst : ∀ params indices insts, SizeOf (T params indices)`."
  [env ind-name fn-name]
  (let [ctx (u/context env)
        info (env/lookup! env (name/from-string ind-name))
        np (.numParams info)
        us (mapv lvl/param (.levelParams info))
        [xs _] (u/forall-telescope ctx (.type info))
        params (subvec xs 0 np) indices (subvec xs np)
        insts (with-local-instances ctx params)
        ind-type (u/app (u/const' ind-name us) xs)
        m (u/local-decl ctx "m" ind-type)
        v (u/mk-lambda-fvars ctx [m] (u/app (u/const' fn-name us) (concat params insts indices [m])))
        mk (u/app (u/const' "SizeOf.mk" [(u/get-level ctx ind-type)]) [ind-type v])]
    (u/add-definition env ctx (str ind-name "._sizeOf_inst") (vec (.levelParams info))
                      (vec (concat xs insts)) (size-of-class ctx ind-type) mk)))

(defn- mk-size-of-spec
  "mkSizeOfSpecTheorem (non-nested): `C.sizeOf_spec : ∀ params insts fields, sizeOf (C …) = 1 + Σ sizeOf field`."
  [env info ctor]
  (let [ctx (u/context env)
        ci (env/lookup! env ctor)
        us (mapv lvl/param (.levelParams ci))
        np (.numParams ci)
        [xs _] (u/forall-telescope ctx (.type ci))
        params (subvec xs 0 np) fields (subvec xs np)
        ctor-app (u/app (e/const' ctor us) xs)
        insts (with-local-instances ctx params)
        ctor-type (u/infer-type ctx ctor-app)
        inst (u/app (u/const' (str (.name info) "._sizeOf_inst") us)
                    (concat params (subvec (vec (e/get-app-args ctor-type)) (.numParams info)) insts))
        lhs (u/app (u/const' "SizeOf.sizeOf" [(u/get-level ctx ctor-type)]) [ctor-type inst ctor-app])
        rhs (reduce (fn [acc f] (if (ignore-field-type? ctx (u/infer-type ctx f)) acc (mk-add acc (mk-size-of ctx f))))
                    (e/lit-nat 1) fields)
        binders (vec (concat params insts fields))
        type (u/mk-forall-fvars ctx binders (u/mk-eq ctx lhs rhs))
        value (u/mk-lambda-fvars ctx binders (u/mk-eq-refl ctx rhs))]
    (env/check-constant env (env/mk-thm (name/mk-str ctor "sizeOf_spec") (vec (.levelParams ci)) type value))))

(defn shape-eligible?
  "mkSizeOfInstances' guard (not an inductive predicate, large eliminating, safe), restricted to
   the shapes ported here (one type, or a mutual/nested block), no instance yet. The SizeOf
   prelude itself is the caller's to provide (see eligible?)."
  [env n]
  (let [info (env/lookup env (name/from-string (str n)))
        rec (env/lookup env (name/from-string (str n ".rec")))]
    (boolean
     (and info rec (.isInduct info)
          (not (.isUnsafe info))
          (not (u/prop-former? (u/context env) (.type info)))
          (> (count (.levelParams rec)) (count (.levelParams info)))
          (not (env/lookup env (name/from-string (str n "._sizeOf_inst"))))))))

(defn- single? [env n]
  (let [info (env/lookup! env (name/from-string (str n)))]
    (and (= 1 (count (.all info))) (zero? (.numNested info)))))

(defn eligible? [env n]
  (and (shape-eligible? env n) (some? (env/lookup env (name/from-string "SizeOf")))))

(defn defaulted?
  "Whether `SizeOf (c xs)`, at fresh parameters with local dictionaries, resolves to the
   zero-valued `instSizeOfDefault` (no instance of its own in this environment)."
  [env c]
  (let [ctx (u/context env)
        info (env/lookup! env (name/from-string (str c)))
        [xs _] (u/forall-telescope ctx (.type info))
        _ (with-local-instances ctx (subvec xs 0 (.numParams info)))
        t (u/app (u/const' c (mapv lvl/param (.levelParams info))) xs)
        r (inst/synthesize* @ctx env (inst/index-for env) (size-of-class ctx t) 0)]
    (or (nil? r) (= "instSizeOfDefault" (str (e/const-name (e/get-app-fn r)))))))

(declare mk-size-of-instances* mk-size-of-single)

(defn- realize-field-instances
  "The construction for each inductive among the constructor field types (and their reduced
   forms: `Unit` is `PUnit`) that is eligible here and would otherwise resolve to the default.
   `st` = {:env :visited #{names} :order [installed names]}."
  [st n]
  (let [env (:env st)
        ctx (u/context env)
        ;; the heads of a field type and of its arguments (`Option Bool`: Option, Bool), through
        ;; non-dependent arrows (`Unit → Opt Nat`)
        heads (fn heads [t]
                (if (e/forall? t)
                  (concat (heads (e/forall-type t))
                          (when-not (e/has-loose-bvars? (e/forall-body t)) (heads (e/forall-body t))))
                  (let [[h as] (e/get-app-fn-args t)]
                    (concat (when (e/const? h) [(str (e/const-name h))]) (mapcat heads as)))))
        classes (env/get-extension env :classes #{})
        cs (reduce (fn [acc ctor]
                     (let [[xs _] (u/forall-telescope ctx (.type (env/lookup! env ctor)))]
                       (into acc (mapcat #(let [t (u/infer-type ctx %)] (concat (heads t) (heads (u/whnf ctx t)))))
                             xs)))
                   #{} (.ctors (env/lookup! env (name/from-string n))))]
    (reduce (fn [st c]
              ;; (a field type's own block is left to its declaration: only single types here)
              (if (and (not ((:visited st) c)) (not (contains? classes c))
                       (shape-eligible? (:env st) c) (single? (:env st) c) (defaulted? (:env st) c))
                (mk-size-of-instances* st c)
                st))
            st (sort cs))))

(defn- block-decl
  "Motive `i`'s declaration `suffix` (rec) of the block `all`: a type of the block, or the
   root's `suffix_k` for a nested auxiliary."
  [all i suffix]
  (if (< i (count all)) (str (nth all i) "." suffix) (str (first all) "." suffix "_" (inc (- i (count all))))))

(defn- block-majors
  "The major type of each motive of the block's recursor, at the parameters `params`."
  [ctx env root params]
  (let [rec (env/lookup! env (name/from-string (str root ".rec")))
        info (env/lookup! env (name/from-string (str root)))
        t (e/instantiate-level-params (.type rec) (zipmap (.levelParams rec)
                                                          (cons (lvl/succ lvl/zero) (map lvl/param (.levelParams info)))))
        t (u/instantiate-forall ctx t params)]
    (scoped ctx #(let [[ms _] (u/forall-telescope ctx t (.numMotives rec))]
                   (mapv (fn [m] (let [[ys _] (u/forall-telescope ctx (u/infer-type ctx m))] (u/infer-type ctx (peek ys))))
                         ms)))))

(defn- aux-index
  "The nested auxiliary motive (index >= |all|) whose major type is `t`, or nil: the
   structurally equal one first (the kernel allocates one auxiliary per syntactic nested
   occurrence, ElimNested), else a definitionally equal one."
  [ctx majors n-all t]
  (or (first (keep-indexed (fn [i m] (when (and (>= i n-all) (= m t)) i)) majors))
      (first (keep-indexed (fn [i m] (when (and (>= i n-all) (tc/is-def-eq @ctx m t)) i)) majors))))

(defn- rewrite-sum
  "A proof of `1 + t₁ + … = 1 + t₁' + …` (left-nested, as mk-size-of-fn builds the sum) from
   `steps` = [[i proof-of tᵢ = tᵢ'] …]: congrArg on each rewritten summand, chained by Eq.trans.
   Equal sides when there is no step."
  [terms steps]
  (let [sum (fn [ts] (reduce mk-add (e/lit-nat 1) ts))
        eq (fn [a b] (u/app (u/const' "Eq" [(lvl/succ lvl/zero)]) [nat a b]))]
    (loop [ts terms [[i [b h]] & more :as steps] steps proof nil]
      (if (empty? steps)
        (or proof (u/app (u/const' "Eq.refl" [(lvl/succ lvl/zero)]) [nat (sum terms)]))
        (let [ts' (assoc ts i b)
              f (e/lam "v" nat (sum (assoc ts i (e/bvar 0))) :default)
              step (u/app (u/const' "congrArg" [(lvl/succ lvl/zero) (lvl/succ lvl/zero)])
                          [nat nat (nth ts i) b f h])
              proof (if proof
                      (u/app (u/const' "Eq.trans" [(lvl/succ lvl/zero)]) [nat (sum terms) (sum ts) (sum ts') proof step])
                      step)]
          (recur ts' more proof))))))

(defn- unit-thunk-target
  "A field `f : Unit → … → X` contributes the size of `f () …` (mkSizeOfFn's rec-field-form-ih):
   [`f () …` X], or [y t] for any other field."
  [ctx y t]
  (if (e/forall? (u/whnf ctx t))
    (loop [y y t (u/whnf ctx t)]
      (if (and (e/forall? t) (not (e/has-loose-bvars? (e/forall-body t)))
               (= (e/forall-type t) (u/const' "Unit" [])))
        (recur (e/app y (u/const' "Unit.unit" [])) (u/whnf ctx (e/forall-body t)))
        [y t]))
    [y t]))

(defn- summands
  "The contributions of the fields `ys` (mkSizeOfFn's minor body; ignored fields skipped): for a
   field of a nested auxiliary's type `k` (possibly under `Unit →`), [`_sizeOf_k y`, the rewrite
   to `sizeOf y`] by `own` (an induction hypothesis) or the auxiliary lemma."
  [ctx env root majors n-all params insts ys own]
  (let [us (mapv lvl/param (.levelParams (env/lookup! env (name/from-string (str root)))))]
    (reduce (fn [[terms steps] y]
              (let [t (u/infer-type ctx y)]
                (if (ignore-field-type? ctx t)
                  [terms steps]
                  (let [[y* t*] (unit-thunk-target ctx y t)]
                    (if-let [k (aux-index ctx majors n-all t*)]
                      (let [fn-k (u/app (u/const' (str root "._sizeOf_" (inc k)) us) (concat params insts [y*]))
                            h (or (own k y)
                                  (u/app (u/const' (str root "._sizeOf_" (inc k) "_eq") us) (concat params insts [y*])))]
                        [(conj terms fn-k) (conj steps [(count terms) [(mk-size-of ctx y) h]])])
                      [(conj terms (mk-size-of ctx y)) steps])))))
            [[] []] ys)))

(defn- field-auxes
  "The nested auxiliaries (motive indices) whose sizes the fields `ys` contribute."
  [ctx majors n-all ys]
  (set (keep (fn [y] (let [t (u/infer-type ctx y)]
                       (when-not (ignore-field-type? ctx t)
                         (aux-index ctx majors n-all (second (unit-thunk-target ctx y t))))))
             ys)))

(defn- mk-aux-lemma
  "mkSizeOfAuxLemma: `root._sizeOf_k_eq : ∀ params insts (x : C …), root._sizeOf_k x = sizeOf x`
   by `C.rec`: in each constructor case both sides are `1 + Σ` of the fields, the auxiliary's
   fields rewritten by the induction hypothesis (the container itself) or by their own lemma."
  [env root k]
  (let [ctx (u/context env)
        info (env/lookup! env (name/from-string (str root)))
        lps (vec (.levelParams info))
        us (mapv lvl/param lps)
        n-all (count (.all info))
        [xs _] (u/forall-telescope ctx (.type info) (.numParams info))
        params xs
        _ (u/implicit! ctx (filter #(= :default (:info (u/decl ctx %))) params))
        insts (with-local-instances ctx params)
        majors (block-majors ctx env root params)
        c-type (nth majors k)
        [c-head c-args] (e/get-app-fn-args c-type)
        c-info (env/lookup! env (e/const-name c-head))
        c-rec (env/lookup! env (name/mk-str (e/const-name c-head) "rec"))
        x (u/local-decl ctx "x" c-type)
        fn-k (fn [y] (u/app (u/const' (str root "._sizeOf_" (inc k)) us) (concat params insts [y])))
        motive (u/mk-lambda-fvars ctx [x] (u/mk-eq ctx (fn-k x) (mk-size-of ctx x)))
        rec-head (u/app (e/const' (.name c-rec) (into [lvl/zero] (e/const-levels c-head)))
                        (concat (subvec (vec c-args) 0 (.numParams c-info)) [motive]))
        [minors _] (u/forall-telescope ctx (u/infer-type ctx rec-head) (.numMinors c-rec))
        minor-vals
        (mapv (fn [m c]
                (scoped ctx
                        (fn []
                          ;; the constructor's fields, then one IH per field of the container's own
                          ;; type, in order (C.rec's minor)
                          (let [nf (.numFields (env/lookup! env c))
                                [fields _] (u/forall-telescope ctx (u/infer-type ctx m) nf)
                                rec-fields (filterv #(tc/is-def-eq @ctx (u/infer-type ctx %) c-type) fields)
                                [ihs _] (u/forall-telescope ctx (u/instantiate-forall ctx (u/infer-type ctx m) fields)
                                                            (count rec-fields))
                                ih-of (zipmap rec-fields ihs)
                                own (fn [kk y] (when (= kk k) (get ih-of y)))
                                [terms steps] (summands ctx env root majors n-all params insts fields own)]
                            (u/mk-lambda-fvars ctx (into fields ihs) (rewrite-sum terms steps))))))
              minors (.ctors c-info))
        proof (u/app rec-head (concat minor-vals [x]))
        binders (vec (concat params insts [x]))]
    (env/check-constant env (env/mk-thm (name/from-string (str root "._sizeOf_" (inc k) "_eq")) lps
                                        (u/mk-forall-fvars ctx binders (u/mk-eq ctx (fn-k x) (mk-size-of ctx x)))
                                        (u/mk-lambda-fvars ctx binders proof)))))

(defn- mk-block-spec
  "mkSizeOfSpecTheorem for a constructor of a mutual/nested block: `1 + Σ sizeOf field`, a
   nested field related to its `_sizeOf_k` by the auxiliary lemma (Eq.refl without one)."
  [env root ctor]
  (let [ctx (u/context env)
        ci (env/lookup! env ctor)
        info (env/lookup! env (.inductName ci))
        rinfo (env/lookup! env (name/from-string (str root)))
        us (mapv lvl/param (.levelParams ci))
        np (.numParams ci)
        [xs _] (u/forall-telescope ctx (.type ci))
        params (subvec xs 0 np) fields (subvec xs np)
        ctor-app (u/app (e/const' ctor us) xs)
        insts (with-local-instances ctx params)
        ctor-type (u/infer-type ctx ctor-app)
        inst (u/app (u/const' (str (.name info) "._sizeOf_inst") us)
                    (concat params (subvec (vec (e/get-app-args ctor-type)) (.numParams info)) insts))
        lhs (u/app (u/const' "SizeOf.sizeOf" [(u/get-level ctx ctor-type)]) [ctor-type inst ctor-app])
        majors (block-majors ctx env root params)
        [terms steps] (summands ctx env root majors (count (.all rinfo)) params insts fields (constantly nil))
        rhs (reduce mk-add (e/lit-nat 1) (reduce (fn [ts [i [b _]]] (assoc ts i b)) terms steps))
        binders (vec (concat params insts fields))
        type (u/mk-forall-fvars ctx binders (u/mk-eq ctx lhs rhs))
        value (u/mk-lambda-fvars ctx binders (rewrite-sum terms steps))]
    (env/check-constant env (env/mk-thm (name/mk-str ctor "sizeOf_spec") (vec (.levelParams ci)) type value))))

(defn- block-supported!
  "The nested containers ported here: each auxiliary's container is a single, unindexed type
   whose recursor has one motive and no reflexive field (Lean also handles indexed and mutual
   containers, e.g. `Vec Expr n`, `AList`/`BList`)."
  [env root]
  (let [ctx (u/context env)
        info (env/lookup! env (name/from-string (str root)))
        [params _] (u/forall-telescope ctx (.type info) (.numParams info))
        majors (block-majors ctx env root params)]
    (doseq [t (drop (count (.all info)) majors)]
      (let [[h _] (e/get-app-fn-args t)
            c (env/lookup! env (e/const-name h))
            rec (env/lookup! env (name/mk-str (e/const-name h) "rec"))]
        (when-not (and (zero? (.numIndices c)) (= 1 (.numMotives rec))
                       (every? (fn [ctor] (let [[fs _] (u/forall-telescope ctx (.type (env/lookup! env ctor)))]
                                            (not-any? (fn [f]
                                                        (let [ft (u/whnf ctx (u/infer-type ctx f))
                                                              hd (when (e/forall? ft)
                                                                   (e/get-app-fn (second (u/forall-telescope ctx ft))))]
                                                          (and hd (e/const? hd) (= (e/const-name h) (e/const-name hd)))))
                                                      fs)))
                               (.ctors c)))
          (throw (ex-info (str "SizeOf: nested container " (e/const-name h) " of " root
                               " is indexed, mutual or reflexive (not supported)")
                          {:kind :size-of :container (str (e/const-name h))})))))))

(defn block-supported?
  "Whether `n`'s block can be derived here (single types always; a mutual/nested block when
   block-supported! accepts its containers)."
  [env n]
  (let [info (env/lookup! env (name/from-string (str n)))]
    (or (and (= 1 (count (.all info))) (zero? (.numNested info)))
        (try (block-supported! env (str (first (.all info)))) true
             (catch clojure.lang.ExceptionInfo _ false)))))

(defn- block-aux-graph
  "{:spec-auxes #{k …} :deps {k #{k' …}}}: the auxiliaries the block's constructors use, and
   those each auxiliary's container constructors use."
  [env root]
  (let [ctx (u/context env)
        info (env/lookup! env (name/from-string (str root)))
        n-all (count (.all info))
        [params _] (u/forall-telescope ctx (.type info) (.numParams info))
        majors (block-majors ctx env root params)
        ;; (the constructor at the container's universe instantiation, as ElimNested does)
        ctor-fields (fn [ctor levels args]
                      (scoped ctx #(let [c (env/lookup! env ctor)
                                         ct (e/instantiate-level-params (.type c) (zipmap (.levelParams c) levels))
                                         t (u/instantiate-forall ctx ct (subvec (vec args) 0 (.numParams c)))
                                         [fs _] (u/forall-telescope ctx t (.numFields c))]
                                     (field-auxes ctx majors n-all fs))))]
    {:spec-auxes (set (mapcat (fn [t] (mapcat #(ctor-fields % (map lvl/param (.levelParams info)) params)
                                              (.ctors (env/lookup! env (name/from-string t)))))
                              (map str (.all info))))
     :deps (into {} (map (fn [k] (let [[h args] (e/get-app-fn-args (nth majors k))]
                                   [k (set (mapcat #(ctor-fields % (e/const-levels h) args)
                                                   (.ctors (env/lookup! env (e/const-name h)))))]))
                         (range n-all (count majors))))}))

(defn- mk-size-of-block
  "mkSizeOfFns / mkSizeOfInstances / mkSizeOfSpecLemmas for a mutual or nested block rooted at
   `root`: `root._sizeOf_i` per motive, an instance per type of the block, the auxiliary lemmas
   `root._sizeOf_k_eq` (innermost container first), then every constructor's spec."
  [st root]
  (let [all (mapv str (.all (env/lookup! (:env st) (name/from-string root))))
        _ (block-supported! (:env st) root)
        st (reduce realize-field-instances (update st :visited into all) all)
        env (:env st)
        rec (env/lookup! env (name/from-string (str root ".rec")))
        nm (.numMotives rec)
        env (reduce (fn [env i] (mk-size-of-fn env (block-decl all i "rec") (str root "._sizeOf_" (inc i))))
                    env (range nm))
        env (reduce (fn [env [j t]]
                      (-> env (mk-size-of-instance t (str root "._sizeOf_" (inc j)))
                          (inst/register-instance (name/from-string (str t "._sizeOf_inst")))))
                    env (map-indexed vector all))
        {:keys [spec-auxes deps]} (block-aux-graph env root)
        ;; Lean proves an auxiliary lemma only where a spec needs one (Eq.refl otherwise), an
        ;; auxiliary's own lemma after the ones its fields use
        needed (loop [need spec-auxes]
                 (let [need' (into need (mapcat deps need))] (if (= need need') need (recur need'))))
        env (loop [env env done #{} pending (sort needed)]
              (if (empty? pending)
                env
                (let [ready (filter #(every? (fn [d] (or (= d %) (done d))) (deps %)) pending)]
                  (when (empty? ready)
                    (throw (ex-info (str "SizeOf: the auxiliary lemmas of " root " depend on each other (not supported)")
                                    {:kind :size-of})))
                  (recur (reduce #(mk-aux-lemma %1 root %2) env ready)
                         (into done ready) (remove (set ready) pending)))))
        env (reduce (fn [env t] (reduce (fn [env c] (mk-block-spec env root c)) env (.ctors (env/lookup! env (name/from-string t)))))
                    env all)]
    (-> st (assoc :env env) (update :order into all))))

(defn- mk-size-of-instances* [st n]
  (let [info (env/lookup! (:env st) (name/from-string n))]
    (if (or (> (count (.all info)) 1) (pos? (.numNested info)))
      (mk-size-of-block st (str (first (.all info))))
      (mk-size-of-single st n))))

(defn- mk-size-of-single [st n]
  (let [st (realize-field-instances (update st :visited conj n) n)
        env (:env st)
        fn-name (str n "._sizeOf_1")
        env (mk-size-of-fn env (str n ".rec") fn-name)
        env (mk-size-of-instance env n fn-name)
        env (inst/register-instance env (name/from-string (str n "._sizeOf_inst")))
        info (env/lookup! env (name/from-string n))]
    (-> st
        (assoc :env (reduce (fn [env c] (mk-size-of-spec env info c)) env (.ctors info)))
        (update :order conj n))))

(defn mk-size-of-instances
  "[env' types]: `env` with `T._sizeOf_1`, `T._sizeOf_inst` (registered as an instance at Lean's
   default priority) and every `C.sizeOf_spec`, for `n` and for the field-type inductives realized
   first (`types`, in installation order: `n` last, or, for a mutual/nested block, the block's
   types in declaration order); or an exception. `[env []]` when not eligible?."
  [env n]
  (if-not (eligible? env n)
    [env []]
    ((juxt :env :order) (mk-size-of-instances* {:env env :visited #{} :order []} (str n)))))
