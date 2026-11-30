(ns ansatz.meta.match.simp-h
  "The constructor part of Lean/Meta/Match/SimpH.lean. A precedence condition
   says that a later alternative cannot match an earlier one."
  (:require [ansatz.kernel.expr :as e]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.name :as name]
            [ansatz.kernel.tc :as tc]
            [ansatz.meta.constructions.util :as u]
            [ansatz.meta.fvar-subst :as subst]))

(defn- constructor-app [environment expr]
  (let [[h args] (e/get-app-fn-args expr)
        ci (when (e/const? h) (env/lookup environment (e/const-name h)))
        nat-value (cond
                    (e/lit-nat? expr) (e/lit-nat-val expr)
                    (and (e/const? h) (= "OfNat.ofNat" (name/->string (e/const-name h)))
                         (= 3 (count args))
                         (e/const? (first args))
                         (= "Nat" (name/->string (e/const-name (first args))))
                         (e/lit-nat? (nth args 1)))
                    (e/lit-nat-val (nth args 1)))]
    (cond
      (some? nat-value)
      (if (zero? nat-value)
        {:name (name/from-string "Nat.zero") :fields []}
        {:name (name/from-string "Nat.succ")
         :fields [(e/lit-nat (dec nat-value))]})
      (and ci (.isCtor ci))
      {:name (e/const-name h)
       :fields (subvec (vec args) (.numParams ci))})))

(defn- pattern-equalities [environment lhs rhs]
  (let [a (constructor-app environment lhs)
        b (constructor-app environment rhs)]
    (cond
      (and a b (not= (:name a) (:name b))) nil
      (and a b (= (:name a) (:name b))
           (= (count (:fields a)) (count (:fields b))))
      (reduce (fn [acc [x y]]
                (when acc (when-let [more (pattern-equalities environment x y)]
                            (into acc more))))
              [] (map vector (:fields a) (:fields b)))
      :else [[lhs rhs]])))

(defn- simp-equalities
  "Lean SimpH.lean processNextEq on the equalities `lhs = rhs` of a precedence condition, the
   current alternative's pattern on the left and the earlier one's on the right: a reflexive
   equality is dropped; one whose right side is a still-quantified field of the earlier
   alternative eliminates that field (substRHS). Returns [equalities remaining-field-ids]."
  [ctx pairs field-ids]
  (loop [pending pairs kept [] fields field-ids]
    (if-let [[lhs rhs] (first pending)]
      (cond
        (tc/is-def-eq @ctx lhs rhs)
        (recur (rest pending) kept fields)

        (and (e/fvar? rhs) (some #{(e/fvar-id rhs)} fields))
        (let [s #(u/replace-fvars % [[rhs lhs]])
              sub (fn [ps] (mapv (fn [[a b]] [(s a) (s b)]) ps))]
          (recur (sub (rest pending)) (sub kept) (vec (remove #{(e/fvar-id rhs)} fields))))

        :else (recur (rest pending) (conj kept [lhs rhs]) fields))
      [kept fields])))

(defn not-alt
  "Instantiate Lean's mkNotAlt at current-patterns, then simplify it as simpH? does: constructor
   equalities by injection, reflexive ones dropped, an earlier field equal to a current pattern
   substituted away; the remaining fields are quantified only when the condition mentions them.
   prior-fields are local declarations in order. nil means the patterns have distinct
   constructors and need no guard."
  [environment lctx current-patterns prior-patterns prior-fields]
  (let [lctx (reduce (fn [lc d] (assoc lc (:id d) d)) lctx prior-fields)
        ctx (atom (tc/attach-lctx (tc/mk-tc-state environment) lctx))
        pairs (reduce (fn [acc [x y]]
                        (when acc (when-let [more (pattern-equalities environment x y)]
                                    (into acc more))))
                      [] (map vector current-patterns prior-patterns))]
    (when pairs
      (let [[pairs field-ids] (simp-equalities ctx pairs (mapv :id prior-fields))
            equalities (mapv #(u/mk-eq-heq ctx (first %) (second %)) pairs)
            impossible (reduce (fn [body eq] (e/arrow eq body))
                               (e/const' (name/from-string "False") [])
                               (reverse equalities))
            fvar-ids (fn [x] (let [ids (volatile! #{})]
                               (subst/map-expr-fvars (fn [id] (vswap! ids conj id) (e/fvar id)) x)
                               @ids))
            ;; SimpH: `xs` are reverted only when the condition depends on them (with the
            ;; fields their types mention)
            needed (reduce (fn [needed id]
                             (if (contains? needed id)
                               (into needed (fvar-ids (:type (get (:lctx @ctx) id))))
                               needed))
                           (fvar-ids impossible) (reverse field-ids))
            field-fvars (mapv e/fvar (filter needed field-ids))]
        (u/mk-forall-fvars ctx field-fvars impossible)))))
