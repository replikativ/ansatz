(ns ansatz.meta.structure
  "Projection declaration generation, following Lean v4.33.1
   Lean/Meta/Structure.lean:mkProjections."
  (:require [ansatz.kernel.env :as env]
            [ansatz.kernel.expr :as e]
            [ansatz.kernel.level :as lvl]
            [ansatz.kernel.name :as name]
            [ansatz.kernel.reduce :as red]
            [ansatz.kernel.tc :as tc]
            [ansatz.meta :as meta]))

(defn projection-binder-info
  "Lean Meta/Structure.lean mkProjections: a projection's parameter is instance-implicit when
   the structure's is (an ordinary structure only — a class projection keeps every outer
   parameter implicit, Meta/Instances.lean), otherwise implicit (strict and explicit ones are
   reset and inferred again from the receiver)."
  [info class?]
  (if (and (not class?) (= :inst-implicit info)) :inst-implicit :implicit))

(defn mk-projections
  "Instantiate each constructor field with its named projection before generating
   the next declaration. Values remain primitive kernel projections. For an ordinary
   structure (`class?` false) a field whose type is a proposition is projected by a theorem;
   class projections stay definitions (instance synthesis reads them as projections)."
  ([env0 struct-name projection-names num-params]
   (mk-projections env0 struct-name projection-names num-params false))
  ([env0 struct-name projection-names num-params class?]
   (let [struct-name (name/from-string struct-name)
         ci (env/lookup env0 struct-name)
         ctor (env/lookup env0 (first (.ctors ci)))
         level-params (vec (.levelParams ci))
         levels (mapv lvl/param level-params)
         [params ctor-type] (loop [i 0 t (.type ctor) params []]
                              (if (= i num-params)
                                [params t]
                                (recur (inc i) (e/forall-body t)
                                      ;; (the constructor's binder kinds: an instance parameter
                                      ;; stays instance-implicit, mkProjections)
                                       (conj params [(e/forall-name t) (e/forall-type t)
                                                     (projection-binder-info (e/forall-info t) class?)]))))
         self-type (reduce e/app (e/const' struct-name levels)
                           (map #(e/bvar (- num-params % 1)) (range num-params)))
         proj-args (conj (mapv #(e/bvar (- num-params %)) (range num-params)) (e/bvar 0))
        ;; Ansatz's surface API takes class dictionaries explicitly as well as
        ;; structure values; retain that binder convention for generated classes.
         bind (fn [binder body]
                (reduce (fn [body [n t info]] (binder n t body info))
                        (binder "self" self-type body :default) (rseq params)))]
     (loop [env env0 i 0 ctor-type (e/lift ctor-type 1 0) names projection-names]
       (if-let [proj-name (first names)]
         (let [proj-name (name/from-string proj-name)
               proj-type (bind e/forall' (e/forall-type ctor-type))
               proj-val (bind e/lam (e/proj struct-name i (e/bvar 0)))
              ;; Lean: a proof field is projected by a theorem, the others by a reducible def
               prop? (and (not class?)
                          (try (let [st (tc/mk-tc-state env)
                                     sort (tc/ensure-sort st (tc/infer-type st proj-type))]
                                 (lvl/level-zero? (lvl/simplify (e/sort-level sort))))
                               (catch Exception ex
                                 (throw (ex-info (str "projection " proj-name ": cannot infer the sort of its type: "
                                                      (.getMessage ex))
                                                 {:projection (str proj-name)} ex)))))
               env (if (env/lookup env proj-name)
                     env
                     (cond-> (env/check-constant env (if prop?
                                                       (env/mk-thm proj-name level-params proj-type proj-val)
                                                       (env/mk-def proj-name level-params proj-type proj-val
                                                                   :hints :abbrev)))
                       ;; "we want instance projections to be in reducible canonical form":
                       ;; a structure's (not a class's) projection definitions are reducible
                       (not (or prop? class?)) (meta/set-reducible proj-name)))
               proj (reduce e/app (e/const' proj-name levels) proj-args)]
           (recur env (inc i) (e/instantiate1 (e/forall-body ctor-type) proj) (next names)))
         env)))))
