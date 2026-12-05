(ns ansatz.surface.subtype
  "Kernel terms for `Subtype B P` refinements whose predicate is decidable by construction: a
   conjunction of `≤`/`<` comparisons between Nat or Int terms, which is what `ansatz.malli`
   builds for a bounded collection, string or int. One shape serves the type, the proof of a literal, the
   runtime check of a computed value and the differential codec, so they cannot drift apart."
  (:require [ansatz.kernel.expr :as e]
            [ansatz.kernel.level :as lvl]
            [ansatz.kernel.name :as name]))

(defn- nm [s] (name/from-string s))
(defn- head-name [x]
  (let [h (e/get-app-fn x)]
    (when (e/const? h) (name/->string (e/const-name h)))))

(def ^:private u1 (lvl/succ lvl/zero))

(defn parts
  "[B P levels] when `T` is `Subtype B P`, else nil."
  [T]
  (let [[h args] (e/get-app-fn-args T)]
    (when (and (e/const? h) (= "Subtype" (name/->string (e/const-name h))) (= 2 (count args)))
      [(first args) (second args) (vec (e/const-levels h))])))

(defn prop-at
  "`P v`, beta-reduced when P is a lambda."
  [P v]
  (if (e/lam? P) (e/instantiate1 (e/lam-body P) v) (e/app P v)))

(defn decidable
  "A `Decidable prop` instance for a conjunction of Nat or Int `≤`/`<` comparisons, or nil."
  [prop]
  (let [args (e/get-app-args prop)]
    (case (head-name prop)
      "And" (let [[p q] args
                  dp (decidable p)
                  dq (decidable q)]
              (when (and dp dq) (e/app* (e/const' (nm "instDecidableAnd") []) p q dp dq)))
      "LE.le" (when-let [t (#{"Nat" "Int"} (head-name (first args)))]
                (e/app* (e/const' (nm (str t ".decLe")) []) (nth args 2) (nth args 3)))
      "LT.lt" (when-let [t (#{"Nat" "Int"} (head-name (first args)))]
                (e/app* (e/const' (nm (str t ".decLt")) []) (nth args 2) (nth args 3)))
      nil)))

(defn decide
  "`Decidable.decide prop inst`: Bool.true exactly when prop holds."
  [prop inst]
  (e/app* (e/const' (nm "Decidable.decide") []) prop inst))

(defn decide-proof
  "A proof of `prop` by evaluation: `of_decide_eq_true prop inst rfl`. It type-checks only when
   `decide prop` reduces to true, so the caller decides first."
  [prop inst]
  (e/app* (e/const' (nm "of_decide_eq_true") []) prop inst
          (e/app* (e/const' (nm "Eq.refl") [u1]) (e/const' (nm "Bool") [])
                  (e/const' (nm "Bool.true") []))))

(defn mk
  "`Subtype.mk B P v h`."
  [[B P levels] v h]
  (e/app* (e/const' (nm "Subtype.mk") levels) B P v h))

(defn val
  "`Subtype.val B P x`: the carrier of a refined value."
  [[B P levels] x]
  (e/app* (e/const' (nm "Subtype.val") levels) B P x))

(defn checked-option
  "`if h : P v then some ⟨v, h⟩ else none` at `Option (Subtype B P)`: the runtime check that
   admits a computed value. nil when P is not decidable by construction."
  [[B P levels :as sp] v]
  (let [prop (prop-at P v)]
    (when-let [inst (decidable prop)]
      (let [S (e/app* (e/const' (nm "Subtype") levels) B P)
            optS (e/app (e/const' (nm "Option") [lvl/zero]) S)]
        (e/app* (e/const' (nm "dite") [u1]) optS prop inst
                (e/lam "h" prop (e/app* (e/const' (nm "Option.some") [lvl/zero]) S
                                        (mk sp v (e/bvar 0)))
                       :default)
                (e/lam "h" (e/app (e/const' (nm "Not") []) prop)
                       (e/app (e/const' (nm "Option.none") [lvl/zero]) S)
                       :default))))))

(def ^:private bind-fvar-id
  "An fvar id no elaboration hands out (theirs count up from 10^6), closed again before use."
  Long/MIN_VALUE)

(defn checked-bind
  "`o.bind (fun v => checked-option v)`: an `Option B` checked into `Option (Subtype B P)`."
  [[B P levels :as sp] o]
  (let [fv (e/fvar bind-fvar-id)]
    (when-let [body (checked-option sp fv)]
      (e/app* (e/const' (nm "Option.bind") [lvl/zero lvl/zero]) B
              (e/app* (e/const' (nm "Subtype") levels) B P)
              o
              (e/lam "v" B (e/abstract1 body bind-fvar-id) :default)))))
