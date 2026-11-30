;; Public adapter for Lean/Elab/Tactic/Omega/Frontend.lean: evalOmega.
;; One decision procedure lives in omega.frontend / omega.core (checkout 55f80e10).
(ns ansatz.tactic.omega
  "Linear arithmetic decision procedure (omega tactic) — user-facing entry point.

   Supported fragment:
   - Nat: +, -, *, /, %, min, max, ≤, <, =, ≠ (multiplication by a literal; x*y is an atom)
   - Int: linear relations, negative literals, products with a constant factor
     (LinearCombo.mul_eval, as Lean's Frontend.lean HMul case), division and remainder
     by a literal (`%` by Int.emod_def)
   - Mixed Nat/Int via coercion, Bool→Prop bridges (Nat.ble/Nat.blt)
   - Systems of linear inequalities, equalities and disjunctions

   Strategy:
   1. `decide`     — kernel evaluation, closes ground goals outright
   2. `assumption` — the goal is literally a hypothesis (common after a Bool→Prop
                     bridge normalises a carried fact to the goal's own shape)
   3. omega-proof  — reify, solve, and reconstruct a kernel-checkable proof term

   As in Lean (Frontend.lean omegaTactic), there is no reflexivity step: a default-
   transparency defeq check of `n - 65536 = m` recurses through 65536 `Nat.sub` steps.

   The kernel always verifies the final proof term."
  (:require [ansatz.tactic.proof :as proof]
            [ansatz.tactic.omega.frontend :as frontend]
            [ansatz.tactic.basic :as basic]
            [ansatz.tactic.omega-proof :as omega-proof]))

(defn- tactic-error! [msg data]
  (throw (ex-info (str "omega: " msg) (merge {:kind :tactic-error} data))))

(defn- try-assumption
  "The goal matches a hypothesis directly. omega often normalises to a Prop that is
   exactly a carried fact (e.g. a refinement's `.property` after a Bool→Prop bridge);
   `decide` cannot certify a non-ground goal, but `assumption` closes it."
  [ps]
  ;; Syntactic match only. Lean's omega has no assumption step; a definitional check here
  ;; (basic/assumption) compares e.g. `9223372036854775808 ≤ x` with `9223372036854775807 ≤ x`
  ;; by unfolding Int.le down to the structural recursion of Nat.sub on the literal, which
  ;; recurses once per unit (Lean's kernel reports "deep recursion" on the same check).
  (let [goal (proof/current-goal ps)
        target (:type goal)]
    (when-let [fid (some (fn [[id decl]]
                           (when (and (= :local (:tag decl)) (= (:type decl) target)) id))
                         (reverse (sort-by key (:lctx goal))))]
      (-> (proof/assign-mvar ps (:id goal) {:kind :assumption :fvar-id fid})
          (proof/record-tactic :assumption [] (:id goal))))))

(defn omega
  "Close the current goal using the omega decision procedure.

   Works for:
   - Nat/Int linear arithmetic goals (=, ≤, <, ≥, >, ≠)
   - With hypotheses providing additional constraints
   - Ground multiplication and division (e.g. 2*x and x/3, but not x*y)

   Everything past the `decide`/`assumption` fast paths is delegated to
   `ansatz.tactic.omega-proof/omega`, which produces a proof term the kernel checks.
   Its own failure message already distinguishes \"could not derive contradiction\"
   from \"found contradiction but cannot certify\" — that distinction now comes from
   the solver that actually knows, so it is reported verbatim."
  [ps]
  (or (frontend/try-decide ps)
      (try-assumption ps)
      (let [goal (proof/current-goal ps)]
        (when-not goal (tactic-error! "No goals" {}))
        (omega-proof/omega ps))))
