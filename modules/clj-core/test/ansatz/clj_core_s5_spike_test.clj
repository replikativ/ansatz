;   Copyright (c) 2026 Christian Weilbach. All rights reserved.
;   The use and distribution terms for this software are covered by the
;   Eclipse Public License 1.0 (http://opensource.org/licenses/eclipse-1.0.php)
;   which can be found in the file epl-v10.html at the root of this distribution.
;   By using this software in any fashion, you are agreeing to be bound by
;   the terms of this license.
;   You must not remove this notice, or any other, from this software.

(ns ansatz.clj-core-s5-spike-test
  "CljCore S5 feasibility spike (doc/clj-core-design.md §12.9): the clocked big-step relation, the
   clocked evaluator and their agreement with the small-step run, kernel-checked on a tiny
   language with CljCore's evaluator architecture (test resource ansatz/clj_core_s5_spike.edn).

   The cost probe on the real evaluator (ansatz/clj_core_s5_real_probe.edn) installs the whole
   CljCore evaluator first, which takes a minute or more; it runs only when CLJ_CORE_S5_PROBE is
   set, so CI time is unchanged."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [ansatz.core :as a]
            [ansatz.fixtures :as fixtures]
            [ansatz.clj-core :as core]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.name :as name]))

(defn- setup [f]
  (binding [a/*verbose* false]
    (a/load-init!)
    (f)))

(use-fixtures :once fixtures/isolated-session setup)

(defn- theorem-ok?
  "n is a kernel-checked theorem that uses no axiom beyond Lean's standard three."
  [n]
  (let [^ansatz.kernel.ConstantInfo ci (env/lookup (a/env) (name/from-string n))]
    (and ci (.isThm ci)
         (empty? (get-in ((requiring-resolve 'ansatz.clj-model.proof/trust-report) (symbol n))
                         [:axioms :other])))))

(def ^:private spike-theorems
  ["S5.run_ex" "S5.eval_ex"
   ;; the clocked evaluator is sound for the relation
   "S5.evalO_sound" "S5.evalL_sound" "S5.eval_sound"
   ;; context lifting
   "S5.steps_trans" "S5.ev_val" "S5.move_next" "S5.move_go" "S5.steps_lift"
   "S5.nc_app_l" "S5.nc_app_r" "S5.nc_let" "S5.nc_try"
   "S5.nc_of_fc" "S5.fin_frame" "S5.fc_app_l" "S5.fc_app_r" "S5.fc_let" "S5.fc_if"
   "S5.fc_throw" "S5.lc_prim" "S5.lc_tail" "S5.evL_cons_nv" "S5.fc_head"
   "S5.ev_prim_vals"
   ;; big-step => run, move for move
   "S5.bs_steps" "S5.steps_runC" "S5.fin_halt" "S5.bs_run" "S5.eval_run"
   ;; inversion and one expansion step
   "S5.bs_let_inv" "S5.exp_let_val"])

(deftest s5-spike-is-kernel-checked
  (let [t0 (System/nanoTime)
        rows (core/eval-forms! (core/read-forms "ansatz/clj_core_s5_spike.edn"))
        ms (Math/round (/ (- (System/nanoTime) t0) 1e6))]
    (println "S5 spike:" (count rows) "forms in" ms "ms")
    (testing "the relation is one mutual block of three inductive predicates"
      (let [^ansatz.kernel.ConstantInfo rec (env/lookup (a/env) (name/from-string "S5.BS.rec"))]
        (is (= 3 (.numMotives rec)))))
    (doseq [n spike-theorems]
      (is (theorem-ok? n) n))))

(deftest s5-real-evaluator-probe
  (if-not (System/getenv "CLJ_CORE_S5_PROBE")
    (println "SKIP s5-real-evaluator-probe (set CLJ_CORE_S5_PROBE to run it)")
    (do
      ((requiring-resolve 'ansatz.clj-core.eval/install!))
      (let [t0 (System/nanoTime)
            rows (core/eval-forms! (core/read-forms "ansatz/clj_core_s5_real_probe.edn"))]
        (println "S5 real-evaluator probe:" (mapv (juxt :form :ms) rows)
                 "total" (Math/round (/ (- (System/nanoTime) t0) 1e6)) "ms"))
      (doseq [n ["CljCore.S5spike.ev_val" "CljCore.S5spike.lift_let"
                 "CljCore.S5spike.lift_bound_next" "CljCore.S5spike.ev_let_val"
                 "CljCore.S5spike.example_two" "CljCore.S5spike.example_three"]]
        (is (theorem-ok? n) n)))))
