;   Copyright (c) 2026 Christian Weilbach. All rights reserved.
;   The use and distribution terms for this software are covered by the
;   Eclipse Public License 1.0 (http://opensource.org/licenses/eclipse-1.0.php)
;   which can be found in the file epl-v10.html at the root of this distribution.
;   By using this software in any fashion, you are agreeing to be bound by
;   the terms of this license.
;   You must not remove this notice, or any other, from this software.

(ns ansatz.clj-core.embed
  "The embedding chain of the three Clojure data universes (doc/clj-core-design.md §3.4):

     iotaV : Value  → CljM.V          piV : CljM.V → Option Value     (ιV / πV)
     iotaM : CljM.V → CljCore.Tm      piM : CljCore.Tm → Option CljM.V (ιM / πM)

   iotaV/piV are the boundary codecs `CljM.ofValue`/`CljM.toValue?` of a/foreign ^:model
   (ansatz.clj-model.boundary), which become proved here. iotaM maps CljM's chains to lists,
   longs out of range to BigInt atoms, strings, keywords and symbols to UTF-16 code units with
   the namespace split off (the JVM's Symbol.intern rule), doubles to their bit patterns, and
   maps of 9+ entries to hashed maps (CljM, like JVM 1.12, treats them as hash maps).

   Round trips (resource ansatz/clj_core/embed.edn), under the conventions of §3.4 item 4 as
   hypotheses:
   - CljCore.piV_iotaV:  wfV 0 v → piV (iotaV v) = some v, for a well-formed Value: chains only
     under vvec/vmap/vset, longs in range, maps of at most 8 and sets of at most 1 entry (larger
     ones iterate in hash order, which CljM.toValue? refuses), no duplicate keys (CljM.keq);
   - CljCore.piM_iotaM:  wfM 0 x → piM (iotaM x) = some x, for a well-formed CljM.V: chains only
     under collections, no doubles. Strings round-trip by Lean's String.ofList_toList (bundled
     Init tier); CljCore.piM_iotaM_all takes it as its hypothesis `hstr`.
   Doubles: Lean's Float is opaque, so their round trip cannot be proved; iotaM takes the bits
   with `CljCore.dblBits` (Lean's opaque Float.toBits, also absent from the bundled Init; at
   runtime Double/doubleToRawLongBits) and piM goes back with Float.ofBits. That round trip,
   and the whole chain on generated values, are tested (modules/clj-core/test/ansatz/clj_core_test.clj).

   `install!` installs CljCore (ansatz.clj-core/install!), the Value type, the CljM model with
   its codecs, and then these forms."
  (:require [ansatz.core :as a]
            [ansatz.clj-core :as cc]
            [ansatz.clj-model.boundary :as b]
            [ansatz.codegen :as cg]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.expr :as e]
            [ansatz.kernel.name :as name]
            [ansatz.surface.data :as data]))

;; ── Doubles: the bit pattern (Lean's opaque Float.toBits) ───────────────────────────────────

(defn float-bits
  "Float.toBits at runtime: the raw IEEE bits of `x` as a UInt64 (a Nat: above Long/MAX_VALUE a
   BigInt, as ansatz.codegen.lean-runtime represents UInt64)."
  [x]
  (let [b (Double/doubleToRawLongBits (double x))]
    (if (neg? b) (+ (bigint b) 18446744073709551616N) b)))

(defn- define-dbl-bits!
  "`CljCore.dblBits : Float → UInt64`, an opaque constant as Lean's `opaque Float.toBits`
   (its value, the default 0, is never unfolded), lowered to `float-bits`."
  []
  (when-not (cc/installed-const? "CljCore.dblBits")
    (cc/eval-forms! ['(a/defn CljCore.dblBitsDefault [f :- Float] UInt64 0)])
    (let [^ansatz.kernel.ConstantInfo d (env/lookup (a/env) (name/from-string "CljCore.dblBitsDefault"))
          ci (env/mk-opaque (name/from-string "CljCore.dblBits") [] (.type d) (.value d))]
      (reset! @#'a/ansatz-env (env/check-constant (a/env) ci))))
  (swap! a/codegen-registry assoc "CljCore.dblBits"
         (fn [env expr names]
           (if (e/app? expr)
             (list `float-bits (cg/ansatz->clj env (e/app-arg expr) names))
             `float-bits))))

;; ── Installation ────────────────────────────────────────────────────────────────────────────

(def resource "ansatz/clj_core/embed.edn")

(def last-install (atom nil))

(defn installed? [] (cc/installed-const? "CljCore.piV_iotaV"))

(defn install!
  "Install CljCore, the Value type, the CljM model and codecs, and the embedding chain with its
   round-trip theorems, on the current env (an Init env). Idempotent. Returns :installed."
  []
  (cc/install!)
  (locking #'install!
    (when-not (installed?)
      (let [t0 (System/nanoTime)]
        (binding [a/*verbose* false]
          (data/install-value-type!)
          (b/install-codecs!))
        (let [t1 (System/nanoTime)]
          (define-dbl-bits!)
          (let [rows (cc/eval-forms! (cc/read-forms resource))]
            (reset! last-install {:ms (Math/round (/ (- (System/nanoTime) t0) 1e6))
                                  :model-ms (Math/round (/ (- t1 t0) 1e6))
                                  :forms rows}))))))
  :installed)
