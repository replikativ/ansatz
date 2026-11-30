;   Copyright (c) 2026 Christian Weilbach. All rights reserved.
;   The use and distribution terms for this software are covered by the
;   Eclipse Public License 1.0 (http://opensource.org/licenses/eclipse-1.0.php)
;   which can be found in the file epl-v10.html at the root of this distribution.
;   By using this software in any fashion, you are agreeing to be bound by
;   the terms of this license.
;   You must not remove this notice, or any other, from this software.

(ns ansatz.clj-core
  "CljCore: an executable, host-parameterized semantics of a core of Clojure, defined in Ansatz
   (design: doc/clj-core-design.md). This namespace installs the S1b layer:

   - types (resource ansatz/clj_core/types.edn): the L0 atoms, kinds, orders, error kinds and
     catch selectors; the mutual block {Tm, Arity, Entry, Catch} (one a/mutual: typed children,
     values are terms, de Bruijn; the structure members are records at runtime); PrimOp/PrimRes; the Host record with the jvm112 and js profiles; the
     Oracle; VarCell/World/Heap/Config/Out/Result/Move;
   - syntax (resource ansatz/clj_core/syntax.edn): lift, subst, isVal, isData, WS, erase, the
     activation stamping `stamp` and `inst`, with their lemmas (kernel-checked).

   The embedding chain Value → CljM.V → Tm is ansatz.clj-core.embed.

   Everything is installed lazily by `install!` on the current env (an Init env, e.g. after
   `a/load-init!`), from forms read out of resources: nothing is defined at load or AOT time,
   and the namespaces are excluded from the jar's AOT (build.clj `aot-excluded`).

   Conventions (from the S1a spike, dev/clj_core_spike on branch clj-core/s1a-spike):
   - traversals are one `a/mutual` block with a function per container type (Tm, Arity, Entry,
     Catch, List Tm, …): recursion through List.map/List.all is not structural (gap G8);
   - binder offsets are added on the LEFT, `(+ k j)`, so `k + (j + 1)` and `(k + j) + 1` meet
     under Nat.add_assoc;
   - lemmas over the block `apply @CljCore.Tm.rec` with explicit motives (gap G3); the forms
     spell `@T.rec` as `at!T.rec` (gap G6), rewritten when read;
   - one constructor level per `match` (gap G5, codegen of deep nested patterns)."
  (:require [ansatz.core :as a]
            [ansatz.config :as config]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.name :as name]
            [ansatz.codegen.decl :as decl]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.walk :as walk]))

;; ── Reading and evaluating the resource forms ───────────────────────────────────────────────

(defn- explicit-at
  "`@X` (Lean's explicit application) cannot be written in Clojure source: the reader turns it
   into (clojure.core/deref X). The forms spell it `at!X` (gap G6)."
  [form]
  (walk/postwalk (fn [x] (if (and (symbol? x) (nil? (namespace x)) (str/starts-with? (name x) "at!"))
                           (symbol (str "@" (subs (name x) 3)))
                           x))
                 form))

(defn read-forms
  "The forms of resource `path`, read with the Clojure reader (`*read-eval*` off: data only)."
  [path]
  (let [src (slurp (or (io/resource path) (throw (ex-info "clj-core: missing resource" {:path path}))))]
    (binding [*read-eval* false]
      (with-open [r (java.io.PushbackReader. (java.io.StringReader. src))]
        (vec (take-while #(not= % ::eof) (repeatedly #(read {:eof ::eof} r))))))))

(def ^:private kernel-ns 'ansatz.clj-core.kernel)

(defn the-kernel-ns
  "The namespace the forms are evaluated in (and their compiled functions live in)."
  []
  (or (find-ns kernel-ns)
      (let [n (create-ns kernel-ns)]
        (binding [*ns* n] (refer-clojure) (alias 'a 'ansatz.core))
        n)))

(defn- declared [form]
  (let [[h n] form]
    (case h
      a/mutual (str (second (second form)))
      (str n))))

(defn installed-const? [n] (some? (env/lookup (a/env) (name/from-string n))))

(defn eval-forms!
  "Evaluate the resource forms in order, skipping those whose (first) name is already declared.
   Returns [{:form name :ms ms}] for the forms evaluated."
  [forms]
  (binding [a/*verbose* false
            config/*clj-surface* false
            *ns* (the-kernel-ns)]
    (vec
     (for [form forms
           :when (not (installed-const? (declared form)))]
       (let [t0 (System/nanoTime)]
         (eval (explicit-at form))
         {:form (declared form) :ms (Math/round (/ (- (System/nanoTime) t0) 1e6))})))))

(def resources ["ansatz/clj_core/types.edn" "ansatz/clj_core/syntax.edn"])

(def last-install
  "Per-form timings of the last `install!` that defined something."
  (atom nil))

(defn installed? [] (installed-const? "CljCore.ws_inst"))

(defn install!
  "Define CljCore's types and syntax operations, with their lemmas, on the current env (an Init
   env). Idempotent. Returns :installed."
  []
  (locking #'install!
    (when-not (installed?)
      (let [t0 (System/nanoTime)
            rows (into [] (mapcat #(eval-forms! (read-forms %))) resources)]
        (reset! last-install {:ms (Math/round (/ (- (System/nanoTime) t0) 1e6)) :forms rows}))))
  :installed)

;; ── Runtime ─────────────────────────────────────────────────────────────────────────────────

(defn record-ctor
  "The positional constructor of a structure's runtime record (e.g. \"CljCore.Arity\": the
   record CljCore$dot$Arity in the kernel namespace), defined by `install!`."
  [tname]
  (or (some-> (get @a/structure-registry tname) :ctor-sym find-var deref)
      (throw (ex-info "clj-core: no runtime record" {:type tname}))))

(defn core-fn
  "The compiled runtime function of a CljCore constant (e.g. \"CljCore.subst\")."
  [kname]
  (or (some-> (find-ns kernel-ns) (ns-resolve (decl/runtime-name (symbol kname))) deref)
      (throw (ex-info "clj-core: no compiled function" {:name kname}))))
