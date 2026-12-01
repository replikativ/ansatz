;   Copyright (c) Rich Hickey. All rights reserved.
;   The use and distribution terms for this software are covered by the
;   Eclipse Public License 1.0 (http://opensource.org/licenses/eclipse-1.0.php)
;   which can be found in the file epl-v10.html at the root of this distribution.
;   By using this software in any fashion, you are agreeing to be bound by
;   the terms of this license.
;   You must not remove this notice, or any other, from this software.
;
;   Portions Copyright (c) 2026 Christian Weilbach
;   Derived from clojure/core.clj (Clojure 1.12.0):
;   the expansion of `loop` (clojure.core/loop), the
;   destructuring of fn parameters (clojure.core/maybe-destructured), and the
;   expansions of `defmulti` and `defmethod`.

(ns ansatz.clj-core.front
  "CljCore S2: the front end (doc/clj-core-design.md §1.1, §1.2). Clojure forms, read by the host
   reader and macroexpanded by the host Clojure 1.12, become closed `CljCore.Tm` terms in the
   runtime representation of ansatz codegen (see ansatz.clj-core.eval).

   - Macros expand with `macroexpand-1` in the probe's namespace; `let`, `loop` and `fn` with
     destructuring patterns are intercepted and destructured over modelled functions
     (ansatz.clj-model.translate/destructure-bindings: the 1.11+ keyword-argument conversion is
     Java interop, here a no-claim primitive).
   - Symbols resolve to locals (de Bruijn: the innermost binder is index 0), to the namespace's
     vars (interned when their `def` is analyzed, as the compiler does), or to clojure.core vars
     the prelude defines (resource ansatz/clj_core/prelude.edn). A call of a core function at an
     arity where its JVM `:inline` applies becomes the primitive.
   - `loop*` binds its locals with `let*`, then calls a self-recursive function on them; a
     `recur` is a call of the innermost loop's or fn arity's own function, a variadic rest passed
     as one argument (an arity that recurs gets such a loop function around its body). Tail
     position, `try` boundaries and the argument count are checked statically, as the compiler
     does.
   - `fn*` arities: at most one variadic, no two of the same fixed count, no fixed one above the
     variadic one, at most 20 parameters.

   Outcomes: a term, or `{:rejected msg}` where the JVM compiler (and cljs) rejects the form, or
   `{:outside msg :cause k}` for a form outside CljCore (the fragment boundary: primitive hints,
   Ratio/BigInt/BigDecimal constants, records, types, interop, a redefined library var; D12,
   D24), or `{:no-claim msg :cause k}` for a CljCore program the model does not cover (an
   unmodelled library function or macro, a js-tower number). k is a key of
   ansatz.clj-core.causes/registry. Never a guessed term."
  (:require [ansatz.clj-core :as cc]
            [ansatz.clj-core.causes :as causes]
            [ansatz.clj-core.embed :as emb]
            [ansatz.clj-model.translate :as tr]
            [ansatz.core :as a]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.name :as name]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.walk :as walk]))

;; ── Outcomes ────────────────────────────────────────────────────────────────────────────────

(def ^:dynamic *js*
  "Translating for a js host: cljs warns where the JVM compiler rejects, except for the checks
   `reject-shared!` marks (recur, inline arity, calling nil), so a JVM-only rejection is no
   claim there."
  false)

(defn reject-shared!
  "A static rejection the JVM compiler and the cljs analyzer share."
  [msg & [form]]
  (throw (ex-info (str "rejected: " msg) {::outcome {:rejected msg} :form form})))

(defn reject!
  "A static rejection of the JVM compiler; no claim on a js host (cljs may only warn)."
  [msg & [form]]
  (if *js*
    (throw (ex-info (str "no claim: cljs: " msg) {::outcome {:no-claim (str "cljs may only warn: " msg) :cause :static/cljs-warns}
                                                 :form form}))
    (reject-shared! msg form)))

(defn- known-cause! [cause]
  (when-not (causes/known? cause)
    (throw (IllegalArgumentException. (str "clj-core: unknown no-claim cause " cause)))))

(defn no-claim!
  "No claim on a CljCore program, for `cause` (a key of ansatz.clj-core.causes/registry)."
  [cause msg & [form]]
  (known-cause! cause)
  (throw (ex-info (str "no claim: " msg) {::outcome {:no-claim msg :cause cause} :form form})))

(defn outside!
  "The form is outside CljCore (the fragment boundary, D24), for `cause`."
  [cause msg & [form]]
  (known-cause! cause)
  (throw (ex-info (str "outside CljCore: " msg) {::outcome {:outside msg :cause cause} :form form})))

(defn outcome-of
  "The front end's outcome map of an exception it threw, else nil."
  [e]
  (::outcome (ex-data e)))

;; ── Runtime representation ──────────────────────────────────────────────────────────────────
;; [ctor-index field…] for inductives, records for the structures of the term block (Arity,
;; Entry, Catch: keyword fields :n :rest :body, :k :v, :sel :h), [field…] for other
;; one-constructor types (Prod), an enumeration by its index (0 as nil), Option as nil / the
;; value, lists as seqs.

(defn enum [i] (when-not (zero? i) i))

(defn tlist [xs] (apply list xs))

(defn units "UTF-16 code units of a string." [^String s] (tlist (map int s)))

(defn name-units "A qualified name ns/name." [ns nm] (units (str ns "/" nm)))

(def a-nil [0])
(defn a-bool [b] [1 b])
(defn a-long [i] [2 i])
(defn a-big [i] [3 i])
(defn a-dbl [bits] [4 bits])
(defn a-char [c] [5 c])
(defn a-str [s] [6 (units s)])
(defn a-kw [k] [7 (some-> (namespace k) units) (units (name k))])
(defn a-sym [s] [8 (some-> (namespace s) units) (units (name s))])

(def k-list [0])
(def k-vec [1])
(defn k-seq [hashed?] [2 (enum (if hashed? 1 0))])
(def k-set [3])
(def ord-ins nil)
(def ord-hashed 1)

(defn lit [atom] [0 atom])
(defn coll [k items] [1 k (tlist items)])
(defn hmap [ord entries] [2 ord (tlist entries)])
(defn ent [e] [3 e])
(defn entry [k v] ((cc/record-ctor "CljCore.Entry") k v))
(defn fnv [self? arities] [4 0 self? (tlist arities)])
(defn arity [n rest? body] ((cc/record-ctor "CljCore.Arity") n rest? body))
(defn vref [g] [6 g])
(defn tvar [i] [9 i])
(defn app [f xs] [10 f (tlist xs)])
(defn let_ [e b] [11 e b])
(defn if_ [c t e] [12 c t e])
(defn letfn_ [fs b] [13 (tlist (map tlist fs)) b])
(defn glob [g] [14 g])
(defn prim [op xs] [15 op (tlist xs)])
(defn throw_ [e] [16 e])
(defn try_ [b cs fin] [17 b (tlist cs) fin])
(defn def_ [g e] [18 g e])
(defn catch_ [sel h] ((cc/record-ctor "CljCore.Catch") sel h))
(defn setv [g e] [19 g e])
(defn binding_ [ps b] [20 (tlist (map (fn [[g t]] [g t]) ps)) b])
(defn quiet_ [b] [22 b])

(def sel-all [0])
(def sel-exception [1])
(def sel-ex-info [2])
(defn sel-kind [k] [3 k])

(def err-kinds [:info :arith :type :arity :index :illegalArg :illegalState :assertion :unsupported :npe :illegalAccess])
(defn err-kind [k] (enum (.indexOf ^java.util.List err-kinds k)))

(def nil-tm (lit a-nil))

(defn- ctor-names
  "The constructor names of an inductive type in the current env, in index order."
  [tname]
  (let [^ansatz.kernel.ConstantInfo ci (env/lookup (a/env) (name/from-string tname))]
    (mapv #(last (str/split (str %) #"\.")) (.ctors ci))))

(def ^:private prim-index
  (delay (into {} (map-indexed (fn [i n] [(keyword n) i])) (ctor-names "CljCore.PrimOp"))))

(def prim-names
  "PrimOp's constructor names in index order (keywords)."
  (delay (mapv keyword (ctor-names "CljCore.PrimOp"))))

(def why-names
  "CljCore.Why's constructor names in index order (keywords; ansatz.clj-core.causes/why-ctors)."
  (delay (mapv keyword (ctor-names "CljCore.Why"))))

(defn prim-op
  "The runtime value of PrimOp constructor `k` (a keyword, e.g. :add)."
  [k]
  (if-let [i (get @prim-index k)]
    (enum i)
    (throw (ex-info "clj-core: unknown primitive" {:op k}))))

;; ── Profiles ────────────────────────────────────────────────────────────────────────────────

(def profiles
  "Front-end facts per model profile: chars as strings and doubles (no claim) on the js hosts,
   and which catch class names select what."
  {:jvm112 {:host :jvm}
   :jvm113 {:host :jvm}
   :bb {:host :jvm}
   :js {:host :js}
   :nbb {:host :js}})

(defn js? [env] (= :js (get-in profiles [(:profile env) :host])))

;; ── Constants ───────────────────────────────────────────────────────────────────────────────

(def ^:private long-min Long/MIN_VALUE)
(def ^:private long-max Long/MAX_VALUE)

(defn- big-int [x]
  (when (or (instance? clojure.lang.BigInt x) (instance? java.math.BigInteger x)) (bigint x)))

(declare const-tm)

(defn- atom-tm [env x]
  (cond
    (nil? x) a-nil
    (boolean? x) (a-bool x)
    (instance? Long x) (if (and (js? env) (> (Math/abs (double x)) 9007199254740991.0))
                         (no-claim! :tower/js-unsafe-long "a long outside the safe integers on the js tower" x)
                         (a-long x))
    (instance? Integer x) (a-long (long x))
    ;; D24: a BigInt constant is outside CljCore (CljM folds one in long range into a long; the
    ;; model has no arithmetic on them, §1.3)
    (big-int x) (outside! :outside/bigint (if (<= long-min (big-int x) long-max) "a BigInt in long range" "a BigInt constant") x)
    ;; on the js tower a number is a double; an integral one in the safe range is the same
    ;; number as the integer (cljs reads 1.0 as 1); -0.0 and the others are no claim there
    (double? x) (if (js? env)
                  (if (and (== x (Math/rint x)) (<= (Math/abs x) 9007199254740991.0)
                           (not (and (zero? x) (neg? (Math/copySign 1.0 x)))))
                    (a-long (long x))
                    (no-claim! :tower/js-double "a double on the js tower" x))
                  (a-dbl (emb/float-bits x)))
    (char? x) (if (js? env) (a-str (str x)) (a-char (int x)))
    (string? x) (a-str x)
    (keyword? x) (a-kw x)
    (symbol? x) (a-sym x)
    :else (outside! (cond (ratio? x) :outside/ratio (decimal? x) :outside/bigdec :else :outside/constant)
                    (str "a constant of type " (.getName (class x))) x)))

(defn constant-form?
  "Is the (unevaluated) form a constant: an atom, a quoted datum, or a collection of constants?"
  [form]
  (cond
    (symbol? form) false
    (seq? form) (or (empty? form) (and (= 'quote (first form)) (= 2 (count form))))
    (map? form) (every? (fn [[k v]] (and (constant-form? k) (constant-form? v))) form)
    (coll? form) (every? constant-form? form)
    :else true))

(defn- map-ord [n] (if (<= n 8) ord-ins ord-hashed))

(declare js-set-lit map-lit-perm)

(defn const-tm
  "The term of a datum (a quoted form, or an evaluated constant). On the js hosts a set of 2+
   elements is built in the oracle's order (js-set-lit), so the term may need evaluation."
  [env x]
  (cond
    (seq? x) (coll k-list (map #(const-tm env %) x))
    (map-entry? x) (ent (entry (const-tm env (key x)) (const-tm env (val x))))
    (vector? x) (coll k-vec (map #(const-tm env %) x))
    ;; Clojure 1.13 keeps a literal of 9-64 entries an array map in source order (canBePAM), which
    ;; the 1.12 reader of the model loses: its insertion order is the oracle's (litPerm)
    (and (map? x) (= :jvm113 (:profile env)) (> (count x) 8))
    (map-lit-perm (map (fn [[k v]] (coll k-vec [(const-tm env k) (const-tm env v)])) x))
    (map? x) (hmap (map-ord (count x)) (map (fn [[k v]] (entry (const-tm env k) (const-tm env v))) x))
    (and (set? x) (js? env) (> (count x) 1)) (js-set-lit (map #(const-tm env %) x))
    (set? x) (coll k-set (map #(const-tm env %) x))
    (coll? x) (outside! :outside/constant "a constant collection of an unmodelled type" x)
    :else (lit (atom-tm env x))))

(defn- unquote-const
  "The datum a constant form evaluates to."
  [form]
  (cond
    (seq? form) (if (empty? form) form (second form))
    (map-entry? form) form
    (map? form) (into {} (map (fn [[k v]] [(unquote-const k) (unquote-const v)])) form)
    (vector? form) (mapv unquote-const form)
    (set? form) (into #{} (map unquote-const) form)
    :else form))

;; ── Environment ─────────────────────────────────────────────────────────────────────────────
;; :ns       the namespace the forms are in (a string)
;; :profile  :jvm112 :bb :js :nbb
;; :interned atom: #{"ns/name" …} the namespace's vars interned so far
;; :core     #{sym …} the library names the prelude defines, qualified (clojure.core/map,
;;           clojure.string/join)
;; :prelude? compiling the prelude: defs go to :lib-ns (clojure.core, or the namespace an in-ns
;;           of the prelude selected), `prim*` is available
;; :locals   [sym …], innermost last
;; :recur    {:self sym :n count :used atom} the innermost loop or fn arity, or nil
;; :tail?    in tail position of the recur target
;; :try?     inside a try body below the recur target

(defn- local-index [env sym]
  (let [ls (:locals env)
        i (.lastIndexOf ^java.util.List ls sym)]
    (when (>= i 0) (- (count ls) 1 i))))

(defn- push [env & syms] (update env :locals into syms))

(defn- non-tail [env] (assoc env :tail? false))

(defn- the-ns-obj [env]
  (or (find-ns (symbol (:ns env)))
      (let [n (create-ns (symbol (:ns env)))] (binding [*ns* n] (refer-clojure)) n)))

(defn- def-ns [env] (if (:prelude? env) (or (:lib-ns env) "clojure.core") (:ns env)))

(def library-nss
  "The namespaces the prelude defines vars in (S4 stage 2: clojure.string besides clojure.core)."
  #{"clojure.core" "clojure.string"})

(defn- lib-var
  "The host's var `ns`/`sym` when it is that namespace's own (not one it refers)."
  [ns sym]
  (when-let [n (find-ns (symbol ns))]
    (let [v (ns-resolve n sym)]
      (when (and (var? v) (= ns (str (:ns (meta v))))) v))))

(defn- core-var [sym] (lib-var "clojure.core" sym))

(defn resolve-global
  "The global a symbol names: {:user name-string} | {:core qualified-sym :var v} (a public var of
   a library namespace, clojure.core or clojure.string; in the prelude also a private one, or a
   prelude name without a host var), or nil (unresolvable). Throws no-claim for names outside the
   modelled namespaces. In the prelude an unqualified name is first the current library
   namespace's own, then clojure.core's."
  [env sym]
  (let [ns (namespace sym) nm (name sym)
        user (str (def-ns env) "/" nm)
        lib (fn [lns] (let [q (symbol lns nm) v (lib-var lns (symbol nm))]
                        (cond
                          (and v (or (:prelude? env) (not (:private (meta v))))) {:core q :var v}
                          (and (:prelude? env) (contains? (:core env) q)) {:core q})))]
    (cond
      (and (nil? ns) (not (:prelude? env)) (contains? @(:interned env) user)) {:user user}
      (nil? ns) (or (when (and (:prelude? env) (not= (def-ns env) "clojure.core")) (lib (def-ns env)))
                    (lib "clojure.core"))
      (and (= ns (def-ns env)) (not (:prelude? env))) (when (contains? @(:interned env) user) {:user user})
      (contains? library-nss ns) (lib ns)
      :else (no-claim! :lib/namespace (str "a name outside the modelled namespaces: " sym) sym))))

;; A form the model makes no claim on may still define names on the host (defrecord, defprotocol,
;; a def inside it): a later reference to one of them is no claim, not "unable to resolve".
(defn names-maybe-defined
  "The names a form outside the model may define: every symbol in it, and the defs of its full
   macroexpansion (best effort)."
  [env form]
  (let [acc (atom #{})
        note (fn [x] (when (symbol? x) (swap! acc conj (name x))) x)]
    (walk/postwalk note form)
    (try (walk/postwalk (fn [x] (when (and (seq? x) (= 'def (first x)) (symbol? (second x))) (swap! acc conj (name (second x)))) x)
                        (binding [*ns* (the-ns-obj env)] (walk/macroexpand-all form)))
         (catch Throwable _ nil))
    @acc))

(defn- unresolved! [env msg s form]
  (if (some-> (:shadowed env) deref (contains? (name s)))
    (no-claim! :front/shadowed (str "a name a form outside the model may define: " s) form)
    (reject! msg form)))

(defn- global-units [g]
  (if-let [u (:user g)]
    (let [[ns nm] (str/split u #"/" 2)] (name-units ns nm))
    (name-units (namespace (:core g)) (name (:core g)))))

;; ── Macroexpansion ──────────────────────────────────────────────────────────────────────────

(def special '#{quote if do let* fn* loop* recur letfn* throw try def var
                new . set! monitor-enter monitor-exit case* deftype* reify* import* clojure.core/import* &})

(defn- macro-cause
  "The cause of an unmodelled core macro: outside CljCore (records, types, protocols, interop,
   namespaces, macro definitions: D24), or a no claim (concurrency, output, the rest)."
  [vname]
  (condp contains? vname
    '#{defprotocol defrecord deftype reify extend-type extend-protocol definterface} :outside/record
    '#{proxy gen-class memfn} :outside/interop
    '#{ns in-ns import require use refer} :outside/namespace
    '#{defmacro} :outside/macro-def
    '#{future locking sync dosync io!} :lib/concurrency
    '#{with-out-str time} :output
    '#{assert} :lib/pre-post
    :lib/unmodelled-macro))

(defn- head-var [env head]
  (when (and (symbol? head) (nil? (local-index env head)) (not (special head)))
    (try (ns-resolve (the-ns-obj env) head) (catch Exception _ nil))))

(def ^:private unmodelled-macros
  "Core macros whose expansion is state, laziness or host interop the model leaves to later
   steps: no claim."
  '#{with-redefs-fn dotimes delay future
     defmacro defprotocol defrecord deftype reify extend-type extend-protocol
     ns in-ns import require use refer locking time with-out-str with-open io! sync dosync
     defonce definterface proxy gen-class memfn assert swap-vals! with-local-vars
     with-bindings with-in-str with-precision})

(defn- patterned? [bv] (and (vector? bv) (some #(not (symbol? %)) (take-nth 2 bv))))

(def ^:private no-claim-form '(ansatz.clj-core/no-claim))
(def ^:private no-claim-form-cause :clj-core/kwargs-destructure)

;; heads of the front end's own forms (uninterned, so a program cannot write them)
(def ^:private binding-head (gensym "cljcore-binding__"))
(def ^:private with-redefs-head (gensym "cljcore-with-redefs__"))
(def ^:private vswap-head (gensym "cljcore-vswap__"))
(def ^:private case-head (gensym "cljcore-case__"))
(def ^:private prim-head (gensym "cljcore-prim__"))
(def ^:private observe-head (gensym "cljcore-observe__"))
(def ^:private core-call-head (gensym "cljcore-core-call__"))

(defn observe-form
  "The probe value of `form` observed as the harness realizes it (the prelude's
   clojure.core/observe, S4b §10.5), a front-end form no program can write."
  [form]
  (list observe-head form))

(defn- prim-form [op & args] (list* prim-head op args))

(defn- core-call
  "A call of the prelude's clojure.core/NM (a name the host's clojure.core need not have), a
   front-end form no program can write."
  [nm & args]
  (list* core-call-head nm args))

(defn- destructure-bv
  "A binding vector with patterns → plain bindings (CljM's port of clojure.core/destructure);
   the keyword-argument conversion of a seq (Java interop in 1.11+) is no claim."
  [form bv]
  (let [r (try (tr/destructure-bindings form bv)
               (catch clojure.lang.ExceptionInfo e (no-claim! :front/destructuring (str "destructuring: " (ex-message e)) form)))]
    (walk/postwalk #(if (= % '(throw nil)) no-claim-form %) r)))

;; ── The fragment (doc/clj-core-design.md §1.1, "CljCore programs") ─────────────────────────
;; Outside it, translation is no claim: primitive type hints (the compiling JVM coerces or throws
;; at a ^long/^double parameter, argument vector or fn name; a primitive local is a compile
;; error), ^:const (inlined at analysis; cljs rejects a redefinition), and metadata whose values
;; are not constants (the JVM, SCI and cljs evaluate a literal's or fn's metadata, the JVM and SCI
;; a def name's). The reader's positions and non-primitive tags are ignored; they are hints.

(def ^:private primitive-tags
  '#{long double int float short byte char boolean void
     longs doubles ints floats shorts bytes chars booleans objects})

(defn- primitive-tag? [x]
  (let [t (:tag (meta x))]
    (or (contains? primitive-tags t) (contains? primitive-tags (:rettag (meta x))))))

(def ^:private ignored-meta #{:line :column :file :end-line :end-column :tag :rettag})

(defn check-fragment!
  "No claim when form x carries a primitive tag or metadata with a non-constant value."
  [x]
  (when (primitive-tag? x) (outside! :outside/prim-hint "a primitive type hint (outside the fragment)" x))
  (when (some (fn [[k v]] (and (not (ignored-meta k)) (not (constant-form? v)))) (meta x))
    (outside! :outside/computed-meta "metadata with a computed value (outside the fragment)" x)))

(defn- check-params! [params]
  (check-fragment! params)
  (doseq [p params :when (symbol? p)] (check-fragment! p)))

(defn- desugar-fn
  "(fn name? [params] body…) or with arities, patterns destructured as `fn` does: a pattern
   parameter is a fresh symbol bound by a let around the body."
  [form]
  (check-fragment! form)
  (let [[_ & more] form
        self (when (symbol? (first more)) (first more))
        _ (when self (check-fragment! self))
        more (if self (rest more) more)
        arities (if (vector? (first more)) [more] more)
        arity (fn [[params & body]]
                (when-not (vector? params) (reject! "fn: parameter declaration is not a vector" form))
                (check-params! params)
                (let [pats (atom [])
                      ps (mapv (fn [p] (if (or (symbol? p)) p
                                           (let [g (gensym "p__")] (swap! pats conj p g) g)))
                               params)
                      ;; a :pre/:post map is a condition (assert: interop)
                      _ (when (and (map? (first body)) (next body)) (no-claim! :lib/pre-post "fn :pre/:post conditions" form))]
                  (list ps (if (seq @pats)
                             (list 'let* (destructure-bv form @pats) (cons 'do body))
                             (cons 'do body)))))]
    (list* 'fn* (concat (when self [self]) (map arity arities)))))

;   Copyright (c) Rich Hickey. All rights reserved.
;   The use and distribution terms for this software are covered by the
;   Eclipse Public License 1.0 (http://opensource.org/licenses/eclipse-1.0.php)
;   which can be found in the file epl-v10.html at the root of this distribution.
;   By using this software in any fashion, you are agreeing to be bound by
;   the terms of this license.
;   You must not remove this notice, or any other, from this software.
;
;   Portions Copyright (c) 2026 Christian Weilbach.
;   Derived from clojure/core.clj (Clojure 1.12.0).
;
;   Applies to the `loop` branch of expand-1 below, which follows the expansion of the
;   clojure.core/loop macro, to desugar-fn above, which follows the parameter
;   destructuring of clojure.core/fn (maybe-destructured), and to expand-for and
;   expand-doseq below, the expansions of clojure.core/for and clojure.core/doseq.
;
;   S4b (doc/clj-core-design.md §10.4): `for` and `doseq` expand as clojure.core 1.12.0's macros
;   do, with their chunked branches; their interop becomes the model's chunk primitives:
;   (.nth c i) is (nth c i), (int x) is x, unchecked-inc is inc, and for's chunk buffer is a
;   vector the inner-most loop accumulates (chunk-append, then chunk: (prim chunkOf b)), with a
;   flag for a :while that stopped it.

(defn- for-err [form & msg] (reject-shared! (apply str msg) form))

(defn expand-for
  "clojure.core/for's expansion (1.12.0), as above."
  [form]
  (let [[_ seq-exprs body-expr & more] form]
    (when-not (and (vector? seq-exprs) (even? (count seq-exprs)) (empty? more))
      (reject-shared! "for requires a vector with an even number of forms and one body" form))
    (let [to-groups (fn [seq-exprs]
                      (reduce (fn [groups [k v]]
                                (if (keyword? k)
                                  (conj (pop groups) (conj (peek groups) [k v]))
                                  (conj groups [k v])))
                              [] (partition 2 seq-exprs)))
          emit-bind (fn emit-bind [[[bind expr & mod-pairs]
                                    & [[_ next-expr] :as next-groups]]]
                      (let [giter (gensym "iter__")
                            gxs (gensym "s__")
                            do-mod (fn do-mod [[[k v :as pair] & etc]]
                                     (cond
                                       (= k :let) `(let ~v ~(do-mod etc))
                                       (= k :while) `(when ~v ~(do-mod etc))
                                       (= k :when) `(if ~v
                                                      ~(do-mod etc)
                                                      (recur (rest ~gxs)))
                                       (keyword? k) (for-err form "Invalid 'for' keyword " k)
                                       next-groups
                                       (let [iterys (gensym "iterys__") fs (gensym "fs__")]
                                         `(let [~iterys ~(emit-bind next-groups)
                                                ~fs (seq (~iterys ~next-expr))]
                                            (if ~fs
                                              (concat ~fs (~giter (rest ~gxs)))
                                              (recur (rest ~gxs)))))
                                       :else `(cons ~body-expr
                                                    (~giter (rest ~gxs)))))]
                        (if next-groups
                          ;; not the inner-most loop
                          `(fn ~giter [~gxs]
                             (lazy-seq
                              (loop [~gxs ~gxs]
                                (when-first [~bind ~gxs]
                                  ~(do-mod mod-pairs)))))
                          ;; inner-most loop: the chunk buffer is the accumulated vector gb; the loop
                          ;; gives [continue? gb] (false: a :while stopped it)
                          (let [gi (gensym "i__")
                                gb (gensym "b__")
                                c (gensym "c__")
                                size (gensym "size__")
                                r (gensym "r__")
                                do-cmod (fn do-cmod [[[k v :as pair] & etc]]
                                          (cond
                                            (= k :let) `(let ~v ~(do-cmod etc))
                                            (= k :while) `(if ~v ~(do-cmod etc) [false ~gb])
                                            (= k :when) `(if ~v
                                                           ~(do-cmod etc)
                                                           (recur (inc ~gi) ~gb))
                                            (keyword? k) (for-err form "Invalid 'for' keyword " k)
                                            :else
                                            `(recur (inc ~gi) (conj ~gb ~body-expr))))]
                            `(fn ~giter [~gxs]
                               (lazy-seq
                                (loop [~gxs ~gxs]
                                  (when-let [~gxs (seq ~gxs)]
                                    (if (chunked-seq? ~gxs)
                                      (let [~c (chunk-first ~gxs)
                                            ~size (count ~c)
                                            ~r (loop [~gi 0 ~gb []]
                                                 (if (< ~gi ~size)
                                                   (let [~bind (nth ~c ~gi)]
                                                     ~(do-cmod mod-pairs))
                                                   [true ~gb]))]
                                        (if (nth ~r 0)
                                          (chunk-cons
                                           ~(prim-form :chunkOf `(nth ~r 1))
                                           (~giter (chunk-rest ~gxs)))
                                          (chunk-cons ~(prim-form :chunkOf `(nth ~r 1)) nil)))
                                      (let [~bind (first ~gxs)]
                                        ~(do-mod mod-pairs)))))))))))
          iter (gensym "iter__")]
      `(let [~iter ~(emit-bind (to-groups seq-exprs))]
         (~iter ~(second seq-exprs))))))

(defn expand-doseq
  "clojure.core/doseq's expansion (1.12.0), as above."
  [form]
  (let [[_ seq-exprs & body] form]
    (when-not (and (vector? seq-exprs) (even? (count seq-exprs)))
      (reject-shared! "doseq requires a vector with an even number of forms" form))
    (let [step (fn step [recform exprs]
                 (if-not exprs
                   [true `(do ~@body)]
                   (let [k (first exprs)
                         v (second exprs)]
                     (if (keyword? k)
                       (let [steppair (step recform (nnext exprs))
                             needrec (steppair 0)
                             subform (steppair 1)]
                         (cond
                           (= k :let) [needrec `(let ~v ~subform)]
                           (= k :while) [false `(when ~v
                                                  ~subform
                                                  ~@(when needrec [recform]))]
                           (= k :when) [false `(if ~v
                                                 (do
                                                   ~subform
                                                   ~@(when needrec [recform]))
                                                 ~recform)]
                           :else (for-err form "Invalid 'doseq' keyword " k)))
                       (let [seq- (gensym "seq_")
                             chunk- (gensym "chunk_")
                             count- (gensym "count_")
                             i- (gensym "i_")
                             c (gensym "c_")
                             recform `(recur (next ~seq-) nil 0 0)
                             steppair (step recform (nnext exprs))
                             needrec (steppair 0)
                             subform (steppair 1)
                             recform-chunk
                             `(recur ~seq- ~chunk- ~count- (inc ~i-))
                             steppair-chunk (step recform-chunk (nnext exprs))
                             subform-chunk (steppair-chunk 1)]
                         [true
                          `(loop [~seq- (seq ~v), ~chunk- nil,
                                  ~count- 0, ~i- 0]
                             (if (< ~i- ~count-)
                               (let [~k (nth ~chunk- ~i-)]
                                 ~subform-chunk
                                 ~@(when needrec [recform-chunk]))
                               (when-let [~seq- (seq ~seq-)]
                                 (if (chunked-seq? ~seq-)
                                   (let [~c (chunk-first ~seq-)]
                                     (recur (chunk-rest ~seq-) ~c
                                            (count ~c) 0))
                                   (let [~k (first ~seq-)]
                                     ~subform
                                     ~@(when needrec [recform]))))))])))))]
      (nth (step nil (seq seq-exprs)) 1))))
(defn- expand-defmulti
  "(defmulti name docstring? attr-map? dispatch-fn & options), as clojure.core's: the name is
   interned, then defined as a new multimethod unless it holds one already (JVM: a MultiFn root;
   cljs's defonce: any root). The value is the var (the def's) or nil. A :hierarchy option is no
   claim (hierarchies are not modelled, D26)."
  [env form]
  (let [[_ mm-name & opts] form
        _ (when-not (symbol? mm-name) (reject! "First argument to def must be a Symbol" form))
        opts (if (string? (first opts)) (next opts) opts)
        [attrs opts] (if (map? (first opts)) [(first opts) (next opts)] [nil opts])
        [dispatch-fn & options] opts]
    (when-not opts (no-claim! :multi/options "defmulti without a dispatch function" form))
    (when (and attrs (not (constant-form? attrs)))
      (outside! :outside/computed-meta "defmulti attributes with a computed value" form))
    (when (odd? (count options)) (no-claim! :multi/options "defmulti options with an odd count" form))
    (let [options (apply hash-map options)]
      (when (contains? options :hierarchy) (no-claim! :multi/hierarchy "defmulti with a :hierarchy" form))
      (when (seq (dissoc options :default)) (no-claim! :multi/options "defmulti with an unknown option" form))
      (swap! (:interned env) conj (str (def-ns env) "/" (name mm-name)))
      (list 'if (if (js? env) (prim-form :boundQ (list 'var mm-name)) (core-call "multi-of" (list 'var mm-name)))
            nil
            (list 'def mm-name (core-call "multi-new" dispatch-fn (get options :default :default)))))))

(defn- expand-defmethod
  "(defmethod multifn dispatch-val & fn-tail), as clojure.core's (. multifn addMethod
   dispatch-val (fn & fn-tail)): the multimethod value, then the dispatch value, then the fn."
  [form]
  (let [[_ multifn dispatch-val & fn-tail] form]
    (core-call "multi-add" multifn dispatch-val (list* 'fn fn-tail))))

(defn expand-1
  "One expansion step of a form whose head is a macro (or nil when it is not a macro call)."
  [env form]
  (let [head (first form)
        v (head-var env head)]
    (when (and (var? v) (:macro (meta v)))
      (let [vname (:name (meta v))
            core? (= "clojure.core" (str (:ns (meta v))))]
        (cond
          (not core?) (outside! :outside/foreign-macro (str "a macro outside clojure.core: " head) form)
          (unmodelled-macros vname) (let [k (macro-cause vname)]
                                      ((if (causes/outside? k) outside! no-claim!) k
                                       (str "the macro " vname " (" (:text (causes/entry k)) ")") form))
          (and (= vname 'let) (patterned? (second form)))
          (list* 'let* (destructure-bv form (second form)) (nnext form))
          (and (= vname 'loop) (patterned? (second form)))
          ;; as clojure.core/loop: the inits destructured once (in order), then a loop* over
          ;; plain symbols whose body destructures again (Clojure-derived: see the notice
          ;; above expand-1)
          (let [bv (second form)
                bs (take-nth 2 bv)
                vs (take-nth 2 (rest bv))
                gs (map #(if (symbol? %) % (gensym "loop__")) bs)
                bfs (vec (mapcat (fn [b v g] (if (symbol? b) [g v] [g v b g])) bs vs gs))]
            (list 'let* (destructure-bv form bfs)
                  (list 'loop* (vec (interleave gs gs))
                        (list* 'let* (destructure-bv form (vec (interleave bs gs))) (nnext form)))))
          (= vname 'fn) (desugar-fn form)
          ;; state macros whose expansions are interop (push-thread-bindings, .bindRoot,
          ;; .reset): translated by the front end (tr-binding, tr-with-redefs, tr-vswap)
          (= vname 'binding) (list* binding-head (rest form))
          (= vname 'with-redefs) (list* with-redefs-head (rest form))
          (= vname 'vswap!) (list* vswap-head (rest form))
          (= vname 'case) (list* case-head (rest form))
          ;; S4b: (lazy-seq body…) is the primitive lazySeq on (fn* [] body…) (§10.2); for and doseq
          ;; expand as above
          (= vname 'lazy-seq) (prim-form :lazySeq (list* 'fn* [] (rest form)))
          (= vname 'for) (expand-for form)
          (= vname 'doseq) (expand-doseq form)
          ;; multimethods (D26): clojure.core's expansions over the prelude's multi-new/multi-add
          (= vname 'defmulti) (expand-defmulti env form)
          (= vname 'defmethod) (expand-defmethod form)
          ;; an expansion to nil or false ((cond), (or), (and false)) is that constant, not
          ;; "no expansion"
          :else (let [x (binding [*ns* (the-ns-obj env)] (macroexpand-1 form))]
                  (if x x (list 'quote x))))))))

;; ── The analysis ────────────────────────────────────────────────────────────────────────────

(declare tr-form)

(defn- tr-body
  "A body of forms (do): nil when empty; a value discarded with a let_ over an unused binder."
  [env forms]
  (let [forms (seq forms)]
    (cond
      (nil? forms) nil-tm
      (nil? (next forms)) (tr-form env (first forms))
      :else (let_ (tr-form (non-tail env) (first forms))
                  (tr-body (push env (gensym "do__")) (next forms))))))

(defn- check-local-name [form s]
  (when-not (symbol? s) (reject! (str "Bad binding form, expected symbol, got: " s) form))
  (when (namespace s) (reject! (str "Can't let qualified name: " s) form))
  (check-fragment! s))

(defn- tr-let [env form]
  (let [[_ bv & body] form]
    (when-not (and (vector? bv) (even? (count bv))) (reject! "let* requires an even number of forms in the binding vector" form))
    (letfn [(go [env pairs]
                (if-let [[[s e] & more] (seq pairs)]
                  (do (check-local-name form s)
                      (let_ (tr-form (non-tail env) e) (go (push env s) more)))
                  (tr-body env body)))]
      (go env (partition 2 bv)))))

(defn- tr-if [env form]
  (case (count form)
    3 (if_ (tr-form (non-tail env) (nth form 1)) (tr-form env (nth form 2)) nil-tm)
    4 (if_ (tr-form (non-tail env) (nth form 1)) (tr-form env (nth form 2)) (tr-form env (nth form 3)))
    (reject! (if (< (count form) 3) "Too few arguments to if" "Too many arguments to if") form)))

;; A body that recurs to a target of k parameters (locals ps on the stack, the last innermost):
;; (loop-fn ps…) where loop-fn binds itself, then k fresh copies of ps, and recur calls it.
(defn- with-recur-target
  "Translate `body-fn` (env → term) where `recur` targets k = (count ps) parameters, the locals
   ps (the last innermost) being the current values. When the body recurs, it becomes
   ((fn* loop [ps…] body) ps…); otherwise it is translated again as the plain body (a body that
   does not recur to this target does not when translated again)."
  [env ps body-fn]
  (let [loop-sym (gensym "recur__")
        used (atom false)
        k (count ps)
        inner (body-fn (-> (apply push env loop-sym ps)
                           (assoc :recur {:self loop-sym :n k :used used} :tail? true :try? false)))]
    (if @used
      (app (fnv true [(arity k false inner)]) (map #(tvar (- k 1 %)) (range k)))
      (body-fn (assoc env :recur {:self loop-sym :n k :used (atom false)} :tail? true :try? false)))))

(defn- tr-loop [env form]
  (let [[_ bv & body] form]
    (when-not (and (vector? bv) (even? (count bv))) (reject! "loop* requires an even number of forms in the binding vector" form))
    (let [pairs (partition 2 bv)
          syms (mapv first pairs)]
      (letfn [(go [env todo]
                  (if-let [[[s e] & more] (seq todo)]
                    (do (check-local-name form s)
                        (let_ (tr-form (non-tail env) e) (go (push env s) more)))
                    (with-recur-target env syms #(tr-body % body))))]
        (go env pairs)))))

(defn- tr-recur [env form]
  (let [{:keys [self n used]} (:recur env)]
    (when (or (not (:tail? env)) (nil? (:recur env)))
      (reject-shared! "Can only recur from tail position" form))
    (when (:try? env) (reject-shared! "Cannot recur across try" form))
    (let [args (rest form)]
      (when (not= n (count args))
        (reject-shared! (format "Mismatched argument count to recur, expected: %d args, got: %d" n (count args)) form))
      (reset! used true)
      (app (tvar (local-index env self)) (map #(tr-form (non-tail env) %) args)))))

;; fn* arities

(defn- parse-params [form params]
  (when-not (vector? params) (reject! "fn* parameter declaration is not a vector" form))
  (check-params! params)
  (let [[fixed [amp rest-sym & extra]] (split-with #(not= '& %) params)]
    (when (or (some #{'&} fixed) (and amp (or (nil? rest-sym) (seq extra))))
      (reject! (str "Invalid parameter list: " params) form))
    (doseq [p (cond-> (vec fixed) rest-sym (conj rest-sym))] (check-local-name form p))
    (when (> (count fixed) 20) (reject! "Can't specify more than 20 params" form))
    {:params (vec fixed) :rest rest-sym}))

(defn- check-arities
  "The JVM compiler's checks on fn* arities. cljs only warns about them (and then emits what
   it emits), so on the js hosts a violation is no claim."
  [env form ars]
  (let [variadic (filter :rest ars)
        fixed (remove :rest ars)
        fail! (fn [msg] (reject! msg form))]
    (when (> (count variadic) 1) (fail! "Can't have more than 1 variadic overload"))
    (when (not= (count fixed) (count (distinct (map #(count (:params %)) fixed))))
      (fail! "Can't have 2 overloads with same arity"))
    (when-let [v (first variadic)]
      (when (some #(> (count (:params %)) (count (:params v))) fixed)
        (fail! "Can't have fixed arity function with more params than variadic function")))))

(defn- parse-fn* [env form]
  (let [[_ & more] form
        self (when (symbol? (first more)) (first more))
        more (if self (rest more) more)
        arities (if (vector? (first more)) [more] more)
        ars (mapv (fn [a]
                    (when-not (seq? a) (reject! "fn*: arity is not a list" form))
                    (assoc (parse-params form (first a)) :body (rest a)))
                  arities)]
    (check-arities env form ars)
    {:self self :arities ars}))

(defn- tr-arity
  "An arity body: `outer` (the self or the group members) are bound above the parameters."
  [env outer {:keys [params rest body]}]
  (let [ps (cond-> params rest (conj rest))
        env (apply push env (concat outer ps))
        body-tm (with-recur-target env ps #(tr-body % body))]
    (arity (count params) (boolean rest) body-tm)))

(defn- tr-fn [env form]
  (check-fragment! form)
  (let [{:keys [self arities]} (parse-fn* env form)]
    (fnv (boolean self) (map #(tr-arity env (if self [self] []) %) arities))))

(defn- tr-letfn [env form]
  (let [[_ bv & body] form]
    (when-not (and (vector? bv) (even? (count bv))) (reject! "letfn* requires an even number of forms" form))
    (let [pairs (partition 2 bv)
          names (mapv first pairs)
          _ (doseq [s names] (check-local-name form s))
          fns (mapv (fn [[s init]]
                      (let [f (loop [f init]
                                (if-let [x (and (seq? f) (not= 'fn* (first f)) (expand-1 env f))] (recur x) f))]
                        (when-not (and (seq? f) (= 'fn* (first f)))
                          (no-claim! :front/letfn "a letfn* binding that is not a fn" form))
                        (let [{:keys [self arities]} (parse-fn* env f)]
                          (when (and self (not= self s)) (no-claim! :front/letfn "a letfn fn with another self name" form))
                          arities)))
                    pairs)
          genv (apply push env names)]
      (letfn_ (map (fn [ars] (map #(tr-arity env names %) ars)) fns)
              (tr-body genv body)))))

;; try / catch / finally

(defn- catch-sel [env cls form]
  (if (js? env)
    (cond
      (= :default cls) sel-all
      (#{'ExceptionInfo 'cljs.core/ExceptionInfo 'cljs.core.ExceptionInfo} cls) sel-ex-info
      (= 'js/Error cls) sel-exception
      :else (no-claim! :front/catch-js (str "catch " cls " (js)") form))
    (let [c (try (binding [*ns* (the-ns-obj env)] (resolve cls)) (catch Exception _ nil))]
      (when-not (class? c) (reject! (str "Unable to resolve classname: " cls) form))
      (condp = c
        Throwable sel-all
        Exception sel-exception
        RuntimeException sel-exception
        clojure.lang.ExceptionInfo sel-ex-info
        ArithmeticException (sel-kind (err-kind :arith))
        ClassCastException (sel-kind (err-kind :type))
        clojure.lang.ArityException (sel-kind (err-kind :arity))
        IndexOutOfBoundsException (sel-kind (err-kind :index))
        IllegalArgumentException (sel-kind (err-kind :illegalArg))
        IllegalStateException (sel-kind (err-kind :illegalState))
        IllegalAccessError (sel-kind (err-kind :illegalAccess))
        AssertionError (sel-kind (err-kind :assertion))
        UnsupportedOperationException (sel-kind (err-kind :unsupported))
        NullPointerException (sel-kind (err-kind :npe))
        (no-claim! :front/catch-class (str "catch " cls) form)))))

(defn- tr-try [env form]
  (let [clauses (rest form)
        op (fn [f] (when (seq? f) (first f)))
        body (take-while #(not (#{'catch 'finally} (op %))) clauses)
        more (drop (count body) clauses)
        catches (take-while #(= 'catch (op %)) more)
        after (drop (count catches) more)
        fin (when (seq after)
              (when (or (next after) (not= 'finally (op (first after))))
                (reject! "finally clause must be last in try expression" form))
              (first after))
        _ (when (some #(not (#{'catch 'finally} (op %))) more)
            (reject! "Only catch or finally clause can follow catch in try expression" form))
        body-tm (tr-body (assoc env :try? true) body)
        cs (mapv (fn [[_ cls sym & h]]
                   (let [sel (catch-sel env cls form)]
                     (check-local-name form sym)
                     (catch_ sel (tr-body (non-tail (push env sym)) h))))
                 catches)
        fin-tm (when fin (tr-body (non-tail env) (rest fin)))]
    (if (and (empty? cs) (nil? fin))
      body-tm
      (try_ body-tm cs fin-tm))))

;; def / var

(defn- tr-def [env form]
  (let [[_ s & more] form]
    (when-not (symbol? s) (reject! "First argument to def must be a Symbol" form))
    (when (and (namespace s) (not= (namespace s) (def-ns env)))
      (reject! "Can't refer to qualified var that doesn't exist" form))
    (let [nm (name s)
          g (str (def-ns env) "/" nm)
          dyn? (boolean (:dynamic (meta s)))
          ;; outside the fragment: ^:const (and any later def of the var), a primitive tag or
          ;; computed metadata on the name; the name is interned (the compiler did), so later
          ;; references resolve
          outside (cond (:const (meta s)) {:outside "a ^:const def (outside the fragment)" :cause :outside/const}
                        (some-> (:consts env) deref (contains? g)) {:outside "a def of a var once ^:const" :cause :outside/const}
                        :else (try (check-fragment! s) nil
                                   (catch clojure.lang.ExceptionInfo e (or (outcome-of e) (throw e)))))
          _ (when outside
              (when (:const (meta s)) (some-> (:consts env) (swap! conj g)))
              (swap! (:interned env) conj g)
              (outside! (:cause outside) (:outside outside) form))
          init (case (count more)
                 0 ::none
                 1 (first more)
                 2 (if (string? (first more)) (second more) (reject! "Too many arguments to def" form))
                 (reject! "Too many arguments to def" form))]
      (when (and (not (:prelude? env)) (core-var (symbol nm)))
        (outside! :outside/library-redef (str "a def that shadows clojure.core/" nm) form))
      ;; the compiler marks a ^:dynamic var when it analyzes the def; a later def without the
      ;; flag clears it when it runs (Var.setDynamic): not modelled
      (when (and (not dyn?) (some-> (:dynamic env) deref (contains? g)))
        (no-claim! :front/dynamic-dropped "a def that drops ^:dynamic" form))
      (swap! (:interned env) conj g)
      (swap! (:defs env) conj g)
      (when dyn?
        (some-> (:dynamic env) (swap! conj g))
        (swap! (:dyns env) conj g))
      (def_ (name-units (def-ns env) nm)
        (when-not (= init ::none) (tr-form (non-tail env) init))))))

(defn- tr-var [env form]
  (let [s (second form)]
    (when-not (and (symbol? s) (= 2 (count form))) (reject! "var takes one symbol" form))
    (if-let [g (resolve-global env s)]
      (vref (global-units g))
      (unresolved! env (str "Unable to resolve var: " s " in this context") s form))))

;; state: set!, binding, with-redefs, vswap!

(defn- user-var
  "The units of a var a state form changes: a namespace var; clojure.core's are fixed in the
   model (no claim); an unresolvable name is rejected."
  [env form s]
  (when-not (symbol? s) (no-claim! :front/state-target "a state form on a non-symbol target" form))
  (when (local-index env s) (reject! (str "Cannot assign to non-mutable: " s) form))
  (let [g (resolve-global env s)]
    (cond
      (nil? g) (unresolved! env (str "Unable to resolve var: " s " in this context") s form)
      (:user g) (global-units g)
      :else (outside! :outside/library-redef (str "changing clojure.core/" (name s) " (the model's core vars are fixed)") form))))

(defn- tr-set! [env form]
  (when-not (= 3 (count form)) (no-claim! :front/state-target "a malformed set!" form))
  (let [[_ target e] form]
    (when-not (symbol? target) (outside! :outside/interop "set! of a field (interop)" form))
    (setv (user-var env form target) (tr-form (non-tail env) e))))

(defn- tr-binding
  "(binding [v e …] body): the values in order (the JVM's hash-map arguments), then the frame;
   the body is inside a try (no recur across it)."
  [env form]
  (let [[_ bv & body] form]
    (when-not (and (vector? bv) (even? (count bv))) (reject! "binding requires a vector with an even number of forms" form))
    (let [pairs (partition 2 bv)
          gs (mapv #(user-var env form (first %)) pairs)
          n (count pairs)]
      (letfn [(go [env todo]
                  (if-let [[[_ e] & more] (seq todo)]
                    (let_ (tr-form (non-tail env) e) (go (push env (gensym "bindv__")) more))
                  ;; a var bound twice takes its last value (hash-map keeps the last key)
                    (binding_ (keep-indexed (fn [i g] (when-not (some #{g} (drop (inc i) gs)) [g (tvar (- n 1 i))])) gs)
                              (tr-body (assoc (non-tail env) :try? true) body))))]
        (go env pairs)))))

(defn- tr-with-redefs
  "(with-redefs [v e …] body): JVM with-redefs-fn — the values, then the old roots, then the
   roots set, the body called as a fn, the old roots restored in a finally; cljs reads the old
   roots first and runs the body in place."
  [env form]
  (let [[_ bv & body] form]
    (when-not (and (vector? bv) (even? (count bv))) (reject! "with-redefs requires a vector with an even number of forms" form))
    (let [pairs (partition 2 bv)
          vs (map first pairs)
          _ (doseq [v vs] (user-var env form v))
          _ (when (> (count vs) 8) (no-claim! :hash/literal "with-redefs of 9+ vars (hash order)" form))
          ;; zipmap at expansion keeps only the last value form of a repeated var
          _ (when (not= (count vs) (count (distinct vs))) (no-claim! :front/with-redefs-twice "with-redefs of a var twice" form))
          news (map (fn [_] (gensym "redef-new__")) pairs)
          olds (map (fn [_] (gensym "redef-old__")) pairs)
          set-roots (fn [vals] (map (fn [v x] (prim-form :bindRoot (list 'var v) x)) vs vals))
          old-binds (mapcat (fn [o v] [o (prim-form :rawRoot (list 'var v))]) olds vs)
          new-binds (mapcat (fn [n [_ e]] [n e]) news pairs)]
      (tr-form env
               (if (js? env)
                 (list 'let* (vec (concat old-binds new-binds))
                       (list 'try (cons 'do (concat (set-roots news) body))
                             (cons 'finally (set-roots olds))))
                 (list 'let* (vec (concat new-binds old-binds))
                       (list 'try (cons 'do (concat (set-roots news) [(list (list* 'fn* [] body))]))
                             (cons 'finally (set-roots olds)))))))))

;; case: the expression once, then its value compared with `=` to each test constant (a list
;; groups alternatives; constants are not evaluated); no match throws IllegalArgumentException
;; (cljs: an Error). The JVM's case* dispatch (:int, :hash-equiv, :hash-identity) and cljs's
;; switch/cond agree with `=` wherever `=` makes a claim (a double or BigInt expression against an
;; integer test is no claim through `=`). A duplicate constant is rejected at expansion on both.
;; cljs compiles a list inside a group as a call (M0 :case/list-test-vector-value): no claim there.
(defn- tr-case [env form]
  (let [[_ e & clauses] form
        default (if (odd? (count clauses)) (last clauses) ::no-match)
        pairs (partition 2 clauses)
        tests (mapcat (fn [[t _]] (if (seq? t) t [t])) pairs)]
    (when (< (count form) 2) (reject-shared! "Wrong number of args passed to macro: clojure.core/case" form))
    ;; nbb's reader reads \a as "a" before case sees it; cljs's case runs on the JVM
    (when (not= (count tests) (count (distinct (map (if (= :nbb (:profile env)) #(if (char? %) (str %) %) identity) tests))))
      (reject-shared! "Duplicate case test constant" form))
    (when (and (= :js (:profile env)) (some (fn [[t _]] (and (seq? t) (some seq? t))) pairs))
      (no-claim! :front/cljs-case-list "cljs: a list in a case group is compiled as a call" form))
    (let [g (gensym "case__")
          test-of (fn [t] (if (seq? t)
                            (cons 'or (map (fn [x] (prim-form :eq g (list 'quote x))) t))
                            (prim-form :eq g (list 'quote t))))
          body (reduce (fn [acc [t then]] (list 'if (test-of t) then acc))
                       (if (= default ::no-match) (prim-form :noMatch g) default)
                       (reverse pairs))]
      (tr-form env (list 'let* [g e] body)))))

(defn- tr-vswap [env form]
  (let [[_ vol f & args] form]
    (when-not (and vol f) (reject! "Wrong number of args passed to macro: clojure.core/vswap!" form))
    (tr-form env (prim-form :vreset vol (list* f (prim-form :deref vol) args)))))

;; symbols and calls

(def inline-prims
  "clojure.core functions whose JVM :inline applies at an arity → the primitive there (or the
   left fold of a binary primitive, as nary-inline expands)."
  '{+ {2 :add :fold :add} - {1 :neg 2 :sub :fold :sub} * {2 :mul :fold :mul}
    < {2 :lt} > {2 :gt} <= {2 :le} >= {2 :ge} == {2 :numEq} = {2 :eq}
    inc {1 :inc} dec {1 :dec} zero? {1 :zeroQ} pos? {1 :posQ} neg? {1 :negQ} nil? {1 :nilQ}
    num {1 :num} boolean {1 :boolean} count {1 :count} identical? {2 :identical}
    nth {2 :nth 3 :nth3} get {2 :get 3 :get3}
    max {2 :max2 :fold :max2} min {2 :min2 :fold :min2} / {2 :div :fold :div} abs {1 :abs}
    compare {2 :compare} quot {2 :quot} rem {2 :rem} reduced? {1 :reducedQ}})

(defn- inline-call
  "The term of a core call where the var's :inline applies at this arity, nil where it does not
   apply. An inline function that does not take the arguments is the compiler's error."
  [env v qsym args]
  (let [m (meta v)
        n (count args)
        sym (symbol (name qsym))]
    (when-let [inl (:inline m)]
      (when (or (nil? (:inline-arities m)) ((:inline-arities m) n))
        (try (apply inl args)
             (catch clojure.lang.ArityException e
               (reject-shared! (str "Wrong number of args (" n ") passed to: clojure.core/" sym "--inliner") args)))
        (let [spec (get inline-prims sym)
              targs (mapv #(tr-form (non-tail env) %) args)]
          (cond
            (get spec n) (prim (prim-op (get spec n)) targs)
            (and (:fold spec) (> n 2)) (reduce (fn [acc x] (prim (prim-op (:fold spec)) [acc x]))
                                               (prim (prim-op (:fold spec)) (subvec targs 0 2))
                                               (subvec targs 2))
            :else (no-claim! :lib/inline-arity (str "the inlined clojure.core/" sym " at arity " n) args)))))))

(def ^:private hash-fns
  "The hash functions of clojure.core: their values are unspecified (D25)."
  '#{clojure.core/hash clojure.core/hash-ordered-coll clojure.core/hash-unordered-coll
     clojure.core/mix-collection-hash clojure.core/hash-combine})

(def ^:private cljs-missing
  "Prelude functions cljs.core does not have (cljs compiles a call with a warning and fails at
   run time; nbb's SCI has them)."
  '#{clojure.core/bound? clojure.core/alter-var-root})

(defn- tr-symbol [env s]
  (if-let [i (local-index env s)]
    (tvar i)
    (do
      (when (or (str/starts-with? (name s) ".") (and (str/ends-with? (name s) ".") (not= s '.)))
        (outside! :outside/interop "interop" s))
      (when (and (namespace s) (try (class? (binding [*ns* (the-ns-obj env)] (resolve (symbol (namespace s))))) (catch Exception _ false)))
        (outside! :outside/interop "a static member (interop)" s))
      (when (and (nil? (namespace s)) (try (class? (binding [*ns* (the-ns-obj env)] (resolve s))) (catch Exception _ false)))
        (outside! :outside/interop "a class (interop)" s))
      (let [g (resolve-global env s)]
        (cond
          (nil? g) (unresolved! env (str "Unable to resolve symbol: " s " in this context") s s)
          (:user g) (glob (global-units g))
          (:macro (meta (:var g))) (reject! (str "Can't take value of a macro: #'" (:core g)) s)
          (and (= :js (:profile env)) (cljs-missing (:core g)))
          (no-claim! :lib/not-in-cljs (str (:core g) " is not in cljs.core") s)
          (contains? (:core env) (:core g)) (glob (global-units g))
          ;; D25: hash values are unspecified (at most laws, never values)
          (hash-fns (:core g)) (no-claim! :hash/value (str (:core g) ": hash values are unspecified") s)
          :else (no-claim! :lib/unmodelled (str (:core g) " is not in the prelude") s))))))

;; cljs's hash-map is a macro over PersistentHashMap.fromArrays: a direct call evaluates all the
;; keys, then all the values (M0 :order/hash-map-fn-args); nbb calls the function
(defn- tr-cljs-hash-map [env f args]
  (when (odd? (count args)) (no-claim! :lib/odd-kvs "cljs: hash-map with an odd number of arguments" args))
  (let [ks (take-nth 2 args) vs (take-nth 2 (rest args))
        kg (map (fn [_] (gensym "hmk__")) ks) vg (map (fn [_] (gensym "hmv__")) vs)]
    (tr-form env (list 'let* (vec (concat (interleave kg ks) (interleave vg vs))) (list* f (interleave kg vg))))))

(defn- tr-call [env form]
  (let [[f & args] form]
    (cond
      (nil? f) (reject-shared! "Can't call nil" form)
      (and (symbol? f) (nil? (local-index env f)))
      (let [g (resolve-global env f)]
        (or (when-let [v (:var g)] (inline-call env v (:core g) args))
            (when (and (= :js (:profile env)) (= 'clojure.core/hash-map (:core g))
                       (some #(not (or (symbol? %) (constant-form? %))) args))
              (tr-cljs-hash-map env f args))
            (app (tr-symbol (non-tail env) f) (map #(tr-form (non-tail env) %) args))))
      :else (app (tr-form (non-tail env) f) (map #(tr-form (non-tail env) %) args)))))

(defn- tr-prim* [env form]
  (when-not (:prelude? env) (reject! "prim* is the prelude's" form))
  ;; (prim* :noClaim :cause): the prelude names the cause of every no claim it makes
  (when (and (= :noClaim (second form)) (not (and (= 3 (count form)) (causes/known? (nth form 2)))))
    (throw (IllegalArgumentException. (str "clj-core: a prelude no claim without a known cause: " (pr-str form)))))
  (prim (prim-op (second form)) (map #(tr-form (non-tail env) %) (nnext form))))

(defn- tr-quiet* [env form]
  (when-not (:prelude? env) (reject! "quiet* is the prelude's" form))
  (quiet_ (tr-body (non-tail env) (rest form))))

;; literals with computed parts

(defn- tr-vector [env form]
  (check-fragment! form)
  (if (constant-form? form)
    (const-tm env (unquote-const form))
    (coll k-vec (map #(tr-form (non-tail env) %) form))))

(defn- thunk "A closure of no parameters over t (it binds nothing: t's indices stay)." [t]
  (fnv false [(arity 0 false t)]))

(defn- lit-perm
  "A hash-ordered literal: its parts (terms) evaluated in the oracle's order (litPerm), then
   `build` (of the n part values in evaluation order, the first the outermost parameter) on them;
   the parts must describe themselves ([k v] pairs, set elements)."
  [parts build]
  (let [n (count parts)]
    (prim (prim-op :litPerm) (cons (fnv false [(arity n false (build (fn [j] (tvar (- n 1 j)))))])
                                   (map thunk parts)))))

(defn- map-lit-perm
  "A map literal of [k v] part terms built in the oracle's order (litPerm): mapLit of the parts
   in the order they are evaluated."
  [parts]
  (lit-perm parts
            (fn [part] (prim (prim-op :mapLit)
                             (mapcat (fn [j] [(prim (prim-op :nth) [(part j) (lit (a-long 0))])
                                              (prim (prim-op :nth) [(part j) (lit (a-long 1))])])
                                     (range (count parts)))))))

(defn- tr-map [env form]
  (check-fragment! form)
  (cond
    (constant-form? form) (const-tm env (unquote-const form))
    ;; 9+ entries: the reader's map is a hash map, whose entries the compiler evaluates in its
    ;; hash order (key, then value): the oracle's litOrder (1.13: in source order, which the
    ;; oracle covers)
    (> (count form) 8)
    (map-lit-perm (map (fn [[k v]] (coll k-vec [(tr-form (non-tail env) k) (tr-form (non-tail env) v)])) form))
    (every? constant-form? (keys form))
    (hmap ord-ins (map (fn [[k v]] (entry (const-tm env (unquote-const k)) (tr-form (non-tail env) v))) form))
    :else (prim (prim-op :mapLit) (mapcat (fn [[k v]] [(tr-form (non-tail env) k) (tr-form (non-tail env) v)]) form))))

(defn- js-set-lit
  "A set of 2+ element terms on the js hosts: cljs and nbb back a set of at most 8 elements with
   an array map, so it iterates in insertion order, and a literal inserts its elements in the
   reader's order, which differs between the hosts' readers (tools.reader gives the JVM's hash
   order, edamame the source order): the oracle's (litPerm), for constant elements too."
  [parts]
  (lit-perm parts (fn [part] (prim (prim-op :setLit) (map part (range (count parts)))))))

(defn- tr-set [env form]
  (check-fragment! form)
  (cond
    (and (js? env) (> (count form) 1)) (js-set-lit (map #(tr-form (non-tail env) %) form))
    (constant-form? form) (const-tm env (unquote-const form))
    ;; the reader's set is a hash set: its elements are evaluated in its hash order
    (> (count (remove constant-form? form)) 1)
    (lit-perm (map #(tr-form (non-tail env) %) form)
              (fn [part] (prim (prim-op :setLit) (map part (range (count form))))))
    :else (prim (prim-op :setLit) (map #(tr-form (non-tail env) %) form))))

(defn tr-form
  "The term of a form in env (see the namespace doc)."
  [env form]
  (cond
    (symbol? form) (tr-symbol env form)
    (and (seq? form) (seq form))
    (let [head (first form)]
      ;; special forms first: a local does not shadow a special form in operator position
      (cond
        (= head 'quote) (do (when-not (= 2 (count form)) (reject! "Wrong number of args to quote" form))
                            (const-tm env (second form)))
        (= head 'if) (tr-if env form)
        (= head 'do) (tr-body env (rest form))
        (= head 'let*) (tr-let env form)
        (= head 'loop*) (tr-loop env form)
        (= head 'recur) (tr-recur env form)
        (= head 'fn*) (tr-fn env form)
        (= head 'letfn*) (tr-letfn env form)
        (= head 'throw) (do (when-not (= 2 (count form)) (reject! "Too many arguments to throw" form))
                            (throw_ (tr-form (non-tail env) (second form))))
        (= head 'try) (tr-try env form)
        (= head 'def) (tr-def env form)
        (= head 'var) (tr-var env form)
        (= form no-claim-form) (prim (prim-op :noClaim) [(const-tm env no-claim-form-cause)])
        (= head 'prim*) (tr-prim* env form)
        (= head 'quiet*) (tr-quiet* env form)
        (= head prim-head) (prim (prim-op (second form)) (map #(tr-form (non-tail env) %) (nnext form)))
        (= head observe-head) (app (glob (name-units "clojure.core" "observe")) [(tr-form (non-tail env) (second form))])
        (= head core-call-head) (app (glob (name-units "clojure.core" (second form))) (map #(tr-form (non-tail env) %) (nnext form)))
        (= head binding-head) (tr-binding env form)
        (= head with-redefs-head) (tr-with-redefs env form)
        (= head vswap-head) (tr-vswap env form)
        (= head case-head) (tr-case env (cons 'case (rest form)))
        (= head 'set!) (tr-set! env form)
        (special head) (outside! :outside/interop (str "the special form " head) form)
        (and (symbol? head) (local-index env head)) (tr-call env form)
        :else (if-let [x (expand-1 env form)]
                (tr-form env x)
                (tr-call env form))))
    (seq? form) (coll k-list [])
    (vector? form) (tr-vector env form)
    (map? form) (tr-map env form)
    (set? form) (tr-set env form)
    :else (const-tm env form)))

(defn translate
  "Translate one form: {:tm term :defs [\"ns/name\" …] :dyns […]} (the names its defs intern,
   and those of them marked ^:dynamic), or
   {:rejected msg} / {:outside msg :cause k} / {:no-claim msg :cause k}."
  [env form]
  (let [defs (atom [])
        dyns (atom [])
        env (assoc env :defs defs :dyns dyns :locals [] :recur nil :tail? false :try? false)]
    (try
      {:tm (binding [*js* (js? env)] (tr-form env form)) :defs (vec (distinct @defs)) :dyns (vec (distinct @dyns))}
      (catch clojure.lang.ExceptionInfo e
        (or (outcome-of e) (throw e)))
      (catch StackOverflowError _
        {:no-claim "the form nests too deeply for the front end" :cause :resource/front-depth}))))
