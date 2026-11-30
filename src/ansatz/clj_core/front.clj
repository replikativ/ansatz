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
   `{:no-claim msg}` for what the model does not cover (interop, macros that expand into it,
   state, laziness, unmodelled core functions). Never a guessed term."
  (:require [ansatz.clj-core :as cc]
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
    (throw (ex-info (str "no claim: cljs: " msg) {::outcome {:no-claim (str "cljs may only warn: " msg)} :form form}))
    (reject-shared! msg form)))

(defn no-claim! [msg & [form]]
  (throw (ex-info (str "no claim: " msg) {::outcome {:no-claim msg} :form form})))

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

(def sel-all [0])
(def sel-exception [1])
(def sel-ex-info [2])
(defn sel-kind [k] [3 k])

(def err-kinds [:info :arith :type :arity :index :illegalArg :illegalState :assertion :unsupported])
(defn err-kind [k] (enum (.indexOf ^java.util.List err-kinds k)))

(def nil-tm (lit a-nil))

(defn- ctor-names
  "The constructor names of an inductive type in the current env, in index order."
  [tname]
  (let [^ansatz.kernel.ConstantInfo ci (env/lookup (a/env) (name/from-string tname))]
    (mapv #(last (str/split (str %) #"\.")) (.ctors ci))))

(def ^:private prim-index
  (delay (into {} (map-indexed (fn [i n] [(keyword n) i])) (ctor-names "CljCore.PrimOp"))))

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
                         (no-claim! "a long outside the safe integers on the js tower" x)
                         (a-long x))
    (instance? Integer x) (a-long (long x))
    (big-int x) (let [b (big-int x)]
                  (if (<= long-min b long-max)
                    ;; CljM folds a BigInt in long range into a long: no claim (§1.3)
                    (no-claim! "a BigInt in long range" x)
                    (a-big b)))
    (double? x) (if (js? env)
                  (no-claim! "a double on the js tower" x)
                  (a-dbl (emb/float-bits x)))
    (char? x) (if (js? env) (a-str (str x)) (a-char (int x)))
    (string? x) (a-str x)
    (keyword? x) (a-kw x)
    (symbol? x) (a-sym x)
    :else (no-claim! (str "a constant of type " (.getName (class x))) x)))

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

(defn const-tm
  "The term of a datum (a quoted form, or an evaluated constant)."
  [env x]
  (cond
    (seq? x) (coll k-list (map #(const-tm env %) x))
    (map-entry? x) (coll k-vec [(const-tm env (key x)) (const-tm env (val x))])
    (vector? x) (coll k-vec (map #(const-tm env %) x))
    (map? x) (hmap (map-ord (count x)) (map (fn [[k v]] (entry (const-tm env k) (const-tm env v))) x))
    (set? x) (coll k-set (map #(const-tm env %) x))
    (coll? x) (no-claim! "a constant collection of an unmodelled type" x)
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
;; :core     #{sym …} the clojure.core names the prelude defines
;; :prelude? compiling the prelude: defs go to clojure.core, `prim*` is available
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

(defn- def-ns [env] (if (:prelude? env) "clojure.core" (:ns env)))

(defn- core-var [sym]
  (let [v (ns-resolve (find-ns 'clojure.core) sym)]
    (when (and (var? v) (= "clojure.core" (str (:ns (meta v))))) v)))

(defn resolve-global
  "The global a symbol names: {:user name-string} | {:core sym :var v} (a public clojure.core
   var; in the prelude also a private one, or a prelude name without a host var), or nil
   (unresolvable). Throws no-claim for names outside the modelled namespaces."
  [env sym]
  (let [ns (namespace sym) nm (name sym)
        user (str (def-ns env) "/" nm)
        core (fn [s] (let [v (core-var s)]
                       (cond
                         (and v (or (:prelude? env) (not (:private (meta v))))) {:core s :var v}
                         (and (:prelude? env) (contains? (:core env) s)) {:core s})))]
    (cond
      (and (nil? ns) (not (:prelude? env)) (contains? @(:interned env) user)) {:user user}
      (nil? ns) (core (symbol nm))
      (and (= ns (def-ns env)) (not (:prelude? env))) (when (contains? @(:interned env) user) {:user user})
      (= ns "clojure.core") (core (symbol nm))
      :else (no-claim! (str "a name outside the modelled namespaces: " sym) sym))))

(defn- core-name [sym] (name-units "clojure.core" (name sym)))

(defn- global-units [g]
  (if-let [u (:user g)]
    (let [[ns nm] (str/split u #"/" 2)] (name-units ns nm))
    (core-name (:core g))))

;; ── Macroexpansion ──────────────────────────────────────────────────────────────────────────

(def special '#{quote if do let* fn* loop* recur letfn* throw try def var
                new . set! monitor-enter monitor-exit case* deftype* reify* import* clojure.core/import* &})

(defn- head-var [env head]
  (when (and (symbol? head) (nil? (local-index env head)) (not (special head)))
    (try (ns-resolve (the-ns-obj env) head) (catch Exception _ nil))))

(def ^:private unmodelled-macros
  "Core macros whose expansion is state, laziness or host interop the model leaves to later
   steps: no claim."
  '#{case binding with-redefs with-redefs-fn doseq for dotimes lazy-seq delay future
     defmacro defmulti defmethod defprotocol defrecord deftype reify extend-type extend-protocol
     ns in-ns import require use refer locking time with-out-str with-open io! sync dosync
     defonce definterface proxy gen-class memfn assert vswap! swap-vals! with-local-vars
     with-bindings with-in-str with-precision lazy-cat})

(defn- patterned? [bv] (and (vector? bv) (some #(not (symbol? %)) (take-nth 2 bv))))

(def ^:private no-claim-form '(ansatz.clj-core/no-claim))

(defn- destructure-bv
  "A binding vector with patterns → plain bindings (CljM's port of clojure.core/destructure);
   the keyword-argument conversion of a seq (Java interop in 1.11+) is no claim."
  [form bv]
  (let [r (try (tr/destructure-bindings form bv)
               (catch clojure.lang.ExceptionInfo e (no-claim! (str "destructuring: " (ex-message e)) form)))]
    (walk/postwalk #(if (= % '(throw nil)) no-claim-form %) r)))

(defn- desugar-fn
  "(fn name? [params] body…) or with arities, patterns destructured as `fn` does: a pattern
   parameter is a fresh symbol bound by a let around the body."
  [form]
  (let [[_ & more] form
        self (when (symbol? (first more)) (first more))
        more (if self (rest more) more)
        arities (if (vector? (first more)) [more] more)
        arity (fn [[params & body]]
                (when-not (vector? params) (reject! "fn: parameter declaration is not a vector" form))
                (let [pats (atom [])
                      ps (mapv (fn [p] (if (or (symbol? p)) p
                                           (let [g (gensym "p__")] (swap! pats conj p g) g)))
                               params)
                      ;; a :pre/:post map is a condition (assert: interop)
                      _ (when (and (map? (first body)) (next body)) (no-claim! "fn :pre/:post conditions" form))]
                  (list ps (if (seq @pats)
                             (list 'let* (destructure-bv form @pats) (cons 'do body))
                             (cons 'do body)))))]
    (list* 'fn* (concat (when self [self]) (map arity arities)))))

(defn expand-1
  "One expansion step of a form whose head is a macro (or nil when it is not a macro call)."
  [env form]
  (let [head (first form)
        v (head-var env head)]
    (when (and (var? v) (:macro (meta v)))
      (let [vname (:name (meta v))
            core? (= "clojure.core" (str (:ns (meta v))))]
        (cond
          (not core?) (no-claim! (str "a macro outside clojure.core: " head) form)
          (unmodelled-macros vname) (no-claim! (str "the macro " vname " (state, laziness or interop)") form)
          (and (= vname 'let) (patterned? (second form)))
          (list* 'let* (destructure-bv form (second form)) (nnext form))
          (and (= vname 'loop) (patterned? (second form)))
          ;; as clojure.core/loop: the inits destructured once (in order), then a loop* over
          ;; plain symbols whose body destructures again
          (let [bv (second form)
                bs (take-nth 2 bv)
                vs (take-nth 2 (rest bv))
                gs (map #(if (symbol? %) % (gensym "loop__")) bs)
                bfs (vec (mapcat (fn [b v g] (if (symbol? b) [g v] [g v b g])) bs vs gs))]
            (list 'let* (destructure-bv form bfs)
                  (list 'loop* (vec (interleave gs gs))
                        (list* 'let* (destructure-bv form (vec (interleave bs gs))) (nnext form)))))
          (= vname 'fn) (desugar-fn form)
          :else (binding [*ns* (the-ns-obj env)] (macroexpand-1 form)))))))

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
  (when (namespace s) (reject! (str "Can't let qualified name: " s) form)))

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
                          (no-claim! "a letfn* binding that is not a fn" form))
                        (let [{:keys [self arities]} (parse-fn* env f)]
                          (when (and self (not= self s)) (no-claim! "a letfn fn with another self name" form))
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
      :else (no-claim! (str "catch " cls " (js)") form))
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
        AssertionError (sel-kind (err-kind :assertion))
        UnsupportedOperationException (sel-kind (err-kind :unsupported))
        (no-claim! (str "catch " cls) form)))))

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
    (when (:dynamic (meta s)) (no-claim! "a dynamic var (S3)" form))
    (let [nm (name s)
          g (str (def-ns env) "/" nm)
          init (case (count more)
                 0 ::none
                 1 (first more)
                 2 (if (string? (first more)) (second more) (reject! "Too many arguments to def" form))
                 (reject! "Too many arguments to def" form))]
      (when (and (not (:prelude? env)) (core-var (symbol nm)))
        (no-claim! (str "a def that shadows clojure.core/" nm) form))
      (swap! (:interned env) conj g)
      (swap! (:defs env) conj g)
      (def_ (name-units (def-ns env) nm)
        (when-not (= init ::none) (tr-form (non-tail env) init))))))

(defn- tr-var [env form]
  (let [s (second form)]
    (when-not (and (symbol? s) (= 2 (count form))) (reject! "var takes one symbol" form))
    (if-let [g (resolve-global env s)]
      (vref (global-units g))
      (reject! (str "Unable to resolve var: " s " in this context") form))))

;; symbols and calls

(def inline-prims
  "clojure.core functions whose JVM :inline applies at an arity → the primitive there (or the
   left fold of a binary primitive, as nary-inline expands)."
  '{+ {2 :add :fold :add} - {1 :neg 2 :sub :fold :sub} * {2 :mul :fold :mul}
    < {2 :lt} > {2 :gt} <= {2 :le} >= {2 :ge} == {2 :numEq} = {2 :eq}
    inc {1 :inc} dec {1 :dec} zero? {1 :zeroQ} pos? {1 :posQ} neg? {1 :negQ} nil? {1 :nilQ}
    num {1 :num} boolean {1 :boolean} count {1 :count} identical? {2 :identical}
    nth {2 :nth 3 :nth3} get {2 :get 3 :get3}})

(defn- inline-call
  "The term of a core call where the var's :inline applies at this arity, nil where it does not
   apply. An inline function that does not take the arguments is the compiler's error."
  [env v sym args]
  (let [m (meta v)
        n (count args)]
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
            :else (no-claim! (str "the inlined clojure.core/" sym " at arity " n) args)))))))

(defn- tr-symbol [env s]
  (if-let [i (local-index env s)]
    (tvar i)
    (do
      (when (or (str/starts-with? (name s) ".") (and (str/ends-with? (name s) ".") (not= s '.)))
        (no-claim! "interop" s))
      (when (and (namespace s) (try (class? (binding [*ns* (the-ns-obj env)] (resolve (symbol (namespace s))))) (catch Exception _ false)))
        (no-claim! "a static member (interop)" s))
      (when (and (nil? (namespace s)) (try (class? (binding [*ns* (the-ns-obj env)] (resolve s))) (catch Exception _ false)))
        (no-claim! "a class (interop)" s))
      (let [g (resolve-global env s)]
        (cond
          (nil? g) (reject! (str "Unable to resolve symbol: " s " in this context") s)
          (:user g) (glob (global-units g))
          (:macro (meta (:var g))) (reject! (str "Can't take value of a macro: #'clojure.core/" (name s)) s)
          (contains? (:core env) (:core g)) (glob (global-units g))
          :else (no-claim! (str "clojure.core/" (name s) " is not in the prelude") s))))))

(defn- tr-call [env form]
  (let [[f & args] form]
    (cond
      (nil? f) (reject-shared! "Can't call nil" form)
      (and (symbol? f) (nil? (local-index env f)))
      (let [g (resolve-global env f)]
        (or (when-let [v (:var g)] (inline-call env v (:core g) args))
            (app (tr-symbol (non-tail env) f) (map #(tr-form (non-tail env) %) args))))
      :else (app (tr-form (non-tail env) f) (map #(tr-form (non-tail env) %) args)))))

(defn- tr-prim* [env form]
  (when-not (:prelude? env) (reject! "prim* is the prelude's" form))
  (prim (prim-op (second form)) (map #(tr-form (non-tail env) %) (nnext form))))

;; literals with computed parts

(defn- tr-vector [env form]
  (if (constant-form? form)
    (const-tm env (unquote-const form))
    (coll k-vec (map #(tr-form (non-tail env) %) form))))

(defn- tr-map [env form]
  (cond
    (constant-form? form) (const-tm env (unquote-const form))
    (> (count form) 8) (no-claim! "a map literal of 9+ entries with computed parts (hash order, S3)" form)
    (every? constant-form? (keys form))
    (hmap ord-ins (map (fn [[k v]] (entry (const-tm env (unquote-const k)) (tr-form (non-tail env) v))) form))
    :else (prim (prim-op :mapLit) (mapcat (fn [[k v]] [(tr-form (non-tail env) k) (tr-form (non-tail env) v)]) form))))

(defn- tr-set [env form]
  (cond
    (constant-form? form) (const-tm env (unquote-const form))
    (> (count (remove constant-form? form)) 1)
    (no-claim! "a set literal with several computed elements (hash order, S3)" form)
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
        (= form no-claim-form) (prim (prim-op :noClaim) [])
        (= head 'prim*) (tr-prim* env form)
        (special head) (no-claim! (str "the special form " head) form)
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
  "Translate one form: {:tm term :defs [\"ns/name\" …]} (the names its defs intern), or
   {:rejected msg} / {:no-claim msg}."
  [env form]
  (let [defs (atom [])
        env (assoc env :defs defs :locals [] :recur nil :tail? false :try? false)]
    (try
      {:tm (binding [*js* (js? env)] (tr-form env form)) :defs (vec (distinct @defs))}
      (catch clojure.lang.ExceptionInfo e
        (or (outcome-of e) (throw e)))
      (catch StackOverflowError _
        {:no-claim "the form nests too deeply for the front end"}))))
