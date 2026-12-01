;   Copyright (c) 2026 Christian Weilbach. All rights reserved.
;   The use and distribution terms for this software are covered by the
;   Eclipse Public License 1.0 (http://opensource.org/licenses/eclipse-1.0.php)
;   which can be found in the file epl-v10.html at the root of this distribution.
;   By using this software in any fashion, you are agreeing to be bound by
;   the terms of this license.
;   You must not remove this notice, or any other, from this software.

(ns ansatz.clj-core.eval
  "CljCore S2: the evaluator for the pure special forms (doc/clj-core-design.md §3.5), its
   primitive tables and host profiles (§1.4, §3.6), and the loader.

   - resource ansatz/clj_core/eval.edn: `ev` (one outcome of a term, one function per container
     type it visits), `frame`, `settle`/`move`/`step`, the budgeted `runC`/`run` (λK's shape,
     klara-lk lk/core.clj), the loader `loadForm`/`loadAll`, and `run`'s monotonicity in fuel;
   - resource ansatz/clj_core/prims.edn: the JVM 1.12 table (CljM through the embedding, with
     throw refinements and the element-agnostic operations on terms), the js table, and the
     profiles jvm112, bb, js (cljs) and nbb.

   `install!` installs the embedding chain (ansatz.clj-core.embed, which installs the S1b layer
   and CljM) and then these forms, lazily, on the current env. Nothing is defined at load or AOT
   time (build.clj excludes ansatz.clj-core.* from the jar's AOT).

   Running: `run-move` drives the compiled `CljCore.move` in a Clojure loop, which is
   `CljCore.runC` unfolded, so a long run needs no stack depth from the compiled structural
   recursion; modules/clj-core/test/ansatz/clj_core_test.clj checks that the two agree."
  (:require [ansatz.core :as a]
            [ansatz.codegen.lean-runtime :as rt]
            [ansatz.clj-core :as cc]
            [ansatz.clj-core.causes :as causes]
            [ansatz.clj-core.embed :as emb]
            [ansatz.clj-core.front :as front]
            [clojure.java.io :as io]))

(def resources ["ansatz/clj_core/eval.edn" "ansatz/clj_core/prims.edn"])

(def last-install
  "Per-form timings of the last `install!` that defined something."
  (atom nil))

(defn installed? [] (cc/installed-const? "CljCore.nbb"))

(defn install!
  "Install the embedding chain, then the evaluator, the primitive tables and the profiles, on the
   current env (an Init env). Idempotent. Returns :installed."
  []
  (emb/install!)
  (locking #'install!
    (when-not (installed?)
      (let [t0 (System/nanoTime)
            rows (into [] (mapcat #(cc/eval-forms! (cc/read-forms %))) resources)]
        (reset! last-install {:ms (Math/round (/ (- (System/nanoTime) t0) 1e6)) :forms rows}))))
  :installed)

;; ── Runtime ─────────────────────────────────────────────────────────────────────────────────
;; Runtime values in the representation of ansatz codegen: an inductive value is
;; [ctor-index field…], a structure (Arity, Entry, Catch, Host, …) is its record, an enumeration
;; is its index (0 as nil), Option is nil / the value, Prod is [fst snd], lists are seqs.

(defn profile
  "The compiled Host record of a profile: :jvm112, :bb, :js or :nbb."
  [k]
  (cc/core-fn (str "CljCore." (name k))))

(defn oracle0 [] (cc/core-fn "CljCore.oracle0"))

(def ^:dynamic *max-depth*
  "A resource bound for `run-move` (doc/clj-core-design.md §3.7, D14): when the evaluation
   context nests more than this many control terms (a deep non-tail recursion, which overflows
   every host's stack), the run ends `exhausted`, which is no claim. nil: no bound (the
   semantics). Checked every 1024 moves."
  nil)

(def ^:private value-ctors
  "Constructor indices of value terms among those from 9 on (S4b: lzy scons chunked rng rep red)."
  #{23 24 25 26 27 29})

(defn context-depth>
  "Does term t (runtime representation) nest more than `limit` control terms (constructor index
   9 and above: var app let_ if_ … quiet, and S4b's forcing frame) on some path? Values
   (literals, collections, closures, S4b's lazy sequence values) are not entered, except the items
   of a collection of at most 8 (a literal with computed parts)."
  [t limit]
  (loop [stack (list [t 0])]
    (if-let [[[x d] & more] (seq stack)]
      (cond
        (> d limit) true
        (vector? x)
        (let [i (nth x 0 nil)]
          (cond
            (not (integer? i)) (recur more)
            (and (>= i 9) (not (value-ctors i))) (recur (into more (map (fn [f] [f (inc d)])) (subvec x 1)))
            (and (= i 1) (<= (count (nth x 2)) 8)) (recur (into more (map (fn [y] [y d]) (nth x 2))))
            :else (recur more)))
        (map? x) (recur (into more (map (fn [y] [y d]) (vals x))))
        (seq? x) (recur (into more (map (fn [y] [y d]) x)))
        :else (recur more))
      false)))

(defn run-move
  "`CljCore.runC H or fuel c` computed by iterating the compiled `CljCore.move`: [result config].
   Under `*max-depth*`, a context deeper than the bound ends the run exhausted, marked
   [3 :depth] (the runner's cause :resource/depth)."
  [H orc fuel c]
  (let [move (cc/core-fn "CljCore.move")
        limit *max-depth*]
    (loop [k fuel c c]
      (cond
        (zero? k) [[3] c]
        (and limit (zero? (bit-and k 1023)) (context-depth> (nth c 6) limit)) [[3 :depth] c]
        :else
        (let [m (move H orc c)]
          (if (= 0 (nth m 0))
            (recur (dec k) (nth m 1))
            [(nth m 1) c]))))))

;; ── Programs: the prelude, top-level forms, probes ──────────────────────────────────────────

(def default-fuel
  "Moves per top-level form (exhausted is no claim)."
  50000000)

(defn prelude-forms
  "The prelude's forms (resource ansatz/clj_core/prelude.edn), read in clojure.core."
  []
  (binding [*ns* (find-ns 'clojure.core) *read-eval* false]
    (cc/read-forms "ansatz/clj_core/prelude.edn")))

(defn- in-ns-form
  "The library namespace an `(in-ns 'ns)` form of the prelude selects (a string), else nil."
  [f]
  (when (and (seq? f) (= 'in-ns (first f))) (str (second (second f)))))

(defn- prelude-names
  "The library names the prelude defines, qualified by the namespace (clojure.core, or the one
   an earlier in-ns selected)."
  [forms]
  (first (reduce (fn [[acc ns] f]
                   (if-let [n (in-ns-form f)]
                     [acc n]
                     [(if (and (seq? f) ('#{defn def} (first f))) (conj acc (symbol ns (name (second f)))) acc) ns]))
                 [#{} "clojure.core"] forms)))

(defn- load-tm
  "Run term t as a top-level form on session s (its defs `gs` interned first, the ^:dynamic ones
   `ds` marked): [result s']."
  [s gs ds t fuel]
  (let [gs (apply list (map front/units gs))
        ds (apply list (map front/units ds))
        load-form (cc/core-fn "CljCore.loadForm")
        [result c] (if (> fuel 100000)
                     ;; loadForm's run, unfolded (run-move): intern, mark,
                     ;; stamp, then iterate `move`
                     (let [stamp (cc/core-fn "CljCore.stamp")
                           intern-all (cc/core-fn "CljCore.internAll")
                           mark-all (cc/core-fn "CljCore.markDynAll")
                           [w s0 h a0 q out] (:config s)
                           [a1 t1] (stamp a0 t)]
                       (run-move (:H s) (:orc s) fuel [(mark-all (intern-all w gs) ds) s0 h a1 q out t1]))
                     (load-form (:H s) (:orc s) fuel (:config s) gs ds t))]
    [result (assoc s :config c)]))

(defn translate
  "The front end on one form in session s (see ansatz.clj-core.front/translate)."
  [s form]
  (front/translate (:env s) form))

(defn session
  "A fresh session for `profile` (:jvm112 :bb :js :nbb) in namespace `ns`, with the prelude
   loaded: {:H :orc :env :config :profile}."
  [p ns & {:keys [fuel] :or {fuel default-fuel}}]
  (install!)
  (let [forms (prelude-forms)
        core (prelude-names forms)
        H (profile p)
        s0 {:H H :orc (oracle0) :profile p
            :config ((cc/core-fn "CljCore.config0") nil)
            :env {:ns ns :profile p :interned (atom #{}) :dynamic (atom #{}) :consts (atom #{})
                  :shadowed (atom #{}) :core core}}
        penv {:ns "clojure.core" :profile p :interned (atom #{}) :core core :prelude? true}]
    (first
     (reduce (fn [[s penv] form]
               (if-let [n (in-ns-form form)]
                 [s (assoc penv :lib-ns n)]
                 (let [r (front/translate penv form)]
                   (when-not (:tm r)
                     (throw (ex-info "clj-core: the prelude does not translate" {:form form :outcome r})))
                   (let [[res s2] (load-tm s (:defs r) (:dyns r) (:tm r) fuel)]
                     (when-not (= 0 (nth res 0))
                       (throw (ex-info "clj-core: a prelude form does not load" {:form form :result res})))
                     [s2 penv]))))
             [s0 penv] forms))))

(defn- top-forms
  "A top-level do is split into its forms, as Compiler.eval does."
  [form]
  (if (and (seq? form) (= 'do (first form)))
    (mapcat top-forms (rest form))
    [form]))

(defn eval-top
  "Load one top-level form on session s: [outcome s'], outcome {:result r :heap h} (the runtime
   Result, and the heap after it, through which a lazy sequence in it is read: `decode`) or the
   front end's {:rejected …} / {:outside … :cause k} / {:no-claim … :cause k}."
  [s form & {:keys [fuel] :or {fuel default-fuel}}]
  (reduce (fn [[o s] f]
            (if (and o (not (and (:result o) (= 0 (nth (:result o) 0)))))
              (reduced [o s])
              (let [r (translate s f)]
                (if-let [t (:tm r)]
                  (let [[res s2] (load-tm s (:defs r) (:dyns r) t fuel)] [{:result res :heap (nth (:config s2) 2)} s2])
                  (do
                    ;; the host may still define names in it: later references are no claim
                    (when-let [sh (and (or (:no-claim r) (:outside r)) (get-in s [:env :shadowed]))]
                      (swap! sh into (front/names-maybe-defined (:env s) f)))
                    [r s])))))
          [nil s] (top-forms form)))

(defn run-probe
  "A probe as the eval runner of tools/clj-hosts runs it: the :setup forms at top level, then
   (fn [] FORM) is analyzed and called, and its value observed as clj-hosts.norm realizes it
   (the prelude's `observe`, doc/clj-core-design.md §10.5: after the call, outside its try).
   [outcome s'], outcome {:result r :heap h} | {:rejected …} | {:outside …} | {:no-claim …} |
   {:setup-failed outcome}."
  [s {:keys [setup form]} & {:keys [fuel] :or {fuel default-fuel}}]
  (let [[so s] (reduce (fn [[_ s] f]
                         (let [[o s2] (eval-top s f :fuel fuel)]
                           (if (and (:result o) (= 0 (nth (:result o) 0)))
                             [nil s2]
                             (reduced [{:setup-failed o} s2]))))
                       [nil s] setup)]
    (if so
      [so s]
      (eval-top s (front/observe-form (list (list 'fn [] form))) :fuel fuel))))

;; ── Values back to Clojure ──────────────────────────────────────────────────────────────────

(defn- unclaimable [what] (throw (ex-info "clj-core: no Clojure value" {::unclaimable what})))

(defn- multifn?
  "Is closure term t a multimethod of the prelude (multi-new's (fn [& args] (multi-dispatch …))):
   a MultiFn, which the hosts print as an object, not a fn (D26)."
  [t]
  (let [ars (seq (nth t 3))
        b (when (= 1 (count ars)) (:body (first ars)))]
    (boolean (and (vector? b) (= 10 (nth b 0)) (vector? (nth b 1)) (= 14 (nth (nth b 1) 0))
                  (= "clojure.core/multi-dispatch" (apply str (map char (nth (nth b 1) 1))))))))

(defn units->str "A string from UTF-16 code units." [us] (String. (char-array (map char us))))

(defn- ns-str
  "The namespace of a keyword or symbol atom: nil for none; some units, an empty namespace boxed
   by codegen (`some []` is a SomeBox around the empty list)."
  [o]
  (when (some? o) (units->str (rt/some-val o))))

(defn- decode-atom [x]
  (case (long (nth x 0))
    0 nil
    1 (boolean (nth x 1))
    2 (long (nth x 1))
    3 (bigint (nth x 1))
    4 (Double/longBitsToDouble (.longValue (biginteger (nth x 1))))
    5 (char (nth x 1))
    6 (units->str (nth x 1))
    7 (keyword (ns-str (nth x 1)) (units->str (nth x 2)))
    8 (symbol (ns-str (nth x 1)) (units->str (nth x 2)))))

(defn- var-value [units]
  (let [[ns nm] (.split ^String (units->str units) "/" 2)]
    (doto (clojure.lang.Var/create) (reset-meta! {:ns (symbol ns) :name (symbol nm)}))))

(def ^:dynamic *host*
  "The profile whose values `decode` builds (:jvm112 :bb :js :nbb): a Cons cell is a list on
   the js hosts (cljs's Cons is an IList), a seq on the JVM."
  :jvm112)

(def ^:dynamic *heap*
  "The lazy objects `decode` reads a lazy sequence through: {id HObj} (`heap-objects`), nil for
   none."
  nil)

(defn heap-objects
  "{id HObj} of a runtime Heap (a log: an id's first obj entry is its current state)."
  [h]
  (loop [h h acc (transient {})]
    (case (long (nth h 0))
      0 (persistent! acc)
      1 (recur (nth h 4) acc)
      2 (let [id (nth h 1)] (recur (nth h 3) (if (contains? acc id) acc (assoc! acc id (nth h 2))))))))

(defmacro with-heap
  "Evaluate body with `decode` reading lazy sequences through runtime heap h."
  [h & body]
  `(binding [*heap* (some-> ~h heap-objects)] ~@body))

(defn- js-host? [] (contains? #{:js :nbb} *host*))

(def ^:private max-seq
  "The items of a seq the observation realizes beyond the 1000 it normalizes (clj-hosts.norm)."
  1001)

(defn- obj-done
  "The done value of heap object id's state, else unclaimable (not realized: the observation
   did not reach it)."
  [id]
  (let [o (or (get *heap* id) (unclaimable :lazy-object-missing))
        st (case (long (nth o 0)) 0 (nth o 1) 1 (nth o 2) 2 (nth o 2))]
    (if (= 3 (long (nth st 0))) (nth st 1) (unclaimable :unrealized-lazy-object))))

(declare decode)

(defn seq-items
  "The item terms of a seq value t (S4b: read through the heap), at most `limit` (nil: all), as
   a vector; unclaimable where a cell before the limit is not realized."
  [t limit]
  (loop [t t acc (transient [])]
    (let [n (count acc)]
      (if (and limit (>= n limit))
        (persistent! acc)
        (case (long (nth t 0))
          0 (if (= 0 (long (nth (nth t 1) 0))) (persistent! acc) (unclaimable :seq-of-a-scalar))
          1 (let [items (vec (nth t 2))]
              (if (and (sequential? (nth t 1)) (= 8 (nth (nth t 1) 0)))
                (unclaimable :chunk)
                (persistent! (reduce conj! acc (if limit (take (- limit n) items) items)))))
          23 (let [id (nth t 1) o (or (get *heap* id) (unclaimable :lazy-object-missing))]
               (case (long (nth o 0))
                 0 (recur (obj-done id) acc)
                 ;; an Iterate node: its seed, then its next node
                 1 (let [v (obj-done id)
                         nxt (nth o 3)]
                     (if (nil? nxt)
                       (if (and limit (>= (inc n) limit)) (persistent! (conj! acc v)) (unclaimable :unrealized-iterate))
                       (recur [23 nxt] (conj! acc v))))
                 ;; a Cycle node: the first item of its current seq, then its next node
                 2 (let [c (obj-done id)
                         v (first (seq-items c 1))
                         nxt (nth o 3)]
                     (if (nil? nxt)
                       (if (and limit (>= (inc n) limit)) (persistent! (conj! acc v)) (unclaimable :unrealized-cycle))
                       (recur [23 nxt] (conj! acc v))))))
          24 (recur (nth t 2) (conj! acc (nth t 1)))
          25 (recur (nth t 2) (reduce conj! acc (nth t 1)))
          26 (let [[_ start end step] t
                   start (long start) step (long step)
                   in? (fn [x] (if (nil? end) true (if (pos? step) (< x (long end)) (> x (long end)))))
                   k (if limit (- limit n) Long/MAX_VALUE)]
               (if (and (nil? end) (nil? limit))
                 (unclaimable :unbounded-range)
                 (persistent! (reduce conj! acc (map (fn [x] [0 [2 x]]) (take k (take-while in? (iterate #(+ % step) start))))))))
          27 (let [[_ c x] t]
               (if (and (nil? c) (nil? limit))
                 (unclaimable :unbounded-repeat)
                 (persistent! (reduce conj! acc (repeat (if limit (min (- limit n) (or c Long/MAX_VALUE)) c) x)))))
          (unclaimable (str "a seq value of constructor " (nth t 0))))))))

(defn- decode-seq
  "A lazy sequence value as the observation leaves it: a seq of its first 1000 items decoded and,
   when it has more, one more element (never normalized: clj-hosts.norm cuts at 1000); a Cons
   cell on the js hosts is a list (IList), all of whose items the observation realized."
  [t]
  (if (and (js-host?) (= 24 (long (nth t 0))))
    (apply list (map decode (seq-items t nil)))
    (let [items (seq-items t max-seq)
          xs (mapv decode (take (dec max-seq) items))]
      (if (> (count items) (dec max-seq))
        (concat xs [::more])
        (or (seq xs) (lazy-seq nil))))))

(defn decode
  "The Clojure value a value term denotes, on the profile `*host*`: lists, vectors, seqs (a
   non-list seq; a lazy seq; a Cons cell, a list on the js hosts), sets, maps and map entries as
   themselves; a closure as a fn object (`:closure` on its metadata: its identity stamp); a var
   as an unnamed Var carrying :ns and :name in its metadata. A heap cell, an exception object, a
   hash-ordered seq or the realized cells of a lazy seq (js: list? unknown) inside a value have
   no claimed Clojure value (ex-info ::unclaimable)."
  [t]
  (case (long (nth t 0))
    0 (decode-atom (nth t 1))
    1 (let [[_ k items] t
            xs (mapv decode items)
            a-seq (fn [] (if (seq xs) (seq xs) (lazy-seq nil)))]
        (case (long (if (sequential? k) (nth k 0) (or k 0)))
          0 (apply list xs)
          1 xs
          2 (if (some? (nth k 1)) (unclaimable :hash-ordered-seq) (a-seq))
          3 (set xs)
          4 (a-seq)
          5 (if (js-host?) (apply list xs) (a-seq))
          6 (unclaimable :realized-lazy-seq)
          7 (a-seq)
          8 (unclaimable :chunk)
          9 xs))
    2 (let [[_ _ es] t] (into {} (map (fn [e] [(decode (:k e)) (decode (:v e))])) es))
    3 (let [e (nth t 1)] (clojure.lang.MapEntry. (decode (:k e)) (decode (:v e))))
    4 (if (multifn? t)
        (unclaimable :multifn)
        (with-meta (fn [& _] (unclaimable :closure-called)) {:closure [(nth t 1) 0]}))
    5 (with-meta (fn [& _] (unclaimable :closure-called)) {:closure [(nth t 1) (inc (nth t 3))]})
    6 (var-value (nth t 1))
    ;; S4b: a lazy sequence (a LazySeq, an Iterate or Cycle node, a Cons cell over a lazy rest, a
    ;; ChunkedCons, a range, a repeat) through the heap
    (23 24 25 26 27) (decode-seq t)
    (unclaimable (str "a value term of constructor " (nth t 0)))))

(defn thrown-object
  "The object a thrown term denotes: an ex-info (message, data), a RuntimeException for a
   built-in error kind (its class and message are not modelled), or the value itself (js)."
  [x]
  (if (= 8 (long (nth x 0)))
    (let [[_ k m d _c] x]
      (if (nil? k)
        (ex-info (decode m) (decode d))
        (RuntimeException. (str "a built-in error of kind " (nth front/err-kinds k)))))
    (decode x)))

(defn why-cause
  "The cause (a key of ansatz.clj-core.causes/registry) of a runtime CljCore.Why value
   ([ctor-index field…]): the Why constructor's key, `:prim/OP` for a primitive that declined,
   the prelude's keyword for a named cause (nil when it named none)."
  [w]
  (let [i (long (nth w 0))
        k (nth @front/why-names i)]
    (case k
      :prim (keyword "prim" (name (nth @front/prim-names (long (or (nth w 1) 0)))))
      :named (let [x (try (decode (nth w 1)) (catch Exception _ nil))] (when (keyword? x) x))
      (causes/why-cause k))))

(defn result-value
  "A Result as {:value v} | {:thrown obj} | {:no-claim true :cause k} | {:exhausted true}; a lazy
   sequence in it is read through `*heap*` (with-heap)."
  [r]
  (case (long (nth r 0))
    0 {:value (decode (nth r 1))}
    1 {:thrown (thrown-object (nth r 1))}
    2 {:no-claim true :cause (why-cause (nth r 1))}
    3 {:exhausted true}))
