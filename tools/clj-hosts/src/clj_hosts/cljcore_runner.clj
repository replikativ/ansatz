(ns clj-hosts.cljcore-runner
  "CljCore as a harness host (modules/clj-core/doc/clj-core-design.md §7.1): the model profiles run the corpus
   and print the same result lines as the hosts (clj-hosts.norm).

     clojure -M:cljcore -m clj-hosts.cljcore-runner PROFILE… -- CORPUS…

   PROFILE is jvm112, jvm113, bb, js or nbb; the host name printed is model-PROFILE. Per profile,
   each corpus file is read with the 1.12 reader (features :clj for jvm112/jvm113/bb, :cljs for js/nbb) in
   the scratch namespace; for each probe the :setup forms and then (fn [] FORM) go through the
   CljCore front end (macroexpanded by this Clojure 1.12) and run under the profile's Host with
   the default oracle, then, where the host's claim differs and the run consulted the oracle, a
   bounded search for an oracle that produces it (§7.2, `search`), and a budget of moves. One
   session per profile, so defs carry over between probes, as in the hosts' one-process runs.

   Outcomes: the claim of a value, a throw or a rejection in clj-hosts.norm's normal form,
   {:outside true} (the form is not a CljCore program: the fragment boundary, D24), or
   {:no-claim true} (the front end's no claim, the model's no claim, a resource limit), with
   the cause in :detail (:cause, a key of ansatz.clj-core.causes/registry, its :class, :ref and
   the :reason), and the search in :detail :oracle."
  (:require [ansatz.core :as a]
            [ansatz.clj-core :as cc]
            [ansatz.clj-core.causes :as causes]
            [ansatz.clj-core.eval :as ev]
            [ansatz.clj-core.front :as front]
            [clj-hosts.norm :as norm]
            [clj-hosts.verdict :as verdict]
            [clojure.edn]
            [clojure.string]))

(def scratch-ns "clj-hosts.scratch")

(def features {"jvm112" #{:clj} "jvm113" #{:clj} "bb" #{:clj} "js" #{:cljs} "nbb" #{:cljs}})

(defn- the-scratch []
  (let [n (create-ns (symbol scratch-ns))]
    (binding [*ns* n] (refer-clojure))
    n))

(defn- select-features
  "A form read with :read-cond :preserve, its reader conditionals resolved for `feats` (the
   Clojure reader always adds :clj; the js profiles need :cljs as the cljs reader picks it)."
  [form feats]
  (letfn [(branch [^clojure.lang.ReaderConditional rc]
            (let [pairs (partition 2 (.-form rc))]
              (some (fn [[k v]] (when (or (feats k) (= k :default)) [v])) pairs)))
          (sel [x]
            (cond
              (instance? clojure.lang.ReaderConditional x)
              (if-let [[v] (branch x)] (sel v) ::omit)
              (seq? x) (with-meta (apply list (splice x)) (meta x))
              (map-entry? x) x
              (vector? x) (with-meta (vec (splice x)) (meta x))
              (map? x) (with-meta (apply array-map (splice (mapcat identity x))) (meta x))
              (set? x) (with-meta (set (splice x)) (meta x))
              :else x))
          (splice [xs]
            (mapcat (fn [x]
                      (if (and (instance? clojure.lang.ReaderConditional x) (.-splicing ^clojure.lang.ReaderConditional x))
                        (if-let [[v] (branch x)] (map sel v) [])
                        (let [y (sel x)] (if (= ::omit y) [] [y]))))
                    xs))]
    (sel form)))

(defn read-corpus
  "The top-level forms of a corpus file for the features `feats`, each with ::text (its
   source text, to recognize what the 1.12 reader expanded: syntax-quote)."
  [path feats]
  (with-open [r (clojure.lang.LineNumberingPushbackReader. (java.io.FileReader. ^String path))]
    (binding [*ns* (the-scratch) *read-eval* false]
      (let [eof (Object.)]
        (loop [acc []]
          (.captureString r)
          (let [f (read {:read-cond :preserve :eof eof} r)
                text (.getString r)]
            (if (identical? f eof)
              acc
              (recur (conj acc (let [g (select-features f feats)]
                                 (if (map? g) (assoc g ::text text) g)))))))))))

;; ── Outcomes ────────────────────────────────────────────────────────────────────────────────

(defn- unclaimable? [e] (::ev/unclaimable (ex-data e)))

(defn- no-claim
  "The outcome of cause k (a key of ansatz.clj-core.causes/registry; nil: unattributed, which
   the comparison and the module's gate reject), with the front end's message as the reason
   when there is one."
  [k & [msg]]
  (let [e (causes/entry k)]
    {:claim (if (= :outside (:class e)) {:outside true} {:no-claim true})
     :detail (cond-> {:cause k :reason (or msg (:text e) "no cause recorded")}
               e (assoc :class (:class e) :ref (:ref e) :text (:text e)))}))

(def ^:private unclaimable-cause
  {:unrealized-lazy-object :observe/unrealized :unrealized-iterate :observe/unrealized
   :unrealized-cycle :observe/unrealized :unbounded-range :observe/unrealized
   :unbounded-repeat :observe/unrealized :lazy-object-missing :observe/unrealized
   :hash-ordered-seq :hash/order :closure-called :observe/closure :multifn :multi/fn-class})

(defn outcome
  "A probe outcome of ev/run-probe in the harness format."
  [o]
  (try
    (cond
      (:rejected o) {:claim {:rejected true} :detail {:message (:rejected o)}}
      (:outside o) (no-claim (:cause o) (:outside o))
      (:no-claim o) (no-claim (:cause o) (:no-claim o))
      (:setup-failed o) (let [so (outcome (:setup-failed o))]
                          (if (or (:throws (:claim so)) (:rejected (:claim so)))
                            {:claim {:rejected true} :detail (:detail so) :setup-failed true}
                            so))
      ;; a lazy sequence in the result is read through the heap after the run (S4b)
      (:result o) (let [r (:result o)]
                    (case (long (nth r 0))
                      0 (norm/value-outcome (ev/with-heap (:heap o) (ev/decode (nth r 1))))
                      1 (norm/thrown-outcome (ev/with-heap (:heap o) (ev/thrown-object (nth r 1))) :call)
                      2 (no-claim (ev/why-cause (nth r 1)))
                      3 (no-claim (if (= :depth (nth r 1 nil)) :resource/depth :resource/budget)))))
    (catch clojure.lang.ExceptionInfo e
      (if-let [u (unclaimable? e)]
        (no-claim (get unclaimable-cause u :observe/value) (str "unclaimable: " u))
        (throw e)))))

;; ── The oracle search (§7.2) ────────────────────────────────────────────────────────────────
;; A host outcome conforms when some oracle produces it. Each probe runs first under the default
;; oracle (litOrder 0: source order; every key at hash position 0: insertion order). When that
;; claim differs from the host's and the run consulted the oracle, a bounded search over oracles
;; follows, from the same session state. An oracle is a choice {:lit {q index} :hash {key pos}}
;; (unlisted: 0), recorded as consulted: the choice counters of the hash-ordered literals and the
;; keys whose hash positions were asked. Candidates:
;; - hash positions: injective in consult order, its reverse, and guided by the host claim (the
;;   keys in the order they first appear in it); every weak order when at most 4 keys were
;;   consulted (exhaustive);
;; - literal orders: every permutation of every consulted literal when (n!)^q <= 216, n the
;;   largest literal size in the probe and q the literals consulted (exhaustive: an index ranges
;;   over n!, and a literal of k <= n parts takes it mod k!); otherwise repairs guided by the host
;;   claim: where the model's claim and the host's hold the same items in another order, the
;;   permutation that reorders them is composed with the literal's current one.
;; The search stops at `search-bound` runs. Not found: the claim of the default oracle, with
;; :oracle {:complete false} when the enumeration was cut, which the comparison reports as
;; `unresolved` rather than a model bug.

(def search-bound 400)

(def host-of {"jvm112" "clj-1.12" "jvm113" "clj-1.13" "bb" "bb" "js" "cljs" "nbb" "nbb"})

(def ^:dynamic *results-dir* "results")

(defn read-claims
  "{id claim} of `host`: results/raw/HOST.run1.out when present, else the committed
   results/results.edn; a run that hit a resource limit is {:resource-limit true}
   (verdict/host-claim)."
  [host]
  (let [rd #(binding [*read-eval* false] (clojure.edn/read-string {:default tagged-literal} %))
        committed (let [f (java.io.File. (str *results-dir* "/results.edn"))]
                    (when (.exists f)
                      (into {} (for [line (clojure.string/split-lines (slurp f))
                                     :when (clojure.string/starts-with? line "{")
                                     :let [m (rd line)]
                                     :when (:id m)
                                     g (:groups m)
                                     :when (some #{host} (:hosts g))]
                                 [(:id m) (verdict/host-claim (:claim g) (get (:detail g) host))]))))
        raw (let [f (java.io.File. (str *results-dir* "/raw/" host ".run1.out"))]
              (when (.exists f)
                (into {} (for [line (clojure.string/split-lines (slurp f))
                               :when (clojure.string/starts-with? line "CLJHOSTS ")
                               :let [m (rd (subs line 9))]
                               :when (and (:id m) (:claim m))]
                           [(:id m) (verdict/host-claim (:claim m) (:detail m))]))))]
    (merge committed raw)))

(defn- recording-oracle
  "An Oracle record for `choice`, recording what it is asked into `rec`."
  [choice rec]
  ((cc/record-ctor "CljCore.Oracle")
   (fn [t] (swap! rec update :keys #(if (some #{t} %) % (conj (or % []) t))) (get (:hash choice) t 0))
   (fn [q] (swap! rec update :lits #(if (some #{q} %) % (conj (or % []) q))) (get (:lit choice) q 0))))

(def ^:dynamic *fuel*
  "Moves per top-level form of a probe (exhausted: no claim). The report uses the evaluator's
   default; the module's corpus gate a smaller budget, to bound its time (it then checks a
   subset of the report's claims)."
  ev/default-fuel)

(defn- run-with [s entry choice]
  (let [rec (atom {})
        [o s2] (try (ev/run-probe (assoc s :orc (recording-oracle choice rec)) entry :fuel *fuel*)
                    (catch Throwable e [{:runner-error (str e)} s]))
        out (if (:runner-error o) o (outcome o))]
    {:out out :s (assoc s2 :orc (:orc s)) :rec @rec}))

(defn- flat-index
  "First occurrence of each subterm of `x` in pre-order: {subterm index}."
  [x]
  (let [acc (volatile! {}) i (volatile! 0)]
    (letfn [(walk [y] (when-not (contains? @acc y) (vswap! acc assoc y @i)) (vswap! i inc)
              (cond (map? y) (doseq [[k v] y] (walk k) (walk v))
                    (coll? y) (doseq [z y] (walk z))))]
      (walk x))
    @acc))

(defn- key-claim [t] (try (:v (:claim (norm/value-outcome (ev/decode t)))) (catch Throwable _ ::none)))

(defn- hash-candidates
  "Hash-position choices for the consulted keys ks given the host claim h."
  [ks h]
  (let [n (count ks)
        inj (fn [order] (zipmap order (map inc (range))))
        idx (flat-index h)
        guided (sort-by (fn [[i k]] [(get idx (key-claim k) Long/MAX_VALUE) i]) (map-indexed vector ks))]
    (distinct (concat [(inj ks) (inj (reverse ks)) (inj (map second guided))]))))

(defn- weak-orders
  "Every assignment of hash positions to the keys ks up to order-equivalence (ordered set
   partitions: 75 for 4 keys)."
  [ks]
  (let [n (count ks)
        rank (fn [vs] (let [r (zipmap (sort (distinct vs)) (range))] (mapv r vs)))]
    (->> (reduce (fn [acc _] (for [a acc v (range n)] (conj a v))) [[]] ks)
         (map rank)
         distinct
         (map #(zipmap ks %)))))

(defn- fact [n] (reduce * 1 (range 1 (inc n))))

(defn- perm->index
  "The Lehmer index of a permutation of 0..n-1 (CljCore.permOf's inverse)."
  [p]
  (loop [p p pool (vec (range (count p))) acc 0]
    (if (empty? p)
      acc
      (let [d (.indexOf ^java.util.List pool (first p))]
        (recur (rest p) (vec (concat (subvec pool 0 d) (subvec pool (inc d)))) (+ acc (* d (fact (dec (count pool))))))))))

(defn- index->perm [i n]
  (loop [i (mod i (fact n)) k n pool (vec (range n)) acc []]
    (if (zero? k)
      acc
      (let [f (fact (dec k)) d (quot i f)]
        (recur (mod i f) (dec k) (vec (concat (subvec pool 0 d) (subvec pool (inc d)))) (conj acc (nth pool d)))))))

(defn- reorder
  "Where the model claim m and the host claim h hold the same items in another order (the
   first such pair of sequences, in parallel pre-order): sigma with h[i] = m[sigma i]."
  [m h]
  (cond
    (and (vector? m) (vector? h) (= 2 (count m) (count h)) (#{:vec :list :seq} (first m)) (= (first m) (first h))
         (sequential? (second m)) (sequential? (second h)))
    (let [xs (vec (second m)) ys (vec (second h))]
      (if (and (= (count xs) (count ys)) (not= xs ys) (= (frequencies xs) (frequencies ys)))
        (let [used (volatile! #{})]
          (mapv (fn [y] (let [j (first (remove @used (keep-indexed (fn [j x] (when (= x y) j)) xs)))] (vswap! used conj j) j)) ys))
        (when (= (count xs) (count ys)) (some identity (map reorder xs ys)))))
    (and (map? m) (map? h)) (some identity (map #(reorder (get m %) (get h %)) (keys m)))
    (and (sequential? m) (sequential? h) (= (count m) (count h))) (some identity (map reorder m h))
    :else nil))

(def ^:private lit-perm-op (delay (front/prim-op :litPerm)))

(defn- lit-sizes
  "The sizes of the hash-ordered literals (litPerm nodes) in the probe's terms."
  [s entry]
  (let [forms (concat (:setup entry) [(list 'fn [] (:form entry))])
        sizes (atom #{})]
    (doseq [f forms]
      (when-let [t (:tm (try (ev/translate s f) (catch Throwable _ nil)))]
        (letfn [(walk [x]
                  (cond (and (vector? x) (= 15 (first x)) (= @lit-perm-op (second x))) (do (swap! sizes conj (dec (count (nth x 2)))) (walk (nth x 2)))
                        (map? x) (doseq [v (vals x)] (walk v))
                        (coll? x) (doseq [y x] (walk y))))]
          (walk t))))
    @sizes))

(defn search
  "The probe's outcome under the default oracle, or under one found to produce host claim h:
   [out s' oracle-detail]."
  [s entry h]
  (let [r0 (run-with s entry {})
        rec0 (:rec r0)
        consulted? (boolean (or (seq (:keys rec0)) (seq (:lits rec0))))]
    (if (or (nil? h) (= h (:claim (:out r0))) (not consulted?))
      [(:out r0) (:s r0) (when consulted? {:consulted true :default true :runs 1})]
      (let [ks (:keys rec0) qs (:lits rec0)
            sizes (when (seq qs)
                    (lit-sizes (update s :env #(assoc % :interned (atom @(:interned %)) :dynamic (atom @(:dynamic %)))) entry))
            lit-n (if (seq sizes) (apply max sizes) 0)
            lit-exhaustive? (or (empty? qs) (and (<= lit-n 4) (<= (Math/pow (fact lit-n) (count qs)) 216)))
            hash-exhaustive? (<= (count ks) 4)
            hash-cands (if hash-exhaustive? (weak-orders ks) (cons {} (hash-candidates ks h)))
            lit-cands (if (and (seq qs) lit-exhaustive?)
                        (reduce (fn [acc q] (for [c acc i (range (fact lit-n))] (assoc c q i))) [{}] qs)
                        [{}])
            initial (for [hc hash-cands lc lit-cands] {:hash hc :lit lc})]
        (loop [queue (vec initial) seen #{} runs 0 complete? (and hash-exhaustive? lit-exhaustive?)]
          (cond
            (>= runs search-bound)
            [(:out r0) (:s r0) {:consulted true :found false :complete false :runs runs}]
            (empty? queue)
            [(:out r0) (:s r0) {:consulted true :found false :complete complete? :runs runs}]
            :else
            (let [c (first queue)]
              (if (seen c)
                (recur (subvec queue 1) seen runs complete?)
                (let [r (run-with s entry c)
                      claim (:claim (:out r))]
                  (cond
                    (= h claim) [(:out r) (:s r) {:consulted true :found true :runs (inc runs)}]
                    ;; new choice points the enumeration did not cover
                    (or (some #(not (some #{%} ks)) (:keys (:rec r))) (some #(not (some #{%} qs)) (:lits (:rec r))))
                    (recur (subvec queue 1) (conj seen c) (inc runs) false)
                    :else
                    (let [sigma (when-not lit-exhaustive? (reorder claim h))
                          repaired (when sigma
                                     (for [q qs
                                           :let [p (index->perm (get (:lit c) q 0) (count sigma))]]
                                       (assoc-in c [:lit q] (perm->index (mapv #(nth p %) sigma)))))]
                      (recur (into (subvec queue 1) (remove seen repaired)) (conj seen c) (inc runs) complete?))))))))))))

(def max-depth
  "The resource bound of the model runs (ansatz.clj-core.eval/*max-depth*, D14): an evaluation
   context nesting more control terms than this (a non-tail recursion some thousands deep, which
   overflows the hosts' stacks) ends the run exhausted, no claim."
  1500)

(defn run-corpus
  "Run the corpus files under `profile` (\"jvm112\", \"jvm113\", \"bb\", \"js\", \"nbb\"), one session for all
   of them, calling `emit` on each probe's result line ({:id :host :claim :detail})."
  [profile files emit]
  (binding [ev/*host* (keyword profile)
            ev/*max-depth* max-depth]
    (let [host (str "model-" profile)
          s0 (ev/session (keyword profile) scratch-ns)
          claims (read-claims (host-of profile))]
      (reduce
       (fn [s path]
         (reduce
          (fn [s entry]
            (if-not (and (map? entry) (:id entry))
              s
              (let [base {:id (:id entry) :host host}
                    t0 (System/nanoTime)
                    [out s2 orc] (cond
                                   (contains? entry :src)
                                   [(outcome {:outside "a reader probe (the reader is not modelled)" :cause :outside/reader}) s]
                                   ;; syntax-quote is expanded by the reader: the model reads with 1.12's
                                   (and (not= profile "jvm112") (some-> (::text entry) (.contains "`")))
                                   [(outcome {:outside "syntax-quote, expanded by the 1.12 reader, not this host's" :cause :outside/reader-host}) s]
                                   :else
                                   (search s (dissoc entry ::text)
                                           (let [h (get claims (:id entry))] (when-not (:resource-limit h) h))))]
                (emit (cond-> (-> (merge base out)
                                  (assoc-in [:detail :ms] (Math/round (/ (- (System/nanoTime) t0) 1e6))))
                        orc (assoc-in [:detail :oracle] orc)))
                s2)))
          s (read-corpus path (features profile))))
       s0 files)
      nil)))

(defn run-profile! [profile files]
  (run-corpus profile files norm/emit!)
  (norm/emit! {:done true :host (str "model-" profile) :version {:clojure (clojure-version) :cljcore "S4b+D26"}}))

(defn -main [& args]
  (let [[profiles [_ & files]] (split-with #(not= "--" %) args)]
    (binding [a/*verbose* false]
      (a/load-init!)
      (ev/install!))
    (doseq [p profiles] (run-profile! p files))
    (flush)
    (shutdown-agents)
    (System/exit 0)))
