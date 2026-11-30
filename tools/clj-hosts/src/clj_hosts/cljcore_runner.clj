(ns clj-hosts.cljcore-runner
  "CljCore as a harness host (doc/clj-core-design.md §7.1): the model profiles run the corpus
   and print the same result lines as the hosts (clj-hosts.norm).

     clojure -M:cljcore -m clj-hosts.cljcore-runner PROFILE… -- CORPUS…

   PROFILE is jvm112, bb, js or nbb; the host name printed is model-PROFILE. Per profile, each
   corpus file is read with the 1.12 reader (features :clj for jvm112/bb, :cljs for js/nbb) in
   the scratch namespace; for each probe the :setup forms and then (fn [] FORM) go through the
   CljCore front end (macroexpanded by this Clojure 1.12) and run under the profile's Host with
   the fixed oracle (oracle0, S2) and a budget of moves. One session per profile, so defs carry
   over between probes, as in the hosts' one-process runs.

   Outcomes: the claim of a value, a throw or a rejection in clj-hosts.norm's normal form, or
   {:no-claim true} (the front end's no claim, the model's no claim, or the budget exhausted),
   with the reason in :detail."
  (:require [ansatz.core :as a]
            [ansatz.clj-core.eval :as ev]
            [clj-hosts.norm :as norm]))

(def scratch-ns "clj-hosts.scratch")

(def features {"jvm112" #{:clj} "bb" #{:clj} "js" #{:cljs} "nbb" #{:cljs}})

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

(defn- no-claim [reason] {:claim {:no-claim true} :detail {:reason reason}})

(defn outcome
  "A probe outcome of ev/run-probe in the harness format."
  [o]
  (try
    (cond
      (:rejected o) {:claim {:rejected true} :detail {:message (:rejected o)}}
      (:no-claim o) (no-claim (:no-claim o))
      (:setup-failed o) (let [so (outcome (:setup-failed o))]
                          (if (or (:throws (:claim so)) (:rejected (:claim so)))
                            {:claim {:rejected true} :detail (:detail so) :setup-failed true}
                            so))
      (:result o) (let [r (:result o)]
                    (case (long (nth r 0))
                      0 (norm/value-outcome (ev/decode (nth r 1)))
                      1 (norm/thrown-outcome (ev/thrown-object (nth r 1)) :call)
                      2 (no-claim "the model makes no claim")
                      3 (no-claim "the budget was exhausted"))))
    (catch clojure.lang.ExceptionInfo e
      (if-let [u (unclaimable? e)] (no-claim (str "unclaimable: " u)) (throw e)))))

(defn run-profile! [profile files]
  (let [host (str "model-" profile)
        s0 (ev/session (keyword profile) scratch-ns)]
    (reduce
     (fn [s path]
       (reduce
        (fn [s entry]
          (if-not (and (map? entry) (:id entry))
            s
            (let [base {:id (:id entry) :host host}
                  t0 (System/nanoTime)
                  [o s2] (cond
                           (contains? entry :src)
                           [{:no-claim "a reader probe (the reader is not modelled)"} s]
                           ;; syntax-quote is expanded by the reader: the model reads with 1.12's
                           (and (not= profile "jvm112") (some-> (::text entry) (.contains "`")))
                           [{:no-claim "syntax-quote, expanded by the 1.12 reader, not this host's"} s]
                           :else
                           (try (ev/run-probe s (dissoc entry ::text))
                                (catch Throwable e [{:runner-error (str e)} s])))
                  out (if (:runner-error o) o (outcome o))]
              (norm/emit! (-> (merge base out)
                              (assoc-in [:detail :ms] (Math/round (/ (- (System/nanoTime) t0) 1e6)))))
              s2)))
        s (read-corpus path (features profile))))
     s0 files)
    (norm/emit! {:done true :host host :version {:clojure (clojure-version) :cljcore "S2"}})))

(defn -main [& args]
  (let [[profiles [_ & files]] (split-with #(not= "--" %) args)]
    (binding [a/*verbose* false]
      (a/load-init!)
      (ev/install!))
    (doseq [p profiles] (run-profile! p files))
    (flush)
    (shutdown-agents)
    (System/exit 0)))
