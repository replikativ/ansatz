(ns clj-hosts.classify
  "Classify raw results and render the reports (run with bb: `bb classify`).

   Per probe, from the claims of every host and run (clj-hosts.norm):
     :nondeterministic  one host's runs disagree
     :version-dependent clj-1.12 and clj-1.13 disagree (same host family, two versions)
     :common            every host makes the same claim
     :host-dependent    deterministic per host, different across hosts (with the groups)
     :runner-error      no result from any host
   :nondeterministic and :version-dependent together are the report's U (unspecified).
   A host without a result for a probe is listed under :missing and left out of the comparison.

   Writes results/results.edn, results/matrix.md (hand probes), results/contract-matrix.md
   (contract rows) and results/summary.md (counts and the comparison with the report's
   predicted S/H/U tables)."
  (:require [babashka.fs :as fs]
            [clj-hosts.driver :as driver]
            [clojure.edn :as edn]
            [clojure.string :as str]
            [edamame.core :as e]))

(def host-order ["clj-1.12" "clj-1.13" "bb" "cljs" "nbb"])

;; ── corpus metadata ──────────────────────────────────────────────────────────────────────

(defn- show-form [x]
  (binding [*print-meta* false *print-length* nil *print-level* nil *print-namespace-maps* false]
    (-> (pr-str x)
        (str/replace #"\(quote ([^()\[\]{} ]+)\)" "'$1")
        (str/replace "clojure.core/" ""))))

(defn- source-slice
  "The source text of a form that carries edamame location metadata, else nil."
  [lines x]
  (let [{:keys [row col end-row end-col]} (meta x)]
    (when (and row end-row)
      (let [ls (subvec lines (dec row) end-row)
            text (if (= row end-row)
                   (subs (first ls) (dec col) (dec end-col))
                   (str/join "\n" (concat [(subs (first ls) (dec col))]
                                          (map str/trim (butlast (rest ls)))
                                          [(str/trim (subs (last ls) 0 (dec end-col)))])))]
        (str/replace text #"\s*\n\s*" " ")))))

(defn corpus-entries
  "Probe metadata in corpus order: :id :file :section :predict :note :row :form-text."
  [files]
  (vec
   (mapcat (fn [file]
             (let [text (slurp file)
                   lines (vec (str/split-lines text))
                   forms (e/parse-string-all text {:all true :read-cond :preserve :end-location true
                                                   :auto-resolve {:current 'clj-hosts.scratch}})]
               (loop [forms forms section nil predict nil acc []]
                 (if-let [[f & more] (seq forms)]
                   (cond (and (map? f) (contains? f :section))
                         (recur more (:section f) (:predict f) acc)
                         (and (map? f) (:id f))
                         (recur more section predict
                                (conj acc {:id (:id f) :file (str (fs/file-name file)) :section section
                                           :predict (if (contains? f :predict) (:predict f) predict)
                                           :note (:note f) :row (:row f)
                                           :setup-text (when (:setup f) (show-form (:setup f)))
                                           :form-text (cond (contains? f :src) (str ":src " (pr-str (:src f)))
                                                            :else (or (source-slice lines (:form f)) (show-form (:form f))))}))
                         :else (recur more section predict acc))
                   acc))))
           files)))

;; ── classification ───────────────────────────────────────────────────────────────────────

(defn load-raw
  "{host {run {id result}}} and {host version-map} from results/raw."
  [hosts runs]
  (let [parsed (for [h hosts r (range 1 (inc runs))] [h r (driver/parse-raw (driver/raw-file h r))])]
    {:results (reduce (fn [acc [h r rs]]
                        (assoc-in acc [h r] (into {} (keep (fn [m] (when (:id m) [(:id m) m]))) rs)))
                      {} parsed)
     :versions (into {} (keep (fn [[h _ rs]] (when-let [d (first (filter :done rs))] [h (:version d)]))) parsed)
     :complete (into {} (map (fn [[h r rs]] [[h r] (boolean (some :done rs))])) parsed)}))

(defn- claim-of [result] (when (and result (:claim result)) (:claim result)))

(defn- erase-numbers [x]
  (cond (and (vector? x) (#{:int :double :bigint :float :decimal} (first x)) (string? (second x)))
        [:n (str/replace (second x) #"\.0$" "")]
        (and (vector? x) (= :char (first x))) (second x)
        (map? x) (into {} (map (fn [[k v]] [k (erase-numbers v)])) x)
        (vector? x) (mapv erase-numbers x)
        :else x))

(defn- erase-chars [x]
  (cond (and (vector? x) (= :char (first x))) (second x)
        (map? x) (into {} (map (fn [[k v]] [k (erase-chars v)])) x)
        (vector? x) (mapv erase-chars x)
        :else x))

(defn- erase-seq-kinds [x]
  (cond (and (vector? x) (#{:list :seq} (first x))) (into [:sequence] (map erase-seq-kinds) (rest x))
        (map? x) (into {} (map (fn [[k v]] [k (erase-seq-kinds v)])) x)
        (vector? x) (mapv erase-seq-kinds x)
        :else x))

(defn- claim-kind [c]
  (cond (contains? c :v) :value (:throws c) :throws (:rejected c) :rejected (:timeout c) :timeout :else :other))

(defn difference-kinds
  "How the distinct claims differ: shape tags for the report."
  [claims]
  (let [kinds (set (map claim-kind claims))
        values (filter #(contains? % :v) claims)]
    (cond-> #{}
      (and (kinds :value) (kinds :throws)) (conj :value-vs-throws)
      (kinds :rejected) (conj :rejected-on-some)
      (kinds :timeout) (conj :timeout-on-some)
      (and (> (count (set values)) 1) (= 1 (count (set (map erase-chars values))))) (conj :char-vs-string)
      (and (> (count (set values)) 1) (= 1 (count (set (map erase-numbers values))))
           (not= 1 (count (set (map erase-chars values))))) (conj :number-repr)
      (and (> (count (set values)) 1) (= 1 (count (set (map erase-seq-kinds values))))) (conj :seq-kind)
      (> (count (set (keep :out claims))) 1) (conj :output)
      (and (every? :throws claims) (> (count (set claims)) 1)) (conj :throw-kind))))

(defn split-shape
  "Which implementations the groups separate: :library (JVM library vs JS library),
   :evaluator-jvm (bb vs clj-1.12: SCI vs the JVM compiler on one library),
   :evaluator-js (nbb vs cljs: SCI vs the cljs compiler on one library)."
  [claim-by-host]
  (let [c claim-by-host
        same (fn [a b] (and (contains? c a) (contains? c b) (= (c a) (c b))))
        differ (fn [a b] (and (contains? c a) (contains? c b) (not= (c a) (c b))))]
    (cond-> #{}
      (and (same "clj-1.12" "bb") (same "cljs" "nbb") (differ "clj-1.12" "cljs")) (conj :library)
      (differ "clj-1.12" "bb") (conj :evaluator-jvm)
      (differ "cljs" "nbb") (conj :evaluator-js)
      (and (same "clj-1.12" "bb") (same "cljs" "nbb") (same "clj-1.12" "cljs") (differ "clj-1.12" "clj-1.13")) (conj :jvm-version-only))))

(defn classify-probe [id hosts runs results]
  (let [per-host (into {} (for [h hosts]
                            [h (mapv #(get-in results [h % id]) (range 1 (inc runs)))]))
        present (into {} (keep (fn [[h rs]] (when (claim-of (first rs)) [h rs]))) per-host)
        missing (vec (remove present hosts))
        claim-by-host (into {} (map (fn [[h rs]] [h (claim-of (first rs))])) present)
        nondet (vec (keep (fn [[h rs]] (let [cs (map claim-of rs)] (when (and (every? some? cs) (apply not= cs)) h))) present))
        distinct-claims (distinct (vals claim-by-host))
        cls (cond (empty? present) :runner-error
                  (seq nondet) :nondeterministic
                  (and (contains? claim-by-host "clj-1.12") (contains? claim-by-host "clj-1.13")
                       (not= (claim-by-host "clj-1.12") (claim-by-host "clj-1.13"))) :version-dependent
                  (= 1 (count distinct-claims)) :common
                  :else :host-dependent)
        groups (vec (for [c distinct-claims]
                      (let [hs (filterv #(= c (claim-by-host %)) (filter present host-order))]
                        {:hosts hs :claim c
                         :detail (into {} (map (fn [h] [h (:detail (first (present h)))])) hs)})))]
    (cond-> {:id id :class cls :groups groups}
      (seq missing) (assoc :missing missing
                           :runner-errors (into {} (keep (fn [h] (when-let [e (:runner-error (first (per-host h)))] [h e]))) missing))
      (seq nondet) (assoc :nondeterministic-hosts nondet
                          :runs (into {} (map (fn [h] [h (mapv claim-of (per-host h))])) nondet))
      (> (count distinct-claims) 1) (assoc :split (split-shape claim-by-host)
                                           :differences (difference-kinds distinct-claims)))))

(def unspecified #{:nondeterministic :version-dependent})

(defn verdict
  "The report's prediction against the observation."
  [predict cls]
  (case predict
    :S (cond (= cls :common) :confirmed (= cls :runner-error) :no-data :else :contradicted)
    :H (cond (#{:host-dependent :version-dependent :nondeterministic} cls) :confirmed
             (= cls :common) :contradicted :else :no-data)
    :U (cond (#{:host-dependent :version-dependent :nondeterministic} cls) :consistent
             (= cls :common) :not-observed :else :no-data)
    :unpredicted))

;; ── rendering ────────────────────────────────────────────────────────────────────────────

(defn- trunc [s n] (if (> (count s) n) (str (subs s 0 n) "…") s))

(defn- md-escape
  "Text for inside a markdown code span in a table cell."
  [s]
  (-> s (str/replace "|" "\\|") (str/replace "\n" "⏎") (str/replace "`" "ˋ")))

(defn- short-class [c] (when c (last (str/split (str c) #"[.$]"))))

(defn render-outcome [claim detail]
  (let [base (cond (contains? claim :v) (or (:printed detail) (pr-str (:v claim)))
                   (= :ex-info (:throws claim)) (str "throws ex-info " (pr-str (:msg claim)) " " (or (:data detail) (pr-str (:data claim))))
                   (= :value (:throws claim)) (str "throws value " (pr-str (:data claim)))
                   (:throws claim) (str "throws " (or (short-class (:class detail)) "error")
                                        (when-let [m (:message detail)] (str ": " (trunc (str m) 60))))
                   (:rejected claim) (str "rejected: " (trunc (str (:message detail)) 70))
                   (:timeout claim) "timeout"
                   (:too-large claim) "too large"
                   :else (pr-str claim))]
    (str (trunc base 110) (when-let [o (:out claim)] (str " [out " (pr-str (trunc o 40)) "]")))))

(defn- cell [s] (str "`" (md-escape s) "`"))

(defn host-cells
  "One cell per host: the outcome, or = when a host agrees with the previous column."
  [{:keys [groups missing runner-errors]} hosts]
  (let [by-host (into {} (for [g groups h (:hosts g)] [h [(:claim g) (get-in g [:detail h])]]))]
    (loop [hs hosts prev nil acc []]
      (if-let [[h & more] (seq hs)]
        (let [[c d] (by-host h)]
          (cond (nil? c) (recur more nil (conj acc (if (get runner-errors h) "runner error" "—")))
                (= c prev) (recur more c (conj acc "="))
                :else (recur more c (conj acc (cell (render-outcome c d))))))
        acc))))

(defn- class-label [{:keys [class split]}]
  (str (name class) (when (seq split) (str " (" (str/join ", " (map name (sort split))) ")"))))

(defn- table-header [hosts]
  [(str "| probe | form | class | " (str/join " | " hosts) " |")
   (str "|---|---|---|" (str/join "" (repeat (count hosts) "---|")))])

(defn matrix-md [hosts entries by-id versions]
  (let [sections (partition-by :section entries)]
    (str/join
     "\n"
     (concat
      ["<!-- GENERATED by clj-hosts.classify (bb classify); do not edit by hand. -->"
       "# Clojure host matrix: hand probes"
       ""
       (str "Hosts: " (str/join ", " (map (fn [h] (str "**" h "** " (pr-str (versions h)))) hosts)))
       ""
       "Cells show each host's outcome (its own printed value, or what it threw); `=` means the same"
       "claim as the column to the left. Values are compared in a host-neutral normal form"
       "(`clj-hosts.norm`), so two hosts can print differently and still agree (e.g. hash-ordered"
       "sets). Class: `common`, `host-dependent` (with which implementations it separates:"
       "`library` = JVM vs JS library, `evaluator-jvm` = bb vs clj, `evaluator-js` = nbb vs cljs),"
       "`version-dependent` (clj-1.12 vs clj-1.13) or `nondeterministic` (runs disagree)."
       ""]
      (mapcat (fn [sec]
                (concat [(str "## " (:section (first sec)) " — predicted " (or (some-> (:predict (first sec)) name) "—")) ""]
                        (table-header hosts)
                        (for [{:keys [id form-text predict] :as ent} sec
                              :let [r (by-id id)]]
                          (str "| `" id "`" (when (not= predict (:predict (first sec))) (str " (pred. " (or (some-> predict name) "none") ")"))
                               " | `" (md-escape (trunc form-text 90)) "` | " (class-label r) " | "
                               (str/join " | " (host-cells r hosts)) " |"))
                        [""]))
              sections)))))

(defn contract-md [hosts entries by-id]
  (let [rows (partition-by (juxt :file :row) entries)]
    (str/join
     "\n"
     (concat
      ["<!-- GENERATED by clj-hosts.classify (bb classify); do not edit by hand. -->"
       "# Clojure host matrix: the Ansatz contract rows"
       ""
       "Each contract row (`ansatz.clj-model.contract` = cm, `ansatz.clj-contract` = cd) ran at up to 12"
       "edge-value argument tuples. Counts are instances per class; the example is the first"
       "instance that is not common."
       ""
       (str "| row | n | common | host-dep. | unspecified | splits | first divergent instance | " (str/join " | " hosts) " |")
       (str "|---|---|---|---|---|---|---|" (str/join "" (repeat (count hosts) "---|")))]
      (for [row rows
            :let [rs (map (comp by-id :id) row)
                  freq (frequencies (map :class rs))
                  ex (first (remove #(= :common (:class %)) rs))
                  ex-ent (when ex (first (filter #(= (:id ex) (:id %)) row)))]]
        (str "| `" (str (if (str/starts-with? (:file (first row)) "80") "cm " "cd ") (:row (first row))) "` | " (count rs)
             " | " (get freq :common 0) " | " (get freq :host-dependent 0)
             " | " (+ (get freq :version-dependent 0) (get freq :nondeterministic 0))
             " | " (str/join ", " (map name (sort (set (mapcat :split rs)))))
             " | " (if ex (str "`" (md-escape (trunc (:form-text ex-ent) 80)) "`") "")
             " | " (if ex (str/join " | " (host-cells ex hosts)) (str/join " | " (repeat (count hosts) "")))
             " |"))))))

(defn summary-md [hosts runs versions entries by-id complete]
  (let [all (map (comp by-id :id) entries)
        hand (filter #(not (str/starts-with? (:file %) "8")) entries)
        contract (filter #(str/starts-with? (:file %) "8") entries)
        counts (fn [ents] (frequencies (map (comp :class by-id :id) ents)))
        fmt-counts (fn [c] (str/join ", " (map (fn [k] (str (name k) " " (get c k 0)))
                                                [:common :host-dependent :version-dependent :nondeterministic :runner-error])))
        sections (partition-by :section hand)
        verdicts (frequencies (map (fn [e] (verdict (:predict e) (:class (by-id (:id e))))) hand))
        notable (fn [v] (for [e hand :let [r (by-id (:id e))] :when (= v (verdict (:predict e) (:class r)))] [e r]))]
    (str/join
     "\n"
     (concat
      ["<!-- GENERATED by clj-hosts.classify (bb classify); do not edit by hand. -->"
       "# Clojure host differential: summary"
       ""
       "## Hosts"
       ""
       "| host | implementation | versions | runs complete |"
       "|---|---|---|---|"]
      (for [h hosts]
        (str "| " h " | " ({"clj-1.12" "JVM compiler + JVM library" "clj-1.13" "JVM compiler + JVM library"
                            "bb" "SCI evaluator + JVM library (native image)" "cljs" "cljs compiler + cljs library, on node"
                            "nbb" "SCI evaluator + cljs library, on node"} h)
             " | `" (pr-str (versions h)) "` | " (str/join " " (map #(if (complete [h %]) "yes" "NO") (range 1 (inc runs)))) " |"))
      [""
       "## Counts"
       ""
       (str "- all probes (" (count all) "): " (fmt-counts (counts entries)))
       (str "- hand probes (" (count hand) "): " (fmt-counts (counts hand)))
       (str "- contract instances (" (count contract) "): " (fmt-counts (counts contract)))
       (str "- non-common probes by split: "
            (str/join ", " (map (fn [[k v]] (str (name k) " " v))
                                (sort-by key (frequencies (mapcat :split (remove #(= :common (:class %)) all)))))))
       (str "- non-common probes by difference: "
            (str/join ", " (map (fn [[k v]] (str (name k) " " v))
                                (sort-by key (frequencies (mapcat :differences (remove #(= :common (:class %)) all)))))))
       ""
       "## Against the report's predicted tables (hand probes)"
       ""
       "S predicted shared: `confirmed` if common, else `contradicted`. H predicted host-dependent:"
       "`confirmed` if not common, `contradicted` if common. U predicted unspecified: `consistent` if"
       "not common, `not-observed` if all hosts agreed (U allows agreement)."
       ""
       (str "Verdicts: " (str/join ", " (map (fn [[k v]] (str (name k) " " v)) (sort-by key verdicts))))
       ""
       "| section | predicted | probes | common | host-dep. | version-dep. | nondet. | verdicts |"
       "|---|---|---|---|---|---|---|---|"]
      (for [sec sections
            :let [c (counts sec)
                  vs (frequencies (map (fn [e] (verdict (:predict e) (:class (by-id (:id e))))) sec))]]
        (str "| " (:section (first sec)) " | " (some-> (:predict (first sec)) name) " | " (count sec)
             " | " (get c :common 0) " | " (get c :host-dependent 0) " | " (get c :version-dependent 0)
             " | " (get c :nondeterministic 0) " | " (str/join ", " (map (fn [[k v]] (str (name k) " " v)) (sort-by key vs))) " |"))
      [""
       "### Contradicted predictions"
       ""
       (str "| probe | predicted | observed | form | " (str/join " | " hosts) " |")
       (str "|---|---|---|---|" (str/join "" (repeat (count hosts) "---|")))]
      (for [[e r] (notable :contradicted)]
        (str "| `" (:id e) "` | " (some-> (:predict e) name) " | " (class-label r) " | `" (md-escape (trunc (:form-text e) 70)) "` | "
             (str/join " | " (host-cells r hosts)) " |"))
      [""
       "### Unspecified observed (version-dependent or nondeterministic), all corpora"
       ""
       (str "| probe | observed | form | " (str/join " | " hosts) " |")
       (str "|---|---|---|" (str/join "" (repeat (count hosts) "---|")))]
      (for [e entries :let [r (by-id (:id e))] :when (unspecified (:class r))]
        (str "| `" (:id e) "` | " (class-label r) " | `" (md-escape (trunc (:form-text e) 70)) "` | "
             (str/join " | " (host-cells r hosts)) " |"))
      [""]))))

(defn -main [& args]
  (let [hosts (or (some-> (first args) (str/split #",")) host-order)
        runs 2
        files (driver/corpus-files)
        entries (corpus-entries files)
        {:keys [results versions complete]} (load-raw hosts runs)
        classified (mapv #(classify-probe (:id %) hosts runs results) entries)
        by-id (into {} (map (juxt :id identity)) classified)
        meta-by-id (into {} (map (juxt :id identity)) entries)]
    (spit "results/results.edn"
          (binding [*print-namespace-maps* false]
            (with-out-str
              (println ";; GENERATED by clj-hosts.classify — one map per probe, in corpus order.")
              (prn {:hosts hosts :versions versions :runs runs})
              (doseq [c classified]
                (let [m (meta-by-id (:id c))]
                  (prn (merge (select-keys m [:file :section :predict :row :form-text])
                              (update c :groups (fn [gs] (mapv #(update % :detail (fn [d] (into {} (map (fn [[h x]] [h (dissoc x :type)])) d))) gs))))))))))
    (spit "results/matrix.md" (matrix-md hosts (remove #(str/starts-with? (:file %) "8") entries) by-id versions))
    (spit "results/contract-matrix.md" (contract-md hosts (filter #(str/starts-with? (:file %) "8") entries) by-id))
    (spit "results/summary.md" (summary-md hosts runs versions entries by-id complete))
    (println (frequencies (map :class classified)))))
