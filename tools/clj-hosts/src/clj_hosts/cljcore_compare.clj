(ns clj-hosts.cljcore-compare
  "The claim-level comparison of the CljCore model profiles with their hosts
   (modules/clj-core/doc/clj-core-design.md §7.2), run with bb: `bb cljcore-compare [CORPUS…]`.

   Profiles and hosts: model-jvm112 ↔ clj-1.12, model-jvm113 ↔ clj-1.13, model-bb ↔ bb,
   model-js ↔ cljs, model-nbb ↔ nbb. Host claims come from results/raw/HOST.run1.out when that file has the probe,
   else from the committed results/results.edn. Per probe, against the host's claim h:
     agree      the model's claim equals h: under the default oracle, or under an oracle the
                runner's bounded search found (clj-hosts.cljcore-runner/search)
     outside    the form is not a CljCore program (the fragment boundary, D24)
     no-claim   the model claims nothing, or it rejects the form statically and the host is an
                SCI host (static rejection is a claim only for compiling hosts, D11)
     unresolved the run consulted the oracle and the search was cut off before finding h:
                neither agreement nor a bug (reported)
     host-bug   (H, probe) on the known-host-deviation list (empty so far)
     model-bug  anything else: fails the run

   Every outside and no-claim verdict has a cause (D23, clj-hosts.verdict/cause): the report
   counts them per cause and profile (the cause ledger) and per corpus file.

   Writes results/cljcore.md and exits 1 when there is a model-bug or an outside or no-claim
   verdict without a known cause."
  (:require [babashka.fs :as fs]
            [clj-hosts.classify :as classify]
            [clj-hosts.driver :as driver]
            [clj-hosts.verdict :as verdict]
            [clojure.edn :as edn]
            [clojure.string :as str]))

(def profiles verdict/profiles)

(defn- committed-claims
  "{id {host claim}} from results/results.edn."
  []
  (let [f "results/results.edn"]
    (if-not (fs/exists? f)
      {}
      (->> (str/split-lines (slurp f))
           (remove #(or (str/blank? %) (str/starts-with? % ";")))
           (map #(edn/read-string {:default tagged-literal} %))
           (filter :id)
           (map (fn [{:keys [id groups]}]
                  [id (into {} (for [{:keys [hosts claim detail]} groups h hosts] [h (verdict/host-claim claim (get detail h))]))]))
           (into {})))))

(defn- raw-claims
  "{id {host claim}} from results/raw/HOST.run1.out for the given hosts."
  [hosts]
  (reduce (fn [acc h]
            (reduce (fn [acc m] (if (and (:id m) (:claim m)) (assoc-in acc [(:id m) h] (verdict/host-claim (:claim m) (:detail m))) acc))
                    acc (driver/parse-raw (driver/raw-file h 1))))
          {} hosts))

(def verdict verdict/verdict)

(defn- show [claim]
  (cond
    (nil? claim) "—"
    (:no-claim claim) "no claim"
    (:outside claim) "outside"
    :else (let [s (binding [*print-namespace-maps* false] (pr-str claim))]
            (str "`" (if (> (count s) 90) (str (subs s 0 90) "…") s) "`"))))

(defn compare-all [files]
  (let [entries (classify/corpus-entries files)
        hosts (map :host profiles)
        claims (merge-with merge (committed-claims) (raw-claims hosts))
        model (raw-claims (map :profile profiles))
        model-detail (reduce (fn [acc p]
                               (reduce (fn [acc m] (if (:id m) (assoc-in acc [(:id m) p] (:detail m)) acc))
                                       acc (driver/parse-raw (driver/raw-file p 1))))
                             {} (map :profile profiles))]
    (for [{:keys [id section form-text row file]} entries]
      {:id id :section section :form form-text :row row :file file
       :rows (vec (for [{:keys [profile host] :as p} profiles]
                    (let [m (get-in model [id profile])
                          h (get-in claims [id host])
                          d (get-in model-detail [id profile])
                          v (verdict p id m h (:oracle d))
                          k (verdict/cause v m d h)]
                      {:profile profile :host host :model m :host-claim h
                       :reason (:reason d)
                       :oracle (:oracle d)
                       :verdict v
                       :cause k
                       :cause-info (when k (or (get verdict/causes k)
                                               (when (and (= k (:cause d)) (:class d)) (select-keys d [:class :ref :text]))))})))})))

(defn unattributed
  "[id profile] of the outside and no-claim verdicts without a known cause."
  [results]
  (for [r results row (:rows r)
        :when (and (#{:outside :no-claim} (:verdict row)) (nil? (:cause-info row)))]
    [(:id r) (:profile row) (:cause row)]))

(defn- summary-rows [results]
  (for [[section rs] (group-by :section results)
        {:keys [profile]} profiles]
    (let [vs (map (fn [r] (:verdict (first (filter #(= profile (:profile %)) (:rows r))))) rs)
          f (frequencies vs)
          n (count vs)]
      {:section section :profile profile :n n :agree (get f :agree 0) :no-claim (get f :no-claim 0) :outside (get f :outside 0)
       :model-bug (get f :model-bug 0) :host-bug (get f :host-bug 0) :unresolved (get f :unresolved 0)
       :searched (count (filter (fn [r] (get-in (first (filter #(= profile (:profile %)) (:rows r))) [:oracle :found])) rs))
       :missing (+ (get f :missing 0) (get f :no-host 0))})))

(defn- count-rows
  "Verdict counts of `results` grouped by (group-fn result), per profile."
  [results group-fn]
  (for [[g rs] (sort-by key (group-by group-fn results))
        {:keys [profile]} profiles]
    (let [f (frequencies (map (fn [r] (:verdict (first (filter #(= profile (:profile %)) (:rows r))))) rs))]
      {:group g :profile profile :n (count rs) :agree (get f :agree 0) :no-claim (get f :no-claim 0)
       :outside (get f :outside 0) :unresolved (get f :unresolved 0) :model-bug (get f :model-bug 0)})))

(defn- pct [a b] (if (pos? b) (Math/round (* 100.0 (/ a b))) 0))

(defn- file-section [results]
  (str "\n## Per corpus file\n\n"
       "Coverage = agree / probes; in fragment = agree / (probes − outside).\n\n"
       "| file | profile | probes | agree | no-claim | outside | unresolved | model-bug | coverage | in fragment |\n|---|---|---|---|---|---|---|---|---|---|\n"
       (apply str (for [{:keys [group profile n agree no-claim outside unresolved model-bug]} (count-rows results :file)]
                    (format "| %s | %s | %d | %d | %d | %d | %d | %d | %d%% | %d%% |\n" group profile n agree no-claim outside unresolved model-bug
                            (pct agree n) (pct agree (- n outside)))))))

(defn ledger
  "The cause ledger: [{:cause :class :ref :text :counts {profile n}}], most frequent first."
  [results]
  (let [rows (for [r results row (:rows r) :when (#{:outside :no-claim} (:verdict row))] row)
        by (group-by :cause rows)]
    (->> (for [[k rs] by
               :let [info (some :cause-info rs)]]
           {:cause k :class (:class info) :ref (:ref info) :text (:text info)
            :counts (frequencies (map :profile rs))})
         (sort-by (fn [{:keys [class counts cause]}] [(if (= class :outside) 0 1) (- (reduce + (vals counts))) (str cause)])))))

(defn- ledger-section [results]
  (str "\n## No-claim causes\n\n"
       "Every outside and no-claim verdict with its cause (D23): the rule that declined and the "
       "decision or section that states it (modules/clj-core/doc/clj-core-design.md §11). "
       "`outside` = not a CljCore program (the fragment boundary, D24).\n\n"
       "| cause | class | ref | " (str/join " | " (map :profile profiles)) " | what |\n|---|---|---|"
       (apply str (repeat (count profiles) "---|")) "---|\n"
       (apply str (for [{:keys [cause class ref text counts]} (ledger results)]
                    (format "| `%s` | %s | %s | %s | %s |\n" cause (if class (name class) "—") (or ref "—")
                            (str/join " | " (map #(get counts (:profile %) 0) profiles))
                            (str/replace (or text "unattributed") "|" "\\|"))))))

(defn- contract-section
  "A generated contract section, one line per contract row and profile: its instances' verdicts,
   and the first no-claim reason; the instances that are not `agree` or `no-claim` in full."
  [section rs]
  (str "\n## " section "\n\n"
       "One line per contract row and profile (instances `:row/iN`): verdict counts and the first "
       "no-claim reason.\n\n"
       "| row | profile | instances | agree | no-claim | unresolved | model-bug | a no-claim reason |\n|---|---|---|---|---|---|---|---|\n"
       (apply str
              (for [rows (partition-by :row rs)
                    :let [row (:row (first rows))]
                    {:keys [profile]} profiles]
                (let [cells (map (fn [r] (first (filter #(= profile (:profile %)) (:rows r)))) rows)
                      f (frequencies (map :verdict cells))
                      reason (some (fn [c] (when (#{:no-claim :outside} (:verdict c)) (str "`" (:cause c) "` " (or (:reason c) "")))) cells)]
                  (format "| `%s` | %s | %d | %d | %d | %d | %d | %s |\n" row profile (count cells)
                          (get f :agree 0) (get f :no-claim 0) (get f :unresolved 0) (get f :model-bug 0)
                          (if reason (str/replace reason "|" "\\|") "")))))
       (let [odd (for [r rs c (:rows r) :when (#{:unresolved :model-bug :host-bug :missing :no-host} (:verdict c))] [r c])]
         (when (seq odd)
           (str "\n| probe | profile | host claim | model claim | verdict |\n|---|---|---|---|---|\n"
                (apply str (for [[r {:keys [profile host-claim model verdict]}] odd]
                             (format "| `%s` | %s | %s | %s | %s |\n" (:id r) profile (show host-claim) (show model) (name verdict)))))))))

(defn render [results]
  (let [sections (distinct (map :section results))
        summ (summary-rows results)]
    (str "<!-- GENERATED by clj-hosts.cljcore-compare (bb cljcore-compare); do not edit by hand. -->\n"
         "# CljCore model profiles against their hosts\n\n"
         "Claim-level comparison (modules/clj-core/doc/clj-core-design.md §7.2): `agree` = the model's claim equals the\n"
         "host's; `no-claim` = the model claims nothing (or rejects statically where the host is an SCI\n"
         "host, D11); `unresolved` = the oracle search was cut off at its bound; `model-bug` = a\n"
         "disagreement. Coverage = agree / probes; `by search` = agreements under an oracle the bounded\n"
         "search found (the rest agree under the default oracle). Profiles: model-jvm112 ↔ clj-1.12,\n"
         "model-jvm113 ↔ clj-1.13, model-bb ↔ bb, model-js ↔ cljs, model-nbb ↔ nbb.\n\n"
         "## Summary\n\n"
         "| section | profile | probes | agree | by search | no-claim | outside | unresolved | model-bug | coverage |\n|---|---|---|---|---|---|---|---|---|---|\n"
         (apply str (for [{:keys [section profile n agree searched no-claim outside unresolved model-bug missing]} summ]
                      (format "| %s | %s | %d | %d | %d | %d | %d | %d | %d%s | %d%% |\n" section profile n agree searched no-claim outside unresolved model-bug
                              (if (pos? missing) (str " (" missing " missing)") "")
                              (pct agree n))))
         (file-section results)
         (ledger-section results)
         (apply str
                (for [section sections
                      :let [rs (filter #(= section (:section %)) results)]]
                  (if (every? :row rs)
                    (contract-section section rs)
                    (str "\n## " section "\n\n"
                         "| probe | profile | host claim | model claim | verdict |\n|---|---|---|---|---|\n"
                         (apply str
                                (for [r rs
                                      {:keys [profile host-claim model verdict reason oracle cause]} (:rows r)]
                                  (format "| `%s` | %s | %s | %s | %s |\n" (:id r) profile (show host-claim)
                                          (cond
                                            (and (:outside model) reason) (str "outside (`" cause "`): " (str/replace reason "|" "\\|"))
                                            (and (:no-claim model) reason) (str "no claim (`" cause "`): " (str/replace reason "|" "\\|"))
                                            :else (show model))
                                          (str (name verdict)
                                               (when (:found oracle) (str " (oracle search, " (:runs oracle) " runs)")))))))))))))

(defn -main [& files]
  (let [files (or (seq files) driver/model-corpus)
        results (compare-all files)
        bugs (for [r results row (:rows r) :when (= :model-bug (:verdict row))] [(:id r) (:profile row)])
        unattr (unattributed results)]
    (spit "results/cljcore.md" (render results))
    (doseq [{:keys [group profile n agree no-claim outside unresolved model-bug]} (count-rows results (constantly "all"))]
      (println (format "%-13s %4d probes  agree %4d (%d%%)  no-claim %3d  outside %3d  unresolved %d  model-bug %d"
                       profile n agree (pct agree n) no-claim outside unresolved model-bug)))
    (println "causes:")
    (doseq [{:keys [cause class counts]} (ledger results)]
      (println (format "  %-32s %-8s %s" cause (if class (name class) "?") (str/join " " (map #(get counts (:profile %) 0) profiles)))))
    (println "wrote results/cljcore.md")
    (when (seq unattr)
      (println "UNATTRIBUTED NO-CLAIMS:" (count unattr) (vec (take 20 unattr))))
    (when (seq bugs)
      (println "MODEL BUGS:" (vec bugs)))
    (when (or (seq bugs) (seq unattr))
      (System/exit 1))))
