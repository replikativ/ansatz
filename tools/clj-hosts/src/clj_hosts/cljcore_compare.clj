(ns clj-hosts.cljcore-compare
  "The claim-level comparison of the CljCore model profiles with their hosts
   (modules/clj-core/doc/clj-core-design.md §7.2), run with bb: `bb cljcore-compare [CORPUS…]`.

   Profiles and hosts: model-jvm112 ↔ clj-1.12, model-bb ↔ bb, model-js ↔ cljs,
   model-nbb ↔ nbb. Host claims come from results/raw/HOST.run1.out when that file has the probe,
   else from the committed results/results.edn. Per probe, against the host's claim h:
     agree      the model's claim equals h: under the default oracle, or under an oracle the
                runner's bounded search found (clj-hosts.cljcore-runner/search)
     no-claim   the model claims nothing, or it rejects the form statically and the host is an
                SCI host (static rejection is a claim only for compiling hosts, D11)
     unresolved the run consulted the oracle and the search was cut off before finding h:
                neither agreement nor a bug (reported)
     host-bug   (H, probe) on the known-host-deviation list (empty so far)
     model-bug  anything else: fails the run

   Writes results/cljcore.md and exits 1 when there is a model-bug."
  (:require [babashka.fs :as fs]
            [clj-hosts.classify :as classify]
            [clj-hosts.driver :as driver]
            [clojure.edn :as edn]
            [clojure.string :as str]))

(def profiles
  [{:profile "model-jvm112" :host "clj-1.12" :static-reject true}
   {:profile "model-bb" :host "bb" :static-reject false}
   {:profile "model-js" :host "cljs" :static-reject true}
   {:profile "model-nbb" :host "nbb" :static-reject false}])

(def host-bugs
  "{[host probe-id] evidence}: known host deviations where a sibling host agrees with the model."
  {})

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
                  [id (into {} (for [{:keys [hosts claim]} groups h hosts] [h claim]))]))
           (into {})))))

(defn- raw-claims
  "{id {host claim}} from results/raw/HOST.run1.out for the given hosts."
  [hosts]
  (reduce (fn [acc h]
            (reduce (fn [acc m] (if (and (:id m) (:claim m)) (assoc-in acc [(:id m) h] (:claim m)) acc))
                    acc (driver/parse-raw (driver/raw-file h 1))))
          {} hosts))

(defn verdict [{:keys [static-reject host]} id model host-claim oracle]
  (cond
    (nil? model) :missing
    (:no-claim model) :no-claim
    (nil? host-claim) :no-host
    (= model host-claim) :agree
    (and (:rejected model) (not static-reject)) :no-claim
    (contains? host-bugs [host id]) :host-bug
    (and (:consulted oracle) (not (:complete oracle))) :unresolved
    :else :model-bug))

(defn- show [claim]
  (cond
    (nil? claim) "—"
    (:no-claim claim) "no claim"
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
    (for [{:keys [id section form-text]} entries]
      {:id id :section section :form form-text
       :rows (vec (for [{:keys [profile host] :as p} profiles]
                    (let [m (get-in model [id profile])
                          h (get-in claims [id host])]
                      {:profile profile :host host :model m :host-claim h
                       :reason (get-in model-detail [id profile :reason])
                       :oracle (get-in model-detail [id profile :oracle])
                       :verdict (verdict p id m h (get-in model-detail [id profile :oracle]))})))})))

(defn- summary-rows [results]
  (for [[section rs] (group-by :section results)
        {:keys [profile]} profiles]
    (let [vs (map (fn [r] (:verdict (first (filter #(= profile (:profile %)) (:rows r))))) rs)
          f (frequencies vs)
          n (count vs)]
      {:section section :profile profile :n n :agree (get f :agree 0) :no-claim (get f :no-claim 0)
       :model-bug (get f :model-bug 0) :host-bug (get f :host-bug 0) :unresolved (get f :unresolved 0)
       :searched (count (filter (fn [r] (get-in (first (filter #(= profile (:profile %)) (:rows r))) [:oracle :found])) rs))
       :missing (+ (get f :missing 0) (get f :no-host 0))})))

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
         "model-bb ↔ bb, model-js ↔ cljs, model-nbb ↔ nbb.\n\n"
         "## Summary\n\n"
         "| section | profile | probes | agree | by search | no-claim | unresolved | model-bug | coverage |\n|---|---|---|---|---|---|---|---|---|\n"
         (apply str (for [{:keys [section profile n agree searched no-claim unresolved model-bug missing]} summ]
                      (format "| %s | %s | %d | %d | %d | %d | %d | %d%s | %d%% |\n" section profile n agree searched no-claim unresolved model-bug
                              (if (pos? missing) (str " (" missing " missing)") "")
                              (if (pos? n) (Math/round (* 100.0 (/ agree n))) 0))))
         (apply str
                (for [section sections]
                  (str "\n## " section "\n\n"
                       "| probe | profile | host claim | model claim | verdict |\n|---|---|---|---|---|\n"
                       (apply str
                              (for [r (filter #(= section (:section %)) results)
                                    {:keys [profile host-claim model verdict reason oracle]} (:rows r)]
                                (format "| `%s` | %s | %s | %s | %s |\n" (:id r) profile (show host-claim)
                                        (if (and (:no-claim model) reason) (str "no claim: " (str/replace reason "|" "\\|")) (show model))
                                        (str (name verdict)
                                             (when (:found oracle) (str " (oracle search, " (:runs oracle) " runs)"))))))))))))

(defn -main [& files]
  (let [files (or (seq files) driver/model-corpus)
        results (compare-all files)
        bugs (for [r results row (:rows r) :when (= :model-bug (:verdict row))] [(:id r) (:profile row)])]
    (spit "results/cljcore.md" (render results))
    (doseq [{:keys [section profile n agree no-claim unresolved model-bug]} (summary-rows results)]
      (println (format "%-55s %-13s %3d probes  agree %3d  no-claim %3d  unresolved %d  model-bug %d" section profile n agree no-claim unresolved model-bug)))
    (println "wrote results/cljcore.md")
    (when (seq bugs)
      (println "MODEL BUGS:" (vec bugs))
      (System/exit 1))))
