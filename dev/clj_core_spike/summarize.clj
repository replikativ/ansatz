;; S1a spike: min-over-runs table from the harness outputs.
;;   clojure -M dev/clj_core_spike/summarize.clj ~/.cache/ansatz-cljcore-spike/runs
(require '[clojure.edn :as edn] '[clojure.java.io :as io] '[clojure.string :as str])

(defn- runs [dir]
  (for [f (.listFiles (io/file dir))
        :when (str/ends-with? (.getName f) ".out")
        :let [line (last (filter #(str/starts-with? % "{:variant") (str/split-lines (slurp f))))]
        :when line]
    (edn/read-string line)))

(defn- generic [form] (str/replace form #"Sp[MP]\." "T."))

(let [dir (first *command-line-args*)
      rs (group-by :variant (runs dir))
      mins (fn [v k] (apply min (map k (rs v))))
      per-form (fn [v] (apply merge-with (fn [a b] (merge-with min a b))
                              (for [r (rs v)] (into {} (for [row (:rows r)] [(generic (:form row)) (select-keys row [:ms :kernel-ms])])))))
      pm (per-form "m") pp (per-form "p")
      forms (distinct (concat (map (comp generic :form) (:rows (first (rs "m"))))
                              (map (comp generic :form) (:rows (first (rs "p"))))))]
  (println "runs:" (into {} (for [[k v] rs] [k (count v)])))
  (println "| form | M ms | M kernel ms | P ms | P kernel ms |")
  (println "|---|---:|---:|---:|---:|")
  (doseq [f forms]
    (println (format "| %s | %s | %s | %s | %s |" (subs f 0 (min 60 (count f)))
                     (get-in pm [f :ms] "–") (get-in pm [f :kernel-ms] "–")
                     (get-in pp [f :ms] "–") (get-in pp [f :kernel-ms] "–"))))
  (doseq [v ["m" "p"]]
    (println v "init-ms" (mins v :init-ms) "l0-ms" (mins v :l0-ms) "total-ms" (mins v :total-ms)
             "total-kernel-ms" (mins v :total-kernel-ms)
             "failed" (distinct (mapcat :failed (rs v))))))
