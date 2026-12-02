(ns clj-hosts.conformance
  "The numbers of CljCore's user-facing conformance report (modules/clj-core/doc/conformance.md),
   computed from results/results.edn (bb classify). The report's prose is written by hand; this
   fills its generated blocks, each between
     <!-- conformance:BEGIN name --> and <!-- conformance:END name -->.

     bb conformance           rewrite the blocks
     bb conformance --check   exit 1 when a block is out of date (for CI)"
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]))

(def doc-path "../../modules/clj-core/doc/conformance.md")

(def host-names
  (array-map "clj-1.12" "Clojure 1.12"
             "clj-1.13" "Clojure 1.13 (alpha)"
             "bb" "babashka"
             "cljs" "ClojureScript"
             "nbb" "nbb"))

(def topics
  "Corpus file → the topic a reader recognises, in report order."
  [["10-evaluation.cljc" "Evaluation: special forms, functions, vars, binding"]
   ["15-evaluator.cljc" "Evaluation: arities, recur, closures"]
   ["20-data-equality.cljc" "Data and equality"]
   ["21-entries-seqs.cljc" "Map entries and kinds of sequences"]
   ["30-numbers.cljc" "Numbers"]
   ["60-strings-names.cljc" "Strings, characters, keywords and symbols"]
   ["40-seqs-laziness.cljc" "Sequences and laziness"]
   ["22-laziness.cljc" "Laziness in depth: chunking, realization, errors"]
   ["50-dispatch-state-errors.cljc" "Dispatch, state (atoms, volatiles) and errors"]
   ["23-library.cljc" "Transients and multimethods"]
   ["80-contract-model.cljc" "clojure.core functions on many argument shapes"]
   ["81-contract-dsl.cljc" "clojure.core functions on typed arguments"]
   ["16-review.cljc" "Cases found in review"]
   ["17-review-resource.cljc" "Resource limits"]
   ["90-followups.cljc" "Follow-up cases"]])

(def split-labels
  (array-map :library "the JVM library vs the JavaScript library (Clojure and babashka on one side, ClojureScript and nbb on the other)"
             :evaluator-jvm "babashka's interpreter vs the Clojure compiler (same library)"
             :evaluator-js "nbb's interpreter vs the ClojureScript compiler (same library)"
             :jvm-version-only "Clojure 1.12 vs Clojure 1.13 only"))

(def difference-labels
  (array-map :value-vs-throws "returns a value on some, throws on others"
             :number-repr "the same number, represented differently (for example `1` vs `1.0`)"
             :rejected-on-some "refused (at compile time) by some"
             :seq-kind "the same items in a different kind of collection (for example a list vs a seq)"
             :char-vs-string "a character on some, a one-letter string on others"
             :throw-kind "throws everywhere, but different kinds of error"
             :timeout-on-some "runs out of time on some"
             :output "prints different output"))

(defn read-results
  "The probe maps of results.edn (its first form is the header)."
  [path]
  (with-open [r (java.io.PushbackReader. (io/reader path))]
    (let [header (edn/read {:default tagged-literal} r)]
      {:header header
       :probes (vec (take-while some? (repeatedly #(edn/read {:eof nil :default tagged-literal} r))))})))

(defn- group-of
  "host → index of the group of hosts that gave the same answer."
  [probe]
  (into {} (for [[i g] (map-indexed vector (:groups probe)) h (:hosts g)] [h i])))

(defn- pct [n d] (if (zero? d) "–" (format "%.0f %%" (* 100.0 (/ n d)))))

(defn headline [probes]
  (let [n (count probes)
        by (frequencies (map :class probes))
        hand (count (remove :row probes))]
    (str "- **" n " programs** ran on all five implementations, twice each ("
         hand " written by hand, " (- n hand) " generated from tables of `clojure.core` functions).\n"
         "- **" (get by :common 0) " (" (pct (get by :common 0) n) ")** give the same answer on all five.\n"
         "- **" (get by :host-dependent 0) "** differ between implementations, and **"
         (get by :version-dependent 0) "** between Clojure 1.12 and 1.13.\n"
         (when (pos? (get by :nondeterministic 0))
           (str "- **" (get by :nondeterministic 0) "** gave different answers on two runs of the same implementation.\n")))))

(defn pairwise [probes]
  (let [hosts (keys host-names)
        gs (map group-of probes)
        agree (fn [a b]
                (let [both (filter #(and (contains? % a) (contains? % b)) gs)]
                  (pct (count (filter #(= (% a) (% b)) both)) (count both))))]
    (str "| | " (str/join " | " (vals host-names)) " |\n"
         "|---|" (str/join "" (repeat (count hosts) "---|")) "\n"
         (str/join "\n" (for [a hosts]
                          (str "| **" (host-names a) "** | "
                               (str/join " | " (for [b hosts] (if (= a b) "" (agree a b)))) " |")))
         "\n")))

(defn splits [probes]
  (let [freq (frequencies (mapcat :split (remove #(= :common (:class %)) probes)))]
    (str "| Where the implementations split | Programs |\n|---|---|\n"
         (str/join "\n" (for [[k label] split-labels :when (pos? (get freq k 0))]
                          (str "| " label " | " (get freq k) " |")))
         "\n")))

(defn differences [probes]
  (let [freq (frequencies (mapcat :differences (remove #(= :common (:class %)) probes)))]
    (str "| How the answers differ | Programs |\n|---|---|\n"
         (str/join "\n" (for [[k label] difference-labels :when (pos? (get freq k 0))]
                          (str "| " label " | " (get freq k) " |")))
         "\n")))

(defn by-topic [probes]
  (let [by-file (group-by :file probes)]
    (str "| Topic | Programs | Same everywhere | Differ by implementation | Differ by version |\n"
         "|---|---|---|---|---|\n"
         (str/join "\n" (for [[f label] topics :let [ps (get by-file f)] :when (seq ps)
                              :let [c (frequencies (map :class ps)) n (count ps)]]
                          (str "| " label " | " n " | " (pct (get c :common 0) n) " | "
                               (get c :host-dependent 0) " | " (get c :version-dependent 0) " |")))
         "\n")))

(defn versions [header]
  (str/join "\n" (for [[h label] host-names]
                   (str "- **" label "**: "
                        (str/join ", " (for [[k v] (get-in header [:versions h]) :when v]
                                         (str (name k) " " v)))))))

(defn blocks [{:keys [header probes]}]
  {"headline" (headline probes)
   "versions" (str (versions header) "\n")
   "pairwise" (pairwise probes)
   "splits" (splits probes)
   "differences" (differences probes)
   "topics" (by-topic probes)})

(defn fill
  "`text` with every generated block replaced by its current content."
  [text bs]
  (reduce (fn [t [k v]]
            (let [re (re-pattern (str "(?s)(<!-- conformance:BEGIN " k " -->\n).*?(<!-- conformance:END " k " -->)"))]
              (when-not (re-find re t)
                (throw (ex-info (str "conformance.md has no block " k) {:block k})))
              (str/replace t re (fn [[_ b e]] (str b v e)))))
          text bs))

(defn -main [& args]
  (let [check? (some #{"--check"} args)
        old (slurp doc-path)
        new (fill old (blocks (read-results "results/results.edn")))]
    (cond
      (= old new) (println "conformance.md is up to date")
      check? (do (println "conformance.md is out of date: run `bb conformance` in tools/clj-hosts") (System/exit 1))
      :else (do (spit doc-path new) (println "wrote" doc-path)))))
