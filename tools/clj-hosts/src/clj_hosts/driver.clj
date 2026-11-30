(ns clj-hosts.driver
  "Run the corpus on every host and collect raw results (run with bb, see bb.edn and README).

     bb hosts [--hosts clj-1.12,clj-1.13,bb,cljs,nbb] [--runs 2] [--corpus FILE…]

   Each host runs every corpus file in ONE process (start-up cost once) and prints one result
   line per probe; the driver stores them under results/raw/HOST.runN.edn. Every JVM
   (clj-1.12, clj-1.13 and the cljs compile) runs inside ONE slot claim of the shared
   jvm-slot.sh script, one after the other (CLJ_HOSTS_JVM_WRAP overrides the wrapper; set it
   to the empty string to run JVMs directly). Each host runs --runs times (default 2) as
   separate processes so run-to-run nondeterminism shows up. Then `bb classify`."
  (:require [babashka.fs :as fs]
            [babashka.process :as p]
            [clojure.edn :as edn]
            [clojure.string :as str]))

(def all-hosts ["clj-1.12" "clj-1.13" "bb" "cljs" "nbb"])
(def jvm-hosts #{"clj-1.12" "clj-1.13"})

(def nbb-bin
  (str (fs/path (fs/home) ".cache" "ansatz-clj-hosts" "nbb" "node_modules" ".bin" "nbb")))

(defn jvm-wrap []
  (let [env (System/getenv "CLJ_HOSTS_JVM_WRAP")
        default (str (fs/path (fs/home) "Development" "ansatz" ".internal" "scripts" "jvm-slot.sh"))]
    (cond (some? env) (remove str/blank? (str/split env #"\s+"))
          (fs/exists? default) [default "run" "--"]
          :else [])))

(def raw-dir "results/raw")

(defn raw-file [host run] (str raw-dir "/" host ".run" run ".out"))

(defn- sh-quote [s] (str "'" (str/replace s "'" "'\\''") "'"))

(defn- cmd-line [args out err]
  (str (str/join " " (map sh-quote args)) " > " (sh-quote out) " 2> " (sh-quote err)))

(defn jvm-command [host corpus]
  (concat ["clojure" "-J-Xmx1g"]
          (if (= host "clj-1.13") ["-M:clj-1.13"] ["-M"])
          ["-m" "clj-hosts.eval-runner" host] corpus))

(defn cljs-build-command [corpus]
  (concat ["clojure" "-J-Xmx1g" "-M:cljs" "-m" "clj-hosts.cljs-gen" "results/cljs-build"] corpus))

(defn run-jvm-batch!
  "All JVM work in one slot: the eval runs of the JVM hosts, then the cljs compile."
  [hosts runs corpus]
  (let [lines (concat
               (for [run (range 1 (inc runs)) host hosts :when (jvm-hosts host)]
                 (cmd-line (jvm-command host corpus) (raw-file host run) (str (raw-file host run) ".err")))
               (when (some #{"cljs"} hosts)
                 [(cmd-line (cljs-build-command corpus) "results/cljs-build.log" "results/cljs-build.err")]))]
    (when (seq lines)
      (let [script (str "set -u\n" (str/join "\n" (map #(str % " || echo \"exit $?\" >&2") lines)) "\n")]
        (println "JVM batch (one slot):" (count lines) "commands")
        @(p/process (concat (jvm-wrap) ["bash" "-c" script]) {:inherit true})))))

(defn run-other! [host run corpus]
  (let [out (raw-file host run)
        cmd (case host
              "bb" (concat ["bb" "-cp" "src" "-m" "clj-hosts.eval-runner" "bb"] corpus)
              "nbb" (concat [nbb-bin "--classpath" "src" "-m" "clj-hosts.eval-runner" "nbb"] corpus)
              "cljs" ["node" "results/cljs-build/main.js"])]
    (println "run" host "#" run)
    (let [{:keys [exit]} @(p/process cmd {:out (fs/file out) :err (fs/file (str out ".err"))
                                           :extra-env {"CLJ_HOSTS_HOST" host}})]
      (when-not (zero? exit) (println "  exit" exit "(see" (str out ".err") ")")))))

(defn parse-raw
  "Result maps from a raw output file (lines after the CLJHOSTS marker)."
  [file]
  (if-not (fs/exists? file)
    []
    (->> (str/split-lines (slurp file))
         (keep (fn [line]
                 (when (str/starts-with? line "CLJHOSTS ")
                   (try (edn/read-string {:default tagged-literal} (subs line 9))
                        (catch Exception e {:parse-error (str e) :line (subs line 0 (min 200 (count line)))})))))
         vec)))

(defn corpus-files [] (mapv str (sort (fs/glob "corpus" "*.cljc"))))

(def model-profiles ["jvm112" "jvm113" "bb" "js" "nbb"])

(def model-corpus
  "The corpus files the model profiles run by default: the evaluation and evaluator probes (S2),
   since S3 the review probes (every step's gate), equality and identity, state, and the
   follow-ups (hash order); since S4 the two contract corpora (CljM's and a/defn's). Also read by
   the module test (modules/clj-core, clj-core-model-corpus-gate) from model-corpus.edn.
   17-review-resource is hosts only (a caught stack overflow: outside the claim)."
  (edn/read-string (slurp "model-corpus.edn")))

(defn run-model!
  "Run the CljCore model profiles (clj-hosts.cljcore-runner) in one JVM slot and split their
   lines into results/raw/model-PROFILE.run1.out. Default corpus: `model-corpus`."
  [& args]
  (let [[profiles files] (if (= "--profiles" (first args))
                           [(str/split (second args) #",") (drop 2 args)]
                           [model-profiles args])
        files (or (seq files) model-corpus)
        out "results/raw/model.run1.all"
        cmd (concat ["clojure" "-J-Xmx1g" "-J-Xss16m" "-M:cljcore" "-m" "clj-hosts.cljcore-runner"]
                    profiles ["--"] files)]
    (fs/create-dirs raw-dir)
    (println "model profiles" profiles "corpus" (vec files))
    @(p/process (concat (jvm-wrap) ["bash" "-c" (cmd-line cmd out (str out ".err"))]) {:inherit true})
    (let [lines (filter #(str/starts-with? % "CLJHOSTS ") (str/split-lines (slurp out)))]
      (doseq [pr profiles]
        (let [host (str "model-" pr)
              mine (filter #(str/includes? % (str ":host \"" host "\"")) lines)]
          (spit (raw-file host 1) (str (str/join "\n" mine) "\n"))
          (println (format "%-13s %4d results" host (count (remove #(str/includes? % ":done true") mine)))))))))

(defn -main [& args]
  (let [opts (loop [args args acc {}]
               (if-let [[a b & more] (seq args)]
                 (case a
                   "--hosts" (recur more (assoc acc :hosts (str/split b #",")))
                   "--runs" (recur more (assoc acc :runs (parse-long b)))
                   "--corpus" (recur (cons b more) (assoc acc :corpus-mode true))
                   (if (:corpus-mode acc)
                     (recur (rest args) (update acc :corpus (fnil conj []) a))
                     (throw (ex-info (str "unknown option " a) {}))))
                 acc))
        hosts (or (:hosts opts) all-hosts)
        runs (or (:runs opts) 2)
        corpus (or (:corpus opts) (corpus-files))]
    (fs/create-dirs raw-dir)
    (println "hosts" hosts "runs" runs "corpus" corpus)
    ;; the non-JVM hosts first (seconds), then the JVM batch (may wait for a slot)
    (doseq [run (range 1 (inc runs)) host hosts :when (#{"bb" "nbb"} host)]
      (run-other! host run corpus))
    (run-jvm-batch! hosts runs corpus)
    (when (some #{"cljs"} hosts)
      (if (fs/exists? "results/cljs-build/main.js")
        (doseq [run (range 1 (inc runs))] (run-other! "cljs" run corpus))
        (println "cljs build failed: see results/cljs-build.err")))
    (doseq [host hosts run (range 1 (inc runs))]
      (let [rs (parse-raw (raw-file host run))]
        (println (format "%-9s run %d: %5d results%s" host run (count (remove :done rs))
                         (if (some :done rs) "" "  (INCOMPLETE: no :done line)")))))))
