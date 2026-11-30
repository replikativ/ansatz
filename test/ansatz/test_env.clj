(ns ansatz.test-env
  "Shared immutable Init environments. Bundled Init is always available through
   the classpath resource API, with separate checked and TRUST replay delays.
   Full Init remains optional: prefer its local PSS store, then checked streaming
   replay of its NDJSON export."
  (:require [ansatz.core :as core]
            [ansatz.export.parser :as parser]
            [ansatz.export.replay :as replay]
            [ansatz.export.storage :as storage]
            [clojure.java.io :as io]))

(defn with-bundled-metadata
  "Attach Lean's bundled Init metadata to a replayed Init test environment, as a `load-init!`
   session does (core/with-bundled-metadata): attributes (reducibility, simp, classes, …),
   matchers and the instance registry. Lean never has an environment without the attributes of
   what it imports."
  [base]
  (core/with-bundled-metadata base))

(defn- store-env [store-dir branch]
  (when (.exists (java.io.File. store-dir))
    (some-> (try (storage/load-env (storage/open-store store-dir) branch)
                 (catch Throwable _ nil))
            with-bundled-metadata)))

(defn ndjson-env
  "Stream an optional export into a test environment with the bundled instance registry."
  [f]
  (when (.exists (java.io.File. f))
    (with-bundled-metadata (:env (replay/replay-file-streaming f)))))

(def init-full-ndjson-env
  "Full Init streamed from the optional export, shared by tests exercising that fixture."
  (delay (ndjson-env "test-data/init.ndjson")))

(def init-full-env
  "Full Lean `Init` library. Prefers the PSS store, falls back to NDJSON. nil if
   neither is present."
  (delay (or (store-env "test-data/init-store" "init")
             @init-full-ndjson-env)))

(def bundled-init-text
  "Read the shipped Init closure through the classpath, independently of export size."
  (delay
    (let [res (io/resource "ansatz/init-medium.ndjson.gz")]
      (when-not res
        (throw (ex-info "bundled Init export missing from the classpath"
                        {:resource "ansatz/init-medium.ndjson.gz"})))
      (with-open [in (java.util.zip.GZIPInputStream. (.openStream res))]
        (slurp in)))))

(defn- replay-bundled
  "Replay the bundled Init declarations `keep?` accepts, streamed from the resource: no caller
   retains the export's text."
  [verify? keep?]
  (parser/with-parser-state
    (with-open [in (java.util.zip.GZIPInputStream. (.openStream (io/resource "ansatz/init-medium.ndjson.gz")))]
      (parser/parse-ndjson-file in))
    (fn [parsed]
      (:env (replay/replay (filterv keep? (:decls parsed)) :verify? verify? :stop-on-error? true)))))

(defn- replay-bundled-init [verify?]
  (with-bundled-metadata (replay-bundled verify? (constantly true))))

(defn bundled-init-without
  "A fresh TRUST replay of the bundled Init without the declarations named in `names` (as a
   dependency closure may omit them), with the bundled metadata unless `metadata?` is false.
   Not cached: a test holds it only while it runs (each is a whole Init environment)."
  ([names] (bundled-init-without names true))
  ([names metadata?]
   (cond-> (replay-bundled false #(not (contains? names (str (.name ^ansatz.kernel.ConstantInfo %)))))
     metadata? with-bundled-metadata)))

(def bundled-init-env
  "Shared bundled Init in TRUST mode, as used by core/load-init!. Never nil."
  (delay (replay-bundled-init false)))

(def checked-bundled-init-env
  "Shared bundled Init with checked replay. Admission failures propagate; never skips."
  (delay (replay-bundled-init true)))

(def init-medium-env
  "Compatibility name for the TRUST-mode bundled Init environment."
  bundled-init-env)
