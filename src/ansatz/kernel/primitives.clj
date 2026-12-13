(ns ansatz.kernel.primitives
  "Canonical inputs for native kernel reductions, taken from shipped Init."
  (:require [ansatz.bundle :as bundle]
            [ansatz.export.parser :as parser]
            [ansatz.export.writer :as writer])
  (:import [ansatz.kernel ConstantInfo Env Name]
           [java.io ByteArrayInputStream]
           [java.math BigInteger]
           [java.security MessageDigest]
           [java.util.zip GZIPInputStream]))

(defonce ^:private references
  (delay
    (let [resources ["ansatz/kernel-primitives.ndjson.gz"
                     "ansatz/kernel-primitives-4.33.1.ndjson.gz"]
          payloads (mapv bundle/classpath-bytes resources)
          digest (MessageDigest/getInstance "SHA-256")]
      ;; Hash the ordered digests of the packaged references, outside any candidate snapshot.
      (doseq [^bytes payload payloads]
        (.update digest (.digest (MessageDigest/getInstance "SHA-256") payload)))
      {:payloads payloads :sha256 (format "%064x" (BigInteger. 1 (.digest digest)))})))

(defn reference-digest [] (:sha256 @references))

(defn- read-bindings [^bytes payload roots]
  (parser/with-parser-state
    (parser/parse-ndjson-file (GZIPInputStream. (ByteArrayInputStream. payload)))
    (fn [{:keys [decls]}]
      (let [bindings (into {} (map (juxt (fn [^ConstantInfo ci] (.name ci)) identity)) decls)
            env (.withExternalLookup (Env.) bindings (count bindings))]
        (into {} (for [^Name root roots :when (contains? bindings root)]
                   [root [(writer/closure-constants env [root])]]))))))

(defn reference-bindings
  "Return the supported declaration dependency closures for each primitive.
   Fingerprints supplied by an external import have no role in selecting the reference."
  [roots]
  (apply merge-with into (map #(read-bindings % roots) (:payloads @references))))
