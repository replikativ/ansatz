;; Regenerate the reference export from the packaged Lean Init.
(require '[ansatz.bundle :as bundle]
         '[ansatz.export.parser :as parser]
         '[ansatz.export.writer :as writer]
         '[clojure.java.io :as io])

(import '[ansatz.kernel ConstantInfo Env PrimitiveBindings]
        '[java.io ByteArrayInputStream]
        '[java.util.zip GZIPInputStream GZIPOutputStream])

(let [[destination source & extra] *command-line-args*]
  (when (or (nil? destination) (seq extra))
    (throw (ex-info "Expected a destination and optional trusted Init export (.ndjson.gz)" {})))
  (let [in (if source
             (io/input-stream source)
             (ByteArrayInputStream. (bundle/verified-bytes "ansatz/init-medium.ndjson.gz")))]
    (parser/with-parser-state
      (parser/parse-ndjson-file (GZIPInputStream. in))
      (fn [{:keys [decls]}]
        (let [bindings (into {} (map (juxt (fn [^ConstantInfo ci] (.name ci)) identity)) decls)
              env (.withExternalLookup (Env.) bindings (count bindings))
              roots (filterv #(contains? bindings %) (PrimitiveBindings/roots))]
          (with-open [out (io/writer (GZIPOutputStream. (io/output-stream destination)) :encoding "UTF-8")]
            (prn (writer/write-closure! env roots out))))))))
