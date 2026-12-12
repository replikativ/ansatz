(ns ansatz.verification-cache
  "Opt-in local records of successful kernel replays."
  (:require [ansatz.export.replay :as replay]
            [ansatz.kernel.primitives :as primitives]
            [clojure.java.io :as io])
  (:import [ansatz.kernel Reducer TypeChecker]
           [java.io IOException OutputStream]
           [java.math BigInteger]
           [java.nio.charset StandardCharsets]
           [java.nio.file CopyOption Files Path StandardCopyOption]
           [java.nio.file.attribute FileAttribute]
           [java.security DigestInputStream MessageDigest]))

(set! *warn-on-reflection* true)

(defn- sha256 ^MessageDigest [] (MessageDigest/getInstance "SHA-256"))
(defn- hex [^bytes digest] (format "%064x" (BigInteger. 1 digest)))

(defn- receipt [directory mode input]
  (let [contents (str "ansatz-verification/v2\n" (name mode) "\n" TypeChecker/ADMISSION_RULES "\n"
                      (Long/toUnsignedString Reducer/NAT_MAX_BYTES) "\n"
                      (primitives/reference-digest) "\n" input "\n")
        key (hex (.digest (sha256) (.getBytes contents StandardCharsets/UTF_8)))]
    [(.toPath (io/file directory (str key ".receipt"))) contents]))

(defn- recorded? [[^Path path ^String contents]]
  (try
    (and (= (Files/size path) (count contents))
         (= contents (Files/readString path StandardCharsets/UTF_8)))
    (catch IOException _ false)
    (catch SecurityException _ false)))

(defn- record! [[^Path path ^String contents]]
  (try
    (let [parent (.getParent path)
          attrs (make-array FileAttribute 0)
          _ (Files/createDirectories parent attrs)
          temp (Files/createTempFile parent ".verification-" ".tmp" attrs)]
      (try
        (spit (.toFile temp) contents :encoding "UTF-8")
        (Files/move temp path (into-array CopyOption [StandardCopyOption/ATOMIC_MOVE
                                                      StandardCopyOption/REPLACE_EXISTING]))
        (finally (Files/deleteIfExists temp))))
    ;; An unavailable cache leaves the checked result usable.
    (catch IOException _ nil)
    (catch SecurityException _ nil)))

(defn replay-bundle!
  "Reuse a successful check of this captured resource, or check and record it."
  [directory sha256 check! reuse!]
  (let [entry (receipt directory :bundled-init sha256)]
    (if (recorded? entry)
      (reuse!)
      (let [checked (check!)]
        (record! entry)
        checked))))

(defn- hash-file [source]
  (let [digest (sha256)]
    (with-open [in (DigestInputStream. (io/input-stream source) digest)]
      (.transferTo in (OutputStream/nullOutputStream)))
    (hex (.digest digest))))

(defn replay-export!
  "Replay a reopenable NDJSON file. Compare the digest of the actual input stream
   before returning its environment or publishing a successful check."
  [directory source]
  (let [expected (hash-file source)
        entry (receipt directory :external-export expected)
        cached? (recorded? entry)
        digest (sha256)
        result (with-open [in (DigestInputStream. (io/input-stream source) digest)]
                 (replay/replay-file-streaming in :source-label source :check-bodies? (not cached?)))]
    (when-not (= expected (hex (.digest digest)))
      (throw (ex-info "Export changed while it was being loaded" {})))
    (when (and (not cached?) (zero? (get-in result [:stats :errors])))
      (record! entry))
    result))
