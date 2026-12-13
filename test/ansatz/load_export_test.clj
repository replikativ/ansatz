(ns ansatz.load-export-test
  "`a/load-export!`: a lean4export NDJSON becomes the session env without a store —
   kernel-checked by default, and an export that does not check is refused."
  (:require [clojure.test :refer [deftest testing is]]
            [ansatz.core :as a]
            [ansatz.export.replay :as replay]
            [ansatz.fixtures :as fixtures]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.name :as name]
            [clojure.java.io :as io])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

(deftest load-export-checks-and-installs
  (binding [a/*verbose* false]
    (testing "a well-typed export is checked and becomes the session env"
      (let [r (a/load-export! "test-data/Nat.add_succ.ndjson")]
        (is (= 32 (:declarations r)))
        (is (some? (env/lookup (a/env) (name/from-string "Nat.add_succ"))))))
    (testing "an export with an ill-typed declaration is refused, the session env is kept"
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"does not check"
                            (a/load-export! "test-data/arena/002_badDef.ndjson")))
      (is (some? (env/lookup (a/env) (name/from-string "Nat.add_succ")))))
    (testing "trust mode admits without re-checking"
      (is (= 1 (:declarations (a/load-export! "test-data/arena/002_badDef.ndjson" :verify? false)))))))

(deftest verification-cache-reuses-only-successful-checks-of-matching-bytes
  (let [directory (.toFile (Files/createTempDirectory "ansatz-verification-" (make-array FileAttribute 0)))
        path (io/file directory "import.ndjson")
        cache-dir (io/file directory "cache")
        original replay/replay-file-streaming
        checks (atom [])]
    (try
      (fixtures/isolated-session
       (fn []
         (binding [a/*verbose* false]
           (with-redefs [replay/replay-file-streaming
                         (fn [source & {:keys [check-bodies?] :as options}]
                           (swap! checks conj check-bodies?)
                           (original source options))]
             (io/copy (io/file "test-data/Nat.add_succ.ndjson") path)
             (binding [*print-length* 1 *print-level* 1]
               (dotimes [_ 2]
                 (is (= 32 (:declarations (a/load-export! path :verification-cache cache-dir)))))
               (spit path "\n" :append true)
               (is (= 32 (:declarations (a/load-export! path :verification-cache cache-dir)))))
             (let [before (a/env)]
               (with-redefs [replay/replay-file-streaming
                             (fn [source & options]
                               (spit path "\n" :append true)
                               (apply original source options))]
                 (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Export changed"
                                       (a/load-export! path :verification-cache cache-dir))))
               (is (identical? before (a/env))))
             (io/copy (io/file "test-data/arena/002_badDef.ndjson") path)
             (dotimes [_ 2]
               (is (thrown-with-msg? clojure.lang.ExceptionInfo #"does not check"
                                     (a/load-export! path :verification-cache cache-dir))))
             (is (= [true false true true true] @checks))
             (is (= 2 (count (.listFiles cache-dir))))
             (is (some? (env/lookup (a/env) (name/from-string "Nat.add_succ"))))))))
      (finally
        (doseq [file (reverse (file-seq directory))] (io/delete-file file))))))
