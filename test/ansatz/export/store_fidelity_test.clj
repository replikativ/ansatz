(ns ansatz.export.store-fidelity-test
  "Store format 3: names by components, complete expressions (let nondep, mdata KVMaps, raw
   levels), wide record fields, and checkpoints bound to the input and the admission rules."
  (:require [clojure.test :refer [deftest testing is]]
            [clojure.java.io :as io]
            [ansatz.export.storage :as storage]
            [ansatz.export.parser :as parser]
            [ansatz.export.codec :as codec]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.name :as name])
  (:import [ansatz.kernel Name Level Expr ExprStore LeanExprKey TypeChecker]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]
           [java.util ArrayList]))

;; «a.b» and a.b, «42» and 42 render alike; L's let is nondep; M carries a KVMap; S and T have
;; levels a normalizing reader would rewrite (max 0 u → u, imax u 0 → 0); Bad names a universe
;; `v` it does not declare, visible only in the raw level imax v 0.
(def ^:private ndjson
  (str "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"}}}\n"
       "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a.b\"}}\n"
       "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"a\"}}\n"
       "{\"in\":3,\"str\":{\"pre\":2,\"str\":\"b\"}}\n"
       "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"42\"}}\n"
       "{\"in\":5,\"num\":{\"pre\":0,\"i\":42}}\n"
       "{\"in\":6,\"str\":{\"pre\":0,\"str\":\"u\"}}\n"
       "{\"in\":7,\"str\":{\"pre\":0,\"str\":\"x\"}}\n"
       "{\"in\":8,\"str\":{\"pre\":0,\"str\":\"L\"}}\n"
       "{\"in\":9,\"str\":{\"pre\":0,\"str\":\"M\"}}\n"
       "{\"in\":10,\"str\":{\"pre\":0,\"str\":\"S\"}}\n"
       "{\"in\":11,\"str\":{\"pre\":0,\"str\":\"T\"}}\n"
       "{\"in\":12,\"str\":{\"pre\":0,\"str\":\"v\"}}\n"
       "{\"in\":13,\"str\":{\"pre\":0,\"str\":\"Bad\"}}\n"
       "{\"il\":1,\"param\":6}\n"
       "{\"il\":2,\"max\":[0,1]}\n"
       "{\"il\":3,\"imax\":[1,0]}\n"
       "{\"il\":4,\"param\":12}\n"
       "{\"il\":5,\"imax\":[4,0]}\n"
       "{\"ie\":0,\"sort\":0}\n"
       "{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}\n"
       "{\"const\":{\"name\":3,\"us\":[]},\"ie\":2}\n"
       "{\"bvar\":0,\"ie\":3}\n"
       "{\"ie\":4,\"letE\":{\"name\":7,\"type\":0,\"value\":1,\"body\":3,\"nondep\":true}}\n"
       "{\"ie\":5,\"mdata\":{\"data\":{\"key\":\"Lean.DataValue.ofBool true\"},\"expr\":2}}\n"
       "{\"ie\":6,\"sort\":2}\n"
       "{\"ie\":7,\"sort\":3}\n"
       "{\"ie\":8,\"sort\":5}\n"
       "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n"
       "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":3,\"type\":0}}\n"
       "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":4,\"type\":0}}\n"
       "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":5,\"type\":0}}\n"
       "{\"def\":{\"all\":[8],\"hints\":{\"regular\":1},\"levelParams\":[],\"name\":8,\"safety\":\"safe\",\"type\":0,\"value\":4}}\n"
       "{\"def\":{\"all\":[9],\"hints\":{\"regular\":1},\"levelParams\":[],\"name\":9,\"safety\":\"safe\",\"type\":0,\"value\":5}}\n"
       "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[6],\"name\":10,\"type\":6}}\n"
       "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[6],\"name\":11,\"type\":7}}\n"
       "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":13,\"type\":8}}\n"))

(defn- temp-dir ^java.io.File []
  (.toFile (Files/createTempDirectory "ansatz-fidelity" (make-array FileAttribute 0))))

(defn- delete-tree! [^java.io.File f]
  (when (.isDirectory f) (run! delete-tree! (.listFiles f)))
  (.delete f))

(def ^:private one-component-ab (Name/mkStr Name/ANONYMOUS_NAME "a.b"))
(def ^:private two-component-ab (Name/mkStr (Name/mkStr Name/ANONYMOUS_NAME "a") "b"))
(def ^:private string-42 (Name/mkStr Name/ANONYMOUS_NAME "42"))
(def ^:private number-42 (Name/mkNum Name/ANONYMOUS_NAME 42))
(defn- n [s] (name/from-string s))
(defn- same? [^Expr a ^Expr b] (.equals (LeanExprKey. a) (LeanExprKey. b)))

(defn- with-imported [f]
  (let [dir (temp-dir) file (io/file dir "fidelity.ndjson") store (io/file dir "store")]
    (try
      (spit file ndjson)
      (let [sm (storage/open-store (.getPath store))]
        (try (storage/import-ndjson-streaming! sm (.getPath file) "lib"
                                               :log-file (.getPath (io/file dir "import.log")))
             (finally (storage/close-store sm))))
      (let [sm (storage/open-store (.getPath store))]
        (try (f sm (parser/parse-ndjson-file (.getPath file)))
             (finally (storage/close-store sm))))
      (finally (delete-tree! dir)))))

(deftest kernel-values-keep-what-format-3-stores
  (testing "names that render alike are distinct under the store order"
    (is (pos? (Math/abs (Name/storeCompare one-component-ab two-component-ab))))
    (is (pos? (Math/abs (Name/storeCompare string-42 number-42))))
    (is (zero? (Name/storeCompare two-component-ab (n "a.b")))))
  (testing "nondep is part of structural equality, not of the hash"
    (let [prop (Expr/sort Level/ZERO_LEVEL false)
          a (Expr/mkLet (n "x") prop prop (Expr/bvar 0) true)
          b (Expr/mkLet (n "x") prop prop (Expr/bvar 0) false)]
      (is (not (same? a b)))
      (is (= (.hashCode a) (.hashCode b)))
      (is (.isLetNondep (Expr/updateLet a prop prop (Expr/bvar 0))))))
  (testing "raw level constructors do not normalize"
    (is (= Level/MAX (.tag (Level/maxRaw Level/ZERO_LEVEL (Level/param (n "u"))))))
    (is (= Level/IMAX (.tag (Level/imaxRaw (Level/param (n "u")) Level/ZERO_LEVEL))))))
