(ns ansatz.export.store-fidelity-test
  "Store format 3: names by components, complete expressions (let nondep, mdata KVMaps, raw
   levels), wide record fields, and checkpoints bound to the input and the admission rules."
  (:require [clojure.test :refer [deftest testing is]]
            [clojure.java.io :as io]
            [clojure.edn :as edn]
            [clojure.string]
            [konserve.core :as k]
            [ansatz.export.storage :as storage]
            [ansatz.export.parser :as parser]
            [ansatz.export.codec :as codec]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.name :as name]
            [ansatz.kernel.expr :as e]
            [ansatz.meta.fvar-subst :as fvar-subst]
            [ansatz.import :as imp]
            [ansatz.proof-cache :as proof-cache]
            [ansatz.tactic.instance])
  (:import [ansatz.kernel Name Level Expr ExprStore LeanExprKey Reducer TypeChecker]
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

(defn- with-imported
  ([f] (with-imported ndjson f))
  ([text f]
   (let [dir (temp-dir) file (io/file dir "fidelity.ndjson") store (io/file dir "store")]
     (try
       (spit file text)
       (let [sm (storage/open-store (.getPath store))]
         (try (storage/import-ndjson-streaming! sm (.getPath file) "lib"
                                                :log-file (.getPath (io/file dir "import.log")))
              (finally (storage/close-store sm))))
       (let [sm (storage/open-store (.getPath store))]
         (try (f sm (parser/parse-ndjson-file (.getPath file)))
              (finally (storage/close-store sm))))
       (finally (delete-tree! dir))))))

(deftest names-that-render-alike-stay-distinct
  (is (= "a.b" (str one-component-ab) (str two-component-ab)))
  (is (not (zero? (Name/storeCompare one-component-ab two-component-ab))))
  (is (not (zero? (Name/storeCompare string-42 number-42))))
  (with-imported
    (fn [sm _]
      (let [order (storage/load-decl-order-names sm "lib")
            resolve (storage/branch-resolver sm "lib")]
        (is (= [one-component-ab two-component-ab string-42 number-42] (take 4 order)))
        (doseq [nm (take 4 order)]
          (is (= nm (.name (resolve nm))) (str "the row of " (pr-str nm) " is its own")))))))

(deftest expressions-keep-nondep-mdata-and-raw-levels
  (with-imported
    (fn [sm parsed]
      (let [resolve (storage/branch-resolver sm "lib")
            parsed-ci (into {} (map (fn [ci] [(.name ci) ci])) (:decls parsed))]
        (testing "parse and store agree structurally (Lean's expr_eq_fn, nondep and mdata included)"
          (doseq [nm [(n "L") (n "M") (n "S") (n "T") (n "Bad")]]
            (let [stored (resolve nm) original (get parsed-ci nm)]
              (is (same? (.type original) (.type stored)) (str nm " type"))
              (when (.getValue original)
                (is (same? (.getValue original) (.getValue stored)) (str nm " value"))))))
        (testing "let nondep"
          (let [^Expr v (.getValue (resolve (n "L")))]
            (is (.isLetNondep v))
            (is (not (same? v (Expr/mkLet (.o0 v) (.o1 v) (.o2 v) (.o3 v) false)))
                "nondep takes part in structural equality")))
        (testing "mdata KVMap"
          (is (= [["key" "Lean.DataValue.ofBool true"]] (vec (.o0 ^Expr (.getValue (resolve (n "M"))))))))
        (testing "raw levels"
          (let [^Level l (.o0 ^Expr (.type (resolve (n "S"))))]
            (is (= Level/MAX (.tag l)) "max 0 u is kept, not simplified to u"))
          (let [^Level l (.o0 ^Expr (.type (resolve (n "T"))))]
            (is (= Level/IMAX (.tag l)) "imax u 0 is kept, not simplified to 0")))))))

(deftest verification-sees-the-raw-levels
  ;; Bad's type is Sort (imax v 0) with no declared universes: Lean's check_level finds the
  ;; undeclared v; a reader that normalized it to Sort 0 would admit Bad
  (with-imported
    (fn [sm _]
      (let [ctx (storage/prepare-verify sm "lib" :log-file "/dev/null")
            r (storage/verify-batch! ctx 9 :stop-on-error? false)]
        (is (= 8 (:ok r)))
        (is (= ["Bad"] (mapv :name (:error-names r))))))))

(deftest expression-records-have-wide-fields
  (let [names (doto (ArrayList.) (.add Name/ANONYMOUS_NAME) (.add (n "c")))
        levels (doto (ArrayList.) (.add Level/ZERO_LEVEL))
        store (ExprStore. names levels)]
    (try
      (let [k 70000
            big (.shiftLeft BigInteger/ONE (* 8 70000))]
        (.storeConst store 0 1 (int-array k 0))
        (.storeLitNat store 1 big)
        (.finishParsing store)
        (is (= k (count (.o1 (.resolve store 0)))) "more than 65535 universe arguments")
        (is (= big (.o0 (.resolve store 1))) "a literal longer than 65535 bytes")
        (is (= (+ 1 4 4 (* 4 k)) (alength (.readRaw store 0)))))
      (finally (.close store)))))

(deftest codec-round-trips-the-new-fields
  (let [reg (codec/registry (fn [_] nil))
        rt (fn [x] (boring.core/decode (boring.core/encode x {:registry reg}) {:registry reg}))
        prop (Expr/sort Level/ZERO_LEVEL false)
        lt (Expr/mkLet (n "x") prop prop (Expr/bvar 0) true)
        raw (Level/maxRaw Level/ZERO_LEVEL (Level/param (n "u")))]
    (is (.isLetNondep ^Expr (rt lt)))
    (is (= Level/MAX (.tag ^Level (rt raw))) "a raw max decodes raw")))

(deftest checkpoints-are-bound-to-the-input-and-the-admission-rules
  (with-imported
    (fn [sm _]
      (let [r (storage/verify-corpus! sm "lib" :workers 1)
            f (io/file (:path sm) "verify-lib.edn")
            cp (clojure.edn/read-string (slurp f))]
        (is (= TypeChecker/ADMISSION_RULES (:admission-rules cp)))
        (is (= Reducer/NAT_MAX_BYTES (:nat-max-bytes cp)))
        (is (= 1 (:errors r)))
        (spit f (pr-str (assoc cp :admission-rules "older-rules")))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"cannot be resumed"
                              (storage/verify-corpus! sm "lib" :workers 1)))
        (spit f (pr-str (update cp :nat-max-bytes bit-xor 1)))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"cannot be resumed"
                              (storage/verify-corpus! sm "lib" :workers 1)))
        (is (= 1 (:errors (storage/verify-corpus! sm "lib" :workers 1 :resume? false))))))))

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

;; ------------------------------------------------------------------ verification bookkeeping

(def ^:private second-ab-fails
  ;; the two-component a.b (rank 1) names an undeclared universe; the one-component «a.b»
  ;; (rank 0) is fine — both render "a.b"
  (-> ndjson
      (clojure.string/replace "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":3,\"type\":0}}"
                              "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":3,\"type\":8}}")))

(defn- checkpoint [sm] (edn/read-string (slurp (io/file (:path sm) "verify-lib.edn"))))

(deftest a-retry-keeps-the-failure-of-the-declaration-that-failed
  (with-imported second-ab-fails
    (fn [sm _]
      (let [r (storage/verify-corpus! sm "lib" :workers 1)
            failed (set (map (juxt :name :rank) (:error-names r)))]
        (is (contains? failed ["a.b" 1]) "the second a.b failed, recorded by its rank")
        (let [retry (storage/reverify-errors! sm "lib")]
          (is (not (some #{"a.b"} (:fixed retry))) "the retry checked rank 1, not the first a.b")
          (is (contains? (set (map :rank (:error-names (checkpoint sm)))) 1)))))))

(deftest checkpoints-name-the-admission-order
  (with-imported
    (fn [sm _]
      (storage/verify-corpus! sm "lib" :workers 1)
      (let [store (:store sm)
            meta (storage/store-get store [:branches "lib"])
            order (storage/load-decl-order-names sm "lib")
            ;; same roots, same total: only the order differs
            reordered (vec (concat [(second order) (first order)] (drop 2 order)))]
        (storage/store-put store [:branches "lib"]
                           (merge meta (#'storage/publish-decl-order! store reordered)))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"cannot be resumed"
                              (storage/verify-corpus! sm "lib" :workers 1)))))))

(deftest the-admission-order-is-complete-or-refused
  (with-imported
    (fn [sm _]
      (let [store (:store sm)
            meta (storage/store-get store [:branches "lib"])]
        (testing "a fork shares the order"
          (storage/fork-branch sm "lib" "fork")
          (is (= (storage/load-decl-order-names sm "lib") (storage/load-decl-order-names sm "fork")))
          (is (= 9 (:total (storage/verify-corpus! sm "fork" :workers 1)))))
        (testing "a legacy order (keyed by its branch) is read from the source after a fork"
          (k/assoc store [:decl-order "legacy" 0] (mapv str (storage/load-decl-order-names sm "lib")) {:sync? true})
          (storage/store-put store [:branches "legacy"]
                             (-> meta (dissoc :decl-order-digests) (assoc :decl-order-chunks 1)))
          (storage/fork-branch sm "legacy" "legacy-fork")
          (is (= 9 (count (storage/load-decl-order-names sm "legacy-fork")))))
        (testing "a missing chunk is an error, not a shorter corpus"
          (k/dissoc store [:decl-order-chunk (first (:decl-order-digests meta))] {:sync? true})
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"chunk missing"
                                (storage/prepare-verify sm "lib" :log-file "/dev/null"))))
        (testing "an order shorter than the branch's declaration count is refused"
          (storage/store-put store [:branches "short"]
                             (-> meta (dissoc :decl-order-digests :decl-order-total) (assoc :decl-order-chunks 1
                                                                                            :decl-order-branch "short")))
          (k/assoc store [:decl-order "short" 0] (vec (take 5 (map str (storage/load-decl-order-names sm "legacy"))))
                   {:sync? true})
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"length differs"
                                (storage/prepare-verify sm "short" :log-file "/dev/null"))))))))

(deftest slice-checkpoints-merge-only-when-they-agree-and-cover
  (with-imported
    (fn [sm _]
      (storage/verify-corpus! sm "lib" :workers 2 :slice 0)
      (storage/verify-corpus! sm "lib" :workers 2 :slice 1)
      (let [read #(#'storage/read-checkpoint sm "lib")
            s1 (io/file (:path sm) "verify-lib-s1.edn")
            good (slurp s1)]
        (is (:done? (read)))
        (doseq [[label change] [["mixed rules" #(assoc % :admission-rules "older")]
                                ["mixed roots" #(assoc % :store-roots ["x" "y" "z" "w"])]]]
          (spit s1 (pr-str (change (edn/read-string good))))
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"different inputs" (read)) label))
        (io/delete-file s1)
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"does not cover" (read)) "a missing slice")))))

;; ------------------------------------------------------------------ the rest of the review

(deftest rebuilt-lets-keep-nondep
  (let [prop (Expr/sort Level/ZERO_LEVEL false)
        lt (Expr/mkLet (n "x") prop (Expr/fvar 1) (Expr/bvar 0) true)]
    (testing "a traversal that changes a child rebuilds the let with its flag"
      (is (.isLetNondep ^Expr (fvar-subst/apply {1 prop} lt))))
    (testing "the proof cache declines a statement it cannot write"
      (binding [proof-cache/*dir* (str (temp-dir))]
        (is (nil? (proof-cache/entry-key (n "t") lt [] [])))
        (is (some? (proof-cache/entry-key (n "t") (Expr/mkLet (n "x") prop prop (Expr/bvar 0) false) [] [])))))))

(deftest one-validation-for-new-records
  (is (thrown? IllegalArgumentException (ExprStore/nondepFlag (byte 2))))
  (is (false? (ExprStore/nondepFlag (byte 0))))
  (let [bb (doto (java.nio.ByteBuffer/allocate 8) (.putInt -1) (.putInt 0) (.flip))]
    (is (thrown? IllegalArgumentException (ExprStore/readMdataPayload bb)) "a negative entry count"))
  (let [bb (doto (java.nio.ByteBuffer/allocate 4) (.putInt 1000000) (.flip))]
    (is (thrown? IllegalArgumentException (ExprStore/readMdataPayload bb)) "a count the bytes cannot back"))
  (testing "the NDJSON nondep is a JSON boolean"
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"JSON boolean"
                          (parser/parse-ndjson-string
                           (clojure.string/replace ndjson "\"nondep\":true" "\"nondep\":\"false\""))))))

(deftest mdata-final-scalar
  (doseq [literal ["true" "false" "-12" "null"]]
    (let [data (str "{\"a\":[1,2],\"b\":" literal "}")
          text (clojure.string/replace ndjson "{\"key\":\"Lean.DataValue.ofBool true\"}" data)
          ci (some #(when (= (n "M") (.name %)) %) (:decls (parser/parse-ndjson-string text)))]
      (is (= [["a" "[1,2]"] ["b" literal]] (.o0 ^Expr (.getValue ci)))))))

(deftest mdata-keeps-the-exported-member-order
  (let [keys (mapv #(str "k" %) [9 3 7 1 8 2 6 4 5])
        data (str "{" (clojure.string/join "," (map #(str "\"" % "\":\"v" % "\"") keys)) "}")
        text (clojure.string/replace ndjson "{\"key\":\"Lean.DataValue.ofBool true\"}" data)
        ci (some #(when (= (n "M") (.name %)) %) (:decls (parser/parse-ndjson-string text)))]
    (is (= keys (mapv first (.o0 ^Expr (.getValue ci)))))))

(deftest legacy-writers-refuse-what-they-would-misread
  (let [prop (Expr/sort Level/ZERO_LEVEL false)
        enc (fn [fmt x] (boring.core/encode x {:registry (codec/registry (fn [_] nil) {:write-format fmt})}))]
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"requires store format 3"
                          (enc 2 (Expr/mkLet (n "x") prop prop (Expr/bvar 0) true))))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"requires store format 3"
                          (enc 2 (Level/maxRaw Level/ZERO_LEVEL (Level/param (n "u"))))))
    (is (some? (enc 2 (Level/max (Level/param (n "v")) (Level/param (n "u"))))) "a normalized max is fine")
    (is (some? (enc 3 (Level/maxRaw Level/ZERO_LEVEL (Level/param (n "u"))))))))

(deftest derived-indexes-look-names-up-by-name
  ;; «Foo.x.y» (one component "x.y" under Foo) renders as Foo.x.y but reparses to three
  ;; components; «a.b» and a.b share a rendering
  (let [text (-> ndjson
                 (clojure.string/replace "{\"in\":13,\"str\":{\"pre\":0,\"str\":\"Bad\"}}"
                                         "{\"in\":13,\"str\":{\"pre\":0,\"str\":\"Bad\"}}\n{\"in\":14,\"str\":{\"pre\":0,\"str\":\"Foo\"}}\n{\"in\":15,\"str\":{\"pre\":14,\"str\":\"x.y\"}}")
                 (str "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":15,\"type\":0}}\n"))
        dir (temp-dir) file (io/file dir "x.ndjson") store (io/file dir "store")]
    (try
      (spit file text)
      (imp/import! (.getPath store) {:ndjson (.getPath file) :branch "lib" :verbose? false :parallelism 1})
      (let [sm (storage/open-store (.getPath store))]
        (try
          (let [k (:store sm)
                facts (into [] (mapcat #(storage/read-derived k "lib" [:facts %]))
                            (range (storage/read-derived k "lib" :facts-chunks)))
                names (set (map :name facts))]
            (is (contains? names "Foo.x.y") "a dotted component is looked up by its Name")
            (is (not (contains? names "a.b")) "a shared rendering is left out")
            (is (contains? names "L")))
          (finally (storage/close-store sm))))
      (finally (delete-tree! dir)))))

;; ------------------------------------------------------------------ round two

;; test-data/store-fixtures:
;; - frozen-store-format-{1,2}.tar.gz: stores written by the pre-format-3 code (00915be5) from
;;   test-data/Nat.add_succ.ndjson (open-store under a {:store/format N} manifest, then
;;   import-ndjson-streaming! into branch "main"); read here, never rewritten.
;; - mutual-block.ndjson: exported from mutual-block.lean (see its header); MOdd, the second
;;   type of a mutual block, sits at rank 34 of 68.
(def ^:private fixtures "test-data/store-fixtures")

(defn- with-fixture-store
  "Import `ndjson-path` into a fresh store (branch \"lib\") and call (f sm)."
  [ndjson-path f]
  (let [dir (temp-dir) store (io/file dir "store")]
    (try
      (let [sm (storage/open-store (.getPath store))]
        (try (storage/import-ndjson-streaming! sm ndjson-path "lib"
                                               :log-file (.getPath (io/file dir "import.log")))
             (finally (storage/close-store sm))))
      (let [sm (storage/open-store (.getPath store))]
        (try (f sm) (finally (storage/close-store sm))))
      (finally (delete-tree! dir)))))

(deftest slices-never-split-a-mutual-block
  (with-fixture-store (str fixtures "/mutual-block.ndjson")
    (fn [sm]
      (let [order (storage/load-decl-order-names sm "lib")
            total (count order)
            after-block (.indexOf ^java.util.List (mapv str order) "MEven.two")]
        (is (= "MOdd" (str (nth order (quot total 2)))) "an unaligned split starts on the block's second type")
        (let [r (storage/verify-corpus! sm "lib" :workers 2 :checkpoint-every 5)]
          (is (:done? r))
          (is (zero? (:errors r)))
          (is (= total (:ok r)))
          (is (= [[0 after-block] [after-block total]] (mapv (juxt :start :end) (:slices r)))
              "the second slice starts after the whole block"))
        (testing "the checkpoint the run wrote is accepted by resume and retry"
          (is (:done? (storage/verify-corpus! sm "lib" :workers 2)))
          (is (= {:fixed [] :still-failing []} (storage/reverify-errors! sm "lib"))))))))

(deftest every-reuse-validates-the-cursors
  (with-imported
    (fn [sm _]
      (storage/verify-corpus! sm "lib" :workers 2)
      (let [f (io/file (:path sm) "verify-lib.edn")
            done (edn/read-string (slurp f))
            rewound (assoc-in done [:slices 1 :idx] (get-in done [:slices 1 :start]))]
        (is (:done? done))
        (testing "a retry derives completion from the cursors, never from the saved :done?"
          (spit f (pr-str (assoc rewound :done? true)))
          (storage/reverify-errors! sm "lib")
          (is (false? (:done? (edn/read-string (slurp f))))))
        (testing "resume finishes the rewound slice"
          (spit f (pr-str (assoc rewound :done? true)))
          (is (:done? (storage/verify-corpus! sm "lib" :workers 2))))
        (testing "a cursor outside its slice is refused by resume and by retry"
          (let [bad (assoc-in done [:slices 0 :idx] (inc (get-in done [:slices 0 :end])))]
            (spit f (pr-str bad))
            (is (thrown-with-msg? clojure.lang.ExceptionInfo #"outside its slice|does not cover"
                                  (storage/verify-corpus! sm "lib" :workers 2)))
            (is (thrown-with-msg? clojure.lang.ExceptionInfo #"outside its slice|does not cover"
                                  (storage/reverify-errors! sm "lib")))))
        (testing "another worker count is refused, not silently restarted"
          (spit f (pr-str done))
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"same worker count"
                                (storage/verify-corpus! sm "lib" :workers 3))))
        (testing "a recorded failure without its rank is not retried"
          (spit f (pr-str (update done :slices
                                  (fn [ss] (mapv (fn [sl] (update sl :error-names #(mapv (fn [e] (dissoc e :rank)) %)))
                                                 ss)))))
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"without an admission rank"
                                (storage/reverify-errors! sm "lib"))))))))

(deftest flat-dag-checkpoints-are-not-reused
  (with-imported
    (fn [sm _]
      (storage/verify-corpus! sm "lib" :workers 1)
      (let [kstore (:store sm)
            meta (storage/store-get kstore [:branches "lib"])]
        ;; the legacy flat layout: expressions under live [:expr id] keys, no :exprs-root
        (storage/store-put kstore [:branches "flat"] (dissoc meta :exprs-root))
        (io/copy (io/file (:path sm) "verify-lib.edn") (io/file (:path sm) "verify-flat.edn"))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"mutable keys"
                              (storage/verify-corpus! sm "flat" :workers 1)))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"mutable keys"
                              (storage/reverify-errors! sm "flat")))))))

(defn- extract! [^String tarball ^java.io.File dir]
  (.mkdirs dir)
  (let [p (.start (ProcessBuilder. ^java.util.List ["tar" "-xzf" tarball "-C" (.getPath dir)]))]
    (is (zero? (.waitFor p)) (str "extract " tarball))))

(deftest frozen-legacy-stores-still-serve-and-verify
  (doseq [fmt [1 2]]
    (let [dir (temp-dir) store (io/file dir "store")]
      (try
        (extract! (str fixtures "/frozen-store-format-" fmt ".tar.gz") store)
        (let [manifest (slurp (io/file store "manifest.edn"))
              sm (storage/open-store (.getPath store))]
          (try
            (testing (str "format " fmt ": lookup")
              (let [env (storage/load-env sm "main")]
                (is (some? (env/lookup env (n "Nat.add_succ"))))
                (is (some? (env/lookup env (n "Nat.rec"))))))
            (testing (str "format " fmt ": verification, resume and retry")
              (let [r (storage/verify-corpus! sm "main" :workers 2)]
                (is (:done? r))
                (is (zero? (:errors r)))
                (is (= 32 (:total r) (:ok r))))
              (is (:done? (storage/verify-corpus! sm "main" :workers 2)))
              (is (= {:fixed [] :still-failing []} (storage/reverify-errors! sm "main"))))
            (is (= manifest (slurp (io/file store "manifest.edn"))) "the store is not rewritten")
            (finally (storage/close-store sm))))
        (finally (delete-tree! dir))))))

(deftest persist-all-refuses-a-repeated-name
  (let [state (parser/parse-ndjson-string ndjson)
        state (update state :decls #(conj (vec %) (first %)))
        dir (temp-dir)]
    (try
      (let [sm (storage/open-store (.getPath (io/file dir "store")))]
        (try
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"repeats a name"
                                (storage/persist-all! sm state nil "dup")))
          (is (nil? (storage/store-get (:store sm) [:branches "dup"])) "nothing is published")
          (finally (storage/close-store sm))))
      (finally (delete-tree! dir)))))

(deftest string-literals-use-the-checked-reader
  (let [bb (fn [^bytes bs] (java.nio.ByteBuffer/wrap bs))]
    (is (thrown? IllegalArgumentException
                 (ExprStore/readUtf8 (bb (byte-array [0 0 0 2 (unchecked-byte 0xC3) (unchecked-byte 0x28)]))))
        "invalid UTF-8")
    (is (thrown? IllegalArgumentException (ExprStore/readUtf8 (bb (byte-array [0x3B 0x9A (unchecked-byte 0xCA) 0 65]))))
        "a length the bytes cannot back, refused before allocating")
    (is (= "é" (ExprStore/readUtf8 (bb (byte-array [0 0 0 2 (unchecked-byte 0xC3) (unchecked-byte 0xA9)])))))))

(deftest instance-registry-names-resolve-by-rendering
  (let [{:keys [by-rendering ambiguous]} (storage/rendering-index [one-component-ab two-component-ab
                                                                   (Name/mkStr (n "Foo") "x.y") (n "C")])
        idx (ansatz.tactic.instance/parse-instance-tsv ["C\ta.b\t1000" "C\tFoo.x.y\t1000" "C\tAbsent\t1000"]
                                                       nil by-rendering)]
    (is (= #{"a.b"} ambiguous))
    (is (= [(Name/mkStr (n "Foo") "x.y")] (mapv :name (get idx (n "C"))))
        "a dotted component keeps its Name; a shared or absent rendering is dropped")))

(deftest nine-key-mdata-through-the-store-and-the-writer
  (let [keys (mapv #(str "k" %) [9 3 7 1 8 2 6 4 5])
        data (str "{" (clojure.string/join "," (map #(str "\"" % "\":\"v" % "\"") keys)) "}")
        text (clojure.string/replace ndjson "{\"key\":\"Lean.DataValue.ofBool true\"}" data)
        md-keys (fn [ci] (mapv first (.o0 ^Expr (.getValue ^ansatz.kernel.ConstantInfo ci))))]
    (with-imported text
      (fn [sm _]
        (let [env (storage/load-env sm "lib")
              ci (env/lookup env (n "M"))]
          (is (= keys (md-keys ci)) "the store keeps the member order")
          (let [w (java.io.StringWriter.)]
            ((requiring-resolve 'ansatz.export.writer/write-closure!) env ["M"] w)
            (let [ci' (some #(when (= (n "M") (.name ^ansatz.kernel.ConstantInfo %)) %)
                            (:decls (parser/parse-ndjson-string (str w))))]
              (is (= keys (md-keys ci')) "the writer emits it, and the parser reads it back, in order"))))))))
