;; lean4export NDJSON parser.

(ns ansatz.export.parser
  "Parser for lean4export NDJSON format (version 3.1.0).
   Reads line-by-line, building up interned tables of Names, Levels, Exprs,
   then emitting Declarations."
  (:require [clojure.data.json :as json]
            [clojure.java.io :as io]
            [clojure.string]
            [ansatz.kernel.name :as name]
            [ansatz.kernel.level :as lvl]
            [ansatz.kernel.env :as env])
  (:import [java.util ArrayList]
           [ansatz.kernel ExprStore Level]))

;; ============================================================
;; Indexed table — ArrayList for O(1) access, much less memory
;; than a Clojure PersistentHashMap for sequential integer keys
;; ============================================================

(defn- mk-indexed-table
  "Create an ArrayList-backed indexed table with an optional initial entry."
  ([] (ArrayList.))
  ([init-idx init-val]
   (let [^ArrayList al (ArrayList. 1024)]
     ;; Pad up to init-idx
     (dotimes [_ init-idx] (.add al nil))
     (.add al init-val)
     al)))

(defn- table-set! [^ArrayList table idx val]
  ;; Extend if needed
  (while (<= (.size table) idx)
    (.add table nil))
  (.set table idx val))

;; ============================================================
;; Parser state
;; ============================================================

(defn mk-parser-state []
  (let [names  (mk-indexed-table 0 (name/anonymous))
        levels (mk-indexed-table 0 lvl/zero)]
    {:names  names                                   ;; index -> Name
     :levels levels                                  ;; index -> Level
     :exprs  (ExprStore. names levels)               ;; file-backed expr store
     :decls  []                     ;; accumulated declarations
     :meta   nil}))                 ;; metadata from first line

;; ============================================================
;; Name resolution
;; ============================================================

(defn- resolve-name [st idx]
  (let [^ArrayList names (:names st)]
    (if (and (>= idx 0) (< idx (.size names)))
      (.get names idx)  ;; nil is valid (anonymous name)
      (throw (ex-info (str "Unknown name index: " idx) {:idx idx})))))

(defn- resolve-level [st idx]
  (let [^ArrayList levels (:levels st)]
    (if (and (>= idx 0) (< idx (.size levels)))
      (let [v (.get levels idx)]
        (if (some? v)
          v
          (throw (ex-info (str "Unknown level index: " idx) {:idx idx}))))
      (throw (ex-info (str "Unknown level index: " idx) {:idx idx})))))

(defn- resolve-expr [st idx]
  (.resolve ^ExprStore (:exprs st) (int idx)))

;; ============================================================
;; Binder info parsing
;; ============================================================

(defn- parse-binder-info [s]
  (case s
    "default" :default
    "implicit" :implicit
    "strictImplicit" :strict-implicit
    "instImplicit" :inst-implicit
    :default))

;; ============================================================
;; Line parsers
;; ============================================================

(defn- json-value-end
  "The index just past the JSON value starting at `i` in `s` (strings, objects, arrays and
   scalars; escapes and nesting respected)."
  ^long [^String s ^long i]
  (let [n (.length s)]
    (loop [j i depth 0 in-str false esc false]
      (when (>= j n) (throw (ex-info "Truncated JSON value in an mdata record" {})))
      (let [c (.charAt s j)]
        (cond
          in-str (cond esc (recur (inc j) depth true false)
                       (= c \\) (recur (inc j) depth true true)
                       (= c \") (if (zero? depth) (inc j) (recur (inc j) depth false false))
                       :else (recur (inc j) depth true false))
          (= c \") (recur (inc j) depth true false)
          (#{\{ \[} c) (recur (inc j) (inc depth) false false)
          (#{\} \]} c) (if (= 1 depth) (inc j) (recur (inc j) (dec depth) false false))
          (and (zero? depth) (#{\, \} \] \space} c)) j
          :else (recur (inc j) depth false false))))))

(defn- ordered-members
  "The members of the JSON object starting at `i` in `s`, as [key value] pairs in the order
   they are written (a Clojure map read from JSON keeps no order past eight keys)."
  [^String s ^long i]
  (let [skip-ws (fn [^long j] (loop [j j] (if (Character/isWhitespace (.charAt s j)) (recur (inc j)) j)))]
    (loop [j (skip-ws (inc i)) out []]
      (if (= \} (.charAt s j))
        out
        (let [k-end (json-value-end s j)
              k (json/read-str (subs s j k-end))
              v-start (skip-ws (inc (skip-ws k-end)))          ; past the colon
              v-end (json-value-end s v-start)
              v (json/read-str (subs s v-start v-end))
              j' (skip-ws v-end)
              out (conj out [k v])]
          (if (= \, (.charAt s j'))
            (recur (skip-ws (inc j')) out)
            out))))))

(defn- read-record
  "One NDJSON record. An mdata record keeps its line, so its KVMap is read in written order."
  [^String line]
  (let [obj (json/read-str line)]
    (if (contains? obj "mdata") (assoc obj ::line line) obj)))

(defn- mdata-entries
  "The exported KVMap of an mdata record in written order (lean4export writes the KVMap as a
   JSON object; fidelity is to that exported payload)."
  [obj]
  (let [line ^String (::line obj)
        at (when line (.indexOf line "\"data\""))]
    (if (and at (>= at 0))
      (let [colon (.indexOf line ":" (int (+ at 6)))
            start (loop [j (inc colon)] (if (Character/isWhitespace (.charAt line j)) (recur (inc j)) j))]
        (ordered-members line start))
      (vec (get-in obj ["mdata" "data"])))))

(defn- parse-name-line [st obj]
  (let [idx (get obj "in")]
    (cond
      (contains? obj "str")
      (let [data (get obj "str")
            pre (resolve-name st (get data "pre"))
            s (get data "str")]
        (table-set! (:names st) idx (name/mk-str pre s))
        st)

      (contains? obj "num")
      (let [data (get obj "num")
            pre (resolve-name st (get data "pre"))
            i (get data "i")]
        (table-set! (:names st) idx (name/mk-num pre i))
        st)

      :else (throw (ex-info "Unknown name variant" {:obj obj})))))

(defn- parse-level-line [st obj]
  (let [idx (get obj "il")]
    (cond
      (contains? obj "succ")
      (do (table-set! (:levels st) idx (lvl/succ (resolve-level st (get obj "succ"))))
          st)

      (contains? obj "max")
      (let [[a b] (get obj "max")]
        ;; raw, as Lean's environment holds it: the kernel normalizes only when it compares
        ;; (is_equivalent), and check_level must see every parameter the export names
        (table-set! (:levels st) idx (Level/maxRaw (resolve-level st a) (resolve-level st b)))
        st)

      (contains? obj "imax")
      (let [[a b] (get obj "imax")]
        (table-set! (:levels st) idx (Level/imaxRaw (resolve-level st a) (resolve-level st b)))
        st)

      (contains? obj "param")
      (do (table-set! (:levels st) idx (lvl/param (resolve-name st (get obj "param"))))
          st)

      :else (throw (ex-info "Unknown level variant" {:obj obj})))))

(defn- parse-expr-line [st obj]
  (let [idx (int (get obj "ie"))
        ^ExprStore exprs (:exprs st)]
    (cond
      (contains? obj "bvar")
      (do (.storeBvar exprs idx (long (get obj "bvar"))) st)

      (contains? obj "sort")
      (do (.storeSort exprs idx (int (get obj "sort"))) st)

      (contains? obj "const")
      (let [data (get obj "const")
            us (get data "us")
            level-ids (int-array (count us) (map int us))]
        (.storeConst exprs idx (int (get data "name")) level-ids)
        st)

      (contains? obj "app")
      (let [data (get obj "app")]
        (.storeApp exprs idx (int (get data "fn")) (int (get data "arg")))
        st)

      (contains? obj "lam")
      (let [data (get obj "lam")]
        (.storeLam exprs idx
                   (ExprStore/binderInfoToByte (parse-binder-info (get data "binderInfo")))
                   (int (get data "name"))
                   (int (get data "type"))
                   (int (get data "body")))
        st)

      (contains? obj "forallE")
      (let [data (get obj "forallE")]
        (.storeForall exprs idx
                      (ExprStore/binderInfoToByte (parse-binder-info (get data "binderInfo")))
                      (int (get data "name"))
                      (int (get data "type"))
                      (int (get data "body")))
        st)

      (contains? obj "letE")
      (let [data (get obj "letE")]
        (.storeLet exprs idx
                   (int (get data "name"))
                   (int (get data "type"))
                   (int (get data "value"))
                   (int (get data "body"))
                   (let [nd (get data "nondep" false)]
                     ;; a JSON boolean: the string "false" is not false
                     (when-not (boolean? nd)
                       (throw (ex-info "letE nondep must be a JSON boolean" {:nondep nd})))
                     nd))
        st)

      (contains? obj "proj")
      (let [data (get obj "proj")]
        (.storeProj exprs idx
                    (int (get data "typeName"))
                    (let [i (get data "idx")]
                      ;; Lean's Nat: a fraction or a negative number is not coerced to a field
                      (when-not (and (integer? i) (<= 0 i Integer/MAX_VALUE))
                        (throw (ex-info "Invalid projection index" {:idx i})))
                      (int i))
                    (int (get data "struct")))
        st)

      (contains? obj "natVal")
      (do (.storeLitNat exprs idx (biginteger (get obj "natVal"))) st)

      (contains? obj "strVal")
      (do (.storeLitStr exprs idx (get obj "strVal")) st)

      (contains? obj "mdata")
      (let [data (get obj "mdata")]
        ;; the KVMap in export order; lean4export renders each DataValue as a string
        (.storeMdata exprs idx (int (get data "expr"))
                     (into-array String (mapcat (fn [[k v]] [(str k) (if (string? v) v (json/write-str v))])
                                                (mdata-entries obj))))
        st)

      :else (throw (ex-info "Unknown expr variant" {:obj obj})))))

;; ============================================================
;; Declaration parsers
;; ============================================================

(defn- parse-level-params [st params]
  (mapv #(resolve-name st %) params))

(defn- parse-hints [h]
  (cond
    (= h "opaque") :opaque
    (= h "abbrev") :abbrev
    (map? h) {:regular (get h "regular")}
    :else :opaque))

(defn- parse-safety [s]
  (case s
    "safe" :safe
    "unsafe" :unsafe
    "partial" :partial
    nil :safe
    (throw (ex-info "unknown definition safety in export" {:safety s}))))

(defn- parse-axiom [st obj]
  (env/mk-axiom
   (resolve-name st (get obj "name"))
   (parse-level-params st (get obj "levelParams"))
   (resolve-expr st (get obj "type"))
   :unsafe? (get obj "isUnsafe" false)))

(defn- parse-def [st obj]
  (env/mk-def
   (resolve-name st (get obj "name"))
   (parse-level-params st (get obj "levelParams"))
   (resolve-expr st (get obj "type"))
   (resolve-expr st (get obj "value"))
   :hints (parse-hints (get obj "hints"))
   :safety (parse-safety (get obj "safety"))
   :all (mapv #(resolve-name st %) (get obj "all"))))

(defn- parse-thm [st obj]
  (env/mk-thm
   (resolve-name st (get obj "name"))
   (parse-level-params st (get obj "levelParams"))
   (resolve-expr st (get obj "type"))
   (resolve-expr st (get obj "value"))
   :all (mapv #(resolve-name st %) (get obj "all"))))

(defn- parse-opaque [st obj]
  (env/mk-opaque
   (resolve-name st (get obj "name"))
   (parse-level-params st (get obj "levelParams"))
   (resolve-expr st (get obj "type"))
   (resolve-expr st (get obj "value"))
   :all (mapv #(resolve-name st %) (get obj "all"))
   :unsafe? (get obj "isUnsafe" false)))

(defn- parse-quot [st obj]
  (env/mk-quot
   (resolve-name st (get obj "name"))
   (parse-level-params st (get obj "levelParams"))
   (resolve-expr st (get obj "type"))
   (keyword (get obj "kind"))))

(defn- parse-recursor-rule [st obj]
  (env/mk-recursor-rule
   (resolve-name st (get obj "ctor"))
   (get obj "nfields")
   (resolve-expr st (get obj "rhs"))))

(defn- check-nonempty-block!
  "An inductive record with no types, constructors or recursors would vanish when flattened,
   escaping the kernel's at-least-one-type check (Lean: invalid empty (mutual) inductive
   datatype declaration)."
  [types ctors recs]
  (when (and (empty? types) (empty? ctors) (empty? recs))
    (throw (ex-info "invalid empty (mutual) inductive datatype declaration, it must contain at least one inductive type" {}))))

(defn- parse-inductive [st obj]
  (let [types-raw (get obj "types" (get obj "inductiveVals" []))
        ctors-raw (get obj "ctors" (get obj "constructorVals" []))
        recs-raw (get obj "recs" (get obj "recursorVals" []))
        _ (check-nonempty-block! types-raw ctors-raw recs-raw)
        decls (atom [])]
    ;; Parse inductive types
    (doseq [t types-raw]
      (swap! decls conj
             (env/mk-induct
              (resolve-name st (get t "name"))
              (parse-level-params st (get t "levelParams"))
              (resolve-expr st (get t "type"))
              :num-params (get t "numParams")
              :num-indices (get t "numIndices")
              :all (mapv #(resolve-name st %) (get t "all"))
              :ctors (mapv #(resolve-name st %) (get t "ctors"))
              :num-nested (get t "numNested" 0)
              :rec? (get t "isRec" false)
              :reflexive? (get t "isReflexive" false)
              :unsafe? (get t "isUnsafe" false))))
    ;; Parse constructors
    (doseq [c ctors-raw]
      (swap! decls conj
             (env/mk-ctor
              (resolve-name st (get c "name"))
              (parse-level-params st (get c "levelParams"))
              (resolve-expr st (get c "type"))
              (resolve-name st (get c "induct"))
              (get c "cidx")
              (get c "numParams")
              (get c "numFields")
              :unsafe? (get c "isUnsafe" false))))
    ;; Parse recursors — sort by name suffix so rec comes before rec_1, rec_2, etc.
    ;; This ensures nested recursors are added to env in order during replay,
    ;; which is required for rule validation (computing minor index offsets).
    (let [sorted-recs (sort-by (fn [r]
                                 (let [n (str (resolve-name st (get r "name")))]
                                   (if-let [m (re-find #"rec_(\d+)$" n)]
                                     (Long/parseLong (second m))
                                     0)))
                               recs-raw)]
      (doseq [r sorted-recs]
        (swap! decls conj
               (env/mk-recursor
                (resolve-name st (get r "name"))
                (parse-level-params st (get r "levelParams"))
                (resolve-expr st (get r "type"))
                :all (mapv #(resolve-name st %) (get r "all"))
                :num-params (get r "numParams")
                :num-indices (get r "numIndices")
                :num-motives (get r "numMotives")
                :num-minors (get r "numMinors")
                :rules (mapv #(parse-recursor-rule st %) (get r "rules"))
                :k? (get r "k" false)
                :unsafe? (get r "isUnsafe" false)))))
    @decls))

(defn- parse-decl-line [st obj]
  (cond
    (contains? obj "axiom")
    (update st :decls conj (parse-axiom st (get obj "axiom")))

    (contains? obj "def")
    (let [d (get obj "def")]
      ;; Can be object or array (format evolution)
      (if (vector? d)
        (reduce (fn [st' x] (update st' :decls conj (parse-def st' x))) st d)
        (update st :decls conj (parse-def st d))))

    (contains? obj "thm")
    (let [d (get obj "thm")]
      (if (vector? d)
        (reduce (fn [st' x] (update st' :decls conj (parse-thm st' x))) st d)
        (update st :decls conj (parse-thm st d))))

    (contains? obj "opaque")
    (update st :decls conj (parse-opaque st (get obj "opaque")))

    (contains? obj "quot")
    (update st :decls conj (parse-quot st (get obj "quot")))

    (contains? obj "inductive")
    (let [decls (parse-inductive st (get obj "inductive"))]
      (update st :decls into decls))

    :else (throw (ex-info (str "Unknown export record: " (pr-str (keys obj)))
                          {:keys (keys obj)}))))

;; ============================================================
;; Line dispatch
;; ============================================================

(def supported-format-versions #{"3.0.0" "3.1.0"})

(defn- parse-meta [st metadata]
  (let [version (get-in metadata ["format" "version"])]
    (when-not (contains? supported-format-versions version)
      (throw (ex-info "Unsupported lean4export format version"
                      {:kind :unsupported-export-format :version version
                       :supported supported-format-versions})))
    (assoc st :meta metadata)))

(defn- parse-line [st obj]
  (cond
    (contains? obj "meta") (parse-meta st (get obj "meta"))
    (contains? obj "in")   (parse-name-line st obj)
    (contains? obj "il")   (parse-level-line st obj)
    (contains? obj "ie")   (parse-expr-line st obj)
    :else                  (parse-decl-line st obj)))

;; ============================================================
;; Raw declaration parsers — emit CI-shells with expr IDs
;; ============================================================

(defn- parse-axiom-raw [st obj]
  {:tag 0
   :name (resolve-name st (get obj "name"))
   :lps (parse-level-params st (get obj "levelParams"))
   :type-id (get obj "type")
   :unsafe? (get obj "isUnsafe" false)})

(defn- parse-def-raw [st obj]
  {:tag 1
   :name (resolve-name st (get obj "name"))
   :lps (parse-level-params st (get obj "levelParams"))
   :type-id (get obj "type")
   :value-id (get obj "value")
   :hints (parse-hints (get obj "hints"))
   :safety (parse-safety (get obj "safety"))
   :all (mapv #(resolve-name st %) (get obj "all"))})

(defn- parse-thm-raw [st obj]
  {:tag 2
   :name (resolve-name st (get obj "name"))
   :lps (parse-level-params st (get obj "levelParams"))
   :type-id (get obj "type")
   :value-id (get obj "value")
   :all (mapv #(resolve-name st %) (get obj "all"))})

(defn- parse-opaque-raw [st obj]
  {:tag 3
   :name (resolve-name st (get obj "name"))
   :lps (parse-level-params st (get obj "levelParams"))
   :type-id (get obj "type")
   :value-id (get obj "value")
   :all (mapv #(resolve-name st %) (get obj "all"))
   :unsafe? (get obj "isUnsafe" false)})

(defn- parse-quot-raw [st obj]
  {:tag 4
   :name (resolve-name st (get obj "name"))
   :lps (parse-level-params st (get obj "levelParams"))
   :type-id (get obj "type")
   :quot-kind (keyword (get obj "kind"))})

(defn- parse-recursor-rule-raw [st obj]
  {:ctor (resolve-name st (get obj "ctor"))
   :nfields (get obj "nfields")
   :rhs-id (get obj "rhs")})

(defn- parse-inductive-raw [st obj]
  (let [types-raw (get obj "types" (get obj "inductiveVals" []))
        ctors-raw (get obj "ctors" (get obj "constructorVals" []))
        recs-raw (get obj "recs" (get obj "recursorVals" []))
        _ (check-nonempty-block! types-raw ctors-raw recs-raw)
        decls (atom [])]
    ;; Parse inductive types
    (doseq [t types-raw]
      (swap! decls conj
             {:tag 5
              :name (resolve-name st (get t "name"))
              :lps (parse-level-params st (get t "levelParams"))
              :type-id (get t "type")
              :num-params (get t "numParams")
              :num-indices (get t "numIndices")
              :all (mapv #(resolve-name st %) (get t "all"))
              :ctors (mapv #(resolve-name st %) (get t "ctors"))
              :num-nested (get t "numNested" 0)
              :is-rec (get t "isRec" false)
              :is-reflexive (get t "isReflexive" false)
              :is-unsafe (get t "isUnsafe" false)}))
    ;; Parse constructors
    (doseq [c ctors-raw]
      (swap! decls conj
             {:tag 6
              :name (resolve-name st (get c "name"))
              :lps (parse-level-params st (get c "levelParams"))
              :type-id (get c "type")
              :induct-name (resolve-name st (get c "induct"))
              :cidx (get c "cidx")
              :num-params (get c "numParams")
              :num-fields (get c "numFields")
              :is-unsafe (get c "isUnsafe" false)}))
    ;; Parse recursors — sorted by suffix (rec before rec_1 before rec_2)
    (let [sorted-recs (sort-by (fn [r]
                                 (let [n (str (resolve-name st (get r "name")))]
                                   (if-let [m (re-find #"rec_(\d+)$" n)]
                                     (Long/parseLong (second m))
                                     0)))
                               recs-raw)]
      (doseq [r sorted-recs]
        (swap! decls conj
               {:tag 7
                :name (resolve-name st (get r "name"))
                :lps (parse-level-params st (get r "levelParams"))
                :type-id (get r "type")
                :all (mapv #(resolve-name st %) (get r "all"))
                :num-params (get r "numParams")
                :num-indices (get r "numIndices")
                :num-motives (get r "numMotives")
                :num-minors (get r "numMinors")
                :rules (mapv #(parse-recursor-rule-raw st %) (get r "rules"))
                :is-k (get r "k" false)
                :is-unsafe (get r "isUnsafe" false)})))
    @decls))

(defn- parse-decl-line-raw [st obj]
  (cond
    (contains? obj "axiom")
    (update st :decls conj (parse-axiom-raw st (get obj "axiom")))

    (contains? obj "def")
    (let [d (get obj "def")]
      (if (vector? d)
        (reduce (fn [st' x] (update st' :decls conj (parse-def-raw st' x))) st d)
        (update st :decls conj (parse-def-raw st d))))

    (contains? obj "thm")
    (let [d (get obj "thm")]
      (if (vector? d)
        (reduce (fn [st' x] (update st' :decls conj (parse-thm-raw st' x))) st d)
        (update st :decls conj (parse-thm-raw st d))))

    (contains? obj "opaque")
    (update st :decls conj (parse-opaque-raw st (get obj "opaque")))

    (contains? obj "quot")
    (update st :decls conj (parse-quot-raw st (get obj "quot")))

    (contains? obj "inductive")
    (let [decls (parse-inductive-raw st (get obj "inductive"))]
      (update st :decls into decls))

    :else (throw (ex-info (str "Unknown export record: " (pr-str (keys obj)))
                          {:keys (keys obj)}))))

(defn- parse-line-raw [st obj]
  (cond
    (contains? obj "meta") (parse-meta st (get obj "meta"))
    (contains? obj "in")   (parse-name-line st obj)
    (contains? obj "il")   (parse-level-line st obj)
    (contains? obj "ie")   (parse-expr-line st obj)
    :else                  (parse-decl-line-raw st obj)))

;; ============================================================
;; Public API
;; ============================================================

(defn- close-after-failure!
  [state ^Throwable failure]
  (try
    (.close ^java.io.Closeable (:exprs state))
    (catch Throwable cleanup
      (when-not (identical? failure cleanup) (.addSuppressed failure cleanup)))))

(defn- parse-string* [text initial parse-record before-line]
  (try
    (reduce (fn [st raw-line]
              (before-line raw-line)
              (let [line (clojure.string/trim raw-line)]
                (if (empty? line) st (parse-record st (read-record line)))))
            initial (clojure.string/split-lines text))
    (catch Throwable failure
      (close-after-failure! initial failure)
      (throw failure))))

(defn with-parser-state
  "Consume a successful caller-owned parser state, then close its expression
   store exactly once. f receives the state and must return detached values,
   not the store or lazy work needing it. On failure, cleanup errors are
   suppressed on the original Throwable; a close failure after success throws."
  [state f]
  (let [result (try
                 (f state)
                 (catch Throwable failure
                   (close-after-failure! state failure)
                   (throw failure)))]
    (.close ^java.io.Closeable (:exprs state))
    result))

(defn parse-ndjson-string
  "Parse a lean4export NDJSON string. Returns state with caller-owned :exprs
   (ExprStore); close it after use. Parsing failures close the allocated store."
  [text]
  (parse-string* text (mk-parser-state) parse-line (constantly nil)))

(defn parse-ndjson-string-raw
  "Parse raw CI shells without ordinary Expr resolution. Retain original
   inductive-record boundaries as :inductive-groups ranges/counts. Successful
   callers own :exprs and must close it; parse/guard failures close it here.
   Optional trusted :before-line!/:before-record! hooks gate input/index volume
   before JSON decoding and record handling respectively. This reuses the same
   Name/Level/ExprStore decoder as existing import infrastructure, not a general
   untrusted-file decoder."
  ([text] (parse-ndjson-string-raw text {}))
  ([text {:keys [before-line! before-record!]
          :or {before-line! (constantly nil) before-record! (constantly nil)}}]
   (when-not (and (ifn? before-line!) (ifn? before-record!))
     (throw (ex-info "Invalid raw parser guards" {})))
   (parse-string*
    text (assoc (mk-parser-state) :inductive-groups [])
    (fn [state record]
      (before-record! record)
      (let [start (count (:decls state))
            parsed (parse-line-raw state record)]
        (if-let [group (get record "inductive")]
          (update parsed :inductive-groups conj
                  {:start start :end (count (:decls parsed))
                   :head-count (count (get group "types" (get group "inductiveVals" [])))
                   :ctor-count (count (get group "ctors" (get group "constructorVals" [])))
                   :recursor-count (count (get group "recs" (get group "recursorVals" [])))})
          parsed)))
    before-line!)))

(defn parse-ndjson-file
  "Parse an NDJSON file (anything clojure.java.io/reader opens, e.g. an InputStream).
   Successful state contains caller-owned :exprs;
   parsing failures close the allocated ExprStore."
  [path]
  (let [initial (mk-parser-state)]
    (try
      (with-open [reader (io/reader path)]
        (reduce (fn [state line]
                  (let [line (clojure.string/trim line)]
                    (if (empty? line) state (parse-line state (read-record line)))))
                initial (line-seq reader)))
      (catch Throwable failure
        (close-after-failure! initial failure)
        (throw failure)))))

(defn parse-ndjson-file-streaming
  "Parse a lean4export NDJSON file, calling decl-fn on each declaration.
   decl-fn receives [state decl] and returns updated state.
   This avoids holding all declarations in memory.
   Returns {:final-state state :parser-meta meta}."
  [path init-state decl-fn]
  (with-open [rdr (io/reader path)]
    (let [parser-st (atom (mk-parser-state))]
      ;; parse-line retains the same expression-store owner in every state.
      (with-parser-state
        @parser-st
        (fn [_]
          (loop [state init-state
                 lines (line-seq rdr)]
            (if-let [line (first lines)]
              (let [line (clojure.string/trim line)]
                (if (empty? line)
                  (recur state (next lines))
                  (let [obj (read-record line)
                        old-decl-count (count (:decls @parser-st))]
                    (swap! parser-st parse-line obj)
                    (let [new-decls (:decls @parser-st)
                          new-state (if (> (count new-decls) old-decl-count)
                                      ;; New declarations emitted — process them
                                      (let [fresh (subvec new-decls old-decl-count)]
                                        (swap! parser-st assoc :decls []) ;; clear to save memory
                                        (reduce decl-fn state fresh))
                                      state)]
                      (recur new-state (next lines))))))
              {:final-state state
               :parser-meta (:meta @parser-st)})))))))

(defn parse-ndjson-file-streaming-raw
  "Parse a lean4export NDJSON file, calling decl-fn on each CI-shell.
   CI-shells contain expression IDs instead of resolved Expr objects.
   decl-fn receives [state ci-shell] and returns updated state.
   Returns {:final-state state :parser-state parser-state :parser-meta meta}.
   The parser-state contains caller-owned :exprs (ExprStore), :names, :levels
   for bulk export. Close :exprs after successful use; parse/callback failures
   close it before rethrowing, because no parser-state is returned."
  [path init-state decl-fn]
  (let [parser-st (atom (mk-parser-state))]
    (try
      (with-open [rdr (io/reader path)]
        (loop [state init-state
               lines (line-seq rdr)]
          (if-let [line (first lines)]
            (let [line (clojure.string/trim line)]
              (if (empty? line)
                (recur state (next lines))
                (let [obj (read-record line)
                      old-decl-count (count (:decls @parser-st))]
                  (swap! parser-st parse-line-raw obj)
                  (let [new-decls (:decls @parser-st)
                        new-state (if (> (count new-decls) old-decl-count)
                                    (let [fresh (subvec new-decls old-decl-count)]
                                      (swap! parser-st assoc :decls [])
                                      (reduce decl-fn state fresh))
                                    state)]
                    (recur new-state (next lines))))))
            {:final-state state
             :parser-state @parser-st
             :parser-meta (:meta @parser-st)})))
      (catch Throwable failure
        (close-after-failure! @parser-st failure)
        (throw failure)))))

(defn build-env
  "Build a kernel environment from parsed declarations.
   Does NOT type-check — just adds declarations in order."
  [decls]
  (reduce (fn [env ci]
            (try
              (env/add-constant env ci)
              (catch Exception ex
                (println "Warning: skipping" (.name ^ansatz.kernel.ConstantInfo ci) "-" (.getMessage ex))
                env)))
          (env/empty-env)
          decls))

(defn load-ndjson
  "Parse an NDJSON file and build an environment (without type-checking)."
  [path]
  (with-parser-state
    (parse-ndjson-file path)
    (fn [st]
      {:env (build-env (:decls st))
       :meta (:meta st)
       :num-names (.size ^ArrayList (:names st))
       :num-levels (.size ^ArrayList (:levels st))
       :num-exprs (.size ^ExprStore (:exprs st))
       :num-decls (count (:decls st))})))
