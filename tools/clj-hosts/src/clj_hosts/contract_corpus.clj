(ns clj-hosts.contract-corpus
  "Generate corpus files from Ansatz's two Clojure contracts (run with bb, see bb.edn):

     corpus/80-contract-model.cljc  from src/ansatz/clj_model/contract.clj (CljM: forms over
                                    EDN generator kinds :int :num :any :coll :map …)
     corpus/81-contract-dsl.cljc    from src/ansatz/clj_contract.clj (the a/defn contract:
                                    forms over Lean types Nat Int Float String (List T) …)

   The row files are read as data (nothing in Ansatz is loaded). Each row becomes up to
   `per-row` probes `((fn [params…] FORM) args…)`: the args are edge values of the row's
   kinds/types — the same edges ansatz.clj-check uses (`edn-edges`, `edges`), written as
   source text so each host reads them itself — taken at evenly spaced points of the
   cartesian product of the edges. Calling through a fn passes boxed arguments, as the
   contract's own differential check does."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]))

(def per-row 12)

;; ── edge values as source text (ansatz.clj-check/edn-edges and /edges) ─────────────────────

(def long-edges ["0" "1" "-1" "2" "7" "-7" "9223372036854775807" "-9223372036854775808"])
(def double-edges ["0.0" "-0.0" "1.5" "-2.0" "##NaN" "##Inf"])
(def string-edges ["\"\"" "\"a\"" "\"ab\"" "\"😀\"" "\" \\t\"" "\"Ab/c\""])
(def keyword-edges [":a" ":b" ":c" ":ns/k"])
(def big-map "(zipmap (map (fn [i] (keyword (str \"k\" i))) (range 10)) (range 10))")

(def coll-edges ["nil" "[]" "()" "{}" "#{}" "[1 2]" "'(1 2)" "{:a 1}" "#{1 2}" "(map inc [0 1])"])

(def edn-edges
  {:double double-edges
   :ints ["nil" "[]" "()" "[1 2 3]" "'(3 1 2)" "[2 2 1]" "[9223372036854775807 1]" "#{1 2 3}" "#{}"
          "(map inc [0 1 2])" "(range 3)" "[-1]"]
   :kmap ["{}" "{:a 1}" "{:a 1 :b 2}" "{:b 2 :a 1 :c 3}" "{:a 9223372036854775807 :b 1}" big-map]
   :mixmap ["{}" "{:b 2 :a 1 :c 3}" "(zipmap [:i :h :g :f :e :d :c :b :a] (range 9))" big-map
            "(zipmap (map (fn [i] (keyword (str (char (+ 97 i))))) (range 12)) (range 12))"]
   :seqable (into coll-edges ["\"\"" "\"ab\"" "\"😀\"" "[1 2 3]" "#{:a :b :c}" big-map])
   :int long-edges
   :nat ["0" "1" "2" "7" "9223372036854775807"]
   :num (into long-edges double-edges)
   :bool ["false" "true"]
   :string string-edges
   :key (into keyword-edges ["0" "1" "\"a\"" "nil"])
   :map ["{}" "{:a 1}" "{:a 1 :b 2}" "{:a 9223372036854775807 :b 1}" "{:a \"x\" :b 1}" "(hash-map :a 1 :b 2)" big-map]
   :coll coll-edges
   :value ["nil" "{:a 1 :b 2}" "{:a 1}" "{:a 9223372036854775807 :b 1}" "{:a -3 :b 1.5}" "{:a \"x\" :b 1}" "{}"
           "[1 2]" "{:b 2 :a 1 :c [1]}" "true" "3" "\"s\"" ":k" "#{1}"]
   :any ["nil" "true" "false" "0" "1" "-1" "9223372036854775807" "-9223372036854775808" "0.0" "-0.0" "1.5"
         "##NaN" "\"\"" "\"😀\"" ":a" ":ns/k" "'sym" "\\a" "()" "'(1 2)" "[]" "[1 2]" "{}" "{:a 1 :b 2}"
         "(hash-map :a 1 :b 2)" big-map "#{}" "#{1 2}" "(map inc [0 1])"]})

(declare type-edges)

(defn- list-edges [es]
  (into ["[]" (str "[" (first es) "]")]
        (when (second es)
          [(str "[" (second es) " " (first es) "]") (str "[" (first es) " " (second es) " " (first es) "]")])))

(defn type-edges
  "Edges of a DSL parameter type (ansatz.clj-check/edges), or nil for a type without a
   Clojure spelling here."
  [t]
  (if (seq? t)
    (case (first t)
      List (some-> (type-edges (second t)) list-edges)
      Option (some->> (type-edges (second t)) (take 3) (into ["nil"]))
      Prod (let [a (type-edges (nth t 1)) b (type-edges (nth t 2))]
             (when (and a b) (vec (for [x (take 3 a) y (take 3 b)] (str "[" x " " y "]")))))
      nil)
    (case t
      Nat ["0" "1" "2" "3" "7"]
      Int ["0" "1" "-1" "2" "-2" "7" "-7"]
      Float ["0.0" "-0.0" "1.0" "-1.0" "2.0" "-2.0" "2.5" "-7.5" "7.0" "0.1" "##NaN" "##Inf" "##-Inf"]
      Bool ["false" "true"]
      String ["\"\"" "\"a\"" "\"ab\"" "\"b\""]
      ;; the row setup's (structure CcPoint [] (x Nat) (y Nat)) runs as a map with :x and :y
      CcPoint ["{:x 0 :y 0}" "{:x 1 :y 2}" "{:x 7 :y 3}"]
      nil)))

;; ── reading the row tables as data ───────────────────────────────────────────────────────

(defn- unquote-form [x] (if (and (seq? x) (= 'quote (first x))) (second x) x))

(defn read-rows
  "The literal row maps of `(def rows [...])` in a source file, unevaluated."
  [path]
  (with-open [r (java.io.PushbackReader. (io/reader path))]
    (let [eof (Object.)]
      (loop []
        (let [f (read {:eof eof :read-cond :allow} r)]
          (cond (identical? f eof) (throw (ex-info "no (def rows …)" {:path path}))
                (and (seq? f) (= 'def (first f)) (= 'rows (second f))) (nth f 2)
                :else (recur)))))))

(defn- spread
  "Up to n tuples at evenly spaced indices of the cartesian product of `edge-lists`."
  [edge-lists n]
  (let [sizes (mapv count edge-lists)
        total (reduce * 1 sizes)
        decode (fn [idx] (loop [i (dec (count sizes)) idx idx acc ()]
                           (if (neg? i) (vec acc)
                               (recur (dec i) (quot idx (sizes i)) (cons (nth (edge-lists i) (rem idx (sizes i))) acc)))))]
    (if (<= total n)
      (mapv decode (range total))
      (vec (distinct (map #(decode (quot (* % total) n)) (range n)))))))

(defn- form-text [form] (binding [*print-meta* false *print-length* nil *print-level* nil] (pr-str form)))

(defn probes-for-row
  "Probe source lines for one row; `edges-of` maps a param kind/type to edge texts."
  [prefix edges-of {:keys [id params form] :as row}]
  (let [params (unquote-form params)
        form (unquote-form form)
        edge-lists (mapv (fn [[_ k]] (edges-of k)) params)]
    (if (some nil? edge-lists)
      [(str ";; skipped " id ": a parameter type without a Clojure spelling here")]
      (let [fn-text (str "(fn [" (str/join " " (map first params)) "] " (form-text form) ")")]
        (map-indexed (fn [i args]
                       (str "{:id " (keyword (str prefix "." (or (namespace id) "row") "." (name id)) (str "i" i))
                            " :row " id
                            " :form (" fn-text (when (seq args) (str " " (str/join " " args))) ")}"))
                     (spread edge-lists per-row))))))

(defn corpus-text [title source prefix edges-of rows]
  (str/join "\n"
            (concat [(str ";; GENERATED by clj-hosts.contract-corpus from " source " — do not edit by hand.")
                     (str ";; " title)
                     ";; Regenerate: (cd tools/clj-hosts && bb gen-contract)"
                     ""
                     (pr-str {:section (str "contract: " title) :predict nil})]
                    (mapcat (fn [row]
                              (cons (str ";; " (:id row) (when-let [n (:note row)] (str " — " n)))
                                    (probes-for-row prefix edges-of row)))
                            rows)
                    [""])))

(defn -main [& [repo-root]]
  (let [root (io/file (or repo-root "../.."))
        model (read-rows (io/file root "src/ansatz/clj_model/contract.clj"))
        dsl (read-rows (io/file root "src/ansatz/clj_contract.clj"))]
    (spit "corpus/80-contract-model.cljc"
          (corpus-text "the CljM model contract (ansatz.clj-model.contract/rows)"
                       "src/ansatz/clj_model/contract.clj" "cm" edn-edges model))
    (spit "corpus/81-contract-dsl.cljc"
          (corpus-text "the a/defn DSL contract (ansatz.clj-contract/rows)"
                       "src/ansatz/clj_contract.clj" "cd" type-edges dsl))
    (println "model rows" (count model) "dsl rows" (count dsl))))
