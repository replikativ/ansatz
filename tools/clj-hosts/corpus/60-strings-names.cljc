;; §3.2/§3.3 Characters, strings (UTF-16, non-BMP), keywords and symbols, str/pr-str.

{:section "3.2 characters" :predict :H}
{:id :char/first-of-string :form (first "ab")}
{:id :char/predicates :form [(char? (first "ab")) (string? (first "ab")) (char? \a) (string? \a)]}
{:id :char/eq-string :form [(= \a "a") (= (str \a) "a") (= (seq "ab") [\a \b]) (= (seq "ab") ["a" "b"])]}
{:id :char/str-of-chars :predict :S :form [(str \a \b) (apply str [\a \b]) (apply str (reverse "abc"))]}
{:id :char/int-of-char :form [(int \a) (int (first "a"))]}
{:id :char/char-fn :form [(char 97) (= (char 97) \a)]}
{:id :char/literals :form [\newline \space \tab \u00e9 \o101 \a]}
{:id :char/unicode-escape-in-code :predict nil :form [(char? \u00e9) (str \u00e9)]}
{:id :char/unicode-escape-read-string :predict nil :form (let [c (read-string "\\u00e9")] [(char? c) (symbol? c) (str c)])}
{:id :char/compare :form [(compare \a \b) (sort [\c \a \b]) (< (int \a) (int \b))]}
{:id :char/set-of-string :form (sort (set "abca"))}
{:id :char/case-char :predict nil :form (mapv (fn [c] (case c \a :a \b :b :other)) "abc")}

{:section "3.2 strings (UTF-16 on both hosts)" :predict :S}
{:id :str/count-non-bmp :form [(count "😀") (count "𝄞a") (count "é") (count "é")]}
{:id :str/subs-non-bmp :form [(subs "😀x" 2) (subs "a😀" 0 2)]}
{:id :str/subs-split-surrogate :note "a lone surrogate in the result" :form (subs "😀x" 1)}
{:id :str/seq-non-bmp :predict :H :form (seq "😀")}
{:id :str/reassemble :form (apply str (seq "a😀b"))}
{:id :str/reverse-non-bmp :form (clojure.string/reverse "a😀b")}
{:id :str/compare-utf16 :note "UTF-16 code-unit order: U+1F600 sorts before U+FFFF" :form (neg? (compare "😀" "￿"))}
{:id :str/subs-errors :predict nil :form (subs "abc" 2 1)}
{:id :str/subs-past-end :predict nil :form (subs "abc" 5)}
{:id :str/basic-fns :predict nil :form [(clojure.string/join ", " [1 2 3]) (clojure.string/upper-case "abc") (clojure.string/lower-case "ABC") (clojure.string/capitalize "aBC") (clojure.string/trim "  a ") (clojure.string/blank? " \t\n") (clojure.string/includes? "abc" "b") (clojure.string/starts-with? "abc" "ab") (clojure.string/index-of "abcb" "b") (clojure.string/last-index-of "abcb" "b")]}
{:id :str/split :predict nil :form [(clojure.string/split "a,b,,c,," #",") (clojure.string/split "a,b,c" #"," 2) (clojure.string/split "abc" #"") (clojure.string/split-lines "a\nb\r\nc")]}
{:id :str/replace :predict nil :form [(clojure.string/replace "aaa" "a" "b") (clojure.string/replace "a.b" "." "x") (clojure.string/replace "abc" #"b" "x") (clojure.string/replace-first "aaa" "a" "b")]}
{:id :str/replace-group-ref :predict nil :form (clojure.string/replace "abc" #"(b)" "[$1]")}
{:id :str/replace-dollar-zero :predict nil :form (clojure.string/replace "abc" #"b" "$0$0")}
{:id :str/replace-fn :predict nil :form (clojure.string/replace "a1b22" #"\d+" (fn [m] (str (count m))))}
{:id :str/regex :predict nil :form [(re-find #"\d+" "ab12c3") (re-seq #"\d" "a1b2") (re-matches #"a(b)?" "a") (re-find #"(a)(b)?" "a") (re-matches #"abc" "abcd")]}
{:id :str/regex-unicode :predict nil :form [(re-find #"." "😀") (count (re-find #"." "😀"))]}
{:id :str/trim-nbsp :predict nil :note "Java Character/isWhitespace excludes NBSP; JS trim removes it" :form (count (clojure.string/trim " a "))}
{:id :str/trim-em-space :predict nil :form (count (clojure.string/trim " a "))}
{:id :str/upper-sharp-s :predict nil :form (clojure.string/upper-case "ß")}
{:id :str/escape :predict nil :form (clojure.string/escape "a<b" {\< "&lt;"})}
{:id :str/format :predict nil :form (format "%d-%s" 1 "a")}
{:id :str/char-escapes :predict nil :form ["\u0000" "\t\n\"\\" "é"]}

{:section "3.2 str and pr-str of values" :predict nil}
{:id :strof/scalars :predict nil :form [(str nil) (str true) (str 1) (str :a) (str :a/b) (str (quote s)) (str "s")]}
{:id :strof/collections :form [(str [1 "a" :k]) (str (list 1 2)) (str {:a 1}) (str #{1}) (str ())]}
{:id :strof/lazy-seq :form (str (map inc [1 2]))}
{:id :strof/range :form (str (range 3))}
{:id :strof/char :form (str \a)}
{:id :strof/pr-str-coll :form [(pr-str [1 "a" \b :k nil]) (pr-str {:a "x"}) (pr-str (quote (quote a)))]}
{:id :strof/print-str :form [(print-str "a" \b) (println-str 1 "a")]}
{:id :strof/prn-output :form (do (prn [1 "a"]) (print "x" "y") (newline) :done)}
{:id :strof/namespaced-map-print :form (pr-str {:a/x 1 :a/y 2})}
{:id :strof/meta-print :form (binding [*print-meta* true] (pr-str (with-meta [1] {:m 1})))}

{:section "3.2 keywords and symbols" :predict nil}
{:id :name/basic :form [(name :a/b) (namespace :a/b) (namespace :a) (name (quote x/y)) (namespace (quote x/y)) (name "s")]}
{:id :name/keyword-of-char :note "the report's zipmap probe relies on this" :form [(keyword \a) (keyword (str \a))]}
{:id :name/keyword-ctor :form [(keyword "a") (keyword "a" "b") (keyword (quote a/b)) (keyword :k) (keyword 1) (keyword nil "a")]}
{:id :name/keyword-odd-strings :predict :U :form [(keyword "a b") (keyword "") (keyword "1") (name (keyword "a/b/c")) (namespace (keyword "a/b/c"))]}
{:id :name/symbol-ctor :form [(symbol "a") (symbol "a" "b") (symbol :k) (symbol (quote s)) (= (symbol "a/b") (quote a/b))]}
{:id :name/symbol-odd :predict :U :form [(symbol "a b") (namespace (symbol "a/b/c")) (name (symbol "/"))]}
{:id :name/predicates :form [(simple-keyword? :a) (qualified-keyword? :a/b) (simple-symbol? (quote a)) (qualified-symbol? (quote a/b)) (ident? :a)]}
{:id :name/invoke :form [(:a {:a 1}) (:a {:b 1} :default) ((quote a) {(quote a) 1}) (:a nil) (#{:a} :a) ({:a 1} :a)]}
{:id :name/keyword-get-non-map :form [(:a [1 2]) (:a 1) (:a "a")]}
{:id :name/find-keyword :predict nil :form [(some? (find-keyword "probe-never-interned-kw-xyz")) (some? (find-keyword "a"))]}
{:id :name/keyword-identical :predict :U :form (identical? (keyword "probe" "k") :probe/k)}
{:id :name/auto-gensym-sym :form (symbol? (quote x#))}
