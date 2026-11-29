(ns clj-hosts.norm
  "Host-neutral normalization of probe outcomes. Portable: loaded as source by JVM Clojure,
   babashka (SCI) and nbb (SCI), and compiled by ClojureScript.

   An outcome has two parts:
     :claim   what the probe *means*, compared across hosts and runs:
                {:v N}                                  returned the value N
                {:throws :ex-info :msg m :data N}       threw an ex-info
                {:throws :error}                        threw a host error (class is detail)
                {:throws :value :data N}                threw a non-error value (cljs)
                {:rejected true}                        the form did not compile/analyze
                {:timeout true}
              plus :out \"…\" when the probe printed to *out*.
     :detail  host-specific facts kept for inspection, never compared for classification:
              :printed (pr-str), :type, :class, :message, :phase, :warnings.

   The normal form N of a value is plain EDN whose only vectors are tags:
     nil true false \"string\" :kw sym
     [:int \"12\"] [:bigint \"12\"] [:ratio \"1/2\"] [:decimal \"1.5\"] [:double \"1.5\"] [:float \"1.5\"]
     [:char \"a\"] [:char-code 55357] [:utf16 [55357 56832]] (a string with a lone surrogate)
     [:kw \"a b\"] [:sym \"a b\"] (a keyword/symbol that would not print readably)
     [:vec [N…]] [:list [N…]] [:seq [N…]] [:seq [N…] :more] (a seq cut at max-seq elements)
     [:map [[K V]…]] [:set [N…]]   (sorted by the printed normal form: hash order is not compared)
     [:sorted-map [[K V]…]] [:sorted-set [N…]] (in their order) [:record \"Name\" [[K V]…]]
     [:fn] [:var \"ns/name\"] [:atom N] [:volatile N] [:regex \"src\"] [:object \"Type\"] …
   Doubles are rendered from the host's shortest round-trip digits into one canonical
   spelling, so 1e21 (JS \"1e+21\", Java \"1.0E21\") normalizes identically on both."
  (:require [clojure.string :as str]))

(def max-seq 1000)
(def max-nodes 50000)

(def ^:dynamic *nodes* nil)

(defn- tick! []
  (when *nodes*
    (when (neg? (vswap! *nodes* dec))
      (throw (ex-info "clj-hosts: result too large to normalize" {:clj-hosts/too-large true})))))

;; ── numbers ──────────────────────────────────────────────────────────────────────────────

(defn- parse-int [s]
  #?(:clj (Long/parseLong s) :cljs (js/parseInt s 10)))

(defn- render-digits
  "digits d1d2… (no leading/trailing zeros) with value 0.d1d2… × 10^point."
  [digits point]
  (let [e (dec point)
        n (count digits)]
    (if (and (<= -7 e) (< e 21))
      (cond (<= point 0) (str "0." (apply str (repeat (- point) "0")) digits)
            (>= point n) (str digits (apply str (repeat (- point n) "0")) ".0")
            :else (str (subs digits 0 point) "." (subs digits point)))
      (str (subs digits 0 1) "." (if (> n 1) (subs digits 1) "0") "E" e))))

(defn canon-float-string
  "Canonical spelling of a finite, nonzero, positive float from the host's string for it
   (Java \"1.0E-5\" / \"123.0\", JS \"1e-5\" / \"0.00001\" / \"1e+21\")."
  [s]
  (let [point-adjust (volatile! 0)
        [mant ex] (str/split s #"[eE]")
        ex (if ex (parse-int (str/replace ex "+" "")) 0)
        [ip fp] (str/split mant #"\.")
        digits (str ip fp)
        lead (count (take-while #(= \0 %) digits))
        digits (subs digits lead)
        point (- (+ (count ip) ex) lead)
        digits (str/replace digits #"0+$" "")
        ;; Java's Double.toString emits at least two digits ("4.9E-324") where the shortest
        ;; round-tripping form has one (JS "5e-324"): prefer one digit when it round-trips
        digits #?(:clj (if (= 2 (count digits))
                         (let [d (+ (- (int (first digits)) 48) (if (>= (- (int (second digits)) 48) 5) 1 0))
                               [one pt] (if (= d 10) ["1" (inc point)] [(str d) point])
                               candidate (str "0." one "E" pt)]
                           (if (= (Double/parseDouble candidate) (Double/parseDouble (str "0." digits "E" point)))
                             (if (= d 10) (do (vreset! point-adjust 1) one) one)
                             digits))
                         digits)
                   :cljs digits)
        point #?(:clj (+ point @point-adjust) :cljs point)]
    (render-digits digits point)))

(defn- neg-zero? [x]
  #?(:clj (and (or (instance? Double x) (instance? Float x)) (zero? (double x))
               (neg? (Math/copySign 1.0 (double x))))
     :cljs (and (zero? x) (neg? (/ 1 x)))))

(defn canon-double [x host-str]
  (cond (not (== x x)) "##NaN"
        (and (pos? x) (> x 1.7976931348623157E308)) "##Inf"
        (and (neg? x) (< x -1.7976931348623157E308)) "##-Inf"
        (neg-zero? x) "-0.0"
        (zero? x) "0.0"
        (neg? x) (str "-" (canon-float-string (subs host-str 1)))
        :else (canon-float-string host-str)))

(defn norm-number [x]
  #?(:clj (cond (or (instance? Long x) (instance? Integer x) (instance? Short x) (instance? Byte x))
                [:int (str x)]
                (or (instance? clojure.lang.BigInt x) (instance? java.math.BigInteger x)) [:bigint (str x)]
                (ratio? x) [:ratio (str x)]
                (decimal? x) [:decimal (str x)]
                (instance? Double x) [:double (canon-double x (str x))]
                (instance? Float x) [:float (canon-double x (str x))]
                :else [:number (str x)])
     ;; a JS number is an :int exactly when it is a safe integer (|x| <= 2^53 - 1), the range
     ;; where integer arithmetic on doubles is exact; anything else is a :double
     :cljs (if (and (js/Number.isSafeInteger x) (not (neg-zero? x)))
             [:int (str (js/BigInt x))]
             [:double (canon-double x (str x))])))

;; ── strings, chars, names ────────────────────────────────────────────────────────────────

(defn code-units [s]
  #?(:clj (mapv int s) :cljs (mapv #(.charCodeAt s %) (range (count s)))))

(defn- surrogate? [c] (<= 0xD800 c 0xDFFF))
(defn- high? [c] (<= 0xD800 c 0xDBFF))
(defn- low? [c] (<= 0xDC00 c 0xDFFF))

(defn well-formed-utf16? [s]
  (loop [cs (code-units s)]
    (if-let [[c & more] (seq cs)]
      (cond (not (surrogate? c)) (recur more)
            (and (high? c) (seq more) (low? (first more))) (recur (rest more))
            :else false)
      true)))

(defn norm-string [s]
  (if (well-formed-utf16? s) s [:utf16 (code-units s)]))

(defn norm-char [c]
  (let [n #?(:clj (int c) :cljs (.charCodeAt c 0))]
    (if (or (surrogate? n) (< n 32) (= n 127)) [:char-code n] [:char (str c)])))

(def ^:private readable-name #"[A-Za-z*+!_?<>=$%&][A-Za-z0-9*+!_?<>=$%&.'#-]*")

(defn- readable? [nm ns]
  (and (or (nil? ns) (re-matches readable-name ns))
       (re-matches readable-name nm)
       (not (str/ends-with? nm "."))))

(defn norm-keyword [k]
  (if (readable? (name k) (namespace k)) k [:kw (str (when (namespace k) (str (namespace k) "/")) (name k))]))

(defn norm-symbol [s]
  (if (or (readable? (name s) (namespace s)) (= "/" (name s)))
    s
    [:sym (str s)]))

;; ── host introspection ───────────────────────────────────────────────────────────────────

(defn type-name [x]
  #?(:clj (if (nil? x) "nil" (.getName (class x)))
     :cljs (cond (nil? x) "nil"
                 (number? x) "number" (string? x) "string" (boolean? x) "boolean"
                 :else (let [s (pr-str (type x))] s))))

(defn- simple-record-name [x]
  ;; #clj_hosts.scratch.ProbeR{…} / #clj-hosts.scratch.ProbeR{…}
  (let [p (pr-str x)
        tag (subs p 1 (or (str/index-of p "{") (count p)))]
    (last (str/split tag #"[./]"))))

(defn- printed-key [n] (binding [*print-length* nil *print-level* nil] (pr-str n)))

(declare norm)

(defn- norm-seq [tag xs]
  (let [taken (doall (take (inc max-seq) xs))
        more? (> (count taken) max-seq)
        items (mapv norm (take max-seq taken))]
    (if more? [tag items :more] [tag items])))

(defn- sort-printed [ns] (vec (sort-by printed-key ns)))

(defn- norm-entries [m] (mapv (fn [[k v]] [(norm k) (norm v)]) m))

(defn- regex? [x]
  #?(:clj (instance? java.util.regex.Pattern x) :cljs (instance? js/RegExp x)))

(defn- regex-source [x]
  #?(:clj (.pattern ^java.util.regex.Pattern x) :cljs (.-source x)))

(defn- error? [x]
  #?(:clj (instance? Throwable x) :cljs (instance? js/Error x)))

(defn norm
  "The normal form of a value (see the namespace doc). Realizes lazy seqs up to max-seq."
  [x]
  (tick!)
  (cond
    (nil? x) nil
    (boolean? x) x
    (string? x) (norm-string x)
    #?@(:clj [(char? x) (norm-char x)])
    (number? x) (norm-number x)
    (keyword? x) (norm-keyword x)
    (symbol? x) (norm-symbol x)
    (record? x) [:record (simple-record-name x) (sort-printed (norm-entries x))]
    (and (map? x) (sorted? x)) [:sorted-map (norm-entries x)]
    (map? x) [:map (sort-printed (norm-entries x))]
    (and (set? x) (sorted? x)) [:sorted-set (mapv norm x)]
    (set? x) [:set (sort-printed (mapv norm x))]
    (vector? x) [:vec (mapv norm x)]
    (list? x) [:list (mapv norm x)]
    (seq? x) (norm-seq :seq x)
    #?@(:clj [(instance? clojure.lang.PersistentQueue x) [:queue (mapv norm x)]]
        :cljs [(instance? PersistentQueue x) [:queue (mapv norm x)]])
    (var? x) [:var (let [m (meta x)] (str (:ns m) "/" (:name m)))]
    (regex? x) [:regex (regex-source x)]
    (error? x) [:exception (type-name x) (ex-message x)]
    (fn? x) [:fn]
    (instance? #?(:clj clojure.lang.Atom :cljs Atom) x) [:atom (norm @x)]
    (volatile? x) [:volatile (norm @x)]
    (uuid? x) [:uuid (str x)]
    (inst? x) [:inst (str (inst-ms x))]
    #?@(:clj [(.isArray (class x)) [:array (mapv norm x)]]
        :cljs [(array? x) [:array (mapv norm x)]])
    (coll? x) (norm-seq :coll x)
    ;; sequential but not a collection, e.g. an eduction: compared by its elements
    (sequential? x) (norm-seq :seq (seq x))
    ;; the value of an unbound var (Var$Unbound, SciUnbound, …)
    (str/includes? (str x) "Unbound: #'") [:unbound]
    :else [:object (type-name x)]))

;; ── outcomes ─────────────────────────────────────────────────────────────────────────────

(defn- root-cause [e]
  #?(:clj (loop [e e] (if-let [c (.getCause ^Throwable e)] (recur c) e))
     :cljs e))

(defn ex-info? [e]
  #?(:clj (instance? clojure.lang.ExceptionInfo e)
     :cljs (instance? ExceptionInfo e)))

(defn- bounded [f]
  (binding [*nodes* (volatile! max-nodes)] (f)))

(defn- printed [v]
  (try (binding [*print-length* 40 *print-level* 6 *print-meta* false]
         (let [s (pr-str v)] (if (> (count s) 400) (str (subs s 0 400) "…") s)))
       (catch #?(:clj Throwable :cljs :default) e (str "<print threw: " (ex-message e) ">"))))

(defn thrown-outcome [e phase]
  (if (error? e)
    (let [exi (ex-info? e)
          data (when exi (try (bounded #(norm (ex-data e))) (catch #?(:clj Throwable :cljs :default) _ :clj-hosts/unprintable)))]
      {:claim (if exi
                {:throws :ex-info :msg (ex-message e) :data data}
                {:throws :error})
       :detail (cond-> {:class (type-name e) :message (ex-message e) :phase phase}
                 exi (assoc :data (printed (ex-data e))))})
    {:claim {:throws :value :data (bounded #(norm e))}
     :detail {:class (type-name e) :phase phase}}))

(defn rejected-outcome [e]
  (let [r (root-cause e)]
    {:claim {:rejected true}
     :detail {:class (type-name r) :message (ex-message r)}}))

(defn value-outcome
  "Normalize a returned value; realizing it may throw (phase :realize)."
  [v]
  (try
    (let [n (bounded #(norm v))]
      {:claim {:v n} :detail {:printed (printed v) :type (type-name v)}})
    (catch #?(:clj Throwable :cljs :default) e
      (if (:clj-hosts/too-large (ex-data e))
        {:claim {:too-large true} :detail {:printed (printed v) :type (type-name v)}}
        (thrown-outcome e :realize)))))

(defn run-thunk
  "Call `thunk` and normalize, capturing everything printed to *out* into :out."
  [thunk]
  (let [result (volatile! nil)
        out (with-out-str
              (vreset! result
                       (try (value-outcome (thunk))
                            (catch #?(:clj Throwable :cljs :default) e (thrown-outcome e :call)))))]
    (cond-> @result (seq out) (assoc-in [:claim :out] out))))

(def marker "CLJHOSTS ")

(defn emit!
  "Print one result line: the marker followed by an EDN map."
  [m]
  (binding [*print-length* nil *print-level* nil *print-meta* false
            #?@(:clj [*print-namespace-maps* false])]
    (println (str marker (pr-str m)))))
