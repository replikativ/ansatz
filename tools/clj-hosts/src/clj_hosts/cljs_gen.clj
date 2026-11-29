(ns clj-hosts.cljs-gen
  "The ClojureScript runner, compile half (JVM):

     clojure -M:cljs -m clj-hosts.cljs-gen OUT-DIR CORPUS…   then   node OUT-DIR/main.js

   ClojureScript has no `eval`, so the corpus is compiled ahead of time, the way cljs code
   is: each corpus file is read with tools.reader as the cljs compiler reads (features #{:cljs},
   cljs tagged literals, syntax-quote resolved by the cljs analyzer), every probe's setup forms
   and `(fn [] FORM)` are analyzed one at a time in the scratch namespace (an analyzer
   exception makes that probe :rejected; analyzer warnings are kept as detail), and the
   accepted probes are written, in corpus order, into one namespace `clj-hosts.scratch`:

     SETUP-FORMS…
     (clj-hosts.norm-cljs/run-probe! ID WARNINGS (fn [] FORM))

   so a probe runs while the namespace loads, after the setups of the probes before it (as on
   the eval hosts). The namespace is built with cljs.build.api for :target :nodejs,
   :optimizations :none; clj-hosts.norm and clj-hosts.norm-cljs come from the classpath."
  (:require [cljs.analyzer :as ana]
            [cljs.build.api :as build]
            [cljs.compiler :as comp]
            [cljs.env :as env]
            [cljs.tagged-literals :as tags]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.tools.reader :as reader]
            [clojure.tools.reader.reader-types :as rt]
            [clojure.walk :as walk]))

(def scratch-ns 'clj-hosts.scratch)

(def ns-form
  (list 'ns scratch-ns
        '(:require [clojure.string] [clojure.set] [clojure.walk] [clj-hosts.norm-cljs])))

(defn- read-opts [] {:read-cond :allow :features #{:cljs} :eof ::eof})

(defmacro with-cljs-reader [& body]
  `(binding [ana/*cljs-ns* scratch-ns
             *ns* (create-ns scratch-ns)
             reader/*data-readers* tags/*cljs-data-readers*
             reader/resolve-symbol ana/resolve-symbol
             reader/*alias-map* {}]
     ~@body))

(defn read-corpus [path]
  (with-cljs-reader
    (let [r (rt/indexing-push-back-reader (slurp path) 1 path)]
      (loop [acc []]
        (let [f (reader/read (read-opts) r)]
          (if (= ::eof f) acc (recur (conj acc f))))))))

(def ^:private location-keys #{:line :column :end-line :end-column :file :source})

(defn strip-locations
  "Forms without reader location metadata, so they print back as source text."
  [form]
  (walk/prewalk (fn [x]
                  (if (and (instance? clojure.lang.IObj x) (meta x))
                    (let [m (apply dissoc (meta x) location-keys)]
                      (with-meta x (when (seq m) m)))
                    x))
                form))

(defn form-source ^String [form]
  (binding [*print-meta* true *print-length* nil *print-level* nil *print-namespace-maps* false]
    (pr-str (strip-locations form))))

(defn- root-message [^Throwable t]
  (let [r (loop [t t] (if-let [c (.getCause t)] (recur c) t))]
    (str (.getSimpleName (class r)) ": " (str/trim (str/replace (str (.getMessage r)) #" at line \d+.*$" "")))))

(defn- analyze! [form warnings]
  ;; the per-file bindings cljs.analyzer/analyze-file establishes (extend-protocol set!s them)
  (binding [ana/*unchecked-if* false
            ana/*unchecked-arrays* false
            ana/*cljs-warning-handlers*
            [(fn [warning-type env extra]
               (when (warning-type ana/*cljs-warnings*)
                 (swap! warnings conj (str (name warning-type) ": " (ana/error-message warning-type extra)))))]]
    (let [env (assoc (ana/empty-env) :ns (ana/get-namespace scratch-ns) :context :expr)]
      ;; emit too, in expression context (a statement-context fn emits nothing): some errors,
      ;; e.g. an unsupported constant, only surface in the compiler
      (comp/emit-str (ana/analyze env form)))))

(defn generate
  "The text of the generated namespace for `corpus-files`."
  [corpus-files]
  (let [cenv (env/default-compiler-env {:target :nodejs})
        out (StringBuilder.)]
    (env/with-compiler-env cenv
      (comp/with-core-cljs {}
        (fn []
          (binding [ana/*cljs-ns* 'cljs.user]
            (ana/analyze (ana/empty-env) (list 'ns scratch-ns '(:require [clojure.string] [clojure.set] [clojure.walk]))))
          (binding [ana/*cljs-ns* scratch-ns]
            (doseq [path corpus-files
                    entry (read-corpus path)
                    :when (and (map? entry) (:id entry))]
              (let [{:keys [id setup form src]} entry
                    warnings (atom [])
                    form (if (contains? entry :src)
                           (try (with-cljs-reader (reader/read-string (dissoc (read-opts) :eof) src))
                                (catch Throwable t {::read-error (root-message t)}))
                           form)
                    rejection (or (::read-error (when (map? form) form))
                                  (some (fn [s] (try (analyze! s warnings) nil (catch Throwable t (root-message t)))) setup)
                                  (try (analyze! (list 'fn [] form) warnings) nil (catch Throwable t (root-message t))))]
                (if rejection
                  (.append out (str "(clj-hosts.norm-cljs/rejected! " (pr-str id) " " (pr-str rejection) ")\n"))
                  (do (doseq [s setup] (.append out (str (form-source s) "\n")))
                      (.append out (str "(clj-hosts.norm-cljs/run-probe! " (pr-str id) " " (pr-str @warnings)
                                        " (fn [] " (form-source form) "))\n"))))))))))
    (str (form-source ns-form) "\n\n" out "\n(clj-hosts.norm-cljs/done!)\n")))

(defn -main [out-dir & corpus-files]
  (let [src-dir (io/file out-dir "gen")
        target (io/file src-dir "clj_hosts" "scratch.cljs")]
    (io/make-parents target)
    (spit target (generate corpus-files))
    (println "generated" (str target))
    (build/build (build/inputs (str src-dir))
                 {:main scratch-ns
                  :target :nodejs
                  :optimizations :none
                  :output-dir (str (io/file out-dir "js"))
                  :output-to (str (io/file out-dir "main.js"))
                  :warnings {:single-segment-namespace false}})
    (println "built" (str (io/file out-dir "main.js")))
    (shutdown-agents)
    (System/exit 0)))
