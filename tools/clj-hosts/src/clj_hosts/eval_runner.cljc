(ns clj-hosts.eval-runner
  "The runner for hosts with `eval`: JVM Clojure, babashka and nbb.

     clojure -M -m clj-hosts.eval-runner HOST CORPUS…
     bb -cp src -m clj-hosts.eval-runner HOST CORPUS…
     nbb --classpath src -m clj-hosts.eval-runner HOST CORPUS…

   One process evaluates whole corpus files: each top-level form is read with the host's own
   reader (reader conditionals on, features of the host) in the scratch namespace. A map with
   an :id is a probe: its :setup forms are evaluated at top level, then (fn [] FORM) is
   evaluated (compiled/analyzed: an exception here is :rejected) and called, and one result
   line is printed per probe (clj-hosts.norm/emit!). :src \"text\" instead of :form reads the
   form from that text at run time. Other top-level forms (section markers) are skipped."
  (:require [clojure.string :as str]
            [clj-hosts.norm :as norm]
            #?@(:org.babashka/nbb [] :clj [[clojure.set] [clojure.walk]]))
  #?(:org.babashka/nbb (:require ["fs" :as fs])))

(def scratch-ns 'clj-hosts.scratch)

(def timeout-ms 10000)

(def features #?(:org.babashka/nbb #{:cljs} :clj #{:clj}))

(defn- the-scratch []
  (let [n (create-ns scratch-ns)]
    #?(:org.babashka/nbb nil
       :clj (binding [*ns* n] (refer-clojure)))
    n))

(defn- read-corpus
  "All top-level forms of a corpus file, read by the host reader in the scratch ns."
  [path]
  #?(:org.babashka/nbb
     (binding [*ns* (the-scratch)]
       (read-string {:read-cond :allow :features features}
                    (str "[" (.readFileSync fs path "utf8") "\n]")))
     :clj
     (with-open [r (java.io.PushbackReader. (java.io.FileReader. ^String path))]
       (binding [*ns* (the-scratch) *read-eval* false]
         (let [eof (Object.)]
           (loop [acc []]
             (let [f (read {:read-cond :allow :features features :eof eof} r)]
               (if (identical? f eof) acc (recur (conj acc f))))))))))

(defn- eval-in [form]
  (binding [*ns* (the-scratch)] (eval form)))

(defn- call-with-timeout [f]
  #?(:org.babashka/nbb (f)
     :clj (let [fut (future (f))
                r (deref fut timeout-ms ::timeout)]
            (if (= r ::timeout)
              (do (future-cancel fut) {:claim {:timeout true} :detail {}})
              r))))

(defn- throwable? [x]
  #?(:org.babashka/nbb (instance? js/Error x) :clj (instance? Throwable x)))

(defn run-probe [host {:keys [id setup form src] :as probe}]
  (let [base {:id id :host host}
        setup-error (reduce (fn [_ s]
                              (try (eval-in s) nil
                                   (catch #?(:clj Throwable :cljs :default) e (reduced e))))
                            nil setup)]
    (if setup-error
      (merge base (norm/rejected-outcome setup-error) {:setup-failed true})
      (let [form (if (contains? probe :src)
                   (try (binding [*ns* (the-scratch)]
                          (read-string {:read-cond :allow :features features} src))
                        (catch #?(:clj Throwable :cljs :default) e e))
                   form)]
        (if (throwable? form)
          (merge base (norm/rejected-outcome form) {:read-failed true})
          (let [thunk (try (eval-in (list 'fn [] form))
                           (catch #?(:clj Throwable :cljs :default) e e))]
            (if (throwable? thunk)
              (merge base (norm/rejected-outcome thunk))
              (merge base (call-with-timeout #(norm/run-thunk thunk))))))))))

(defn -main [host & corpus-files]
  (the-scratch)
  (doseq [path corpus-files
          entry (read-corpus path)
          :when (and (map? entry) (:id entry))]
    (norm/emit! (try (run-probe host entry)
                     (catch #?(:clj Throwable :cljs :default) e
                       {:id (:id entry) :host host :runner-error (str e)}))))
  (norm/emit! {:done true :host host
               :version #?(:org.babashka/nbb {:nbb (some-> (resolve 'nbb.core/version) deref (apply []))}
                           :clj {:clojure (clojure-version)
                                 :java (System/getProperty "java.version")
                                 :babashka (System/getProperty "babashka.version")})})
  #?(:org.babashka/nbb nil
     :clj (do (flush) (shutdown-agents) (System/exit 0))))
