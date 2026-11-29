;; S1a spike harness: load a variant form by form, timing each form's wall time and the part of
;; it spent in the kernel (env/check-constant, env/add-inductive). Not a library namespace.
;;
;;   clojure -M -i dev/clj_core_spike/harness.clj -e "(clj-core-spike/main \"m\")"
;;
;; See README.md.
(ns clj-core-spike
  (:require [ansatz.core :as a]
            [ansatz.inductive :as ind]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.name :as name]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.walk :as walk]))

(def ^:private kernel-ns (atom 0))
(def ^:private depth (atom 0))

(defn- timed-kernel [f]
  (fn [& args]
    (if (pos? @depth)
      (apply f args)
      (let [t0 (System/nanoTime)]
        (swap! depth inc)
        (try (apply f args)
             (finally (swap! depth dec)
                      (swap! kernel-ns + (- (System/nanoTime) t0))))))))

;; `@X` (Lean's explicit application) cannot be written in Clojure source: the reader turns it
;; into (clojure.core/deref X). The spike spells it `at!X`.
(defn- explicit-at [form]
  (walk/postwalk (fn [x] (if (and (symbol? x) (str/starts-with? (name x) "at!"))
                           (symbol (str "@" (subs (name x) 3)))
                           x))
                 form))

;; ---------------------------------------------------------------------------
;; Prototype surface for a mutual inductive block (Lean `mutual inductive … structure … end`,
;; Elab/MutualInductive.lean). Ansatz has the builder (ansatz.inductive/define-mutual-inductive)
;; but no a/-level surface; a real one is its own Ansatz PR.
;;
;;   (mutual-inductive
;;     (inductive T [] (c1 [x A]) (c2 [xs (List T)]))
;;     (structure R [] (f A) (g T)))
;;
;; A structure member becomes a one-constructor `mk` type; its projections are not generated here.
(defmacro mutual-inductive [& members]
  (let [specs (mapv (fn [[kind tname params & body]]
                      (assert (empty? params) "spike: no parameters")
                      (case kind
                        inductive [(str tname)
                                   (mapv (fn [c] (if (seq? c)
                                                   [(first c) (vec (apply concat (rest c)))]
                                                   [c []]))
                                         body)]
                        structure [(str tname) [['mk (vec (apply concat body))]]]))
                    members)]
    `(do (ind/define-mutual-inductive (a/env) [] '~specs)
         ~@(for [[n] specs] `(a/derive-injectivity! ~n))
         nil)))

;; ---------------------------------------------------------------------------

(defn- label [form]
  (let [[h n] (if (seq? form) form [form])]
    (cond
      (= h 'mutual-inductive) (str "mutual-inductive " (str/join " " (map second (rest form))))
      (= h 'a/mutual) (str "a/mutual " (str/join " " (map second (rest form))))
      (seq? form) (str h " " n)
      :else (str form))))

(defn- read-forms [file]
  (with-open [r (java.io.PushbackReader. (io/reader file))]
    (binding [*ns* (the-ns 'clj-core-spike)]
      (doall (take-while #(not= % ::eof) (repeatedly #(read {:eof ::eof} r)))))))

(def ^:dynamic *progress*
  "When set, a file each row is appended to as soon as its form finishes."
  nil)

(defn run-forms
  "Evaluate every form of `file`; returns [{:form :ms :kernel-ms :ok :error}]."
  [file]
  (with-redefs [env/check-constant (timed-kernel env/check-constant)
                env/add-inductive (timed-kernel env/add-inductive)]
    (binding [*ns* (the-ns 'clj-core-spike) a/*verbose* false]
      (vec
       (for [form (read-forms file)
             :when (not (and (seq? form) ('#{in-ns comment} (first form))))]
         (let [_ (reset! kernel-ns 0)
               t0 (System/nanoTime)
               res (try (eval (explicit-at form)) {:ok true}
                        (catch Throwable t
                          {:ok false :error (let [m (str (.getMessage t) " "
                                                         (some-> (.getCause t) .getMessage))]
                                              (subs m 0 (min 600 (count m))))}))
               ms (/ (- (System/nanoTime) t0) 1e6)]
           (doto (merge {:form (label form) :ms (Math/round ^double ms)
                         :kernel-ms (Math/round (/ @kernel-ns 1e6))}
                        res)
             (#(when *progress* (spit *progress* (str (pr-str %) "\n") :append true))))))))))

(def dir "dev/clj_core_spike/")

(defn main
  "Run one variant (\"m\" or \"p\") in this JVM and print its rows as EDN."
  [variant]
  (let [t0 (System/nanoTime)
        _ (binding [a/*verbose* false] (a/init!))
        init-ms (Math/round (/ (- (System/nanoTime) t0) 1e6))
        l0 (run-forms (str dir "l0.clj"))
        rows (run-forms (str dir "variant_" variant ".clj"))
        out {:variant variant :init-ms init-ms
             :l0-ms (reduce + (map :ms l0))
             :rows rows
             :total-ms (reduce + (map :ms rows))
             :total-kernel-ms (reduce + (map :kernel-ms rows))
             :failed (vec (keep #(when-not (:ok %) (:form %)) rows))}]
    (prn out)
    out))
