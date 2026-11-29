;; Baseline: λK's term.clj (chains, plain inductive Tm with 26 constructors) loaded read-only
;; from ~/Development/klara-lk with the spike's kernel timer. Not modified.
(in-ns 'clj-core-spike)
(def lk (str (System/getProperty "user.home") "/Development/klara-lk/formal/src/klara/lk/"))
(binding [a/*verbose* false] (load-file (str lk "data.clj")))
(dosync (alter @#'clojure.core/*loaded-libs* conj 'klara.lk.data))
;; per-form timing inside the klara.lk.term namespace
(defn run-lk-forms [file nsym]
  (with-redefs [env/check-constant (#'clj-core-spike/timed-kernel env/check-constant)
                env/add-inductive (#'clj-core-spike/timed-kernel env/add-inductive)]
    (with-open [r (java.io.PushbackReader. (io/reader file))]
      (let [first-form (read r)]
        (binding [a/*verbose* false] (eval first-form))
        (binding [*ns* (the-ns nsym) a/*verbose* false]
          (vec (for [form (doall (take-while #(not= % ::eof) (repeatedly #(read {:eof ::eof} r))))]
                 (let [_ (reset! @#'clj-core-spike/kernel-ns 0)
                       t0 (System/nanoTime)
                       ok (try (eval form) true (catch Throwable t (.getMessage t)))]
                   {:form (#'clj-core-spike/label form) :ms (Math/round (/ (- (System/nanoTime) t0) 1e6))
                    :kernel-ms (Math/round (/ @@#'clj-core-spike/kernel-ns 1e6)) :ok ok}))))))))
(let [rows (run-lk-forms (str lk "term.clj") 'klara.lk.term)]
  (prn {:lk-term rows :total-ms (reduce + (map :ms rows)) :total-kernel-ms (reduce + (map :kernel-ms rows))}))
(System/exit 0)
