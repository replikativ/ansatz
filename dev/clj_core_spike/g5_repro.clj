;; G5 repro: codegen time of a nested pattern match over SpM.Tm, by pattern depth (RESULTS.md).
;; Run after (clj-core-spike/main "m"); each depth in a future with a 240 s timeout.
(in-ns 'clj-core-spike)
(def pats
  [["d1" '(SpM.Tm.app f (List.cons x List.nil)) '(Option.some SpM.Tm x)]
   ["d2" '(SpM.Tm.app (SpM.Tm.fnv id false ars) (List.cons x List.nil)) '(Option.some SpM.Tm x)]
   ["d3" '(SpM.Tm.app (SpM.Tm.fnv id false (List.cons ar List.nil)) (List.cons x List.nil)) '(Option.some SpM.Tm x)]
   ["d4" '(SpM.Tm.app (SpM.Tm.fnv id false (List.cons (SpM.Arity.mk n r b) List.nil)) (List.cons x List.nil)) '(Option.some SpM.Tm b)]])
(doseq [[nm pat rhs] pats]
  (let [t0 (System/nanoTime)
        f (future (try (binding [a/*verbose* false *ns* (the-ns 'clj-core-spike)]
                         (eval (list 'a/defn (symbol (str "SpM.deep-" nm)) '[t :- SpM.Tm] '(Option SpM.Tm)
                                     (list 'match 't pat rhs '_ '(Option.none SpM.Tm)))))
                       :ok (catch Throwable e (subs (str (.getMessage e)) 0 (min 200 (count (str (.getMessage e))))))))
        r (deref f 240000 :timeout)]
    (println "G5" nm r (Math/round (/ (- (System/nanoTime) t0) 1e6)) "ms")
    (when (= r :timeout) (System/exit 0))))
(System/exit 0)
