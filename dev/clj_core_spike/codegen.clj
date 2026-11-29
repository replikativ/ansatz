;; S1a spike: does the type run? Builds sample terms with verified builders and times the
;; Clojure code Ansatz generated for `subst`, `wsb` and `isVal`. Load after harness.clj; needs
;; a variant loaded (codegen-main loads one).
(in-ns 'clj-core-spike)

(defn- builders
  "The a/defn forms of the sample builders for variant prefix T (\"SpM\"/\"SpP\").
   tree n: a term of 2^n leaves that uses var, lit, let_, app, coll, fnv (one arity), if_.
   (fnv bodies refer to the parameter and to the outer let.)"
  [T m?]
  (let [ar (if m?
             (str "(" T ".Arity.mk 1 false (" T ".Tm.app (" T ".Tm.var 0) (List.cons " T ".Tm (" T ".Tm.var 1) (List.nil " T ".Tm))))")
             (str "(Prod.mk Nat (Prod Bool " T ".Tm) 1 (Prod.mk Bool " T ".Tm false (" T ".Tm.app (" T ".Tm.var 0) (List.cons " T ".Tm (" T ".Tm.var 1) (List.nil " T ".Tm)))))"))
        art (if m? (str T ".Arity") (str "(Prod Nat (Prod Bool " T ".Tm))"))]
    (map read-string
         [(str "(a/defn " T ".tree [n :- Nat] " T ".Tm
             (match n
               zero (" T ".Tm.var 0)
               (succ k) (" T ".Tm.let_ (" T ".tree k)
                          (" T ".Tm.if_ (" T ".Tm.var 0)
                            (" T ".Tm.app (" T ".Tm.fnv 0 false (List.cons " art " " ar " (List.nil " art ")))
                                       (List.cons " T ".Tm (" T ".Tm.lit CljCore.Atom.nil) (List.nil " T ".Tm)))
                            (" T ".Tm.coll CljCore.Kind.vec (List.cons " T ".Tm (" T ".Tm.var 1)
                                                         (List.cons " T ".Tm (" T ".tree k) (List.nil " T ".Tm))))))))")
          (str "(a/defn " T ".nilv [u :- Nat] " T ".Tm (" T ".Tm.lit CljCore.Atom.nil))")])))

(defn- rt [s] @(ns-resolve 'clj-core-spike (symbol (str (ansatz.codegen.decl/runtime-name s)))))

(defn- bench-ms
  "Min wall time (ms) over `reps` calls of f after `warm` warm-up calls."
  [f warm reps]
  (dotimes [_ warm] (f))
  (apply min (for [_ (range reps)]
               (let [t0 (System/nanoTime)] (f) (/ (- (System/nanoTime) t0) 1e6)))))

(defn codegen-run
  "Run the generated code of variant T on trees of depth 10..16; returns rows."
  [T m?]
  (binding [*ns* (the-ns 'clj-core-spike) a/*verbose* false]
    (doseq [f (builders T m?)] (eval f)))
  (let [tree (rt (str T ".tree")) subst (rt (str T ".subst")) wsb (rt (str T ".wsb"))
        is-val (rt (str T ".isVal")) closed-v ((rt (str T ".nilv")) 0)]
    (vec
     (for [n [10 12 14 16]]
       (let [t (tree n)]
         {:variant T :depth n :leaves (bit-shift-left 1 n)
          :wsb-0 (wsb 0 t) :wsb-1 (wsb 1 t)
          :subst-ms (bench-ms #(subst 0 closed-v t) 3 5)
          :wsb-ms (bench-ms #(wsb 1 t) 3 5)
          :isVal-ms (bench-ms #(is-val t) 3 5)
          :sample (when (= n 10) (pr-str (subst 0 closed-v (tree 1))))})))))

(defn codegen-main [variant]
  (let [r (main variant)
        T (if (= variant "m") "SpM" "SpP")
        rows (codegen-run T (= variant "m"))]
    (prn {:codegen rows})
    rows))
