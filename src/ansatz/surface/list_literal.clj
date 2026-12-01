(ns ansatz.surface.list-literal
  "Large list literals without deep terms, as Lean desugars them.

   Lean's `[a, b, …]` (Init/Data/List/Notation.lean, v4.36.0) expands to nested `List.cons`
   below 64 elements; from 64 on it goes through `%[elems | tail]` (Init/NotationExtra.lean),
   which splits the elements in halves under `let`s,

     %[xs | k]  =  xs.size < 8 ? foldr List.cons k xs
                              : let y := %[second half | k]; %[first half | y]

   so the term is O(log n) deep instead of n. Every pass over a deep term (source walks, the
   elaborator, the kernel, codegen, the Clojure compiler) would otherwise recurse once per
   element.

   `literal` builds that form from elements; `shallow-spines` rewrites an explicit
   right-nested `(List.cons T x (List.cons T y …))` spine of at least 64 elements — the form
   generated code writes — to the same shape at `(List T)`, walking the spine with a loop.")

(def ^:const split-threshold
  "Lean's: list literals of at least this many elements desugar through `%[… | …]`."
  64)

(defn- tree
  "Lean's `%[elems | tail]`: `cons-form` builds one cell from an element and a tail form,
   `let-form` binds a fresh symbol to a value form around a body."
  [elems tail cons-form let-form]
  (if (< (count elems) 8)
    (reduce (fn [acc x] (cons-form x acc)) tail (rseq elems))
    (let [m (quot (count elems) 2)
          y (gensym "list_literal_")]
      (let-form y (tree (subvec elems m) tail cons-form let-form)
                (tree (subvec elems 0 m) y cons-form let-form)))))

(defn literal
  "The surface form of the list `elems` (a vector of forms) ending in `tail`: nested conses
   below `split-threshold` elements, else Lean's balanced `let` tree. `cons-form` builds one
   cell from an element and a tail form; `let-form` binds a symbol to a value form around a
   body (the caller gives it the list type, so each intermediate tail is solved where bound)."
  [elems tail cons-form let-form]
  (let [elems (vec elems)]
    (if (< (count elems) split-threshold)
      (reduce (fn [acc x] (cons-form x acc)) tail (rseq elems))
      (tree elems tail cons-form let-form))))

(defn- spine-cell?
  "`(List.cons T x tail)` with an explicit element type `T` (not the hole `_`). An untyped
   spine is left nested: its let tree would carry unsolved element types and numerals through
   every unification of the elaborator."
  [form]
  (and (seq? form) (= 'List.cons (first form)) (= 4 (count form)) (not= '_ (second form))))

(defn shallow-spines
  "`form` with every explicit `List.cons` spine of at least `split-threshold` cells rewritten
   to Lean's balanced `let` tree (`literal`), its intermediate tails bound at `(List T)`;
   everything else is unchanged (and identical when nothing was rewritten). The spine is
   walked by a loop; recursion is only into the elements and into other forms, whose depth
   the source itself bounds."
  [form]
  (letfn [(walk-children [form]
            (cond
              (and (seq? form) (= 'quote (first form))) form
              (seq? form)
              (let [xs (mapv walk form)]
                (if (every? true? (map identical? xs form))
                  form
                  (with-meta (apply list xs) (meta form))))
              (vector? form)
              (let [xs (mapv walk form)]
                (if (every? true? (map identical? xs form)) form (with-meta xs (meta form))))
              (map? form)
              (let [m (into {} (map (fn [[k v]] [(walk k) (walk v)])) form)]
                (if (= m form) form (with-meta m (meta form))))
              :else form))
          (spine [form]
            ;; [type elements tail] of the maximal spine of cells at the type of `form`
            (let [typ (second form)
                  same? (fn [f] (and (spine-cell? f) (= typ (second f))))]
              (loop [f form acc []]
                (if (same? f)
                  (recur (nth f 3) (conj acc (nth f 2)))
                  [typ acc f]))))
          (walk [form]
            (if (spine-cell? form)
              (let [[typ elems tail] (spine form)]
                (if (< (count elems) split-threshold)
                  (walk-children form)
                  (literal (mapv walk elems) (walk tail)
                           (fn [x acc] (list 'List.cons typ x acc))
                           (fn [y v body] (list 'let [y (list 'List typ) v] body)))))
              (walk-children form)))]
    (walk form)))
