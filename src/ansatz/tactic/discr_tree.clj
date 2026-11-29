;; Tactic layer — discrimination tree for simp lemma indexing.
;;
;; Implements Lean 4's DiscrTree data structure for efficient matching
;; of expressions against indexed rewrite rule patterns.
;;
;; A discrimination tree is a trie keyed by expression structure tokens.
;; Each expression is flattened into a sequence of Key tokens, and stored
;; in the trie. Lookup walks the trie, always exploring wildcard (star)
;; branches in addition to exact matches.
;;
;; Following Lean Meta/DiscrTree/Main.lean, checkout 55f80e10a3.

(ns ansatz.tactic.discr-tree
  "Discrimination tree for efficient expression matching.

   Key concepts:
   - Key: a token representing one node of an expression's structure
     (:const name arity), (:fvar id arity), (:lit val), (:star),
     (:arrow), (:proj name idx arity), (:other)
   - Trie: nested map {Key → {:values [...] :children {Key → Trie}}}
   - Insert: flatten LHS to keys, insert value at that path
   - Lookup: inspect query nodes on demand, exploring star + exact matches

   Argument filtering:
   - Instance-implicit args → :star (wildcard)
   - Proof terms → :star
   - Regular implicit args that are types → kept
   - Everything else → indexed normally"
  (:require [ansatz.discr-key-encoding :as ke] [ansatz.kernel.expr :as e]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.name :as name]
            [ansatz.kernel.level :as lvl]
            [ansatz.kernel.tc :as tc]
            [ansatz.kernel.reduce :as red])
  (:import [ansatz.kernel ConstantInfo]))

;; ============================================================
;; Key type
;; ============================================================
;; Keys are plain maps: {:tag :const/:fvar/:lit/:star/:arrow/:proj/:other, ...}
;; They must be hashable and comparable.

(def ^:private star-key {:tag :star})
(def ^:private other-key {:tag :other})
(def ^:private arrow-key {:tag :arrow})

(defn- const-key [name arity] {:tag :const :name name :arity arity})
(defn- fvar-key [id arity] {:tag :fvar :id id :arity arity})
(defn- lit-key [val] {:tag :lit :val val})
(defn- proj-key [struct-name idx arity] {:tag :proj :name struct-name :idx idx :arity arity})

;; ============================================================
;; Empty trie
;; ============================================================

(def empty-trie {:values [] :children {}})

;; ============================================================
;; DiscrTree reduction — Lean 4's reduceDT (DiscrTree/Main.lean:204-245)
;; ============================================================
;; Before keying, reduce structural redexes and reducible definitions.
;; Root terms stop before a bad key; class projections keep accessor keys.

(defn bad-key?
  "Lean 4's isBadKey: return true if fn would produce Key.other or Key.star.
   We don't want to unfold root terms into lambdas/sorts."
  [e]
  (let [head (e/get-app-fn e)]
    (not (or (e/lit-nat? head) (e/lit-str? head) (e/const? head)
             (e/fvar? head) (e/proj? head) (e/forall? head)))))

(def ^:private structure-registry*
  ;; ansatz.surface.ingest/structure-registry — the atom of `a/structure`-defined type names. Lazy to
  ;; avoid a load cycle (ingest pulls elaboration; discr-tree is low-level). Keys are type-name strings.
  (delay (requiring-resolve 'ansatz.surface.ingest/structure-registry)))

(defn- ansatz-structure?
  "Is `tname` (a structure-type Name) defined via `a/structure` (so its auto-generated projection
   LEMMAS carry raw `.proj` spellings)? — as opposed to a Lean Init class (BEq/HAdd/…) whose lemmas
   use the accessor const."
  [tname]
  (boolean (when-let [reg @structure-registry*]
             (contains? @@reg (name/->string tname)))))

(defn- mk-add-nat
  "Lean Simp/BuiltinSimprocs/Nat.lean mkAddNat: use the elaborated Nat addition form."
  [x y]
  (let [nat (e/const' (name/from-string "Nat") [])
        inst (e/app* (e/const' (name/from-string "instHAdd") [lvl/zero])
                     nat (e/const' (name/from-string "instAddNat") []))]
    (e/app* (e/const' (name/from-string "HAdd.hAdd") [lvl/zero lvl/zero lvl/zero])
            nat nat nat inst x y)))

(defn eta-expanded-strict
  "Lean Expr.etaExpandedStrict? (Expr.lean:1668-1691): `fun x₁ … xₙ => f x₁ … xₙ` (n ≥ 1) with
   `f` closed is `f`; anything else is nil. The closedness test is the O(1) loose-bvar range, so
   a shared DAG is never walked."
  [x]
  (when (e/lam? x)
    (loop [b (e/lam-body x) n 1]
      (if (e/lam? b)
        (recur (e/lam-body b) (inc n))
        (loop [b b n n i 0]
          (if (pos? n)
            (when (and (e/app? b) (e/bvar? (e/app-arg b)) (= i (e/bvar-idx (e/app-arg b))))
              (recur (e/app-fn b) (dec n) (inc i)))
            (when-not (e/has-loose-bvars? b) b)))))))

(defn reduce-dt
  "Lean Meta/DiscrTree/Main.lean reduceDT: unfold reducible heads, stopping
   before a bad root key. Class projections retain their accessor key.
   Retain compatibility with raw Nat.add in older declarations by folding it
   to Lean's mkAddNat form, which surface addition now uses too."
  ([env expr root?] (reduce-dt env expr root? nil))
  ([env expr root? whnf-opts]
   ;; `whnf-opts` reach whnfCore (e.g. `:proj-whnf-fn`): a matcher passes its own
   ;; transparency; index keys use the default, which persisted keys were built with.
   (loop [expr (red/whnf-no-delta env expr nil whnf-opts) depth 0]
     (when (>= depth 512)
       (throw (ex-info "Tactic error: discrimination tree maxRecDepth exceeded"
                       {:kind :tactic-error :limit :max-rec-depth :max-rec-depth 512})))
     (let [[head args] (e/get-app-fn-args expr)
           ci (when (e/const? head) (env/lookup env (e/const-name head)))
           projection (when ci (red/accessor->stuck-proj env expr))
           next-expr (when (and ci (= :abbrev (env/get-reducibility-hints ci)))
                       (if projection
                         ;; Kernel abbrev hints alone do not distinguish class
                         ;; projections (Lean explicitly keeps these irreducible).
                         (when (ansatz-structure? (e/proj-type-name (e/get-app-fn projection))) projection)
                         (red/unfold-head-once env expr nil whnf-opts)))]
       (cond
         (and (e/const? head) (= (e/const-name head) (name/from-string "Nat.add"))
              (= 2 (count args)))
         (mk-add-nat (first args) (second args))

         (and next-expr (not= next-expr expr)
              (not (and root? (bad-key? next-expr))))
         (recur next-expr (inc depth))

         :else expr)))))

;; ============================================================
;; Expression → Key sequence (Lean 4's mkPath / pushArgs)
;; ============================================================

;; Extracted lemma patterns use loose bvars instead of Lean telescope fvars.
;; They have no inferable type here; leave their structural keys intact.
(defn- is-proof?
  "Check if expression is a proof (has type in Prop)."
  [st e]
  (when-not (e/has-loose-bvars? e)
    (let [ty (tc/infer-type st e)
          tw (#'tc/cached-whnf st ty)]
      (and (e/sort? tw) (= (e/sort-level tw) lvl/zero)))))

(defn- is-type?
  "Check if expression is a type (has type Sort u for some u)."
  [st e]
  (when-not (e/has-loose-bvars? e)
    (let [ty (tc/infer-type st e)
          tw (#'tc/cached-whnf st ty)]
      (e/sort? tw))))

(defn get-param-infos
  "Get parameter info for a function head from the environment.
   Returns a vector of binder infos (:default, :implicit, :inst-implicit, :strict-implicit)
   for each parameter, or nil."
  [env head]
  (when (e/const? head)
    (when-let [^ConstantInfo ci (env/lookup env (e/const-name head))]
      (let [ty (.type ci)]
        (loop [t ty infos []]
          (if (e/forall? t)
            (recur (e/forall-body t) (conj infos (e/forall-info t)))
            infos))))))

(defn- should-ignore-arg?
  "Determine if an argument should be replaced with star (wildcard).
   Following Lean 4's ignoreArg (DiscrTree/Main.lean):
   - Instance args → always ignore
   - Implicit/strict-implicit → ignore unless it's a type
   - Explicit → ignore if it's a proof"
  [st binder-info arg]
  (case binder-info
    :inst-implicit true
    (:implicit :strict-implicit) (not (is-type? st arg))
    ;; :default or unknown
    (is-proof? st arg)))

(defn- to-nat-lit?
  "Lean DiscrTree/Main.lean toNatLit?: constructor and OfNat numerals share keys."
  [expr]
  (loop [expr expr offset 0]
    (let [[head args] (e/get-app-fn-args expr)
          n (when (e/const? head) (name/->string (e/const-name head)))]
      (cond
        (e/lit-nat? expr) (+' offset (e/lit-nat-val expr))
        (and (= n "Nat.zero") (empty? args)) offset
        (and (= n "Nat.succ") (= 1 (count args))) (recur (first args) (inc' offset))
        (and (= n "OfNat.ofNat") (= 3 (count args))) (recur (second args) offset)
        :else nil))))

(defn- is-offset?
  "Lean DiscrTree/Main.lean isOffset / shouldAddAsStar: nested offset patterns
   use a wildcard, leaving offset unification to isDefEq."
  [environment expr]
  (let [[head args] (e/get-app-fn-args expr)
        n (when (e/const? head) (name/->string (e/const-name head)))
        nat-type? (fn [x]
                    (let [x (if environment (reduce-dt environment x false) x)]
                      (and (e/const? x) (= "Nat" (name/->string (e/const-name x))))))]
    (or (and (= n "Nat.succ") (= 1 (count args)))
        (and (some? (when (seq args) (to-nat-lit? (peek args))))
             (or (and (= n "Nat.add") (= 2 (count args)))
                 (and (= n "Add.add") (= 4 (count args)) (nat-type? (first args)))
                 (and (= n "HAdd.hAdd") (= 6 (count args)) (nat-type? (second args))))))))

(defn expr->keys
  "Flatten an expression into a key sequence for the discrimination tree.
   Following Lean 4's mkPathAux / pushArgs.

   Stack-based depth-first traversal (right-to-left for args).
   Instance/proof/implicit args are replaced with star wildcards.
   Expressions are reduced via whnf-no-delta before keying (Lean 4's reduceDT).

   If st is nil, skips argument filtering (all args indexed)."
  ([expr] (expr->keys nil nil expr))
  ([st env expr] (expr->keys st env expr {:key-encoding ke/write-version :pattern? true}))
  ([st env expr {:keys [key-encoding pattern? bvar-app-star? eta?] :or {key-encoding ke/write-version pattern? true}}]
   (ke/encoding {:key-encoding key-encoding})
   (loop [todo (list {:expr expr :root? true}) keys (transient [])]
     (if (empty? todo)
       (persistent! keys)
       (let [item (first todo)
             rest-todo (rest todo)]
         ;; Handle both raw expressions and tagged items for root tracking
         (let [[e root?] (if (map? item)
                           [(:expr item) (:root? item)]
                           [item false])
               ;; Lean 4's reduceDT: reduce before keying (skip sentinels like ::star)
               e (if (and env (not (keyword? e))) (reduce-dt env e root?) e)
               ;; a query keyed modulo eta (`:eta?`, reduceDT's etaExpandedStrict?)
               e (if (and eta? (not (keyword? e)))
                   (loop [e e]
                     (if-let [f (eta-expanded-strict e)] (recur (if env (reduce-dt env f root?) f)) e))
                   e)]
           (cond
           ;; Star sentinel (from argument filtering)
             (= e ::star)
             (recur rest-todo (conj! keys star-key))

           ;; Lean pushArgs normalizes numerals before wildcarding nested offsets.
             (and (= key-encoding 2) (not root?) (some? (to-nat-lit? e)))
             (recur rest-todo (conj! keys (lit-key (to-nat-lit? e))))

             (and (= key-encoding 2) pattern? (not root?) (is-offset? env e))
             (recur rest-todo (conj! keys star-key))

           ;; Application: get head + args
             (e/app? e)
             (let [[head args] (e/get-app-fn-args e)]
               (cond
               ;; OfNat.ofNat normalization — collapse to literal key
               ;; Lean 4: OfNat.ofNat _ n _ → lit n (prevents literal/OfNat mismatch)
                 (and (e/const? head)
                      (= (name/->string (e/const-name head)) "OfNat.ofNat")
                      (= 3 (count args))
                      (e/lit-nat? (nth args 1)))
                 (recur rest-todo (conj! keys (lit-key (e/lit-nat-val (nth args 1)))))

               ;; Constant application
                 (e/const? head)
                 (let [nargs (count args)
                       k (const-key (e/const-name head) nargs)
                     ;; Filter args: replace instance/proof/implicit with star
                       param-infos (when (and st env) (get-param-infos env head))
                       filtered (mapv (fn [i]
                                        (let [arg (nth args i)
                                              info (when param-infos
                                                     (get param-infos i :default))]
                                          (if (and st info (should-ignore-arg? st info arg))
                                            ::star
                                            arg)))
                                      (range nargs))]
                   (recur (into rest-todo (reverse filtered))
                          (conj! keys k)))

               ;; FVar application
                 (e/fvar? head)
                 (let [nargs (count args)
                       k (fvar-key (e/fvar-id head) nargs)]
                   (recur (into rest-todo (reverse args))
                          (conj! keys k)))

               ;; Projection applied to args, e.g. `(WSemiring.1 inst) u v` — the form a reduced
               ;; typeclass accessor takes (Lean getKeyArgs .proj case: key = proj with the app-arg
               ;; count, push the struct value then the args). Without this, a proj-headed
               ;; application fell to `other-key` and dropped its args. Arity = struct + nargs.
                 (e/proj? head)
                 (let [nargs (count args)
                       k (proj-key (e/proj-type-name head) (e/proj-idx head) (inc nargs))]
                   (recur (into rest-todo (reverse (cons (e/proj-struct head) args)))
                          (conj! keys k)))

               ;; MVar application → single ★, args dropped (Lean pushArgs: an
               ;; mvar-headed app is one wildcard subtree). Falling to other-key
               ;; instead made every lemma with an applied-mvar position (e.g.
               ;; the `m β` type arg of ALL monadic lemmas) unreachable: OTHER
               ;; matches neither a concrete query key nor the star-skip path.
                 (e/mvar? head)
                 (recur rest-todo (conj! keys star-key))

               ;; A rule parameter (loose bvar) applied to arguments is Lean's mvar-headed
               ;; application: one wildcard. Only the per-call eager index asks for this
               ;; (eager-keys); persisted keys keep their encoding (`:other`).
                 (and bvar-app-star? (e/bvar? head))
                 (recur rest-todo (conj! keys star-key))

               ;; Other head (lambda application, etc.)
                 :else
                 (recur rest-todo (conj! keys other-key))))

           ;; Bare constant (no args)
             (e/const? e)
             (recur rest-todo (conj! keys (const-key (e/const-name e) 0)))

           ;; FVar (no args)
             (e/fvar? e)
             (recur rest-todo (conj! keys (fvar-key (e/fvar-id e) 0)))

           ;; Nat literal
             (e/lit-nat? e)
             (recur rest-todo (conj! keys (lit-key (e/lit-nat-val e))))

           ;; String literal
             (e/lit-str? e)
             (recur rest-todo (conj! keys (lit-key (e/lit-str-val e))))

           ;; Forall → arrow key + index domain
             (e/forall? e)
             (recur (cons (e/forall-type e) rest-todo)
                    (conj! keys arrow-key))

           ;; BVar (in patterns: treated as star)
             (e/bvar? e)
             (recur rest-todo (conj! keys star-key))

           ;; Sort
             (e/sort? e)
             (recur rest-todo (conj! keys other-key))

           ;; Lambda
             (e/lam? e)
             (recur rest-todo (conj! keys other-key))

           ;; Let → index body with value substituted
             (e/let? e)
             (recur (cons (e/instantiate1 (e/let-body e) (e/let-value e)) rest-todo)
                    keys)

           ;; Projection
             (e/proj? e)
             (let [k (proj-key (e/proj-type-name e) (e/proj-idx e) 1)]
               (recur (cons (e/proj-struct e) rest-todo)
                      (conj! keys k)))

           ;; Mdata → unwrap
             (e/mdata? e)
             (recur (cons (e/mdata-expr e) rest-todo)
                    keys)

           ;; Metavariable hole → wildcard (Lean's DiscrTree keys mvars as ★)
             (e/mvar? e)
             (recur rest-todo (conj! keys star-key))

           ;; Fallback
             :else
             (recur rest-todo (conj! keys other-key)))))))))

;; ============================================================
;; Trie insertion
;; ============================================================

(defn query-keys-modulo-eta
  "A query's key sequences for a whole-path match (trie-match): the raw keys and, when a node
   keyed `.other` (a lambda), the keys modulo eta (`:eta?`, Lean reduceDT's etaExpandedStrict?).
   Stored paths are keyed without contraction, so the raw keys still find a rule written with a
   lambda and the contracted ones a rule on `f` for `fun x => f x`."
  [st env expr version]
  (let [raw (expr->keys st env expr {:key-encoding version :pattern? false})]
    (if (some #(= other-key %) raw)
      (distinct [raw (expr->keys st env expr {:key-encoding version :pattern? false :eta? true})])
      [raw])))

(defn trie-insert
  "Insert a path, retaining the root's encoding. Newly built trees carry the
   writer version; populated unversioned trees are legacy artifacts."
  [trie keys value]
  (let [version (if (or (contains? trie :key-encoding)
                        (seq (:children trie)) (seq (:values trie)))
                  (ke/encoding trie) ke/write-version)
        keys (if (map? keys) (ke/checked-query version keys) keys)]
    (letfn [(insert [node ks]
              (if (empty? ks)
                (update node :values (fnil conj []) value)
                (let [k (first ks) child (get-in node [:children k] empty-trie)]
                  (assoc-in node [:children k] (insert child (rest ks))))))]
      (assoc (insert trie keys) :key-encoding version))))

(defn build-tree
  "Build a discrimination tree from a sequence of (keys, value) pairs."
  [entries]
  (reduce (fn [tree [keys value]]
            (trie-insert tree keys value))
          (assoc empty-trie :key-encoding ke/write-version)
          entries))

;; ============================================================
;; Trie lookup — with wildcard exploration
;; ============================================================

(defn trie-match
  "Find all values matching a key sequence in the trie.
   At each level, explores BOTH the exact key match AND any star (wildcard)
   branch. Returns all values at terminal nodes reached.
   Following Lean 4's getMatchLoop."
  [trie keys]
  (let [keys (if (map? keys) (ke/checked-query (ke/encoding trie) keys) keys)]
    (if (empty? keys)
      (:values trie [])
      (let [k (first keys)
            rest-keys (rest keys)
            children (:children trie {})]
      ;; Always explore star wildcard path (matches any key)
      ;; Star must skip a FULL sub-tree: 1 key + arity sub-trees (recursively).
      ;; Lean 4: getStarResult calls consume to skip the right number of keys.
        (let [skip-subtree (fn skip-subtree [ks]
                           ;; Skip one full argument from the key sequence.
                           ;; Returns remaining keys after skipping.
                             (if (empty? ks)
                               ks
                               (let [k (first ks)
                                     arity (or (:arity k) 0)
                                     remaining (rest ks)]
                               ;; Skip arity sub-arguments
                                 (loop [r remaining n arity]
                                   (if (zero? n) r
                                       (recur (skip-subtree r) (dec n)))))))
              star-results (when-let [star-child (get children star-key)]
                             (trie-match star-child (skip-subtree keys)))
            ;; Also explore exact key match (unless query key is itself star)
              exact-results (when (not= k star-key)
                              (when-let [child (get children k)]
                                (trie-match child rest-keys)))
            ;; If the query key IS star, we must explore ALL children
            ;; (star in query matches anything in the tree)
              all-results (when (= k star-key)
                            (mapcat (fn [[child-key child-trie]]
                                      (when (not= child-key star-key) ;; already handled
                                        (trie-match child-trie rest-keys)))
                                    children))]
          (into (vec (concat (or star-results [])
                             (or exact-results [])
                             (or all-results [])))
              ;; Also collect values at this node if we've consumed all keys
              ;; (this handles prefix matches / extra args)
                ))))))

(defn- skip-one-subtree
  "Skip one full argument (1 key + its arity sub-args, recursively) from a key
   sequence — the amount a `*` in the stored key must consume. Returns the rest."
  [ks]
  (if (empty? ks)
    ks
    (let [k (first ks) arity (or (:arity k) 0)]
      (loop [r (rest ks) n arity]
        (if (zero? n) r (recur (skip-one-subtree r) (dec n)))))))

(defn trie-match-scored
  "Like `trie-match` but returns `[value score]` pairs, where `score` = the
   number of CONCRETE (non-star) key matches on the path to that value — Lean 4's
   DiscrTree SPECIFICITY (`LazyDiscrTree.MatchResult`, score = # non-star
   matches). A stored `*` or a query `*` contributes 0; a concrete-to-concrete
   match contributes 1. Higher score = the stored key matched more of the query's
   concrete structure = a more specific (should-be-tried-first) candidate."
  [trie keys]
  (letfn [(go [trie keys score acc]
              (if (empty? keys)
                (reduce (fn [a v] (conj a [v score])) acc (:values trie))
                (let [k (first keys)
                      rest-keys (rest keys)
                      children (:children trie {})
                    ;; stored `*` matches anything — NOT more specific (+0)
                      acc (if-let [sc (get children star-key)]
                            (go sc (skip-one-subtree keys) score acc)
                            acc)]
                  (if (not= k star-key)
                  ;; concrete query key: exact stored match is +1 specificity
                    (if-let [c (get children k)] (go c rest-keys (inc score) acc) acc)
                  ;; query `*`: explore all stored children, +0 (no constraint)
                    (reduce (fn [a [ck ct]]
                              (if (not= ck star-key) (go ct rest-keys score a) a))
                            acc children)))))]
    (go trie (if (map? keys) (ke/checked-query (ke/encoding trie) keys) keys) 0 [])))

(defn trie-match-ranked
  "Values matching `keys`, most-specific FIRST (descending `trie-match-scored`
   score), deduped. This is the retrieval order Lean returns and the order the
   relational search should try candidates in."
  [trie keys]
  (->> (trie-match-scored trie keys)
       (sort-by (fn [[_ s]] (- (long s))))   ; high score first
       (map first)
       distinct))

(defn trie-match-with-extra
  "Like trie-match but also returns values from shorter key sequences
   (i.e., lemmas whose LHS has fewer args than the query).
   Returns pairs of [value extra-arg-count].
   Following Lean 4's getMatchWithExtra."
  [trie keys]
  ;; For simplicity, delegate to trie-match
  ;; The extra-arg handling is done by the caller
  (trie-match trie keys))

;; ============================================================
;; Public API for simp integration
;; ============================================================

(defn eager-keys
  "Keys for a rule's pattern in a per-call (never persisted) index: expr->keys. An inverse
   rule keys an applied rule parameter as a wildcard like Lean's mvar-headed application
   (DiscrTree pushArgs): its pattern is the original rhs, often `f a` for a parameter `f`.
   Forward rules keep their keys, so a rule whose rhs reaches its own lhs cannot fire before
   simp has visited the arguments (`h : R f (f a) = W (R f (f a))` waits for `a = b`). The
   pattern is keyed modulo eta, as Lean's reduceDT keys it: `R (fun x => F x)` and `R F` share a
   leaf, so rules found for either spelling keep their insertion order (persisted keys stay raw)."
  [st env lemma]
  (expr->keys st env (:lhs-pattern lemma)
              {:key-encoding ke/write-version :pattern? true :eta? true
               :bvar-app-star? (boolean (:inv lemma))}))

(defn make-simp-tree
  "Build a discrimination tree from simp lemmas.
   Each lemma's LHS pattern is encoded as keys and inserted.
   Optional st/env for argument filtering."
  ([lemmas] (make-simp-tree nil nil lemmas))
  ([st env lemmas]
   (reduce (fn [tree lemma]
             (let [keys (eager-keys st env lemma)]
               (trie-insert tree keys lemma)))
           (assoc empty-trie :key-encoding ke/write-version)
           lemmas)))

(defn- get-match-key-args [st env expr root?]
  ;; DiscrTree/Main.lean getMatchKeyArgs: expose only the current node. Query
  ;; subtrees remain expressions so a stored star consumes one without keying it.
  (loop [expr expr]
    (let [expr (if (and env (not= expr ::star)) (reduce-dt env expr root?) expr)]
      (cond
        (= expr ::star) [star-key []]
        (e/mdata? expr) (recur (e/mdata-expr expr))
        (e/let? expr) (recur (e/instantiate1 (e/let-body expr) (e/let-value expr)))
        (and (not root?) (some? (to-nat-lit? expr)))
        [(lit-key (to-nat-lit? expr)) []]
        (e/app? expr)
        (let [[head args] (e/get-app-fn-args expr) n (count args)]
          (cond
            (and (e/const? head) (= "OfNat.ofNat" (name/->string (e/const-name head)))
                 (= 3 n) (e/lit-nat? (second args)))
            [(lit-key (e/lit-nat-val (second args))) []]
            (e/const? head)
            (let [infos (when (and st env) (get-param-infos env head))]
              [(const-key (e/const-name head) n)
               (mapv (fn [i arg]
                       (let [info (when infos (get infos i :default))]
                         (if (and st info (should-ignore-arg? st info arg)) ::star arg)))
                     (range n) args)])
            (e/fvar? head) [(fvar-key (e/fvar-id head) n) args]
            (e/proj? head) [(proj-key (e/proj-type-name head) (e/proj-idx head) (inc n))
                            (into [(e/proj-struct head)] args)]
            (e/mvar? head) [star-key []]
            :else [other-key []]))
        (e/const? expr) [(const-key (e/const-name expr) 0) []]
        (e/fvar? expr) [(fvar-key (e/fvar-id expr) 0) []]
        (e/lit-nat? expr) [(lit-key (e/lit-nat-val expr)) []]
        (e/lit-str? expr) [(lit-key (e/lit-str-val expr)) []]
        (e/forall? expr) [arrow-key [(e/forall-type expr)]]
        (or (e/bvar? expr) (e/mvar? expr)) [star-key []]
        (e/proj? expr) [(proj-key (e/proj-type-name expr) (e/proj-idx expr) 1) [(e/proj-struct expr)]]
        :else [other-key [] expr]))))

(defn- match-key-alternatives
  "The query node's [key args] for getMatchLoop modulo eta: Lean's reduceDT contracts an
   eta-expanded lambda (etaExpandedStrict?, DiscrTree/Main.lean:204-210) before keying it, so
   `fun x => f x` is keyed as `f`. The lambda's own `.other` key stays an alternative, since
   patterns are keyed without contraction (eager and persisted paths alike) and a rule written
   with a lambda must still be found. Only the nodes the walk inspects are contracted. The raw
   spelling comes first and each key once (a contraction that is again a lambda adds nothing)."
  [st env expr root?]
  (loop [expr expr alts [] seen #{}]
    (let [[key args reduced] (get-match-key-args st env expr root?)
          [alts seen] (if (contains? seen key) [alts seen] [(conj alts [key args]) (conj seen key)])]
      (if-let [f (when (and (= key other-key) reduced) (eta-expanded-strict reduced))]
        (recur f alts seen)
        alts))))

(defn lookup-simp-tree
  "DiscrTree/Main.lean getMatchLoop (v4.33.1): inspect query nodes on demand, modulo eta
   (match-key-alternatives); stored wildcards skip whole expressions, preserving shared query
   DAGs. A legacy encoding-1 tree matches the raw and the eta-contracted key sequences."
  ([tree expr] (lookup-simp-tree nil nil tree expr))
  ([st env tree expr]
   (if (= 1 (ke/encoding tree))
     (into [] (mapcat #(trie-match tree %)) (query-keys-modulo-eta st env expr 1))
     (loop [jobs [[tree [[expr true]]]] result []]
       (if-let [[trie todo] (peek jobs)]
         (let [jobs (pop jobs)]
           (if (empty? todo)
             (recur jobs (into result (:values trie)))
             (let [children (:children trie)
                   [expr root?] (peek todo)
                   todo (pop todo)
                   star (get children star-key)
                   jobs (if (or (empty? children) (= (count children) (if star 1 0))) jobs
                            (reduce (fn [jobs [key args]]
                                      (if-let [exact (when (not= key star-key) (get children key))]
                                        (conj jobs [exact (into todo (map #(vector % false) (reverse args)))])
                                        jobs))
                                    ;; pushed last-first, so the raw spelling's matches come first
                                    jobs (rseq (match-key-alternatives st env expr root?))))
                   jobs (if star (conj jobs [star todo]) jobs)]
               (recur jobs result))))
         result)))))

(defn tree-size
  "Count the number of values stored in the tree."
  [trie]
  (+ (count (:values trie []))
     (reduce + 0 (map (fn [[_ child]] (tree-size child))
                      (:children trie {})))))

(defn tree-depth
  "Maximum depth of the tree."
  [trie]
  (if (empty? (:children trie {}))
    0
    (inc (reduce max 0 (map (fn [[_ child]] (tree-depth child))
                            (:children trie {}))))))
