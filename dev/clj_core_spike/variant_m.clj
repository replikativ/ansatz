;; S1a spike, variant (M): a mutual block {Tm, Arity, Entry, Catch} with typed children
;; (List Tm, List Arity, Option Tm, ...). Design: doc/clj-core-design.md §3.3 (branch
;; clj-core/m1-design). Loaded form by form by harness.clj after l0.clj.
(in-ns 'clj-core-spike)

;; ---------------------------------------------------------------------------
;; Types

(mutual-inductive
 (inductive SpM.Tm []
   ;; values
   (lit    [a CljCore.Atom])
   (coll   [k CljCore.Kind] [items (List SpM.Tm)])
   (hmap   [o CljCore.Ord] [es (List SpM.Entry)])
   (ent    [e SpM.Entry])
   (fnv    [id Nat] [self Bool] [ars (List SpM.Arity)])
   (grp    [id Nat] [fs (List (List SpM.Arity))] [i Nat])
   (vref   [g (List Nat)])
   (cell   [id Nat])
   (exn    [k CljCore.ErrKind] [msg SpM.Tm] [data SpM.Tm] [cause SpM.Tm])
   ;; control
   (var    [i Nat])
   (app    [f SpM.Tm] [as (List SpM.Tm)])
   (let_   [e SpM.Tm] [b SpM.Tm])
   (if_    [c SpM.Tm] [t SpM.Tm] [e SpM.Tm])
   (letfn_ [fs (List (List SpM.Arity))] [b SpM.Tm])
   (glob   [g (List Nat)])
   (prim   [op CljCore.PrimOp] [as (List SpM.Tm)])
   (throw_ [e SpM.Tm])
   (try_   [b SpM.Tm] [cs (List SpM.Catch)] [fin (Option SpM.Tm)])
   (def_   [g (List Nat)] [e (Option SpM.Tm)])
   (setv   [g (List Nat)] [e SpM.Tm])
   (binding_ [ps (List (Prod (List Nat) SpM.Tm))] [b SpM.Tm])
   ;; runtime forms
   (bound  [fr (List (Prod (List Nat) SpM.Tm))] [b SpM.Tm])
   (quiet  [b SpM.Tm]))
 (structure SpM.Arity [] (n Nat) (rest Bool) (body SpM.Tm))
 (structure SpM.Entry [] (k SpM.Tm) (v SpM.Tm))
 (structure SpM.Catch [] (sel CljCore.Sel) (h SpM.Tm)))

;; ---------------------------------------------------------------------------
;; Substitution of a closed value v for index j (indices above j drop by one).
;; An arity body binds `s` (self: 0/1; a group: k) + n + rest? variables.

(a/defn SpM.substVar [v :- SpM.Tm, i :- Nat, j :- Nat] SpM.Tm
  (match (Nat.beq i j)
    true v
    false (match (Nat.blt j i) true (SpM.Tm.var (Nat.sub i 1)) false (SpM.Tm.var i))))

(a/defn SpM.restN [r :- Bool] Nat (match r true 1 false 0))

(a/mutual
 (a/defn SpM.subst [j :- Nat, v :- SpM.Tm, t :- SpM.Tm] SpM.Tm
   (match t
     (SpM.Tm.lit a) (SpM.Tm.lit a)
     (SpM.Tm.coll k xs) (SpM.Tm.coll k (SpM.substL j v xs))
     (SpM.Tm.hmap o es) (SpM.Tm.hmap o (SpM.substEs j v es))
     (SpM.Tm.ent e) (SpM.Tm.ent (SpM.substE j v e))
     (SpM.Tm.fnv id self ars) (SpM.Tm.fnv id self (SpM.substArs j v (SpM.restN self) ars))
     (SpM.Tm.grp id fs i) (SpM.Tm.grp id (SpM.substGrp j v (List.length (List SpM.Arity) fs) fs) i)
     (SpM.Tm.vref g) (SpM.Tm.vref g)
     (SpM.Tm.cell id) (SpM.Tm.cell id)
     (SpM.Tm.exn k m d c) (SpM.Tm.exn k (SpM.subst j v m) (SpM.subst j v d) (SpM.subst j v c))
     (SpM.Tm.var i) (SpM.substVar v i j)
     (SpM.Tm.app f xs) (SpM.Tm.app (SpM.subst j v f) (SpM.substL j v xs))
     (SpM.Tm.let_ e b) (SpM.Tm.let_ (SpM.subst j v e) (SpM.subst (+ j 1) v b))
     (SpM.Tm.if_ c u e) (SpM.Tm.if_ (SpM.subst j v c) (SpM.subst j v u) (SpM.subst j v e))
     (SpM.Tm.letfn_ fs b) (SpM.Tm.letfn_ (SpM.substGrp j v (List.length (List SpM.Arity) fs) fs)
                                         (SpM.subst (+ (List.length (List SpM.Arity) fs) j) v b))
     (SpM.Tm.glob g) (SpM.Tm.glob g)
     (SpM.Tm.prim op xs) (SpM.Tm.prim op (SpM.substL j v xs))
     (SpM.Tm.throw_ e) (SpM.Tm.throw_ (SpM.subst j v e))
     (SpM.Tm.try_ b cs fin) (SpM.Tm.try_ (SpM.subst j v b) (SpM.substCs j v cs) (SpM.substO j v fin))
     (SpM.Tm.def_ g e) (SpM.Tm.def_ g (SpM.substO j v e))
     (SpM.Tm.setv g e) (SpM.Tm.setv g (SpM.subst j v e))
     (SpM.Tm.binding_ ps b) (SpM.Tm.binding_ (SpM.substPs j v ps) (SpM.subst j v b))
     (SpM.Tm.bound fr b) (SpM.Tm.bound (SpM.substPs j v fr) (SpM.subst j v b))
     (SpM.Tm.quiet b) (SpM.Tm.quiet (SpM.subst j v b))))
 (a/defn SpM.substAr [j :- Nat, v :- SpM.Tm, s :- Nat, ar :- SpM.Arity] SpM.Arity
   (match ar
     (SpM.Arity.mk n r b) (SpM.Arity.mk n r (SpM.subst (+ (+ s (+ n (SpM.restN r))) j) v b))))
 (a/defn SpM.substE [j :- Nat, v :- SpM.Tm, e :- SpM.Entry] SpM.Entry
   (match e (SpM.Entry.mk k x) (SpM.Entry.mk (SpM.subst j v k) (SpM.subst j v x))))
 (a/defn SpM.substC [j :- Nat, v :- SpM.Tm, c :- SpM.Catch] SpM.Catch
   (match c (SpM.Catch.mk sel h) (SpM.Catch.mk sel (SpM.subst (+ j 1) v h))))
 (a/defn SpM.substL [j :- Nat, v :- SpM.Tm, xs :- (List SpM.Tm)] (List SpM.Tm)
   (match xs
     (List.nil) (List.nil SpM.Tm)
     (List.cons x r) (List.cons SpM.Tm (SpM.subst j v x) (SpM.substL j v r))))
 (a/defn SpM.substArs [j :- Nat, v :- SpM.Tm, s :- Nat, ars :- (List SpM.Arity)] (List SpM.Arity)
   (match ars
     (List.nil) (List.nil SpM.Arity)
     (List.cons x r) (List.cons SpM.Arity (SpM.substAr j v s x) (SpM.substArs j v s r))))
 (a/defn SpM.substGrp [j :- Nat, v :- SpM.Tm, k :- Nat, fs :- (List (List SpM.Arity))] (List (List SpM.Arity))
   (match fs
     (List.nil) (List.nil (List SpM.Arity))
     (List.cons x r) (List.cons (List SpM.Arity) (SpM.substArs j v k x) (SpM.substGrp j v k r))))
 (a/defn SpM.substEs [j :- Nat, v :- SpM.Tm, es :- (List SpM.Entry)] (List SpM.Entry)
   (match es
     (List.nil) (List.nil SpM.Entry)
     (List.cons x r) (List.cons SpM.Entry (SpM.substE j v x) (SpM.substEs j v r))))
 (a/defn SpM.substCs [j :- Nat, v :- SpM.Tm, cs :- (List SpM.Catch)] (List SpM.Catch)
   (match cs
     (List.nil) (List.nil SpM.Catch)
     (List.cons x r) (List.cons SpM.Catch (SpM.substC j v x) (SpM.substCs j v r))))
 (a/defn SpM.substO [j :- Nat, v :- SpM.Tm, o :- (Option SpM.Tm)] (Option SpM.Tm)
   (match o
     (Option.none) (Option.none SpM.Tm)
     (Option.some x) (Option.some SpM.Tm (SpM.subst j v x))))
 (a/defn SpM.substPs [j :- Nat, v :- SpM.Tm, ps :- (List (Prod (List Nat) SpM.Tm))] (List (Prod (List Nat) SpM.Tm))
   (match ps
     (List.nil) (List.nil (Prod (List Nat) SpM.Tm))
     (List.cons x r) (List.cons (Prod (List Nat) SpM.Tm) (SpM.substP j v x) (SpM.substPs j v r))))
 (a/defn SpM.substP [j :- Nat, v :- SpM.Tm, p :- (Prod (List Nat) SpM.Tm)] (Prod (List Nat) SpM.Tm)
   (match p (Prod.mk g x) (Prod.mk (List Nat) SpM.Tm g (SpM.subst j v x)))))

;; ---------------------------------------------------------------------------
;; Lifting: indices at or above the cutoff c move up by one.

(a/defn SpM.liftVar [c :- Nat, i :- Nat] SpM.Tm
  (match (Nat.blt i c) true (SpM.Tm.var i) false (SpM.Tm.var (+ i 1))))

(a/mutual
 (a/defn SpM.lift [c :- Nat, t :- SpM.Tm] SpM.Tm
   (match t
     (SpM.Tm.lit a) (SpM.Tm.lit a)
     (SpM.Tm.coll k xs) (SpM.Tm.coll k (SpM.liftL c xs))
     (SpM.Tm.hmap o es) (SpM.Tm.hmap o (SpM.liftEs c es))
     (SpM.Tm.ent e) (SpM.Tm.ent (SpM.liftE c e))
     (SpM.Tm.fnv id self ars) (SpM.Tm.fnv id self (SpM.liftArs c (SpM.restN self) ars))
     (SpM.Tm.grp id fs i) (SpM.Tm.grp id (SpM.liftGrp c (List.length (List SpM.Arity) fs) fs) i)
     (SpM.Tm.vref g) (SpM.Tm.vref g)
     (SpM.Tm.cell id) (SpM.Tm.cell id)
     (SpM.Tm.exn k m d x) (SpM.Tm.exn k (SpM.lift c m) (SpM.lift c d) (SpM.lift c x))
     (SpM.Tm.var i) (SpM.liftVar c i)
     (SpM.Tm.app f xs) (SpM.Tm.app (SpM.lift c f) (SpM.liftL c xs))
     (SpM.Tm.let_ e b) (SpM.Tm.let_ (SpM.lift c e) (SpM.lift (+ c 1) b))
     (SpM.Tm.if_ x u e) (SpM.Tm.if_ (SpM.lift c x) (SpM.lift c u) (SpM.lift c e))
     (SpM.Tm.letfn_ fs b) (SpM.Tm.letfn_ (SpM.liftGrp c (List.length (List SpM.Arity) fs) fs)
                                         (SpM.lift (+ (List.length (List SpM.Arity) fs) c) b))
     (SpM.Tm.glob g) (SpM.Tm.glob g)
     (SpM.Tm.prim op xs) (SpM.Tm.prim op (SpM.liftL c xs))
     (SpM.Tm.throw_ e) (SpM.Tm.throw_ (SpM.lift c e))
     (SpM.Tm.try_ b cs fin) (SpM.Tm.try_ (SpM.lift c b) (SpM.liftCs c cs) (SpM.liftO c fin))
     (SpM.Tm.def_ g e) (SpM.Tm.def_ g (SpM.liftO c e))
     (SpM.Tm.setv g e) (SpM.Tm.setv g (SpM.lift c e))
     (SpM.Tm.binding_ ps b) (SpM.Tm.binding_ (SpM.liftPs c ps) (SpM.lift c b))
     (SpM.Tm.bound fr b) (SpM.Tm.bound (SpM.liftPs c fr) (SpM.lift c b))
     (SpM.Tm.quiet b) (SpM.Tm.quiet (SpM.lift c b))))
 (a/defn SpM.liftAr [c :- Nat, s :- Nat, ar :- SpM.Arity] SpM.Arity
   (match ar (SpM.Arity.mk n r b) (SpM.Arity.mk n r (SpM.lift (+ (+ s (+ n (SpM.restN r))) c) b))))
 (a/defn SpM.liftE [c :- Nat, e :- SpM.Entry] SpM.Entry
   (match e (SpM.Entry.mk k x) (SpM.Entry.mk (SpM.lift c k) (SpM.lift c x))))
 (a/defn SpM.liftC [c :- Nat, x :- SpM.Catch] SpM.Catch
   (match x (SpM.Catch.mk sel h) (SpM.Catch.mk sel (SpM.lift (+ c 1) h))))
 (a/defn SpM.liftL [c :- Nat, xs :- (List SpM.Tm)] (List SpM.Tm)
   (match xs
     (List.nil) (List.nil SpM.Tm)
     (List.cons x r) (List.cons SpM.Tm (SpM.lift c x) (SpM.liftL c r))))
 (a/defn SpM.liftArs [c :- Nat, s :- Nat, ars :- (List SpM.Arity)] (List SpM.Arity)
   (match ars
     (List.nil) (List.nil SpM.Arity)
     (List.cons x r) (List.cons SpM.Arity (SpM.liftAr c s x) (SpM.liftArs c s r))))
 (a/defn SpM.liftGrp [c :- Nat, k :- Nat, fs :- (List (List SpM.Arity))] (List (List SpM.Arity))
   (match fs
     (List.nil) (List.nil (List SpM.Arity))
     (List.cons x r) (List.cons (List SpM.Arity) (SpM.liftArs c k x) (SpM.liftGrp c k r))))
 (a/defn SpM.liftEs [c :- Nat, es :- (List SpM.Entry)] (List SpM.Entry)
   (match es
     (List.nil) (List.nil SpM.Entry)
     (List.cons x r) (List.cons SpM.Entry (SpM.liftE c x) (SpM.liftEs c r))))
 (a/defn SpM.liftCs [c :- Nat, cs :- (List SpM.Catch)] (List SpM.Catch)
   (match cs
     (List.nil) (List.nil SpM.Catch)
     (List.cons x r) (List.cons SpM.Catch (SpM.liftC c x) (SpM.liftCs c r))))
 (a/defn SpM.liftO [c :- Nat, o :- (Option SpM.Tm)] (Option SpM.Tm)
   (match o
     (Option.none) (Option.none SpM.Tm)
     (Option.some x) (Option.some SpM.Tm (SpM.lift c x))))
 (a/defn SpM.liftPs [c :- Nat, ps :- (List (Prod (List Nat) SpM.Tm))] (List (Prod (List Nat) SpM.Tm))
   (match ps
     (List.nil) (List.nil (Prod (List Nat) SpM.Tm))
     (List.cons x r) (List.cons (Prod (List Nat) SpM.Tm) (SpM.liftP c x) (SpM.liftPs c r))))
 (a/defn SpM.liftP [c :- Nat, p :- (Prod (List Nat) SpM.Tm)] (Prod (List Nat) SpM.Tm)
   (match p (Prod.mk g x) (Prod.mk (List Nat) SpM.Tm g (SpM.lift c x)))))

;; ---------------------------------------------------------------------------
;; Values (§3.3): lit fnv grp vref cell; coll hmap ent exn when every part is a value.
;; The block covers only Tm, Entry, List Tm, List Entry of the inductive group.

(a/mutual
 (a/defn SpM.isVal [t :- SpM.Tm] Bool
   (match t
     (SpM.Tm.lit a) true
     (SpM.Tm.coll k xs) (SpM.isValL xs)
     (SpM.Tm.hmap o es) (SpM.isValEs es)
     (SpM.Tm.ent e) (SpM.isValE e)
     (SpM.Tm.fnv id self ars) true
     (SpM.Tm.grp id fs i) true
     (SpM.Tm.vref g) true
     (SpM.Tm.cell id) true
     (SpM.Tm.exn k m d c) (Bool.and (SpM.isVal m) (Bool.and (SpM.isVal d) (SpM.isVal c)))
     _ false))
 (a/defn SpM.isValE [e :- SpM.Entry] Bool
   (match e (SpM.Entry.mk k v) (Bool.and (SpM.isVal k) (SpM.isVal v))))
 (a/defn SpM.isValL [xs :- (List SpM.Tm)] Bool
   (match xs (List.nil) true (List.cons x r) (Bool.and (SpM.isVal x) (SpM.isValL r))))
 (a/defn SpM.isValEs [es :- (List SpM.Entry)] Bool
   (match es (List.nil) true (List.cons x r) (Bool.and (SpM.isValE x) (SpM.isValEs r)))))

;; ---------------------------------------------------------------------------
;; Well-scopedness: every free index is below m. WS m t := wsb m t = true.

(a/mutual
 (a/defn SpM.wsb [m :- Nat, t :- SpM.Tm] Bool
   (match t
     (SpM.Tm.lit a) true
     (SpM.Tm.coll k xs) (SpM.wsbL m xs)
     (SpM.Tm.hmap o es) (SpM.wsbEs m es)
     (SpM.Tm.ent e) (SpM.wsbE m e)
     (SpM.Tm.fnv id self ars) (SpM.wsbArs m (SpM.restN self) ars)
     (SpM.Tm.grp id fs i) (SpM.wsbGrp m (List.length (List SpM.Arity) fs) fs)
     (SpM.Tm.vref g) true
     (SpM.Tm.cell id) true
     (SpM.Tm.exn k x d c) (Bool.and (SpM.wsb m x) (Bool.and (SpM.wsb m d) (SpM.wsb m c)))
     (SpM.Tm.var i) (Nat.blt i m)
     (SpM.Tm.app f xs) (Bool.and (SpM.wsb m f) (SpM.wsbL m xs))
     (SpM.Tm.let_ e b) (Bool.and (SpM.wsb m e) (SpM.wsb (+ m 1) b))
     (SpM.Tm.if_ c u e) (Bool.and (SpM.wsb m c) (Bool.and (SpM.wsb m u) (SpM.wsb m e)))
     (SpM.Tm.letfn_ fs b) (Bool.and (SpM.wsbGrp m (List.length (List SpM.Arity) fs) fs)
                                    (SpM.wsb (+ (List.length (List SpM.Arity) fs) m) b))
     (SpM.Tm.glob g) true
     (SpM.Tm.prim op xs) (SpM.wsbL m xs)
     (SpM.Tm.throw_ e) (SpM.wsb m e)
     (SpM.Tm.try_ b cs fin) (Bool.and (SpM.wsb m b) (Bool.and (SpM.wsbCs m cs) (SpM.wsbO m fin)))
     (SpM.Tm.def_ g e) (SpM.wsbO m e)
     (SpM.Tm.setv g e) (SpM.wsb m e)
     (SpM.Tm.binding_ ps b) (Bool.and (SpM.wsbPs m ps) (SpM.wsb m b))
     (SpM.Tm.bound fr b) (Bool.and (SpM.wsbPs m fr) (SpM.wsb m b))
     (SpM.Tm.quiet b) (SpM.wsb m b)))
 (a/defn SpM.wsbAr [m :- Nat, s :- Nat, ar :- SpM.Arity] Bool
   (match ar (SpM.Arity.mk n r b) (SpM.wsb (+ (+ s (+ n (SpM.restN r))) m) b)))
 (a/defn SpM.wsbE [m :- Nat, e :- SpM.Entry] Bool
   (match e (SpM.Entry.mk k x) (Bool.and (SpM.wsb m k) (SpM.wsb m x))))
 (a/defn SpM.wsbC [m :- Nat, c :- SpM.Catch] Bool
   (match c (SpM.Catch.mk sel h) (SpM.wsb (+ m 1) h)))
 (a/defn SpM.wsbL [m :- Nat, xs :- (List SpM.Tm)] Bool
   (match xs (List.nil) true (List.cons x r) (Bool.and (SpM.wsb m x) (SpM.wsbL m r))))
 (a/defn SpM.wsbArs [m :- Nat, s :- Nat, ars :- (List SpM.Arity)] Bool
   (match ars (List.nil) true (List.cons x r) (Bool.and (SpM.wsbAr m s x) (SpM.wsbArs m s r))))
 (a/defn SpM.wsbGrp [m :- Nat, k :- Nat, fs :- (List (List SpM.Arity))] Bool
   (match fs (List.nil) true (List.cons x r) (Bool.and (SpM.wsbArs m k x) (SpM.wsbGrp m k r))))
 (a/defn SpM.wsbEs [m :- Nat, es :- (List SpM.Entry)] Bool
   (match es (List.nil) true (List.cons x r) (Bool.and (SpM.wsbE m x) (SpM.wsbEs m r))))
 (a/defn SpM.wsbCs [m :- Nat, cs :- (List SpM.Catch)] Bool
   (match cs (List.nil) true (List.cons x r) (Bool.and (SpM.wsbC m x) (SpM.wsbCs m r))))
 (a/defn SpM.wsbO [m :- Nat, o :- (Option SpM.Tm)] Bool
   (match o (Option.none) true (Option.some x) (SpM.wsb m x)))
 (a/defn SpM.wsbPs [m :- Nat, ps :- (List (Prod (List Nat) SpM.Tm))] Bool
   (match ps (List.nil) true (List.cons x r) (Bool.and (SpM.wsbP m x) (SpM.wsbPs m r))))
 (a/defn SpM.wsbP [m :- Nat, p :- (Prod (List Nat) SpM.Tm)] Bool
   (match p (Prod.mk g x) (SpM.wsb m x))))

;; ---------------------------------------------------------------------------
;; Lemmas. Ansatz's `induction` refuses nested/mutual types (as Lean's does), and has no
;; `induction … using r (motive_2 := …)`: every lemma applies the block's recursor
;; `@SpM.Tm.rec` with its 12 motives (Tm, Arity, Entry, Catch, List Tm, List Entry,
;; List Arity, List (List Arity), List Catch, Option Tm, List (Prod (List Nat) Tm),
;; Prod (List Nat) Tm) and closes the 41 minor premises.
;;
;; Convention that keeps the arithmetic syntactic: a binder offset is added on the LEFT
;; (`(+ k j)` for an arity body or a letfn group, `(+ j 1)` for let_/catch), so that
;; `k + (j + 1)` and `(k + j) + 1` meet under Nat.add_assoc.

(a/theorem SpM.substVar-lt [v :- SpM.Tm, i :- Nat, j :- Nat, h :- (< i j)]
  (= SpM.Tm (SpM.substVar v i j) (SpM.Tm.var i))
  (simp [SpM.substVar])
  (split_ifs)
  (all_goals (simp_all [Nat.beq_eq, Nat.blt_eq]))
  (all_goals (omega)))

;; L1: substitution at an index the term does not reach is the identity
;; (so a closed term is unchanged by any closed-value substitution).
(a/theorem SpM.subst-id [v :- SpM.Tm, t :- SpM.Tm]
  (forall [j :- Nat] (=> (= Bool (SpM.wsb j t) true) (= SpM.Tm (SpM.subst j v t) t)))
  (apply (at!SpM.Tm.rec
          (fn [t :- SpM.Tm] (forall [j :- Nat] (=> (= Bool (SpM.wsb j t) true) (= SpM.Tm (SpM.subst j v t) t))))
          (fn [x :- SpM.Arity] (forall [j :- Nat] (forall [s :- Nat] (=> (= Bool (SpM.wsbAr j s x) true) (= SpM.Arity (SpM.substAr j v s x) x)))))
          (fn [x :- SpM.Entry] (forall [j :- Nat] (=> (= Bool (SpM.wsbE j x) true) (= SpM.Entry (SpM.substE j v x) x))))
          (fn [x :- SpM.Catch] (forall [j :- Nat] (=> (= Bool (SpM.wsbC j x) true) (= SpM.Catch (SpM.substC j v x) x))))
          (fn [x :- (List SpM.Tm)] (forall [j :- Nat] (=> (= Bool (SpM.wsbL j x) true) (= (List SpM.Tm) (SpM.substL j v x) x))))
          (fn [x :- (List SpM.Entry)] (forall [j :- Nat] (=> (= Bool (SpM.wsbEs j x) true) (= (List SpM.Entry) (SpM.substEs j v x) x))))
          (fn [x :- (List SpM.Arity)] (forall [j :- Nat] (forall [s :- Nat] (=> (= Bool (SpM.wsbArs j s x) true) (= (List SpM.Arity) (SpM.substArs j v s x) x)))))
          (fn [x :- (List (List SpM.Arity))] (forall [j :- Nat] (forall [k :- Nat] (=> (= Bool (SpM.wsbGrp j k x) true) (= (List (List SpM.Arity)) (SpM.substGrp j v k x) x)))))
          (fn [x :- (List SpM.Catch)] (forall [j :- Nat] (=> (= Bool (SpM.wsbCs j x) true) (= (List SpM.Catch) (SpM.substCs j v x) x))))
          (fn [x :- (Option SpM.Tm)] (forall [j :- Nat] (=> (= Bool (SpM.wsbO j x) true) (= (Option SpM.Tm) (SpM.substO j v x) x))))
          (fn [x :- (List (Prod (List Nat) SpM.Tm))] (forall [j :- Nat] (=> (= Bool (SpM.wsbPs j x) true) (= (List (Prod (List Nat) SpM.Tm)) (SpM.substPs j v x) x))))
          (fn [x :- (Prod (List Nat) SpM.Tm)] (forall [j :- Nat] (=> (= Bool (SpM.wsbP j x) true) (= (Prod (List Nat) SpM.Tm) (SpM.substP j v x) x))))))
  ;; `intro`, not `intros`: see RESULTS.md, gap G4 (simp_all and an IH whose side condition
  ;; needs a hypothesis simp_all itself simplified)
  (all_goals (intro))
  (all_goals (simp_all [SpM.subst SpM.substAr SpM.substE SpM.substC SpM.substL SpM.substArs SpM.substGrp
                        SpM.substEs SpM.substCs SpM.substO SpM.substPs SpM.substP
                        SpM.wsb SpM.wsbAr SpM.wsbE SpM.wsbC SpM.wsbL SpM.wsbArs SpM.wsbGrp
                        SpM.wsbEs SpM.wsbCs SpM.wsbO SpM.wsbPs SpM.wsbP SpM.substVar-lt])))

;; L2a: weakening by one, then from 0 to any depth (a closed value is well-scoped everywhere).
(a/theorem SpM.ws-weaken [t :- SpM.Tm]
  (forall [m :- Nat] (=> (= Bool (SpM.wsb m t) true) (= Bool (SpM.wsb (+ m 1) t) true)))
  (apply (at!SpM.Tm.rec
          (fn [t :- SpM.Tm] (forall [m :- Nat] (=> (= Bool (SpM.wsb m t) true) (= Bool (SpM.wsb (+ m 1) t) true))))
          (fn [x :- SpM.Arity] (forall [m :- Nat] (forall [s :- Nat] (=> (= Bool (SpM.wsbAr m s x) true) (= Bool (SpM.wsbAr (+ m 1) s x) true)))))
          (fn [x :- SpM.Entry] (forall [m :- Nat] (=> (= Bool (SpM.wsbE m x) true) (= Bool (SpM.wsbE (+ m 1) x) true))))
          (fn [x :- SpM.Catch] (forall [m :- Nat] (=> (= Bool (SpM.wsbC m x) true) (= Bool (SpM.wsbC (+ m 1) x) true))))
          (fn [x :- (List SpM.Tm)] (forall [m :- Nat] (=> (= Bool (SpM.wsbL m x) true) (= Bool (SpM.wsbL (+ m 1) x) true))))
          (fn [x :- (List SpM.Entry)] (forall [m :- Nat] (=> (= Bool (SpM.wsbEs m x) true) (= Bool (SpM.wsbEs (+ m 1) x) true))))
          (fn [x :- (List SpM.Arity)] (forall [m :- Nat] (forall [s :- Nat] (=> (= Bool (SpM.wsbArs m s x) true) (= Bool (SpM.wsbArs (+ m 1) s x) true)))))
          (fn [x :- (List (List SpM.Arity))] (forall [m :- Nat] (forall [k :- Nat] (=> (= Bool (SpM.wsbGrp m k x) true) (= Bool (SpM.wsbGrp (+ m 1) k x) true)))))
          (fn [x :- (List SpM.Catch)] (forall [m :- Nat] (=> (= Bool (SpM.wsbCs m x) true) (= Bool (SpM.wsbCs (+ m 1) x) true))))
          (fn [x :- (Option SpM.Tm)] (forall [m :- Nat] (=> (= Bool (SpM.wsbO m x) true) (= Bool (SpM.wsbO (+ m 1) x) true))))
          (fn [x :- (List (Prod (List Nat) SpM.Tm))] (forall [m :- Nat] (=> (= Bool (SpM.wsbPs m x) true) (= Bool (SpM.wsbPs (+ m 1) x) true))))
          (fn [x :- (Prod (List Nat) SpM.Tm)] (forall [m :- Nat] (=> (= Bool (SpM.wsbP m x) true) (= Bool (SpM.wsbP (+ m 1) x) true))))))
  (all_goals (intro))
  (all_goals (simp_all [SpM.wsb SpM.wsbAr SpM.wsbE SpM.wsbC SpM.wsbL SpM.wsbArs SpM.wsbGrp
                        SpM.wsbEs SpM.wsbCs SpM.wsbO SpM.wsbPs SpM.wsbP <- Nat.add_assoc]))
  (all_goals (omega)))

(a/theorem SpM.ws-closed [v :- SpM.Tm, h :- (= Bool (SpM.wsb 0 v) true), k :- Nat]
  (= Bool (SpM.wsb k v) true)
  (induction k)
  (all_goals (first (exact h) (apply (SpM.ws-weaken v))))
  (all_goals (assumption)))

;; L2: well-scopedness is preserved by closed-value substitution.
(a/theorem SpM.substGrp-length [j :- Nat, v :- SpM.Tm, k :- Nat, fs :- (List (List SpM.Arity))]
  (= Nat (List.length (List SpM.Arity) (SpM.substGrp j v k fs)) (List.length (List SpM.Arity) fs))
  (induction fs)
  (all_goals (simp_all [SpM.substGrp])))

(a/theorem SpM.beq-false-ne [a :- Nat, b :- Nat, h :- (= Bool (Nat.beq a b) false)] (Not (= Nat a b))
  (grind))

(a/theorem SpM.ws-substVar [v :- SpM.Tm, hv :- (forall [k :- Nat] (= Bool (SpM.wsb k v) true)),
                            i :- Nat, j :- Nat, h :- (< i (+ j 1))]
  (= Bool (SpM.wsb j (SpM.substVar v i j)) true)
  (simp [SpM.substVar])
  (split_ifs)
  (all_goals (simp_all [Nat.beq_eq Nat.blt_eq SpM.wsb]))
  (all_goals (have hne (Not (= Nat i j))))
  (all_goals (try (apply SpM.beq-false-ne) (assumption)))
  (all_goals (omega)))

(a/theorem SpM.ws-subst [v :- SpM.Tm, hv :- (forall [k :- Nat] (= Bool (SpM.wsb k v) true)), t :- SpM.Tm]
  (forall [j :- Nat] (=> (= Bool (SpM.wsb (+ j 1) t) true) (= Bool (SpM.wsb j (SpM.subst j v t)) true)))
  (apply (at!SpM.Tm.rec
          (fn [t :- SpM.Tm] (forall [j :- Nat] (=> (= Bool (SpM.wsb (+ j 1) t) true) (= Bool (SpM.wsb j (SpM.subst j v t)) true))))
          (fn [x :- SpM.Arity] (forall [j :- Nat] (forall [s :- Nat] (=> (= Bool (SpM.wsbAr (+ j 1) s x) true) (= Bool (SpM.wsbAr j s (SpM.substAr j v s x)) true)))))
          (fn [x :- SpM.Entry] (forall [j :- Nat] (=> (= Bool (SpM.wsbE (+ j 1) x) true) (= Bool (SpM.wsbE j (SpM.substE j v x)) true))))
          (fn [x :- SpM.Catch] (forall [j :- Nat] (=> (= Bool (SpM.wsbC (+ j 1) x) true) (= Bool (SpM.wsbC j (SpM.substC j v x)) true))))
          (fn [x :- (List SpM.Tm)] (forall [j :- Nat] (=> (= Bool (SpM.wsbL (+ j 1) x) true) (= Bool (SpM.wsbL j (SpM.substL j v x)) true))))
          (fn [x :- (List SpM.Entry)] (forall [j :- Nat] (=> (= Bool (SpM.wsbEs (+ j 1) x) true) (= Bool (SpM.wsbEs j (SpM.substEs j v x)) true))))
          (fn [x :- (List SpM.Arity)] (forall [j :- Nat] (forall [s :- Nat] (=> (= Bool (SpM.wsbArs (+ j 1) s x) true) (= Bool (SpM.wsbArs j s (SpM.substArs j v s x)) true)))))
          (fn [x :- (List (List SpM.Arity))] (forall [j :- Nat] (forall [k :- Nat] (=> (= Bool (SpM.wsbGrp (+ j 1) k x) true) (= Bool (SpM.wsbGrp j k (SpM.substGrp j v k x)) true)))))
          (fn [x :- (List SpM.Catch)] (forall [j :- Nat] (=> (= Bool (SpM.wsbCs (+ j 1) x) true) (= Bool (SpM.wsbCs j (SpM.substCs j v x)) true))))
          (fn [x :- (Option SpM.Tm)] (forall [j :- Nat] (=> (= Bool (SpM.wsbO (+ j 1) x) true) (= Bool (SpM.wsbO j (SpM.substO j v x)) true))))
          (fn [x :- (List (Prod (List Nat) SpM.Tm))] (forall [j :- Nat] (=> (= Bool (SpM.wsbPs (+ j 1) x) true) (= Bool (SpM.wsbPs j (SpM.substPs j v x)) true))))
          (fn [x :- (Prod (List Nat) SpM.Tm)] (forall [j :- Nat] (=> (= Bool (SpM.wsbP (+ j 1) x) true) (= Bool (SpM.wsbP j (SpM.substP j v x)) true))))))
  (all_goals (intro))
  (all_goals (simp_all [SpM.subst SpM.substAr SpM.substE SpM.substC SpM.substL SpM.substArs SpM.substGrp
                        SpM.substEs SpM.substCs SpM.substO SpM.substPs SpM.substP
                        SpM.wsb SpM.wsbAr SpM.wsbE SpM.wsbC SpM.wsbL SpM.wsbArs SpM.wsbGrp
                        SpM.wsbEs SpM.wsbCs SpM.wsbO SpM.wsbPs SpM.wsbP SpM.substGrp-length
                        SpM.ws-substVar hv Nat.add_assoc])))

;; L3: valuehood is preserved by lifting (motives for the types isVal does not visit are True).
(a/theorem SpM.isVal-liftVar [c :- Nat, i :- Nat] (= Bool (SpM.isVal (SpM.liftVar c i)) false)
  (simp [SpM.liftVar])
  (split)
  (all_goals (simp [SpM.isVal])))

(a/theorem SpM.isVal-lift [t :- SpM.Tm]
  (forall [c :- Nat] (= Bool (SpM.isVal (SpM.lift c t)) (SpM.isVal t)))
  (apply (at!SpM.Tm.rec
          (fn [t :- SpM.Tm] (forall [c :- Nat] (= Bool (SpM.isVal (SpM.lift c t)) (SpM.isVal t))))
          (fn [x :- SpM.Arity] True)
          (fn [x :- SpM.Entry] (forall [c :- Nat] (= Bool (SpM.isValE (SpM.liftE c x)) (SpM.isValE x))))
          (fn [x :- SpM.Catch] True)
          (fn [x :- (List SpM.Tm)] (forall [c :- Nat] (= Bool (SpM.isValL (SpM.liftL c x)) (SpM.isValL x))))
          (fn [x :- (List SpM.Entry)] (forall [c :- Nat] (= Bool (SpM.isValEs (SpM.liftEs c x)) (SpM.isValEs x))))
          (fn [x :- (List SpM.Arity)] True)
          (fn [x :- (List (List SpM.Arity))] True)
          (fn [x :- (List SpM.Catch)] True)
          (fn [x :- (Option SpM.Tm)] True)
          (fn [x :- (List (Prod (List Nat) SpM.Tm))] True)
          (fn [x :- (Prod (List Nat) SpM.Tm)] True)))
  (all_goals (try (intro)))
  (all_goals (simp_all [SpM.lift SpM.liftE SpM.liftL SpM.liftEs SpM.isVal SpM.isValE SpM.isValL SpM.isValEs
                        SpM.isVal-liftVar])))

;; L4: one `ev` case — β for a single fixed arity (no self, one parameter, no rest).
;; One constructor level per match: a single nested pattern
;;   (app (fnv id false (cons (Arity.mk 1 false b) nil)) (cons x nil))
;; does not finish compiling to Clojure (RESULTS.md, gap G5).
(a/defn SpM.betaAr [x :- SpM.Tm, ar :- SpM.Arity] (Option SpM.Tm)
  (match ar
    (SpM.Arity.mk n r b) (match (Bool.and (Nat.beq n 1) (Bool.not r))
                    true (match (SpM.isVal x) true (Option.some SpM.Tm (SpM.subst 0 x b)) false (Option.none SpM.Tm))
                    false (Option.none SpM.Tm))))

(a/defn SpM.betaFn [f :- SpM.Tm, x :- SpM.Tm] (Option SpM.Tm)
  (match f
    (SpM.Tm.fnv id self ars)
    (match self
      true (Option.none SpM.Tm)
      false (match ars
              (List.nil) (Option.none SpM.Tm)
              (List.cons ar rest) (match rest (List.nil) (SpM.betaAr x ar) (List.cons a2 r2) (Option.none SpM.Tm))))
    _ (Option.none SpM.Tm)))

(a/defn SpM.beta [t :- SpM.Tm] (Option SpM.Tm)
  (match t
    (SpM.Tm.app f xs) (match xs
                        (List.nil) (Option.none SpM.Tm)
                        (List.cons x rest) (match rest (List.nil) (SpM.betaFn f x) (List.cons y r2) (Option.none SpM.Tm)))
    _ (Option.none SpM.Tm)))

(a/theorem SpM.beta-step [id :- Nat, b :- SpM.Tm, x :- SpM.Tm, hx :- (= Bool (SpM.isVal x) true)]
  (= (Option SpM.Tm)
     (SpM.beta (SpM.Tm.app (SpM.Tm.fnv id false (List.cons SpM.Arity (SpM.Arity.mk 1 false b) (List.nil SpM.Arity)))
                           (List.cons SpM.Tm x (List.nil SpM.Tm))))
     (Option.some SpM.Tm (SpM.subst 0 x b)))
  (simp [SpM.beta SpM.betaFn SpM.betaAr hx]))

(a/theorem SpM.beta-ws [id :- Nat, b :- SpM.Tm, x :- SpM.Tm,
                        h :- (= Bool (SpM.wsb 0 (SpM.Tm.app (SpM.Tm.fnv id false (List.cons SpM.Arity (SpM.Arity.mk 1 false b) (List.nil SpM.Arity)))
                                                            (List.cons SpM.Tm x (List.nil SpM.Tm)))) true)]
  (= Bool (SpM.wsb 0 (SpM.subst 0 x b)) true)
  (simp [SpM.wsb SpM.wsbL SpM.wsbArs SpM.wsbAr SpM.restN] at h)
  (apply (SpM.ws-subst x (SpM.ws-closed x (And.right h)) b 0))
  (exact (And.left h)))
