;; S1a spike, variant (P): ONE nested inductive Tm; the records are products:
;; Arity = Prod Nat (Prod Bool Tm), Entry = Prod Tm Tm, Catch = Prod Sel Tm. Design: doc/clj-core-design.md §3.3 (branch
;; clj-core/m1-design). Loaded form by form by harness.clj after l0.clj.
(in-ns 'clj-core-spike)

;; ---------------------------------------------------------------------------
;; Types

(a/inductive SpP.Tm []
  ;; values
  (lit    [a CljCore.Atom])
  (coll   [k CljCore.Kind] [items (List SpP.Tm)])
  (hmap   [o CljCore.Ord] [es (List (Prod SpP.Tm SpP.Tm))])          ; entries: (k, v)
  (ent    [e (Prod SpP.Tm SpP.Tm)])
  (fnv    [id Nat] [self Bool] [ars (List (Prod Nat (Prod Bool SpP.Tm)))])  ; arity: (n, rest?, body)
  (grp    [id Nat] [fs (List (List (Prod Nat (Prod Bool SpP.Tm))))] [i Nat])
  (vref   [g (List Nat)])
  (cell   [id Nat])
  (exn    [k CljCore.ErrKind] [msg SpP.Tm] [data SpP.Tm] [cause SpP.Tm])
  ;; control
  (var    [i Nat])
  (app    [f SpP.Tm] [as (List SpP.Tm)])
  (let_   [e SpP.Tm] [b SpP.Tm])
  (if_    [c SpP.Tm] [t SpP.Tm] [e SpP.Tm])
  (letfn_ [fs (List (List (Prod Nat (Prod Bool SpP.Tm))))] [b SpP.Tm])
  (glob   [g (List Nat)])
  (prim   [op CljCore.PrimOp] [as (List SpP.Tm)])
  (throw_ [e SpP.Tm])
  (try_   [b SpP.Tm] [cs (List (Prod CljCore.Sel SpP.Tm))] [fin (Option SpP.Tm)])  ; catch: (sel, h)
  (def_   [g (List Nat)] [e (Option SpP.Tm)])
  (setv   [g (List Nat)] [e SpP.Tm])
  (binding_ [ps (List (Prod (List Nat) SpP.Tm))] [b SpP.Tm])
  ;; runtime forms
  (bound  [fr (List (Prod (List Nat) SpP.Tm))] [b SpP.Tm])
  (quiet  [b SpP.Tm]))

;; ---------------------------------------------------------------------------
;; Substitution of a closed value v for index j (indices above j drop by one).
;; An arity body binds `s` (self: 0/1; a group: k) + n + rest? variables.

(a/defn SpP.substVar [v :- SpP.Tm, i :- Nat, j :- Nat] SpP.Tm
  (match (Nat.beq i j)
    true v
    false (match (Nat.blt j i) true (SpP.Tm.var (Nat.sub i 1)) false (SpP.Tm.var i))))

(a/defn SpP.restN [r :- Bool] Nat (match r true 1 false 0))

(a/mutual
 (a/defn SpP.subst [j :- Nat, v :- SpP.Tm, t :- SpP.Tm] SpP.Tm
   (match t
     (SpP.Tm.lit a) (SpP.Tm.lit a)
     (SpP.Tm.coll k xs) (SpP.Tm.coll k (SpP.substL j v xs))
     (SpP.Tm.hmap o es) (SpP.Tm.hmap o (SpP.substEs j v es))
     (SpP.Tm.ent e) (SpP.Tm.ent (SpP.substE j v e))
     (SpP.Tm.fnv id self ars) (SpP.Tm.fnv id self (SpP.substArs j v (SpP.restN self) ars))
     (SpP.Tm.grp id fs i) (SpP.Tm.grp id (SpP.substGrp j v (List.length (List (Prod Nat (Prod Bool SpP.Tm))) fs) fs) i)
     (SpP.Tm.vref g) (SpP.Tm.vref g)
     (SpP.Tm.cell id) (SpP.Tm.cell id)
     (SpP.Tm.exn k m d c) (SpP.Tm.exn k (SpP.subst j v m) (SpP.subst j v d) (SpP.subst j v c))
     (SpP.Tm.var i) (SpP.substVar v i j)
     (SpP.Tm.app f xs) (SpP.Tm.app (SpP.subst j v f) (SpP.substL j v xs))
     (SpP.Tm.let_ e b) (SpP.Tm.let_ (SpP.subst j v e) (SpP.subst (+ j 1) v b))
     (SpP.Tm.if_ c u e) (SpP.Tm.if_ (SpP.subst j v c) (SpP.subst j v u) (SpP.subst j v e))
     (SpP.Tm.letfn_ fs b) (SpP.Tm.letfn_ (SpP.substGrp j v (List.length (List (Prod Nat (Prod Bool SpP.Tm))) fs) fs)
                                         (SpP.subst (+ (List.length (List (Prod Nat (Prod Bool SpP.Tm))) fs) j) v b))
     (SpP.Tm.glob g) (SpP.Tm.glob g)
     (SpP.Tm.prim op xs) (SpP.Tm.prim op (SpP.substL j v xs))
     (SpP.Tm.throw_ e) (SpP.Tm.throw_ (SpP.subst j v e))
     (SpP.Tm.try_ b cs fin) (SpP.Tm.try_ (SpP.subst j v b) (SpP.substCs j v cs) (SpP.substO j v fin))
     (SpP.Tm.def_ g e) (SpP.Tm.def_ g (SpP.substO j v e))
     (SpP.Tm.setv g e) (SpP.Tm.setv g (SpP.subst j v e))
     (SpP.Tm.binding_ ps b) (SpP.Tm.binding_ (SpP.substPs j v ps) (SpP.subst j v b))
     (SpP.Tm.bound fr b) (SpP.Tm.bound (SpP.substPs j v fr) (SpP.subst j v b))
     (SpP.Tm.quiet b) (SpP.Tm.quiet (SpP.subst j v b))))
 (a/defn SpP.substAr [j :- Nat, v :- SpP.Tm, s :- Nat, ar :- (Prod Nat (Prod Bool SpP.Tm))] (Prod Nat (Prod Bool SpP.Tm))
   (match ar
     (Prod.mk n (Prod.mk r b)) (Prod.mk Nat (Prod Bool SpP.Tm) n (Prod.mk Bool SpP.Tm r (SpP.subst (+ (+ s (+ n (SpP.restN r))) j) v b)))))
 (a/defn SpP.substE [j :- Nat, v :- SpP.Tm, e :- (Prod SpP.Tm SpP.Tm)] (Prod SpP.Tm SpP.Tm)
   (match e (Prod.mk k x) (Prod.mk SpP.Tm SpP.Tm (SpP.subst j v k) (SpP.subst j v x))))
 (a/defn SpP.substC [j :- Nat, v :- SpP.Tm, c :- (Prod CljCore.Sel SpP.Tm)] (Prod CljCore.Sel SpP.Tm)
   (match c (Prod.mk sel h) (Prod.mk CljCore.Sel SpP.Tm sel (SpP.subst (+ j 1) v h))))
 (a/defn SpP.substL [j :- Nat, v :- SpP.Tm, xs :- (List SpP.Tm)] (List SpP.Tm)
   (match xs
     (List.nil) (List.nil SpP.Tm)
     (List.cons x r) (List.cons SpP.Tm (SpP.subst j v x) (SpP.substL j v r))))
 (a/defn SpP.substArs [j :- Nat, v :- SpP.Tm, s :- Nat, ars :- (List (Prod Nat (Prod Bool SpP.Tm)))] (List (Prod Nat (Prod Bool SpP.Tm)))
   (match ars
     (List.nil) (List.nil (Prod Nat (Prod Bool SpP.Tm)))
     (List.cons x r) (List.cons (Prod Nat (Prod Bool SpP.Tm)) (SpP.substAr j v s x) (SpP.substArs j v s r))))
 (a/defn SpP.substGrp [j :- Nat, v :- SpP.Tm, k :- Nat, fs :- (List (List (Prod Nat (Prod Bool SpP.Tm))))] (List (List (Prod Nat (Prod Bool SpP.Tm))))
   (match fs
     (List.nil) (List.nil (List (Prod Nat (Prod Bool SpP.Tm))))
     (List.cons x r) (List.cons (List (Prod Nat (Prod Bool SpP.Tm))) (SpP.substArs j v k x) (SpP.substGrp j v k r))))
 (a/defn SpP.substEs [j :- Nat, v :- SpP.Tm, es :- (List (Prod SpP.Tm SpP.Tm))] (List (Prod SpP.Tm SpP.Tm))
   (match es
     (List.nil) (List.nil (Prod SpP.Tm SpP.Tm))
     (List.cons x r) (List.cons (Prod SpP.Tm SpP.Tm) (SpP.substE j v x) (SpP.substEs j v r))))
 (a/defn SpP.substCs [j :- Nat, v :- SpP.Tm, cs :- (List (Prod CljCore.Sel SpP.Tm))] (List (Prod CljCore.Sel SpP.Tm))
   (match cs
     (List.nil) (List.nil (Prod CljCore.Sel SpP.Tm))
     (List.cons x r) (List.cons (Prod CljCore.Sel SpP.Tm) (SpP.substC j v x) (SpP.substCs j v r))))
 (a/defn SpP.substO [j :- Nat, v :- SpP.Tm, o :- (Option SpP.Tm)] (Option SpP.Tm)
   (match o
     (Option.none) (Option.none SpP.Tm)
     (Option.some x) (Option.some SpP.Tm (SpP.subst j v x))))
 (a/defn SpP.substPs [j :- Nat, v :- SpP.Tm, ps :- (List (Prod (List Nat) SpP.Tm))] (List (Prod (List Nat) SpP.Tm))
   (match ps
     (List.nil) (List.nil (Prod (List Nat) SpP.Tm))
     (List.cons x r) (List.cons (Prod (List Nat) SpP.Tm) (SpP.substP j v x) (SpP.substPs j v r))))
 (a/defn SpP.substP [j :- Nat, v :- SpP.Tm, p :- (Prod (List Nat) SpP.Tm)] (Prod (List Nat) SpP.Tm)
   (match p (Prod.mk g x) (Prod.mk (List Nat) SpP.Tm g (SpP.subst j v x)))))

;; ---------------------------------------------------------------------------
;; Lifting: indices at or above the cutoff c move up by one.

(a/defn SpP.liftVar [c :- Nat, i :- Nat] SpP.Tm
  (match (Nat.blt i c) true (SpP.Tm.var i) false (SpP.Tm.var (+ i 1))))

(a/mutual
 (a/defn SpP.lift [c :- Nat, t :- SpP.Tm] SpP.Tm
   (match t
     (SpP.Tm.lit a) (SpP.Tm.lit a)
     (SpP.Tm.coll k xs) (SpP.Tm.coll k (SpP.liftL c xs))
     (SpP.Tm.hmap o es) (SpP.Tm.hmap o (SpP.liftEs c es))
     (SpP.Tm.ent e) (SpP.Tm.ent (SpP.liftE c e))
     (SpP.Tm.fnv id self ars) (SpP.Tm.fnv id self (SpP.liftArs c (SpP.restN self) ars))
     (SpP.Tm.grp id fs i) (SpP.Tm.grp id (SpP.liftGrp c (List.length (List (Prod Nat (Prod Bool SpP.Tm))) fs) fs) i)
     (SpP.Tm.vref g) (SpP.Tm.vref g)
     (SpP.Tm.cell id) (SpP.Tm.cell id)
     (SpP.Tm.exn k m d x) (SpP.Tm.exn k (SpP.lift c m) (SpP.lift c d) (SpP.lift c x))
     (SpP.Tm.var i) (SpP.liftVar c i)
     (SpP.Tm.app f xs) (SpP.Tm.app (SpP.lift c f) (SpP.liftL c xs))
     (SpP.Tm.let_ e b) (SpP.Tm.let_ (SpP.lift c e) (SpP.lift (+ c 1) b))
     (SpP.Tm.if_ x u e) (SpP.Tm.if_ (SpP.lift c x) (SpP.lift c u) (SpP.lift c e))
     (SpP.Tm.letfn_ fs b) (SpP.Tm.letfn_ (SpP.liftGrp c (List.length (List (Prod Nat (Prod Bool SpP.Tm))) fs) fs)
                                         (SpP.lift (+ (List.length (List (Prod Nat (Prod Bool SpP.Tm))) fs) c) b))
     (SpP.Tm.glob g) (SpP.Tm.glob g)
     (SpP.Tm.prim op xs) (SpP.Tm.prim op (SpP.liftL c xs))
     (SpP.Tm.throw_ e) (SpP.Tm.throw_ (SpP.lift c e))
     (SpP.Tm.try_ b cs fin) (SpP.Tm.try_ (SpP.lift c b) (SpP.liftCs c cs) (SpP.liftO c fin))
     (SpP.Tm.def_ g e) (SpP.Tm.def_ g (SpP.liftO c e))
     (SpP.Tm.setv g e) (SpP.Tm.setv g (SpP.lift c e))
     (SpP.Tm.binding_ ps b) (SpP.Tm.binding_ (SpP.liftPs c ps) (SpP.lift c b))
     (SpP.Tm.bound fr b) (SpP.Tm.bound (SpP.liftPs c fr) (SpP.lift c b))
     (SpP.Tm.quiet b) (SpP.Tm.quiet (SpP.lift c b))))
 (a/defn SpP.liftAr [c :- Nat, s :- Nat, ar :- (Prod Nat (Prod Bool SpP.Tm))] (Prod Nat (Prod Bool SpP.Tm))
   (match ar (Prod.mk n (Prod.mk r b)) (Prod.mk Nat (Prod Bool SpP.Tm) n (Prod.mk Bool SpP.Tm r (SpP.lift (+ (+ s (+ n (SpP.restN r))) c) b)))))
 (a/defn SpP.liftE [c :- Nat, e :- (Prod SpP.Tm SpP.Tm)] (Prod SpP.Tm SpP.Tm)
   (match e (Prod.mk k x) (Prod.mk SpP.Tm SpP.Tm (SpP.lift c k) (SpP.lift c x))))
 (a/defn SpP.liftC [c :- Nat, x :- (Prod CljCore.Sel SpP.Tm)] (Prod CljCore.Sel SpP.Tm)
   (match x (Prod.mk sel h) (Prod.mk CljCore.Sel SpP.Tm sel (SpP.lift (+ c 1) h))))
 (a/defn SpP.liftL [c :- Nat, xs :- (List SpP.Tm)] (List SpP.Tm)
   (match xs
     (List.nil) (List.nil SpP.Tm)
     (List.cons x r) (List.cons SpP.Tm (SpP.lift c x) (SpP.liftL c r))))
 (a/defn SpP.liftArs [c :- Nat, s :- Nat, ars :- (List (Prod Nat (Prod Bool SpP.Tm)))] (List (Prod Nat (Prod Bool SpP.Tm)))
   (match ars
     (List.nil) (List.nil (Prod Nat (Prod Bool SpP.Tm)))
     (List.cons x r) (List.cons (Prod Nat (Prod Bool SpP.Tm)) (SpP.liftAr c s x) (SpP.liftArs c s r))))
 (a/defn SpP.liftGrp [c :- Nat, k :- Nat, fs :- (List (List (Prod Nat (Prod Bool SpP.Tm))))] (List (List (Prod Nat (Prod Bool SpP.Tm))))
   (match fs
     (List.nil) (List.nil (List (Prod Nat (Prod Bool SpP.Tm))))
     (List.cons x r) (List.cons (List (Prod Nat (Prod Bool SpP.Tm))) (SpP.liftArs c k x) (SpP.liftGrp c k r))))
 (a/defn SpP.liftEs [c :- Nat, es :- (List (Prod SpP.Tm SpP.Tm))] (List (Prod SpP.Tm SpP.Tm))
   (match es
     (List.nil) (List.nil (Prod SpP.Tm SpP.Tm))
     (List.cons x r) (List.cons (Prod SpP.Tm SpP.Tm) (SpP.liftE c x) (SpP.liftEs c r))))
 (a/defn SpP.liftCs [c :- Nat, cs :- (List (Prod CljCore.Sel SpP.Tm))] (List (Prod CljCore.Sel SpP.Tm))
   (match cs
     (List.nil) (List.nil (Prod CljCore.Sel SpP.Tm))
     (List.cons x r) (List.cons (Prod CljCore.Sel SpP.Tm) (SpP.liftC c x) (SpP.liftCs c r))))
 (a/defn SpP.liftO [c :- Nat, o :- (Option SpP.Tm)] (Option SpP.Tm)
   (match o
     (Option.none) (Option.none SpP.Tm)
     (Option.some x) (Option.some SpP.Tm (SpP.lift c x))))
 (a/defn SpP.liftPs [c :- Nat, ps :- (List (Prod (List Nat) SpP.Tm))] (List (Prod (List Nat) SpP.Tm))
   (match ps
     (List.nil) (List.nil (Prod (List Nat) SpP.Tm))
     (List.cons x r) (List.cons (Prod (List Nat) SpP.Tm) (SpP.liftP c x) (SpP.liftPs c r))))
 (a/defn SpP.liftP [c :- Nat, p :- (Prod (List Nat) SpP.Tm)] (Prod (List Nat) SpP.Tm)
   (match p (Prod.mk g x) (Prod.mk (List Nat) SpP.Tm g (SpP.lift c x)))))

;; ---------------------------------------------------------------------------
;; Values (§3.3): lit fnv grp vref cell; coll hmap ent exn when every part is a value.
;; The block covers only Tm, Entry, List Tm, List Entry of the inductive group.

(a/mutual
 (a/defn SpP.isVal [t :- SpP.Tm] Bool
   (match t
     (SpP.Tm.lit a) true
     (SpP.Tm.coll k xs) (SpP.isValL xs)
     (SpP.Tm.hmap o es) (SpP.isValEs es)
     (SpP.Tm.ent e) (SpP.isValE e)
     (SpP.Tm.fnv id self ars) true
     (SpP.Tm.grp id fs i) true
     (SpP.Tm.vref g) true
     (SpP.Tm.cell id) true
     (SpP.Tm.exn k m d c) (Bool.and (SpP.isVal m) (Bool.and (SpP.isVal d) (SpP.isVal c)))
     _ false))
 (a/defn SpP.isValE [e :- (Prod SpP.Tm SpP.Tm)] Bool
   (match e (Prod.mk k v) (Bool.and (SpP.isVal k) (SpP.isVal v))))
 (a/defn SpP.isValL [xs :- (List SpP.Tm)] Bool
   (match xs (List.nil) true (List.cons x r) (Bool.and (SpP.isVal x) (SpP.isValL r))))
 (a/defn SpP.isValEs [es :- (List (Prod SpP.Tm SpP.Tm))] Bool
   (match es (List.nil) true (List.cons x r) (Bool.and (SpP.isValE x) (SpP.isValEs r)))))

;; ---------------------------------------------------------------------------
;; Well-scopedness: every free index is below m. WS m t := wsb m t = true.

(a/mutual
 (a/defn SpP.wsb [m :- Nat, t :- SpP.Tm] Bool
   (match t
     (SpP.Tm.lit a) true
     (SpP.Tm.coll k xs) (SpP.wsbL m xs)
     (SpP.Tm.hmap o es) (SpP.wsbEs m es)
     (SpP.Tm.ent e) (SpP.wsbE m e)
     (SpP.Tm.fnv id self ars) (SpP.wsbArs m (SpP.restN self) ars)
     (SpP.Tm.grp id fs i) (SpP.wsbGrp m (List.length (List (Prod Nat (Prod Bool SpP.Tm))) fs) fs)
     (SpP.Tm.vref g) true
     (SpP.Tm.cell id) true
     (SpP.Tm.exn k x d c) (Bool.and (SpP.wsb m x) (Bool.and (SpP.wsb m d) (SpP.wsb m c)))
     (SpP.Tm.var i) (Nat.blt i m)
     (SpP.Tm.app f xs) (Bool.and (SpP.wsb m f) (SpP.wsbL m xs))
     (SpP.Tm.let_ e b) (Bool.and (SpP.wsb m e) (SpP.wsb (+ m 1) b))
     (SpP.Tm.if_ c u e) (Bool.and (SpP.wsb m c) (Bool.and (SpP.wsb m u) (SpP.wsb m e)))
     (SpP.Tm.letfn_ fs b) (Bool.and (SpP.wsbGrp m (List.length (List (Prod Nat (Prod Bool SpP.Tm))) fs) fs)
                                    (SpP.wsb (+ (List.length (List (Prod Nat (Prod Bool SpP.Tm))) fs) m) b))
     (SpP.Tm.glob g) true
     (SpP.Tm.prim op xs) (SpP.wsbL m xs)
     (SpP.Tm.throw_ e) (SpP.wsb m e)
     (SpP.Tm.try_ b cs fin) (Bool.and (SpP.wsb m b) (Bool.and (SpP.wsbCs m cs) (SpP.wsbO m fin)))
     (SpP.Tm.def_ g e) (SpP.wsbO m e)
     (SpP.Tm.setv g e) (SpP.wsb m e)
     (SpP.Tm.binding_ ps b) (Bool.and (SpP.wsbPs m ps) (SpP.wsb m b))
     (SpP.Tm.bound fr b) (Bool.and (SpP.wsbPs m fr) (SpP.wsb m b))
     (SpP.Tm.quiet b) (SpP.wsb m b)))
 (a/defn SpP.wsbAr [m :- Nat, s :- Nat, ar :- (Prod Nat (Prod Bool SpP.Tm))] Bool
   (match ar (Prod.mk n (Prod.mk r b)) (SpP.wsb (+ (+ s (+ n (SpP.restN r))) m) b)))
 (a/defn SpP.wsbE [m :- Nat, e :- (Prod SpP.Tm SpP.Tm)] Bool
   (match e (Prod.mk k x) (Bool.and (SpP.wsb m k) (SpP.wsb m x))))
 (a/defn SpP.wsbC [m :- Nat, c :- (Prod CljCore.Sel SpP.Tm)] Bool
   (match c (Prod.mk sel h) (SpP.wsb (+ m 1) h)))
 (a/defn SpP.wsbL [m :- Nat, xs :- (List SpP.Tm)] Bool
   (match xs (List.nil) true (List.cons x r) (Bool.and (SpP.wsb m x) (SpP.wsbL m r))))
 (a/defn SpP.wsbArs [m :- Nat, s :- Nat, ars :- (List (Prod Nat (Prod Bool SpP.Tm)))] Bool
   (match ars (List.nil) true (List.cons x r) (Bool.and (SpP.wsbAr m s x) (SpP.wsbArs m s r))))
 (a/defn SpP.wsbGrp [m :- Nat, k :- Nat, fs :- (List (List (Prod Nat (Prod Bool SpP.Tm))))] Bool
   (match fs (List.nil) true (List.cons x r) (Bool.and (SpP.wsbArs m k x) (SpP.wsbGrp m k r))))
 (a/defn SpP.wsbEs [m :- Nat, es :- (List (Prod SpP.Tm SpP.Tm))] Bool
   (match es (List.nil) true (List.cons x r) (Bool.and (SpP.wsbE m x) (SpP.wsbEs m r))))
 (a/defn SpP.wsbCs [m :- Nat, cs :- (List (Prod CljCore.Sel SpP.Tm))] Bool
   (match cs (List.nil) true (List.cons x r) (Bool.and (SpP.wsbC m x) (SpP.wsbCs m r))))
 (a/defn SpP.wsbO [m :- Nat, o :- (Option SpP.Tm)] Bool
   (match o (Option.none) true (Option.some x) (SpP.wsb m x)))
 (a/defn SpP.wsbPs [m :- Nat, ps :- (List (Prod (List Nat) SpP.Tm))] Bool
   (match ps (List.nil) true (List.cons x r) (Bool.and (SpP.wsbP m x) (SpP.wsbPs m r))))
 (a/defn SpP.wsbP [m :- Nat, p :- (Prod (List Nat) SpP.Tm)] Bool
   (match p (Prod.mk g x) (SpP.wsb m x))))

;; ---------------------------------------------------------------------------
;; Lemmas. Ansatz's `induction` refuses nested/mutual types (as Lean's does), and has no
;; `induction … using r (motive_2 := …)`: every lemma applies the block's recursor
;; `@SpP.Tm.rec` with its 13 motives (Tm and the kernel's 12 auxiliary nested types, in the
;; kernel's order, including `Prod Bool Tm` inside an arity) and closes the 42 minor premises.
;; `Prod Bool Tm` has no function of its own: its motive restates the ARITY property for every
;; `n`, because an arity `(n, p)` with an opaque `p` does not unfold `substAr`.
;;
;; Convention that keeps the arithmetic syntactic: a binder offset is added on the LEFT
;; (`(+ k j)` for an arity body or a letfn group, `(+ j 1)` for let_/catch), so that
;; `k + (j + 1)` and `(k + j) + 1` meet under Nat.add_assoc.

(a/theorem SpP.substVar-lt [v :- SpP.Tm, i :- Nat, j :- Nat, h :- (< i j)]
  (= SpP.Tm (SpP.substVar v i j) (SpP.Tm.var i))
  (simp [SpP.substVar])
  (split_ifs)
  (all_goals (simp_all [Nat.beq_eq, Nat.blt_eq]))
  (all_goals (omega)))

;; L1: substitution at an index the term does not reach is the identity
;; (so a closed term is unchanged by any closed-value substitution).
(a/theorem SpP.subst-id [v :- SpP.Tm, t :- SpP.Tm]
  (forall [j :- Nat] (=> (= Bool (SpP.wsb j t) true) (= SpP.Tm (SpP.subst j v t) t)))
  (apply (at!SpP.Tm.rec
          (fn [t :- SpP.Tm] (forall [j :- Nat] (=> (= Bool (SpP.wsb j t) true) (= SpP.Tm (SpP.subst j v t) t))))
          (fn [x :- (List SpP.Tm)] (forall [j :- Nat] (=> (= Bool (SpP.wsbL j x) true) (= (List SpP.Tm) (SpP.substL j v x) x))))
          (fn [x :- (List (Prod SpP.Tm SpP.Tm))] (forall [j :- Nat] (=> (= Bool (SpP.wsbEs j x) true) (= (List (Prod SpP.Tm SpP.Tm)) (SpP.substEs j v x) x))))
          (fn [x :- (Prod SpP.Tm SpP.Tm)] (forall [j :- Nat] (=> (= Bool (SpP.wsbE j x) true) (= (Prod SpP.Tm SpP.Tm) (SpP.substE j v x) x))))
          (fn [x :- (List (Prod Nat (Prod Bool SpP.Tm)))] (forall [j :- Nat] (forall [s :- Nat] (=> (= Bool (SpP.wsbArs j s x) true) (= (List (Prod Nat (Prod Bool SpP.Tm))) (SpP.substArs j v s x) x)))))
          (fn [x :- (List (List (Prod Nat (Prod Bool SpP.Tm))))] (forall [j :- Nat] (forall [k :- Nat] (=> (= Bool (SpP.wsbGrp j k x) true) (= (List (List (Prod Nat (Prod Bool SpP.Tm)))) (SpP.substGrp j v k x) x)))))
          (fn [x :- (List (Prod CljCore.Sel SpP.Tm))] (forall [j :- Nat] (=> (= Bool (SpP.wsbCs j x) true) (= (List (Prod CljCore.Sel SpP.Tm)) (SpP.substCs j v x) x))))
          (fn [x :- (Option SpP.Tm)] (forall [j :- Nat] (=> (= Bool (SpP.wsbO j x) true) (= (Option SpP.Tm) (SpP.substO j v x) x))))
          (fn [x :- (List (Prod (List Nat) SpP.Tm))] (forall [j :- Nat] (=> (= Bool (SpP.wsbPs j x) true) (= (List (Prod (List Nat) SpP.Tm)) (SpP.substPs j v x) x))))
          (fn [x :- (Prod Nat (Prod Bool SpP.Tm))] (forall [j :- Nat] (forall [s :- Nat] (=> (= Bool (SpP.wsbAr j s x) true) (= (Prod Nat (Prod Bool SpP.Tm)) (SpP.substAr j v s x) x)))))
          (fn [x :- (Prod CljCore.Sel SpP.Tm)] (forall [j :- Nat] (=> (= Bool (SpP.wsbC j x) true) (= (Prod CljCore.Sel SpP.Tm) (SpP.substC j v x) x))))
          (fn [x :- (Prod (List Nat) SpP.Tm)] (forall [j :- Nat] (=> (= Bool (SpP.wsbP j x) true) (= (Prod (List Nat) SpP.Tm) (SpP.substP j v x) x))))
          (fn [p :- (Prod Bool SpP.Tm)] (forall [n :- Nat] (forall [j :- Nat] (forall [s :- Nat] (=> (= Bool (SpP.wsbAr j s (Prod.mk Nat (Prod Bool SpP.Tm) n p)) true) (= (Prod Nat (Prod Bool SpP.Tm)) (SpP.substAr j v s (Prod.mk Nat (Prod Bool SpP.Tm) n p)) (Prod.mk Nat (Prod Bool SpP.Tm) n p)))))))))
  ;; `intro`, not `intros`: see RESULTS.md, gap G4 (simp_all and an IH whose side condition
  ;; needs a hypothesis simp_all itself simplified)
  (all_goals (intro))
  (all_goals (simp_all [SpP.subst SpP.substAr SpP.substE SpP.substC SpP.substL SpP.substArs SpP.substGrp
                        SpP.substEs SpP.substCs SpP.substO SpP.substPs SpP.substP
                        SpP.wsb SpP.wsbAr SpP.wsbE SpP.wsbC SpP.wsbL SpP.wsbArs SpP.wsbGrp
                        SpP.wsbEs SpP.wsbCs SpP.wsbO SpP.wsbPs SpP.wsbP SpP.substVar-lt])))

;; L2a: weakening by one, then from 0 to any depth (a closed value is well-scoped everywhere).
(a/theorem SpP.ws-weaken [t :- SpP.Tm]
  (forall [m :- Nat] (=> (= Bool (SpP.wsb m t) true) (= Bool (SpP.wsb (+ m 1) t) true)))
  (apply (at!SpP.Tm.rec
          (fn [t :- SpP.Tm] (forall [m :- Nat] (=> (= Bool (SpP.wsb m t) true) (= Bool (SpP.wsb (+ m 1) t) true))))
          (fn [x :- (List SpP.Tm)] (forall [m :- Nat] (=> (= Bool (SpP.wsbL m x) true) (= Bool (SpP.wsbL (+ m 1) x) true))))
          (fn [x :- (List (Prod SpP.Tm SpP.Tm))] (forall [m :- Nat] (=> (= Bool (SpP.wsbEs m x) true) (= Bool (SpP.wsbEs (+ m 1) x) true))))
          (fn [x :- (Prod SpP.Tm SpP.Tm)] (forall [m :- Nat] (=> (= Bool (SpP.wsbE m x) true) (= Bool (SpP.wsbE (+ m 1) x) true))))
          (fn [x :- (List (Prod Nat (Prod Bool SpP.Tm)))] (forall [m :- Nat] (forall [s :- Nat] (=> (= Bool (SpP.wsbArs m s x) true) (= Bool (SpP.wsbArs (+ m 1) s x) true)))))
          (fn [x :- (List (List (Prod Nat (Prod Bool SpP.Tm))))] (forall [m :- Nat] (forall [k :- Nat] (=> (= Bool (SpP.wsbGrp m k x) true) (= Bool (SpP.wsbGrp (+ m 1) k x) true)))))
          (fn [x :- (List (Prod CljCore.Sel SpP.Tm))] (forall [m :- Nat] (=> (= Bool (SpP.wsbCs m x) true) (= Bool (SpP.wsbCs (+ m 1) x) true))))
          (fn [x :- (Option SpP.Tm)] (forall [m :- Nat] (=> (= Bool (SpP.wsbO m x) true) (= Bool (SpP.wsbO (+ m 1) x) true))))
          (fn [x :- (List (Prod (List Nat) SpP.Tm))] (forall [m :- Nat] (=> (= Bool (SpP.wsbPs m x) true) (= Bool (SpP.wsbPs (+ m 1) x) true))))
          (fn [x :- (Prod Nat (Prod Bool SpP.Tm))] (forall [m :- Nat] (forall [s :- Nat] (=> (= Bool (SpP.wsbAr m s x) true) (= Bool (SpP.wsbAr (+ m 1) s x) true)))))
          (fn [x :- (Prod CljCore.Sel SpP.Tm)] (forall [m :- Nat] (=> (= Bool (SpP.wsbC m x) true) (= Bool (SpP.wsbC (+ m 1) x) true))))
          (fn [x :- (Prod (List Nat) SpP.Tm)] (forall [m :- Nat] (=> (= Bool (SpP.wsbP m x) true) (= Bool (SpP.wsbP (+ m 1) x) true))))
          (fn [p :- (Prod Bool SpP.Tm)] (forall [n :- Nat] (forall [m :- Nat] (forall [s :- Nat] (=> (= Bool (SpP.wsbAr m s (Prod.mk Nat (Prod Bool SpP.Tm) n p)) true) (= Bool (SpP.wsbAr (+ m 1) s (Prod.mk Nat (Prod Bool SpP.Tm) n p)) true))))))))
  (all_goals (intro))
  (all_goals (simp_all [SpP.wsb SpP.wsbAr SpP.wsbE SpP.wsbC SpP.wsbL SpP.wsbArs SpP.wsbGrp
                        SpP.wsbEs SpP.wsbCs SpP.wsbO SpP.wsbPs SpP.wsbP <- Nat.add_assoc]))
  (all_goals (omega)))

(a/theorem SpP.ws-closed [v :- SpP.Tm, h :- (= Bool (SpP.wsb 0 v) true), k :- Nat]
  (= Bool (SpP.wsb k v) true)
  (induction k)
  (all_goals (first (exact h) (apply (SpP.ws-weaken v))))
  (all_goals (assumption)))

;; L2: well-scopedness is preserved by closed-value substitution.
(a/theorem SpP.substGrp-length [j :- Nat, v :- SpP.Tm, k :- Nat, fs :- (List (List (Prod Nat (Prod Bool SpP.Tm))))]
  (= Nat (List.length (List (Prod Nat (Prod Bool SpP.Tm))) (SpP.substGrp j v k fs)) (List.length (List (Prod Nat (Prod Bool SpP.Tm))) fs))
  (induction fs)
  (all_goals (simp_all [SpP.substGrp])))

(a/theorem SpP.beq-false-ne [a :- Nat, b :- Nat, h :- (= Bool (Nat.beq a b) false)] (Not (= Nat a b))
  (grind))

(a/theorem SpP.ws-substVar [v :- SpP.Tm, hv :- (forall [k :- Nat] (= Bool (SpP.wsb k v) true)),
                            i :- Nat, j :- Nat, h :- (< i (+ j 1))]
  (= Bool (SpP.wsb j (SpP.substVar v i j)) true)
  (simp [SpP.substVar])
  (split_ifs)
  (all_goals (simp_all [Nat.beq_eq Nat.blt_eq SpP.wsb]))
  (all_goals (have hne (Not (= Nat i j))))
  (all_goals (try (apply SpP.beq-false-ne) (assumption)))
  (all_goals (omega)))

(a/theorem SpP.ws-subst [v :- SpP.Tm, hv :- (forall [k :- Nat] (= Bool (SpP.wsb k v) true)), t :- SpP.Tm]
  (forall [j :- Nat] (=> (= Bool (SpP.wsb (+ j 1) t) true) (= Bool (SpP.wsb j (SpP.subst j v t)) true)))
  (apply (at!SpP.Tm.rec
          (fn [t :- SpP.Tm] (forall [j :- Nat] (=> (= Bool (SpP.wsb (+ j 1) t) true) (= Bool (SpP.wsb j (SpP.subst j v t)) true))))
          (fn [x :- (List SpP.Tm)] (forall [j :- Nat] (=> (= Bool (SpP.wsbL (+ j 1) x) true) (= Bool (SpP.wsbL j (SpP.substL j v x)) true))))
          (fn [x :- (List (Prod SpP.Tm SpP.Tm))] (forall [j :- Nat] (=> (= Bool (SpP.wsbEs (+ j 1) x) true) (= Bool (SpP.wsbEs j (SpP.substEs j v x)) true))))
          (fn [x :- (Prod SpP.Tm SpP.Tm)] (forall [j :- Nat] (=> (= Bool (SpP.wsbE (+ j 1) x) true) (= Bool (SpP.wsbE j (SpP.substE j v x)) true))))
          (fn [x :- (List (Prod Nat (Prod Bool SpP.Tm)))] (forall [j :- Nat] (forall [s :- Nat] (=> (= Bool (SpP.wsbArs (+ j 1) s x) true) (= Bool (SpP.wsbArs j s (SpP.substArs j v s x)) true)))))
          (fn [x :- (List (List (Prod Nat (Prod Bool SpP.Tm))))] (forall [j :- Nat] (forall [k :- Nat] (=> (= Bool (SpP.wsbGrp (+ j 1) k x) true) (= Bool (SpP.wsbGrp j k (SpP.substGrp j v k x)) true)))))
          (fn [x :- (List (Prod CljCore.Sel SpP.Tm))] (forall [j :- Nat] (=> (= Bool (SpP.wsbCs (+ j 1) x) true) (= Bool (SpP.wsbCs j (SpP.substCs j v x)) true))))
          (fn [x :- (Option SpP.Tm)] (forall [j :- Nat] (=> (= Bool (SpP.wsbO (+ j 1) x) true) (= Bool (SpP.wsbO j (SpP.substO j v x)) true))))
          (fn [x :- (List (Prod (List Nat) SpP.Tm))] (forall [j :- Nat] (=> (= Bool (SpP.wsbPs (+ j 1) x) true) (= Bool (SpP.wsbPs j (SpP.substPs j v x)) true))))
          (fn [x :- (Prod Nat (Prod Bool SpP.Tm))] (forall [j :- Nat] (forall [s :- Nat] (=> (= Bool (SpP.wsbAr (+ j 1) s x) true) (= Bool (SpP.wsbAr j s (SpP.substAr j v s x)) true)))))
          (fn [x :- (Prod CljCore.Sel SpP.Tm)] (forall [j :- Nat] (=> (= Bool (SpP.wsbC (+ j 1) x) true) (= Bool (SpP.wsbC j (SpP.substC j v x)) true))))
          (fn [x :- (Prod (List Nat) SpP.Tm)] (forall [j :- Nat] (=> (= Bool (SpP.wsbP (+ j 1) x) true) (= Bool (SpP.wsbP j (SpP.substP j v x)) true))))
          (fn [p :- (Prod Bool SpP.Tm)] (forall [n :- Nat] (forall [j :- Nat] (forall [s :- Nat] (=> (= Bool (SpP.wsbAr (+ j 1) s (Prod.mk Nat (Prod Bool SpP.Tm) n p)) true) (= Bool (SpP.wsbAr j s (SpP.substAr j v s (Prod.mk Nat (Prod Bool SpP.Tm) n p))) true))))))))
  (all_goals (intro))
  (all_goals (simp_all [SpP.subst SpP.substAr SpP.substE SpP.substC SpP.substL SpP.substArs SpP.substGrp
                        SpP.substEs SpP.substCs SpP.substO SpP.substPs SpP.substP
                        SpP.wsb SpP.wsbAr SpP.wsbE SpP.wsbC SpP.wsbL SpP.wsbArs SpP.wsbGrp
                        SpP.wsbEs SpP.wsbCs SpP.wsbO SpP.wsbPs SpP.wsbP SpP.substGrp-length
                        SpP.ws-substVar hv Nat.add_assoc])))

;; L3: valuehood is preserved by lifting (motives for the types isVal does not visit are True).
(a/theorem SpP.isVal-liftVar [c :- Nat, i :- Nat] (= Bool (SpP.isVal (SpP.liftVar c i)) false)
  (simp [SpP.liftVar])
  (split)
  (all_goals (simp [SpP.isVal])))

(a/theorem SpP.isVal-lift [t :- SpP.Tm]
  (forall [c :- Nat] (= Bool (SpP.isVal (SpP.lift c t)) (SpP.isVal t)))
  (apply (at!SpP.Tm.rec
          (fn [t :- SpP.Tm] (forall [c :- Nat] (= Bool (SpP.isVal (SpP.lift c t)) (SpP.isVal t))))
          (fn [x :- (List SpP.Tm)] (forall [c :- Nat] (= Bool (SpP.isValL (SpP.liftL c x)) (SpP.isValL x))))
          (fn [x :- (List (Prod SpP.Tm SpP.Tm))] (forall [c :- Nat] (= Bool (SpP.isValEs (SpP.liftEs c x)) (SpP.isValEs x))))
          (fn [x :- (Prod SpP.Tm SpP.Tm)] (forall [c :- Nat] (= Bool (SpP.isValE (SpP.liftE c x)) (SpP.isValE x))))
          (fn [x :- (List (Prod Nat (Prod Bool SpP.Tm)))] True)
          (fn [x :- (List (List (Prod Nat (Prod Bool SpP.Tm))))] True)
          (fn [x :- (List (Prod CljCore.Sel SpP.Tm))] True)
          (fn [x :- (Option SpP.Tm)] True)
          (fn [x :- (List (Prod (List Nat) SpP.Tm))] True)
          (fn [x :- (Prod Nat (Prod Bool SpP.Tm))] True)
          (fn [x :- (Prod CljCore.Sel SpP.Tm)] True)
          (fn [x :- (Prod (List Nat) SpP.Tm)] True)
          (fn [p :- (Prod Bool SpP.Tm)] True)))
  (all_goals (try (intro)))
  (all_goals (simp_all [SpP.lift SpP.liftE SpP.liftL SpP.liftEs SpP.isVal SpP.isValE SpP.isValL SpP.isValEs
                        SpP.isVal-liftVar])))

;; L4: one `ev` case — β for a single fixed arity (no self, one parameter, no rest).
;; One constructor level per match: a single nested pattern
;;   (app (fnv id false (cons (Arity.mk 1 false b) nil)) (cons x nil))
;; does not finish compiling to Clojure (RESULTS.md, gap G5).
(a/defn SpP.betaAr [x :- SpP.Tm, ar :- (Prod Nat (Prod Bool SpP.Tm))] (Option SpP.Tm)
  (match ar
    (Prod.mk n (Prod.mk r b)) (match (Bool.and (Nat.beq n 1) (Bool.not r))
                    true (match (SpP.isVal x) true (Option.some SpP.Tm (SpP.subst 0 x b)) false (Option.none SpP.Tm))
                    false (Option.none SpP.Tm))))

(a/defn SpP.betaFn [f :- SpP.Tm, x :- SpP.Tm] (Option SpP.Tm)
  (match f
    (SpP.Tm.fnv id self ars)
    (match self
      true (Option.none SpP.Tm)
      false (match ars
              (List.nil) (Option.none SpP.Tm)
              (List.cons ar rest) (match rest (List.nil) (SpP.betaAr x ar) (List.cons a2 r2) (Option.none SpP.Tm))))
    _ (Option.none SpP.Tm)))

(a/defn SpP.beta [t :- SpP.Tm] (Option SpP.Tm)
  (match t
    (SpP.Tm.app f xs) (match xs
                        (List.nil) (Option.none SpP.Tm)
                        (List.cons x rest) (match rest (List.nil) (SpP.betaFn f x) (List.cons y r2) (Option.none SpP.Tm)))
    _ (Option.none SpP.Tm)))

(a/theorem SpP.beta-step [id :- Nat, b :- SpP.Tm, x :- SpP.Tm, hx :- (= Bool (SpP.isVal x) true)]
  (= (Option SpP.Tm)
     (SpP.beta (SpP.Tm.app (SpP.Tm.fnv id false (List.cons (Prod Nat (Prod Bool SpP.Tm)) (Prod.mk Nat (Prod Bool SpP.Tm) 1 (Prod.mk Bool SpP.Tm false b)) (List.nil (Prod Nat (Prod Bool SpP.Tm)))))
                           (List.cons SpP.Tm x (List.nil SpP.Tm))))
     (Option.some SpP.Tm (SpP.subst 0 x b)))
  (simp [SpP.beta SpP.betaFn SpP.betaAr hx]))

(a/theorem SpP.beta-ws [id :- Nat, b :- SpP.Tm, x :- SpP.Tm,
                        h :- (= Bool (SpP.wsb 0 (SpP.Tm.app (SpP.Tm.fnv id false (List.cons (Prod Nat (Prod Bool SpP.Tm)) (Prod.mk Nat (Prod Bool SpP.Tm) 1 (Prod.mk Bool SpP.Tm false b)) (List.nil (Prod Nat (Prod Bool SpP.Tm)))))
                                                            (List.cons SpP.Tm x (List.nil SpP.Tm)))) true)]
  (= Bool (SpP.wsb 0 (SpP.subst 0 x b)) true)
  (simp [SpP.wsb SpP.wsbL SpP.wsbArs SpP.wsbAr SpP.restN] at h)
  (apply (SpP.ws-subst x (SpP.ws-closed x (And.right h)) b 0))
  (exact (And.left h)))
