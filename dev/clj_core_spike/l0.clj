;; S1a spike — shared L0 types (§3.2 of doc/clj-core-design.md), minimal.
;; Loaded (load-file) by both variants after (a/init!). Not a library namespace.
(in-ns 'clj-core-spike)

(a/inductive CljCore.Atom []
  (nil)
  (bool [b Bool])
  (long [i Int])
  (big  [i Int])
  (dbl  [bits UInt64])
  (char [c Nat])
  (str  [u (List Nat)])
  (kw   [ns (Option (List Nat))] [name (List Nat)])
  (sym  [ns (Option (List Nat))] [name (List Nat)]))

(a/inductive CljCore.Ord [] (ins) (hashed))
(a/inductive CljCore.Kind [] (list) (vec) (seq [o CljCore.Ord]) (set))
(a/inductive CljCore.ErrKind []
  (info) (arith) (type) (arity) (index) (illegalArg) (illegalState) (assertion) (unsupported))
(a/inductive CljCore.Sel [] (all) (exception) (exInfo) (kind [k CljCore.ErrKind]))
(a/inductive CljCore.PrimOp [] (add) (sub) (lt) (eq) (count) (conj) (get) (assoc))
