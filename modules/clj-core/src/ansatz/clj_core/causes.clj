;   Copyright (c) 2026 Christian Weilbach. All rights reserved.
;   The use and distribution terms for this software are covered by the
;   Eclipse Public License 1.0 (http://opensource.org/licenses/eclipse-1.0.php)
;   which can be found in the file epl-v10.html at the root of this distribution.
;   By using this software in any fashion, you are agreeing to be bound by
;   the terms of this license.
;   You must not remove this notice, or any other, from this software.

(ns ansatz.clj-core.causes
  "Why the model makes no claim (doc/clj-core-design.md §11, D23, D24): every outcome without a
   claim carries a cause, the rule that declined, and the cause names the decision or section
   of the design note that states the rule. A cause is metadata: it is decided where the rule
   declines and changes nothing the rule does.

   Two classes:
   - :outside   the form is not a CljCore program (the fragment boundary, decided statically by
                the front end or the runner: the reader, primitive hints, Ratio/BigInt/BigDecimal
                constants, records, types and interop, a redefined library var, …), D24;
   - :no-claim  a CljCore program on which the model declines: a library function or arity it
                does not model, behaviour the hosts leave unspecified or that the model does not
                track, a resource limit.

   Sources of a cause:
   - the evaluator: the `CljCore.Why` value on a no-claim Result (types.edn; `why-ctors` is its
     constructor order), the primitive tables naming the op that declined (`:prim/OP`), the
     prelude naming a key of `registry` ((prim* :noClaim :cause));
   - the front end and the runner: a key of `registry` on their outcome;
   - the comparison (clj-hosts.verdict): a host run that hit a resource limit, a static
     rejection on an SCI host.

   Pure data: no dependency, so the harness and the front end can both read it.")

(def why-ctors
  "The constructors of CljCore.Why in order (types.edn; append only): the runtime tag of a Why
   value is its index here."
  [:shape :domain :prim :named :output :wrong :jsArity :jsError :sciStatic :unbound :coreVar
   :quiet :swapRetry :casIdentity :lzReentrant :lzFailed :lzUnsure :lzJvmStr :lzApply :lzColl
   :hashOrder :inexact :jsNum :chunk :bound :seqClass :identity :ratio :intRange :unicode :jsDef
   :infinite :reducedBox])

(def why-cause
  "The registry key of each CljCore.Why constructor (:prim and :named carry their own)."
  {:shape :eval/shape :domain :eval/domain :output :output :wrong :eval/wrong
   :jsArity :js/arity :jsError :js/error :sciStatic :sci/static-arity :unbound :state/unbound
   :coreVar :state/library-var :quiet :quiet/effect :swapRetry :state/swap-retry
   :casIdentity :state/cas-identity :lzReentrant :lazy/reentrant :lzFailed :lazy/failed
   :lzUnsure :lazy/realized-unsure :lzJvmStr :lazy/jvm-str :lzApply :lazy/apply-leading
   :lzColl :lazy/in-map-or-set :hashOrder :hash/order :inexact :num/inexact :jsNum :js/number
   :chunk :lazy/chunk-arg :bound :resource/model-bound :seqClass :seq/class :identity :identity/data
   :ratio :num/ratio :intRange :num/int-range :unicode :str/unicode :jsDef :js/def-value
   :infinite :lazy/infinite :reducedBox :lazy/reduced-box})

(defn- c [cls ref text] {:class cls :ref ref :text text})

(def registry
  "{cause {:class :outside|:no-claim, :ref decision-or-section, :text what declined}}."
  {;; ── outside CljCore: the fragment boundary (D12, D24) ──────────────────────────────────
   :outside/reader          (c :outside "§1.1, D24" "a reader probe: the reader (L1) is not modelled")
   :outside/reader-host     (c :outside "§1.1, D24" "syntax-quote, expanded by the 1.12 reader, not this host's")
   :outside/prim-hint       (c :outside "D12" "a primitive type hint")
   :outside/const           (c :outside "D12" "a ^:const def, or a later def of a var once ^:const")
   :outside/computed-meta   (c :outside "D12" "metadata with a computed value on a literal, fn or def name")
   :outside/ratio           (c :outside "§1.3, D24" "a Ratio constant")
   :outside/bigint          (c :outside "§1.3, D24" "a BigInt constant")
   :outside/bigdec          (c :outside "§1.3, D24" "a BigDecimal constant")
   :outside/constant        (c :outside "§1.3, D24" "a constant of a type outside the data universe (a regex, a host object)")
   :outside/interop         (c :outside "§1.6, D24" "host interop: a method, field, class or static member, new, .")
   :outside/record          (c :outside "D9, D24" "records, types, protocols, reify (defrecord, deftype, defprotocol, …)")
   :outside/namespace       (c :outside "§1.2, D24" "namespaces and loading (ns, require, import, …): one namespace, user")
   :outside/macro-def       (c :outside "§1.6, D24" "defining a macro (macros in the model are M3)")
   :outside/library-redef   (c :outside "D12" "redefining a clojure.core var (def, set!, binding, with-redefs, alter-var-root)")
   :outside/foreign-macro   (c :outside "§1.1, D24" "a macro outside clojure.core")
   ;; ── static no claim: a CljCore program the front end declines ──────────────────────────
   :lib/unmodelled          (c :no-claim "§1.4" "a library function the prelude does not define")
   :lib/namespace           (c :no-claim "§1.4" "a library namespace the model does not include")
   :lib/not-in-cljs         (c :no-claim "§1.4" "a prelude function cljs.core does not have")
   :lib/inline-arity        (c :no-claim "§1.4" "a clojure.core call the JVM inlines at an arity the model leaves out")
   :lib/unmodelled-macro    (c :no-claim "§1.6" "a clojure.core macro whose expansion the model does not cover (state, interop)")
   :lib/concurrency         (c :no-claim "§1.6, M5" "concurrency: future, locking, refs, agents, delays")
   :lib/pre-post            (c :no-claim "§1.6" "fn :pre/:post conditions (assert)")
   :tower/js-unsafe-long    (c :no-claim "§1.3" "a long outside the safe integers on the js tower")
   :tower/js-double         (c :no-claim "§1.3, D3" "a double on the js tower")
   :static/cljs-warns       (c :no-claim "D11" "a form the JVM compiler rejects and cljs only warns about")
   :front/shadowed          (c :no-claim "§1.1" "a name a form outside the model may have defined")
   :front/destructuring     (c :no-claim "§1.1" "a destructuring form CljM's port rejects")
   :front/letfn             (c :no-claim "§1.2" "a letfn binding that is not a plain fn")
   :front/catch-class       (c :no-claim "§3.2" "a catch of a class outside the modelled error kinds")
   :front/catch-js          (c :no-claim "§3.6" "a catch by a JS class (cljs)")
   :front/dynamic-dropped   (c :no-claim "§1.5" "a def that drops ^:dynamic (Var.setDynamic)")
   :front/state-target      (c :no-claim "§1.5" "a state form on a target that is not a var name")
   :front/with-redefs-twice (c :no-claim "§1.5" "with-redefs of a var twice")
   :front/cljs-case-list    (c :no-claim "M0" "cljs compiles a list in a case group as a call")
   :hash/literal            (c :no-claim "§3.5" "with-redefs of 9+ vars: their order is the hash order of a map")
   :resource/front-depth    (c :no-claim "D14" "the form nests too deeply for the front end")
   ;; ── the runner and the comparison ──────────────────────────────────────────────────────
   :resource/budget         (c :no-claim "§1.5, D14" "the budget of moves was exhausted")
   :resource/depth          (c :no-claim "D14" "the evaluation context nests deeper than the model's bound (1500)")
   :resource/host           (c :no-claim "D14" "the host run hit a resource limit (stack overflow, out of memory)")
   :static/sci              (c :no-claim "D11" "a static rejection on an SCI host (bb, nbb), which accepts it")
   :observe/unrealized      (c :no-claim "§10.5" "the observation did not realize a part of the value (1001 items)")
   :observe/closure         (c :no-claim "§7.1" "a value the harness cannot print alike (a closure called by the printer)")
   :observe/value           (c :no-claim "§7.1" "a value with no Clojure counterpart in the harness")
   ;; ── the evaluator (CljCore.Why) ────────────────────────────────────────────────────────
   :eval/shape              (c :no-claim "§1.4" "arguments of a shape the front end never builds (a guard)")
   :eval/domain             (c :no-claim "§1.4" "a primitive declines on its arguments")
   :eval/wrong              (c :no-claim "§3.5" "a free variable (excluded by well-scopedness)")
   :output                  (c :no-claim "D8" "printing (output is M2)")
   :js/arity                (c :no-claim "§3.6" "a call no arity matches: cljs pads or drops the arguments")
   :js/error                (c :no-claim "§3.6" "a JS error the model does not model (a TypeError, a missing function)")
   :js/number               (c :no-claim "§1.3" "a js-tower number the model has no integer for (unsafe, -0)")
   :js/def-value            (c :no-claim "§1.2" "the value of a def without an init on cljs")
   :sci/static-arity        (c :no-claim "D11" "a keyword or symbol call at another arity: SCI rejects it statically")
   :state/unbound           (c :no-claim "§1.5" "the root of an unbound var (JVM Var$Unbound, cljs nil)")
   :state/library-var       (c :no-claim "§1.1, D12" "changing a var of the model's library")
   :state/swap-retry        (c :no-claim "§1.5" "a JVM swap! whose function wrote the atom (the CAS outcome)")
   :state/cas-identity      (c :no-claim "§1.5" "compare-and-set! on values without a modelled identity")
   :state/atom-options      (c :no-claim "§1.5" "atom validators and metadata options")
   :quiet/effect            (c :no-claim "§1.4" "a throw, state change or read under quiet*: the number and order of calls are unspecified")
   :lazy/reentrant          (c :no-claim "D17" "a demand on a lazy object from inside its own thunk")
   :lazy/failed             (c :no-claim "D17" "a demand on a lazy object whose computation threw")
   :lazy/realized-unsure    (c :no-claim "D17" "realized? at a realization time the hosts do not share")
   :lazy/jvm-str            (c :no-claim "§10.13" "str of a LazySeq on the JVM (its hash)")
   :lazy/apply-leading      (c :no-claim "§10.13" "apply's lazy last argument after leading arguments, or beyond the bounded count")
   :lazy/in-map-or-set      (c :no-claim "§10.13" "= on a map or set holding a lazy seq")
   :lazy/chunk-arg          (c :no-claim "§10.4" "a chunk given to an operation other than count, nth and the chunk operations")
   :lazy/infinite           (c :no-claim "§10.5" "an operation that needs all of an unbounded sequence")
   :lazy/reduced-box        (c :no-claim "§10.13" "= or str on a Reduced box")
   :resource/model-bound    (c :no-claim "D14" "a bound of the model's own walks (object nesting, forwarding chains)")
   :hash/order              (c :no-claim "D13, §3.5" "a hashed collection's order where no oracle choice point covers it")
   :hash/value              (c :no-claim "D25" "a hash value (hash is unspecified)")
   :num/inexact             (c :no-claim "D3, §1.3" "a double or BigInt operand: rounding and promotion are unspecified")
   :num/ratio               (c :no-claim "§1.3" "a Ratio result")
   :num/int-range           (c :no-claim "§1.3" "an index or count outside the int range")
   :num/bigint-promotion    (c :no-claim "§1.3" "a BigInt result (inc' at Long/MAX_VALUE)")
   :seq/class               (c :no-claim "§10.2" "a seq whose class (ArraySeq, KeySeq, Cons) the model does not track")
   :identity/data           (c :no-claim "D10, §3.3" "identical? where the model has no identity (js keywords)")
   :str/unicode             (c :no-claim "§1.3" "case mapping outside ASCII")
   ;; ── the prelude ((prim* :noClaim :cause)) ──────────────────────────────────────────────
   :lib/odd-kvs             (c :no-claim "§1.4" "an odd number of key and value arguments")
   :lib/arity               (c :no-claim "§1.4" "an arity the prelude leaves out (several collections)")
   :lib/transducer          (c :no-claim "D20" "a transducer arity (sequence, eduction, into with xform)")
   :lib/blocking-deref      (c :no-claim "§1.6, M5" "deref with a timeout (blocking references)")
   :lib/keys-of-non-map     (c :no-claim "§1.4" "keys or vals of a seqable that is not a map (review R8)")
   :lib/array-map-size      (c :no-claim "D22" "array-map of 9+ entries")
   :lib/kv-reduce           (c :no-claim "§1.4" "reduce-kv over a value that is neither a map nor a vector")
   :lib/unported            (c :no-claim "§1.4" "a library function the prelude declares but does not model")
   :sort/comparator         (c :no-claim "§1.4" "sort with a comparator that is not a total preorder on the items")
   :sort/bound              (c :no-claim "§1.4" "sort of more than 64 items (the bound of the order check)")
   :clj-core/kwargs-destructure (c :no-claim "§1.1" "map destructuring of a seq (keyword arguments: interop since 1.11)")
   ;; ── the library additions (D26) ────────────────────────────────────────────────────────
   :multi/hierarchy         (c :no-claim "D26" "a multimethod dispatch a hierarchy could decide (a namespaced keyword or symbol without a method of its own, :hierarchy)")
   :multi/not-a-multimethod (c :no-claim "D26" "defmethod, methods or get-method on a value that is not a multimethod")
   :multi/fn-class          (c :no-claim "D26" "a multimethod as a value: a MultiFn, no fn? and no printed fn")
   :multi/options           (c :no-claim "D26" "defmulti without a dispatch function or with options other than :default")
   :transient/stale         (c :no-claim "D26" "a transient used after an operation returned its successor (changed in place or not, by implementation)")
   :transient/not-editable  (c :no-claim "D26" "transient of a collection that is not editable (the hosts' cast fails)")})

(defn entry
  "The registry entry of cause k; a `:prim/OP` cause (a primitive table declining on its
   arguments) is generated. nil for an unknown cause."
  [k]
  (or (get registry k)
      (when (and (keyword? k) (= "prim" (namespace k)))
        (c :no-claim "§1.4" (str "primitive " (name k) " declines on these arguments (outside its modelled domain)")))))

(defn outside? [k] (= :outside (:class (entry k))))

(defn known? [k] (some? (entry k)))
