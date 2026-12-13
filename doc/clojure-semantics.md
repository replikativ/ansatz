# Clojure semantics in Ansatz

Ansatz gives Clojure code two different meanings, depending on how the code is written, and
connects them with checked codecs:

| | `a/defn` (the DSL) | `a/foreign ^:model` / `a/defmodel` (the Clojure model) |
|---|---|---|
| Written as | Clojure syntax over Lean types (`Nat`, `Int`, `List`, `Option`, structures) | plain Clojure over any EDN |
| Means | a Lean term: Lean's semantics | a term of the model `CljM` of clojure.core |
| Guarantee | every accepted spelling computes what clojure.core computes; the rest is refused | when the model answers, clojure.core returns that value |
| Contract | [clojure-contract.md](clojure-contract.md) | [clojure-model-contract.md](clojure-model-contract.md) |
| Checked by | `test/ansatz/clj_core_conformance_test.clj` | `test/ansatz/clj_model_contract_test.clj` |

Both contract documents are generated from their test tables: every row in them is run against
clojure.core on generated inputs. This page explains how the pieces fit together; the tables
are the precise reference. The worked example is [`examples/clojure_model.clj`](../examples/clojure_model.clj),
loaded by `ansatz.examples-test` (`test/ansatz/examples_test.clj`).

## 1. The DSL: Lean semantics with a clojure.core contract

An `a/defn` body is Clojure syntax, but it elaborates to a Lean term over Lean types, which the
kernel checks, proofs reason about and codegen compiles back to Clojure. Lean and Clojure
disagree in places — `Nat` subtraction stops at 0, Lean has no truthiness, `nil` is not a
`Nat` — so the DSL keeps one rule: **an accepted Clojure spelling computes the value
clojure.core computes on every call where clojure.core returns; anything else is refused when
the definition is elaborated**, with a reason and a hint.

```clojure
(a/defn diff [a :- Nat, b :- Nat] Nat (- a b))
;; refused: :nat-sub-may-be-negative — Lean truncates at 0, Clojure goes negative.
;; Declare Int, guard with (<= b a), or write (Nat.sub a b) for Lean's meaning.

(a/defn diff [a :- Nat, b :- Nat] Nat (if (<= b a) (- a b) 0))   ; accepted: the guard rules it out
```

The representation choices that make the rule possible:

- A `List` is a Clojure sequence, and `nil` is the empty list.
- An `Option` is `nil` or the value itself.
- A structure runs as a map keyed by its field names.
- Truthiness is not modelled: a test is a `Bool`. A nil check is accepted only where it means
  the same as a Lean construct (`if-some` on an `Option`, `(seq xs)` as a test, `empty?` on a
  `List`, …); `(if n …)` on a number is refused (`:non-bool-test`).

Explicit Lean spellings (`Nat.sub`, `HSub.hSub`), theorem statements, tactic arguments and
`a/defn ^:lean` bodies keep their Lean meaning. `^:check` on an `a/defn` (or
`ansatz.clj-check/check-clojure!`) runs the whole definition against clojure.core on generated
inputs.

## 2. The Clojure model `CljM`

The DSL covers code written for it. The model covers ordinary Clojure: a library function, or
code that works on maps, keywords and destructuring. `a/foreign ^:model` translates a
function's **source** into a kernel definition (`ansatz.clj-model.translate`), so the function
is no longer a trusted axiom.

### The universe

`CljM.V` is one inductive type for every Clojure value. Its 15 constructors:

| Constructors | Clojure values |
|---|---|
| `vnil`, `vbool`, `vlong` (an `Int`), `vdouble`, `vchar`, `vstr`, `vkw`, `vsym` | scalars |
| `vcons h t`, `ventry k v r` | chain cells of sequences and maps |
| `vlist`, `vlseq ordered items`, `vvec`, `vmap`, `vset` | lists, other seqs, vectors, maps (entries in insertion order), sets |

At runtime a `CljM.V` is the tagged representation `[cidx field…]`; `edn->cljv` and
`cljv->edn` convert to and from EDN.

### No claim

Every operation of the model has type `V → … → Option V`. `some v` claims that clojure.core
returns a value whose EDN is `v`. `none` claims nothing: clojure.core throws, a long
overflows, or the case is not modelled. The guarantee is **one-directional**: the model can
miss values, never invent them. A model that answers `none` everywhere is useless but correct;
a model that answers a wrong `some` is a bug, and the contract tests look for exactly that.

### Order

Clojure fixes the iteration order of some collections and not of others, and the model tracks
exactly the fixed ones. A map of at most 8 entries is an array map and iterates in insertion
order, which the model follows. A larger map or any set iterates in hash order: a seq over it
is marked unordered (`vlseq false …`), and order-sensitive uses of it (`first`, `nth`,
`reduce`, `vec`, `str`) answer `none`. Order-insensitive ones (`count`, `contains?`, `sort`,
building a set) still answer.

### Functions

Functions are a second sort, `V → … → Option V`, not values in the universe. Fn literals,
clojure.core functions, `partial`, `comp`, `complement`, `constantly`, `juxt`, and keywords,
maps and sets used as functions can be called or passed to a modelled higher-order function
(`map`, `filter`, `reduce`, `some`, `group-by`, transducers built from `map`/`filter`/
`remove`/`keep`, …). A function that is stored in data, returned or compared is refused
(`:escaping-fn`).

### Recursion

A call selects an exact fixed arity first, then an applicable variadic arity. The model
tracks calls between those implementations. For example, `([x] (f x 0))` calling
`([x y] (+ x y))` needs no induction. An arity that calls itself through `recur` or a
cycle of calls runs as a fixpoint. A path leading into a cycle shares that fixpoint
so it keeps the caller’s fuel even if the callee drops an argument. Explicit `:fuel`
keeps the original group together so delegation still consumes the requested budget.

A fixpoint uses `Nat` fuel bounding the depth of nested calls. Running out is no claim.
The default fuel is one more than the *weight* of the arguments and of the values in
scope (the number of nodes of a value, an integer counting |i| + 1, a string its length + 1),
plus the magnitudes of the integer literals in the original group. So recursion that walks into a
collection, shortens a string, counts toward 0 or counts up to a bound in scope is never cut
short. Other recursion (Collatz, growing arguments) can be; `^{:fuel form}` on the function
name sets the fuel. The claim is what Clojure returns given enough stack: a non-tail self-call
deep enough to overflow the JVM stack is reported as *resource*, not as a disagreement.

### Calls to other functions

- An `a/defmodel` function is modelled from its source (each strongly connected group once).
- An `a/defn` over `Nat`, `Int`, `Bool`, `String` or `Float` is called through the codecs below.
- Anything else is an opaque axiom `V → … → Option V`, which assumes the function is pure, and
  is listed by `a/trust-report`.

### Refused forms

Interop, mutable state (`atom`, `swap!`, `deref`), `try`, protocols and multimethods, regular
expressions, infinite sequences, `eval`, side effects and clojure.core functions the model does
not cover are refused at definition time with
`{:kind :clj/refused :reason r :form f}`. The reasons are listed at the end of
[clojure-model-contract.md](clojure-model-contract.md#refused-forms).

## 3. The boundary: from a model to a DSL function

`ansatz.clj-model.boundary` connects the declared types of a foreign function with the model,
through codecs `enc_T : T → CljM.V`, `dec_T : CljM.V → Option T` and a default `d_T`, for
`Nat`, `Int`, `Bool`, `String`, `Float`, `List T`, `Option T`, `Prod A B`, `a/structure`s,
`Subtype T P` (as a parameter) and the DSL's `Value` (any EDN). From

```clojure
(a/foreign ^:model clamp [x :- Int, lo :- Int, hi :- Int] Int
  (fn [x lo hi] (cond (< x lo) lo (> x hi) hi :else x)))
```

Ansatz builds two definitions:

```
clamp.clj : CljM.V → CljM.V → CljM.V → Option CljM.V      -- the translated source
clamp     : Int → Int → Int → Int
          := fun x lo hi => Option.getD (Option.bind (clamp.clj (enc x) (enc lo) (enc hi)) dec_Int) d_Int
```

`clamp` is irreducible, and its runtime is the function you wrote (Lean's `@[implemented_by]`).

### The trust ladder

| Status | Reached by | What a theorem about `f` means |
|---|---|---|
| `:tested` | defining it | holds of the model, which answers `d_R` where it makes no claim |
| `:proved` | `(a/conforms f)` | holds of what clojure.core computes, for inputs of the declared types |
| `:ported` | `(a/port f g)` | `f = g` for an `a/defn g`; `g` is the runtime, the trusted base is the kernel and codegen |

**`:tested`** is where every modelled function starts. Its conformance to the declared types is
checked by testing, and at runtime `dec_R` is checked on every result. The gap: proofs can
unfold `f` (marking it irreducible stops Meta unfolding, but `rfl`, `decide` and `simp` reach
the kernel), so a theorem holds of the *model*. For `(fn [x] (+ x 1))` at `Int`,
`f Long/MAX_VALUE = 0` is provable, because the model answers `none` there and `d_Int` is 0,
while the real function throws. The runtime never returns that 0: it runs your function.

**`:proved`** closes the gap. `(a/conforms f)` proves

```
f.conforms : ∀ x…, Option.isSome (Option.bind (f.clj (enc x)…) dec_R) = true
f.spec     : ∀ x…, Option.bind (f.clj (enc x)…) dec_R = some (f x)
```

— the model answers on every input of the declared types, and `f` is that answer. Without
tactics it runs the default script: unfold `f.clj`, `simp` with the `clj_model` set, split the
`if`s, close arithmetic with `omega`. Recursive models are proved through `CljM.fix<k>.induct`
(see Proofs below). A function that does not conform — `(+ x 1)` at `Int` — cannot be proved
and stays `:tested`.

**`:ported`**: `(a/port f g)` proves `f.ported : f = g` for an `a/defn g` of the same type,
registers it with `a/csimp`, so compiled code calls `g`, and makes `g` the runtime of `f`.

Two tools cross-check the levels. `ansatz.clj-check/check-model!` samples random EDN and inputs
of the declared types and reports `:conforming`, `:nonconforming` (with witnesses) or
`:model-bug`; a proved function the sampler finds a witness against would be a soundness bug,
and a test checks that this never happens on the proof corpus. `^:paranoid` on the name (or
`(ansatz.clj-model.boundary/paranoid! 'f true)`) runs the model next to the real function on every call and throws
`:clj-model/model-disagrees` where they differ.

`(a/trust-report thm)` lists what a declaration rests on beyond the kernel: the axioms in its
dependency closure (Lean's standard axioms apart) and the modelled functions it reaches, with
their status. `:tested` names the gap.

## 4. Proofs about models

The simp set `clj_model` holds what `simp` needs to compute a model on the values the codecs
produce:

- **Constructor lemmas**, one per operation and constructor pattern, generated by kernel
  evaluation, e.g. `CljM.lt (vlong i) (vlong j) = some (vbool (decide (i < j)))`. Each is
  `Eq.refl`. A pattern is refined one argument at a time, only where the operation is stuck, and
  lemmas are generated on demand from the model being proved, so a new operation needs no
  lemma code.
- **Codec round trips**, `dec_T (enc_T x) = some x` where that holds by `rfl`.
- The small helper definitions the right-hand sides use, and `Int.le`/`Int.lt` as `≤`/`<` for
  `omega`.

A recursive group runs as `CljM.fix<k> F fuel tag x…`, structural recursion on the fuel.
`CljM.fix<k>.induct`, proved once per arity, is the adequacy argument: for an invariant `I` on
arguments, a measure `μ` and a property `Q` of results, if one step of `F` establishes `Q`
whenever its recursive calls on smaller arguments in `I` do, then `Q` holds of the fixpoint for
every fuel above `μ`. So a proof never reasons about fuel arithmetic: the step is proved with
the recursive call abstract. The measure defaults to the arguments' weight (the same measure
the default fuel is built from), and the invariant is inferred as templates of the shapes the
arguments take.

## 5. The DSL `Value` type

Separately from `CljM.V`, the DSL has its own EDN universe `Value` (`ansatz.surface.data`): a
cons-cell inductive with total operations, for dynamic data inside `a/defn` bodies, installed
with `(ansatz.surface.data/install-value-type!)`. It is the codec for an argument of any EDN
shape; at runtime such an argument is passed in the DSL's representation of `Value`, converted
with `data/edn->value` (and results back with `data/value->edn`):

```clojure
(a/defmodel total [m] (+ (:a m 0) (:b m 0)))
(a/foreign ^:model total-of [m :- Value] Int total)
(total-of (data/edn->value {:a 1 :b 2}))   ;=> 3
```

 `CljM.ofValue` and `CljM.toValue?` convert, the latter answering `none` for a map over
8 entries or a set over one element, whose runtime order is the hash order.

## Worked example

[`examples/clojure_model.clj`](../examples/clojure_model.clj) runs every step on the bundled
Init environment, asserting each result:

1. `clamp` from a fn literal — a definition, status `:tested`, runtime is the fn.
2. `check-model!` — `:conforming`.
3. `a/conforms clamp` — `:proved`; `a/defn clamp-dsl` and `a/port clamp clamp-dsl` — `:ported`.
4. `a/trust-report` on a theorem that uses `clamp` — `{"clamp" :ported}`.
5. `succ` = `(+ x 1)` at `Int` — `check-model!` finds the overflow witness, `a/conforms` fails,
   the status stays `:tested`.
6. `a/defmodel total [m] (+ (:a m 0) (:b m 0))` at `Value` — keyword lookup with defaults on
   any map.
7. A `loop`/`recur` search over a list — proved to conform by induction over the fixpoint.
8. A function using an atom — refused with `:mutable-state`.

## Where the code is

| Namespace | Role |
|---|---|
| `ansatz.clj-model` | the universe `CljM.V`, truthiness, numbers, equality, scalar and lookup operations, the fixpoints |
| `ansatz.clj-model.colls` | sequences, maps, sets, strings, higher-order functions |
| `ansatz.clj-model.translate` | Clojure source → model, including destructuring and refusals |
| `ansatz.clj-model.callees` | calls of other functions: modelled, DSL or opaque |
| `ansatz.clj-model.boundary` | codecs, `define-modelled`, the status ladder, `port!`, the paranoid runtime |
| `ansatz.clj-model.proof` | the `clj_model` simp set, the default script, `trust-report` |
| `ansatz.clj-model.recursion` | conformance proofs of recursive models |
| `ansatz.clj-model.contract` | the model contract table and its generated document |
| `ansatz.clj-contract` | the DSL contract table and its generated document |
| `ansatz.clj-check` | `check-clojure!` (DSL) and `check-model!` (model) against clojure.core |
