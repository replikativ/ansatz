# S1a spike results: CljCore's `Tm` in Ansatz

Spike for §3.1/§3.3/§8 (S1a) of `doc/clj-core-design.md` (branch `clj-core/m1-design`). The code is in this
directory, and [README.md](README.md) says how to rerun it. Ansatz base: `origin/main` at e64e231e
(Lean v4.36.0 reference).

## Recommendation

**Variant (M), the mutual block `{Tm, Arity, Entry, Catch}`.** Do not fall back to chains.

- **Cost is not the deciding factor.** Both variants cost the same within the noise: 17.0 s vs
  16.0 s for everything, and 0.9 s vs 1.0 s in the kernel. Proof effort is also the same: the same
  tactic script, and every lemma passes in both.
- **The differences favour M:**
  - M's types, equations and rules read as Clojure records (`Arity.mk n rest body`,
    `List Arity`). P reads as tuples (`(n, rest, body)`, `List (Nat × Bool × Tm)`).
  - P pays a motive tax for each nested `Prod` level. One extra motive, for `Prod Bool Tm`, has to
    restate the arity property for every `n`. Each further `Prod` level adds another.
- **M needs one Ansatz feature first:** a surface for mutual inductive blocks (G1, below). The
  builder works today, so S1b can start on the builder.
- **Ansatz handles typed children.** The kernel, recursors, `below`/`brecOn`, `SizeOf`,
  `a/mutual` structural recursion, equation lemmas and codegen all work for both variants.
  The gaps that turned up have workarounds. One of them (G4) is fixed in
  [PR #490](https://github.com/replikativ/ansatz/pull/490).

## What was built (both variants, all 23 constructors of §3.3)

| | (M) mutual block | (P) `Prod` nesting |
|---|---|---|
| Types | `SpM.Tm` + `SpM.Arity`/`Entry`/`Catch` (one-constructor `mk`), through `ind/define-mutual-inductive` and the spike's prototype `mutual-inductive` surface (`harness.clj`) | one nested `a/inductive SpP.Tm`; `Arity = Prod Nat (Prod Bool Tm)`, `Entry = Prod Tm Tm`, `Catch = Prod Sel Tm` |
| Recursor | 12 motives, 41 minors | 13 motives (adds `Prod Bool Tm`), 42 minors |
| `subst`, `lift`, `wsb` | `a/mutual` blocks of 12 functions each (Tm, the 3 records, 8 containers) | 12 functions each; the arity pattern `(Prod.mk n (Prod.mk r b))` needs no function for `Prod Bool Tm` |
| `isVal` | `a/mutual` over 4 of the 12 types | same |
| Lemmas | `subst-id`, `ws-weaken`/`ws-closed`, `ws-subst`, `isVal-lift`, `beta-step`/`beta-ws` (+5 helpers) | same |

Binding follows §3.3: an arity body binds `self? + n + rest?` (or the `k` group members), `let_`
and catch bind 1, and `letfn_` binds `k`. De Bruijn indices, with the last parameter as index 0.

## Numbers

Fresh JVM per run (`-Xmx1g -Xss16m`), 3 runs per variant with the order alternated. Each cell is
the minimum over the runs. "Kernel" is the time inside `env/check-constant`/`env/add-inductive`;
"total" also includes elaboration, tactics, equation lemmas and codegen. The machine is shared,
so expect ±20 % per form.

| form | M ms | M kernel | P ms | P kernel |
|---|---:|---:|---:|---:|
| type(s): `mutual-inductive` / `a/inductive` (+ aux: casesOn, below, brecOn, SizeOf, injEq) | 1,535 | 295 | 1,717 | 354 |
| `a/mutual` subst (12 fns, 23+28 eqns) | 1,526 | 95 | 1,223 | 112 |
| `a/mutual` lift (12 fns) | 1,064 | 78 | 741 | 88 |
| `a/mutual` isVal (4 fns) | 394 | 24 | 323 | 28 |
| `a/mutual` wsb (12 fns) | 939 | 72 | 621 | 86 |
| `subst-id` | 2,418 | 70 | 2,341 | 77 |
| `ws-weaken` | 1,923 | 42 | 2,033 | 49 |
| `ws-subst` (+ `ws-substVar` 480/452) | 2,873 | 95 | 3,038 | 104 |
| `isVal-lift` | 1,189 | 39 | 1,196 | 41 |
| `beta` (3 defns) + `beta-step` + `beta-ws` | 809 | 6 | 711 | 6 |
| **variant total** (min of totals) | **17,037** | **881** | **16,027** | **970** |

The variant total excludes JVM start-up, `init!` (medium Init, 3.1 s) and L0 (0.7 s).

- **Where the time goes.** Elaboration and tactics take about 95 %. The kernel is about 5 %.
- **The type definition** costs 1.5–1.7 s per variant.
- **Each 12-function block** costs 0.6–1.5 s.
- **Each lemma over the recursor** costs 1.2–3 s.
- **R1 (λK's suite already takes about 7 minutes)** is not made worse by typed children. Under
  either variant, CljCore's term layer costs seconds.

**λK baseline (chains).** λK's own `term.clj` was loaded read-only and timed with the same kernel
timer, 2 runs, after `init!`. It has a chained, plain 26-constructor `Tm` and one function per
traversal:

- `a/inductive Tm` takes 337 ms (53 ms kernel);
- `subst` 342 ms (37 ms);
- `wsb` 143 ms (22 ms);
- the whole file, 23 forms including `closeAt`/`toDB`/`fnames`, 2.4 s (0.3 s kernel).

**Typed children cost about 4–5× per definition.** For the type, 1.5–1.7 s against 0.34 s. For
`subst`, 1.2–1.5 s for the 12-function block against 0.34 s. In absolute terms that is seconds
for the whole term layer, against λK's 7-minute suite.

**Codegen (both variants run).** `subst 0 nil t`, `wsb 1 t` and `isVal t` were run on generated
trees of 2^n leaves (about 5 nodes per leaf). The trees use `var`, `lit`, `let_`, `if_`, `app`,
`coll` and a one-arity `fnv` whose body refers to its parameter and to the outer `let`. Each time
is the minimum of 5 runs after 3 warm-ups, measured in a warm REPL:

| leaves | M subst | P subst | M wsb | P wsb |
|---:|---:|---:|---:|---:|
| 1,024 | 4.8 ms† | 3.3 ms | 2.9 ms† | 1.9 ms |
| 16,384 | 34 ms | 35 ms | 18 ms | 19 ms |
| 65,536 | 168 ms | 178 ms | 84 ms | 86 ms |

† M ran first and was still warming up the JIT. From 16k leaves on, the variants are
indistinguishable: about 2.6 µs per leaf for `subst`, in the tagged-vector runtime.

**Runtime representation.**
- An M arity is a plain vector `[n rest body]`. A P arity is a nested pair `[n [rest body]]`.
- Constructors are `[tag fields…]`, and lists are Clojure lists. For example,
  `subst 0 nil (tree 1)` = `[11 [0 [0]] [12 [9 0] [10 [4 0 false ([1 false [10 …]])] …]]]` (M).

## Proof effort

The lemmas have identical shape in M and P. Lines are counted without comments.

| lemma | M lines | P lines | tactic script |
|---|---:|---:|---|
| `subst-id`: `wsb j t → subst j v t = t` | 22 | 23 | `apply @Tm.rec` with all motives, `intro`, `simp_all [eqns…]` |
| `ws-weaken` (`wsb m t → wsb (m+1) t`) | 19 | 20 | same, plus `← Nat.add_assoc`, `omega` |
| `ws-closed` | 5 | 5 | `induction k` + `ws-weaken` |
| `ws-subst`: closed `v`, `wsb (j+1) t → wsb j (subst j v t)` | 21 | 22 | same, plus `Nat.add_assoc`, a var lemma (9 lines) and `substGrp-length` (4) |
| `isVal-lift` | 18 | 19 | same; `True` motives for the 8 types `isVal` does not visit |
| β: `beta-step`, `beta-ws` | 6 + 7 | 6 + 7 | `simp [beta…]`; `ws-subst` applied to `ws-closed` |

- **The difficulty is low and uniform.** Every recursor lemma is:
  - one `apply` that lists all the motives;
  - then `intro` / `simp_all` over the equation lemmas.
- **Most of the lines are motive boilerplate:** 12 or 13 motives, each restating the property for
  its type. A Lean-style `induction t using Tm.rec (motive_2 := …)` (G3) would not shorten this; it
  only relabels it. Lean users write the same motives, or they write `mutual theorem … end` by
  structural recursion.
- **One convention keeps the arithmetic syntactic.** Binder offsets are added on the left
  (`(+ k j)` for an arity body or a letfn group). Then `k + (j + 1)` and `(k + j) + 1` meet under
  `Nat.add_assoc`, and `simp_all` uses the induction hypotheses without manual instantiation. This
  is worth keeping in S1b.
- **P's extra cost.** `Prod Bool Tm` is an auxiliary type of the nested block, with its own motive
  and its own minor. Its elements `(r, b)` have no function of their own, so the motive must
  restate the arity property:
  `fun p => ∀ n j s, wsbAr j s (n, p) → substAr j v s (n, p) = (n, p)`.
  The more obvious motive, a property of `p` alone, does not unfold `substAr`: the pattern
  `(n, (r, b))` does not match an opaque `p`. Every `Prod` nesting level adds one such motive per
  lemma, and records with more fields nest deeper.

**Structural recursion and the generated equipment work for both variants:**
- `a/mutual` structural recursion over a mutual + nested group, with varying arguments (`j`, `s`)
  and a block that covers only part of the group (`isVal`: 4 of 12 types);
- recursors with nested motives, `below`/`brecOn`, `SizeOf` (`_sizeOf_k`, `sizeOf_spec`);
- `casesOn`/`noConfusion`, and equation lemmas for every member (`subst.eq_1…23`);
- `simp` with those equations; codegen of every function.

## Ansatz gaps found

| # | Gap | Status / workaround |
|---|---|---|
| G1 | **No `a/`-level surface for a mutual inductive block.** Lean v4.36 has `mutual inductive … structure … end` (`Elab/MutualInductive.lean`; structures may be members, `Structure.lean:883` only forbids extending a sibling). Ansatz has the builder `ansatz.inductive/define-mutual-inductive`, while `a/mutual` accepts only `a/defn`. | The spike's 25-line prototype macro `mutual-inductive` in `harness.clj` calls the builder and `derive-injectivity!`. A real surface needs `a/inductive`/`a/structure` members in `a/mutual`, projections, parameters, deriving and runtime record names. It is its own Ansatz PR, not opened. |
| G2 | `define-mutual-inductive` does not generate `C.inj`/`C.injEq`. `a/inductive` does, through `derive-injectivity!`. Repro: `(ind/define-mutual-inductive (a/env) [] [["XT" [['leaf []] ['node '[as (List XA) o (Option XT)]]]] ["XA" [['mk '[n Nat b XT]]]]])`, then `XT.node.injEq` is absent. | Calling `(a/derive-injectivity! "XT")` per type works (the prototype does this). It belongs in G1's PR. |
| G3 | `induction` on a nested or mutual type fails with "induction: ill-formed recursor". Lean also refuses there (`Elab/Tactic/Induction.lean:834-836`, with a clearer message). Ansatz has no `induction t using T.rec` and no named arguments `(motive_2 := …)`, which are Lean's route. | `(apply (@T.rec m₁ … mₖ))`, then `intro`/`simp_all`. This works. |
| G4 | **`simp`/`simp_all` could not discharge a side condition when an earlier hypothesis matched it only by unfolding a definition.** `simp_all` keeps unsimplified originals, so an induction hypothesis with a side condition failed to fire. Minimal repro: `yr1` in PR #490 (Lean closes it). | **Fixed: [PR #490](https://github.com/replikativ/ansatz/pull/490)** (CI green, not merged) (`try-discharge` searches most-recent-first at reducible transparency, as Lean's `dischargeUsingAssumption?`). Workaround without the fix: `(all_goals (intro))` instead of `intros`. With #490, both variants also prove every lemma with `intros`. |
| G5 | **A deep nested pattern over the 23-constructor `Tm` does not finish compiling to Clojure.** `(match t (Tm.app (Tm.fnv id false (List.cons (Arity.mk 1 false b) List.nil)) (List.cons x List.nil)) … _ …)` elaborates and kernel-checks, but `recursor-group->clj` recursed for more than 20 minutes (thread dump: `codegen/compile-minor` → `types/irrelevant?` → `infer-type`). | Split the match into one constructor level per definition (`betaAr`/`betaFn`/`beta`, 0.3 s each). See "G5 repro" below. Not fixed. |
| G6 | `@T.rec` (Lean's explicit application) cannot be written in Clojure source: the reader turns `@x` into `(clojure.core/deref x)`. The tests build it with `(symbol "@T.rec")`. | The spike writes `at!T.rec` and rewrites it in the harness. A reader-friendly spelling is needed. |
| G7 | `apply` with explicit motives leaves `(fun t => …) x` redexes in the new goals and the induction hypotheses. Lean's goals are beta-reduced: `intro as o _ _` shows `as_ih✝ : True`. In Ansatz, `simp_all` then carries both the redex and its reduced copy. | Cosmetic once G4 is fixed. |
| G8 | Recursion "through `List.map`/`List.all`", as §3.3 phrases it, is not structural (also not in Lean). It needs well-founded recursion with auto-attach (`wfParam`), which fails in Ansatz ("wf-fix encoding unavailable … omega failed") and needs `List.attach`, absent from medium Init. | Use one `a/mutual` block with a function per container type (12 per traversal here). This is the Lean-faithful structural form. §3.3's wording should change. |

### G5 repro

After `variant_m.clj` is loaded, `a/defn SpM.deep-dK [t :- SpM.Tm] (Option SpM.Tm)` was timed
as `(match t PATTERN rhs _ (Option.none SpM.Tm))`, in a fresh JVM, wall time per definition:

| | pattern | time |
|---|---|---:|
| d1 | `(SpM.Tm.app f (List.cons x List.nil))` | 0.4 s |
| d2 | `(SpM.Tm.app (SpM.Tm.fnv id false ars) (List.cons x List.nil))` | 24 s |
| d3 | `(SpM.Tm.app (SpM.Tm.fnv id false (List.cons ar List.nil)) (List.cons x List.nil))` | 27 s |
| d4 | `(SpM.Tm.app (SpM.Tm.fnv id false (List.cons (SpM.Arity.mk n r b) List.nil)) (List.cons x List.nil))` | > 240 s (a separate run: > 600 s) |

- **What triggers it:** a second `Tm` level under a `Tm` constructor. With a wildcard
  alternative, that level has 23 × 23 minor premises.
- **Where the time goes:** a thread dump during d4 shows
  `codegen/recursor-group->clj` → `compile-minor` → `types/irrelevant?` → `types/infer-type`,
  nested about 130 frames deep. It is codegen, not the kernel.
- **Workaround:** one constructor level per `match`, as `betaAr`/`betaFn`/`beta` do. Each of
  those takes 0.3 s.
- **Why it matters for S2:** `ev`/`move` will match on redex shapes like these.

## How the rendered rules would read

The β case (`beta-step`), as Ansatz prints the statement:

- **M:** `beta (app (fnv id false [Arity.mk 1 false b]) [x]) = some (subst 0 x b)`. The arity
  equation is `substAr j v s (Arity.mk n r b) = Arity.mk n r (subst (s + (n + restN r) + j) v b)`.
  A renderer can map `Arity.mk n r b` to `(fn [x₁ … xₙ & r] b)` by name. Field access reads
  `ar.body`.
- **P:** `beta (app (fnv id false [(1, false, b)]) [x]) = some (subst 0 x b)`. The equation is
  `substAr j v s (n, r, b) = (n, r, subst … b)`. This is shorter in the β case. But the
  signatures show `List (Nat × Bool × Tm)`, `List (Tm × Tm)` and `List (Sel × Tm)`, and a
  renderer cannot tell an arity from a catch clause or a map entry by type. Field access reads
  `ar.2.2`.
- **Chains (C, λK)** would add `tnil`/`tcons` junk cases to every rule (§3.1).

M is the readable one for the rendered semantics of §5.

## Suggested follow-ups (not done here)

1. An Ansatz PR for the mutual-block surface (G1 + G2), following Lean's `mutual … end` with
   `inductive`/`structure` members.
2. G5: compile nested patterns without per-minor type re-inference (the codegen side of
   matchers).
3. G6: a Clojure-readable spelling for explicit `@` application. G3: `induction … using …` with
   named motives.
4. S1b: build on M through the builder until (1) lands. Keep the binder-offsets-on-the-left
   convention.
