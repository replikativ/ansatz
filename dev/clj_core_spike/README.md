# S1a spike: how CljCore's `Tm` is represented in Ansatz

Spike code for step S1a of the CljCore plan (`doc/clj-core-design.md` §3.1, §3.3, §8 on the
branch `clj-core/m1-design`). Not a library: nothing here is on the classpath, AOT'd or tested by
CI. Results and the recommendation: [RESULTS.md](RESULTS.md).

| File | Content |
|---|---|
| `l0.clj` | minimal L0: `CljCore.Atom` (bit-pattern doubles), `Ord`, `Kind`, `ErrKind`, `Sel`, `PrimOp` |
| `variant_m.clj` | (M) mutual block `{SpM.Tm, SpM.Arity, SpM.Entry, SpM.Catch}`, all 23 constructors |
| `variant_p.clj` | (P) one nested `SpP.Tm`; records as `Prod` (`Prod Nat (Prod Bool Tm)`, `Prod Tm Tm`, `Prod Sel Tm`) |
| `harness.clj` | loads a variant form by form; wall time and kernel time per form; the prototype `mutual-inductive` surface |
| `codegen.clj` | runs the compiled `subst` on sample terms |
| `summarize.clj`, `g5_repro.clj`, `lk_baseline.clj` | timing table; gap G5 repro; λK chains baseline |

Each variant defines `subst` (closed value, de Bruijn, last parameter = index 0), `lift`,
`isVal`, `wsb` (`WS m t := wsb m t = true`) as `a/mutual` structural blocks, and proves:

- `subst-id`: `wsb j t → subst j v t = t` (a closed term is unchanged by substitution);
- `ws-weaken` / `ws-closed`: weakening; a closed value is well-scoped at every depth;
- `ws-subst`: `wsb (j+1) t → wsb j (subst j v t)` for a closed `v`;
- `isVal-lift`: `isVal (lift c t) = isVal t`;
- `beta-step` / `beta-ws`: one `ev` case, β for a single fixed arity, and its scoping.

## Running the measurements

From the repository root (after `clj -T:build javac` in a fresh worktree). Every JVM goes through
the slot script; one variant per fresh JVM:

```bash
SLOT=~/Development/ansatz/.internal/scripts/jvm-slot.sh
OUT=~/.cache/ansatz-cljcore-spike
for i in 1 2 3; do
  for v in m p; do
    $SLOT run -- clojure -J-Xmx1g -J-Xss16m -M -i dev/clj_core_spike/harness.clj \
      -e "(clj-core-spike/main \"$v\")" > $OUT/run-$v-$i.edn 2>$OUT/run-$v-$i.err
  done
done
```

Each run prints one EDN map: `:init-ms`, `:l0-ms`, and per form `:ms` (wall: elaboration,
tactics, equation lemmas, codegen and kernel) and `:kernel-ms` (time inside
`env/check-constant` / `env/add-inductive`). `dev/clj_core_spike/summarize.clj` takes the minimum
over runs per form.

`codegen.clj` (after a variant has loaded) builds sample terms and times the compiled `subst`:

```bash
$SLOT run -- clojure -J-Xmx1g -J-Xss16m -M -i dev/clj_core_spike/harness.clj \
  -i dev/clj_core_spike/codegen.clj -e "(clj-core-spike/codegen-main \"m\")"
```

Min-over-runs table:

```bash
$SLOT run -- clojure -M dev/clj_core_spike/summarize.clj ~/.cache/ansatz-cljcore-spike/runs
```

Gap G5 (nested-pattern codegen) and the λK chains baseline (reads `~/Development/klara-lk`,
does not modify it):

```bash
$SLOT run -- clojure -J-Xmx1g -J-Xss16m -M -i dev/clj_core_spike/harness.clj \
  -e '(clj-core-spike/main "m")' -i dev/clj_core_spike/g5_repro.clj
$SLOT run -- clojure -J-Xmx1g -J-Xss16m -M -i dev/clj_core_spike/harness.clj \
  -e '(binding [ansatz.core/*verbose* false] (ansatz.core/init!))' -i dev/clj_core_spike/lk_baseline.clj
```
