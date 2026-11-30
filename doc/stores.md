# Publishing a store

A store is published **per import**, never per ansatz release. Its identity is

    <name>-<library tag>-f<store format>[-r<revision>]      e.g. mathlib-v4.36.0-f3

- **name** — the store's branch (`:branch` in its manifest, `mathlib`): the name `init!` resolves,
  whatever directory the import was written to.
- **library tag** — what was imported (`MATHLIB_TAG` in `scripts/setup-mathlib.sh`).
- **store format** — `ansatz.store/write-format` is the format new imports emit;
  `ansatz.store/readable-formats` is the set this build reads. Fetch selects the highest
  published readable format satisfying explicit consumer requirements.
- **revision** — bump when the same library and format are imported *again* because our
  importer changed (new derived state, a fixed registry, …).

The artifacts live in [replikativ/ansatz-stores](https://github.com/replikativ/ansatz-stores):
one release per store id carrying `blobs.tar.gz`, `catalogue.tar.gz`, `meta.tar.gz` (the
manifest and the Lean export inputs) and `store.edn` (the descriptor, with each part's
SHA-256). The repository's `stores.edn` is the **index**: it maps a store name and format to
the current id and its parts, and `ansatz.store.fetch` reads it at fetch time — which is what
lets a new import reach existing users with no ansatz release. The copy in
`resources/ansatz/stores.edn` is only the offline fallback.

## Procedure

```bash
./scripts/setup-mathlib.sh                      # import (or re-import) the store
./scripts/verify-mathlib.sh && ./scripts/verify-mathlib.sh retry   # it must verify
./scripts/publish-store.sh ~/.local/share/ansatz/stores/mathlib
```

`publish-store.sh` packs the store (`ansatz.store.pack`: deterministic `.tar.gz`, so the same
store always gives the same checksums), creates the release, and prints the index entry to
commit to `stores.edn` in the store repository. Until that commit lands nothing changes for
users; after it, the next `(a/init! "mathlib")` on a machine without the store fetches the new
one. A published release is immutable — re-importing the same library and format means a new
`-r<n>`.

Verify a store before publishing it. What is published is what every user runs.

## Consuming

`(a/init! "mathlib")` fetches when the store is absent. `ANSATZ_OFFLINE=1` refuses to,
`ANSATZ_STORE_INDEX` points at another index (a path or a URL), `ANSATZ_STORE_BASE` at another
host for the artifacts — a mirror needs only the same `<base>/<id>/<file>` layout.

## Reader compatibility and verification

New imports write format 3. This build reads formats 1, 2 and 3, so existing format-1 and
format-2 Mathlib stores remain usable and discoverable without reimporting them.

Format 3 makes the store faithful to the export:

- **Names by components.** The env tree is ordered by `Name/storeCompare` (components, not the
  rendered string) and the declaration order is stored as Names; the branch metadata says
  `:name-order :structural`. Under formats 1/2 the one-component `«a.b»` and the two-component
  `a.b`, or the string component `"42"` and the number `42`, rendered alike and collided.
- **Complete expressions.** `let` keeps Lean's `nondep` flag and `mdata` its KVMap (in export
  order, each value as lean4export renders it — exported with `--export-mdata`); both take
  part in structural equality as in Lean's `expr_eq_fn`. Levels are stored raw: `max 0 u` and
  `imax u 0` are not simplified on import, so the kernel's `check_level` sees every universe
  parameter the export names, and universe comparison normalizes only where Lean does.
- **Wide fields.** Expression records use new tags with 32-bit universe-count and
  literal-length fields (format 2's were 16-bit and could truncate); old tags stay readable.
- **The admission order** is persisted as content-addressed chunks (`[:decl-order-chunk
  <sha256>]`, listed in the branch metadata as `:decl-order-digests`): forks share them, every
  advertised chunk must be present and match its digest, and the assembled order must have the
  branch's declaration count — a verification never runs over a shorter corpus.
- **Verification checkpoints** record `TypeChecker/ADMISSION_RULES`, the branch's store roots,
  the digest of the admission order verified and the verdict-affecting branch settings, all
  from one branch snapshot taken at the start of the run. A checkpoint written for other
  rules, another import or another order is refused; per-slice files are merged only when
  they agree and cover the corpus. Resume, seeding a slice from the combined file and
  `reverify-errors!` all pass one validation: the same identity, the same worker count, the
  snapshot's actual total, exactly the slice bounds this run computes (slices never start
  inside an inductive bundle, mutual blocks included) and every cursor within its slice;
  totals and `:done?` are derived from the cursors on every write.
- **Legacy flat-DAG branches** (`:dag-storage? true` without an `:exprs-root`) resolve
  expressions from overwritable `[:expr id]` keys, so their verdicts cannot be bound to an
  immutable input: their checkpoints are never reused (run with `:resume? false`, or
  re-import the store). A recorded failure carries its admission rank (`:rank`);
  `reverify-errors!` retries by rank, never by the rendered name.
- **String-keyed derived indexes** (recall, simp, facts, catalogue) look each declaration up
  by its Name; a rendering shared by two declarations is left out of them and logged.
- **API:** `prepare-verify`'s context holds Names in `:decl-order`, and `:resolve-fn` is called
  with Names (it still accepts a rendered string). A caller wrapping `:resolve-fn` must compare
  Names (or their renderings), not strings.
- **mdata fidelity is to the exported payload**: lean4export writes each KVMap as a JSON object
  (keys as strings, values rendered); the parser keeps that object's member order.

Migration: a format 1/2 store keeps working as before (rendered-name order, no nondep or
mdata payloads, its levels as stored). A store cannot be extended into format 3 — importing
into an older store is refused — so re-import with `scripts/setup-mathlib.sh` into a new
directory to obtain format 3. A checkpoint from before format 3 has no admission-rules
version and is refused; start a fresh verification run (`:resume? false`).

Format 2 marks
the extended full-`ConstantInfo` reducibility-hint encoding: regular height zero and
all UInt32 heights survive exactly. Format-1 full-CI integer hints retain their legacy
interpretation; information already lost by an old writer cannot be recovered by
changing a manifest. The symbolic `CIShell` encoding already existed in format 1.

Opening an existing store selects its manifest's writer format. A format-1 writer
rejects extended full-CI hints instead of writing format-2-only values under a
format-1 manifest. Symbolic shells and ordinary maps remain supported. Unmanifested
stores default to format 3; an explicit `:write-format` cannot override an existing
manifest. Readers remain independent of writer selection.

`check-format!` establishes readable storage only. `check-compatible!` additionally
accepts exact `:branch`, `:store/format`, and `:artifact/cohort` requirements,
a `:provenance` key/value subset, and a required `:store/capabilities` subset.
Missing required metadata is incompatible. `fetch!` and `ensure-store!` accept these
constraints as `:requirements`; the packer preserves provenance/cohort/capabilities
in published entries. Fetch validates the unpacked manifest against the selected
format, requested branch, advertised metadata, and consumer requirements before
installation. Checksums detect changed parts relative to the index; the index itself
is a distribution trust boundary.

These checks do not independently verify declarations. Loading a prepared store
uses its existing declarations without checking every proof at startup. The recorded
[Mathlib verification](kernel-validation.md) remains evidence for that preparation;
binding evidence to exact artifact hashes, checker identity, and admission policy is
separate from schema compatibility. A serialized `:verified true` grants no authority.

Named loading does not imply that every name has a published download. A locally
prepared `init` store can be loaded, but the current public index publishes Mathlib,
not full Init. `(init!)` remains the bundled setup; no additional Init option matrix
is introduced.

## Frontend companions

Kernel stores, guest Lean ModuleData, and executable/runtime artifacts provide
different capabilities. A future release manifest will coordinate their exact
producer identities and hashes. Kernel PSS data alone does not reconstruct missing
macro implementations or persistent Lean extensions. Bundled Init, custom preludes,
attributes, matchers, and instances must form one generated cohort before being
advertised as matching a frontend release. The bundled cohort's Lean 4.36.0 producer
record is not by itself evidence of compatibility with the experimental frontend.

The optional `:artifact/cohort` field is an exact matching constraint, not a signature
or proof that resources were generated together. This change provides metadata
plumbing; it does not regenerate bundles or publish a prepared frontend cohort.


## Bundled resource inventory

`ansatz/bundle.edn` records the exact six bundled resource paths and hashes.
Bundled initialization verifies and captures all six before activating proof state;
metadata loaders consume that captured snapshot. Lazy preludes require the active
bundled environment's cohort, and JAR/uberjar builds verify the copied staging
resources before archiving them.

The shipped manifest is schema 2 (`ansatz-bundle/2`, `:bundle/status :generated`): all
six resources were generated together by `scripts/generate-bundle.py` from Lean 4.36.0
and lean4export `df81913` (tag `v4.36.0-rc1`, built on the 4.36.0 release), and the manifest
records the producer, the captured generation inputs and the companion dumpers. The Init role
holds 7,262 declarations. Schema 2 was promoted in #230 with a Lean 4.33.1 cohort (6,619 Init
declarations), replacing the earlier schema-1 byte inventory of Lean 4.29.0-rc2 exports; the
reader accepts exactly the Lean producer it ships with, so a jar and its bundle move together. Hash agreement does not establish proof validity,
authenticity, or frontend compatibility. The former individual regeneration scripts fail
before writing anything; changing resource bytes without updating a valid inventory is
rejected.

The schema-2 generator creates a six-resource candidate:

```sh
python3 scripts/generate-bundle.py --exporter-source /path/to/lean4export \
  --lean-root /path/to/pinned/lean/toolchain --output target/bundle-candidate
```

It pins Lean 4.36.0 and the exporter commit, captures their actual generation
inputs, rebuilds the exporter and Java checker in staging, checks public roots,
replays each kernel closure, compares overlapping declarations, and validates
selected companion rows. The final manifest is written last. Each role must close its own global
companion references before kernel replay; names exported only by another role
do not satisfy that gate. The shared metadata corpus is rendered only after all
three roles pass. Kernel raw files are captured once, decoded with strict UTF-8,
and those same bytes are compressed after checking.

Each staging directory is claimed atomically before validation work. The claim
stays after success or failure; another validation attempt refuses before parsing
or writing resources. Retry requires a fresh staging directory, preserving the
failed capture. The claim coordinates validator writers; it is not checking
authority or protection from arbitrary external filesystem writers.

Every owned parser store must close before candidate files are written. Final
manifest publication links a complete, closed staging-local temporary file into
its final name without replacing an existing marker; filesystems without that
operation fail closed. Validation, parser-close and precommit failures leave no
new final marker. A temporary-file cleanup failure after publication reports a
published outcome with a bounded retained-file diagnostic. This does not promote
or activate the candidate, or provide general input decoding budgets.

Public roots from
the legacy inventory require an explicit version migration when absent; private
generated names are reached through dependency closure. The generator never
ignores missing requested roots or installs the result into the repository.

The staged exporter applies the captured
`scripts/lean4export-structural-exprs.patch`: upstream's alpha-equivalence cache
can otherwise change emitted binder annotations with traversal order. The base
and effective source inventories are recorded separately, and the manifest
identifies the effective source hash. Full declaration overlap checks retain
binder metadata; the source checkout is not modified.

`validation.edn` distinguishes structural generation from consumer support and
records actual supplemental dependencies in the Init closure. Unsupported
unfolding or simp-phase fields remain preserved in staging but reject
activation. Generic attribute imports now reject the same unsupported semantics
before mutation, while retaining legacy absent-priority rows and four-element
persisted tuples. Existing stores do not require a tuple-format migration.

Promotion still requires active-environment companion coverage, including lazy
prelude admission and replacement targets, plus WF/SizeOf acceptance. A staged
candidate is neither a prepared frontend nor a kernel proof certificate.

Historical note: the first 4.33 candidate passed all three kernel replays and exact
overlap checks, then failed companion closure (selected compiler replacements referenced
declarations outside the seed closures). Generation now realizes Lean's equation lemmas
and closes compiler replacement references before validation; the resulting 4.33.1
candidate was the bundle shipped from #230 until the 4.36.0 regeneration.

The 4.36.0 roots continue the 4.33.1 roots through a second receipt,
`scripts/bundle-root-migrations-4.36.0.json` (profile `ansatz-bundle-root-migration/2`): it
names its predecessor's result by Lean version, count and digest, renames or retires the roots
Lean 4.36 removed (renumbered `_proof_N`/`match_N` auxiliaries, `Bool.and'_eq_and` and the
`Bool.and.match_1` that went with Lean's kernel-efficient `Bool.and`, `Nat.instLawfulBEq`,
`Option.instBEq` → `instBEqOption`), and adds `List.set`, `List.getD`, `String.ofList_toList`,
`String.toList_ofList` and `Float.toBits`. The generator replays the whole chain from the legacy
inventory and requires its result to equal `scripts/bundle-init-roots.txt`.

## Scoped proof sessions

`ansatz.session/capture` returns a complete snapshot over the existing ProofContext:
Env, indexes, borrowed store descriptor, recall source, and tactic caches. Its
synthesis-cache atom is independent of the live atom. The record retains its
original three fields; capture adds the session fields as extension keys. Bare
`a/context` or `a/make-context` values remain useful for proof APIs but are not
complete snapshots accepted by `session/activate!`. For example:

```clojure
(require '[ansatz.core :as a] '[ansatz.session :as session])
(def saved (session/capture))
(def result
  (session/with-session saved
    (fn []
      ;; Run ordinary proof operations against this session.
      (a/env))))
(:value result)   ; callback result
(:session result) ; updated complete snapshot
```

Scopes restore the previous session on return or exception; nested scopes are allowed.
If restoration itself fails, an existing error is preserved with any distinct
restoration error suppressed; otherwise the restoration error is reported directly.
The caller must inspect and repair the remaining state.
`activate!` installs a complete captured snapshot after validation and attempts
rollback if installation fails. Store handles remain borrowed and must outlive
all sessions using them. Catalogue connections are not resurrected; lookup uses
the restored source path and reconnects lazily.

A shared lock serializes these operations and session activation during initialization.
Unlocked definition
macros are still outside that concurrency contract. Sessions do not roll back
namespace Vars, host registries, arbitrary IO, or external effects. They are also
separate from the experimental guest Lean runtime contexts.

Reducibility attributes are separate from the kernel's definition hints. The
Lean attribute producer (4.33.1 and later) exports a `reducibility` row for every constant,
with `status` equal to `reducible`, `semireducible`, `irreducible`,
`implicitReducible`, or `instanceReducible` (`Lean/ReducibilityAttrs.lean`,
`getReducibilityStatus`). Import persists these in the existing derived `:attrs`
blob as `["reducibility" name status nil]`; activation installs the immutable
`:reducibility-status` environment extension. This adds no binary encoding, so
store formats 1, 2 and 3 remain readable. Older
readers cannot consume the new attribute kind.

Old stores remain readable but cannot recover attributes missing from their
producer. A session whose attribute corpus has no `reducibility` rows (an old
store, or `load-export!` without `:attrs`) is marked `:reducibility-legacy` and
retains the legacy abbrev/class-projection and registered-instance
approximation, and closed comparisons at a restricted transparency stay
unrestricted (`ansatz.meta/legacy-reducibility?`). Every other environment reads
statuses as Lean does: an absent entry is `semireducible`. To obtain exact status metadata, re-run `scripts/setup-mathlib.sh` with
a new destination store directory. The script uses an `attrs-v2.ndjson.gz` cache
name to avoid reusing an older dump. For manual imports, regenerate the attrs
corpus with `scripts/dump_attrs.lean` in the matching Lean/Mathlib toolchain and
pass it to `ansatz.import` along with the original export. Do not overwrite a
live store's derived attributes: simp/instance indices must be rebuilt together.

Bundled Init is regenerated as a complete candidate using
`python3 scripts/generate-bundle.py --exporter-source /path/to/lean4export
--lean-root /path/to/leanprover--lean4---v4.36.0 --output /tmp/bundle-candidate`.
Validate the candidate and promote all six resources and `bundle.edn` together;
the manifest records the dumper input hash and new attrs resource hash.
Ordinary ansatz definitions have the semireducible default. Declarations Ansatz
generates record the status Lean gives them (`ansatz.meta/set-reducibility-status`):
structure projections and the auxiliary constructions (`casesOn`, `recOn`,
`below`, `brecOn`, `noConfusion`, `ctorElim`, …) are `reducible`, matchers and
registered instances (`ansatz.tactic.instance/register-instance`) are
`instanceReducible`; a kernel `abbrev` hint alone is not a status. There is
currently no general Lean-style declaration attribute surface for annotating an
`a/defn`; adding one is a follow-up.

Reducibility rows and custom-eliminator rows can share the four-slot persisted
attrs format. Reducibility uses a status string in slot three; induction/cases
eliminators use a vector of explicit target type names there. The kind selects
validation and installation, so neither requires changing the tuple arity.
When combining these producers/readers, retain both kind registrations and
validation branches. The common row-to-tuple helper must select `status` for
`reducibility`, `types` for eliminators, and `theorems` for `unfold-thms`, in both
the file parser and verified-bundle path. Eliminators install target-vector to
name mappings; reducibility installs name to status mappings.

After combining the source changes, regenerate the complete bundle candidate
with the command above using the combined dumper and reader. Preserve both the
custom-eliminator global-entry loop and the per-constant reducibility export,
including loaded extension state. Validate and promote the six generated
resources and their matching manifest together. Selecting either previous attrs
gzip or merging manifest hashes by hand would lose one producer's metadata.
For Mathlib imports, prefer a cache filename keyed by the combined dumper's
source hash so neither single-producer dump can be reused. If retaining a static
`attrs-v2` filename, discard its earlier dump before exporting with the combined
dumper. Import into a fresh destination to rebuild indices and attributes together.
