# Development notes

Notes for people working on Ansatz itself: how CI runs the test suite, and the compatibility
policy of the search keys Ansatz persists in stores. Users of Ansatz do not need them.

## CI test groups

`bin/run-unittests 0` through `bin/run-unittests 3` run disjoint groups of all
`test/**/*_test.clj` namespaces, excluding `:wip` tests. Discovery includes new
namespaces automatically. The group of a namespace is stable: `bin/test-groups.json`
records the group of every namespace measured so far (balanced by CI time), and a
namespace not listed there goes to the group given by the SHA-256 of its name, so
adding or removing a namespace never moves another one. `python3 bin/test-namespaces
--rebalance <logs>` rewrites the file from CI logs when the groups' times drift apart.
Each group runs in one JVM, one namespace at a time (`bin/run-test-group.clj`), which
prints `NS-STATS <ns> ms=… peak-after-gc-mb=… live-after-mb=… live-decls=…` after each
namespace: its wall time, the most heap in use after any GC while it ran, the full GCs
heap pressure forced meanwhile, and the heap and kernel declarations still live after a
full GC (measured once 2 s of tests have run since the last measurement). `live-after-mb` should stay flat along a group: a value
that keeps rising means something retains every namespace's state, and the group's heap
then depends on which namespaces share it. Discovery reads each file with the Clojure reader,
checks its namespace against its path, rejects duplicate/ambiguous declarations,
and verifies the four groups cover every eligible namespace exactly once. The
runner compares its selected list with every `Testing <ns>` line and fails on
missing, duplicate or unexpected namespaces. `python3 bin/test-namespaces --self-test`
checks reader/coverage behavior, including an intentionally failing fixture outside
the regular test tree; group 0 runs this check in CI.
`python3 bin/test-namespaces --inventory` lists every
namespace and its fixture requirements; the commented exclusion map in that script
contains only namespaces needing full Init exports/stores or the Mathlib store.
The shared test helper reads the bundled Init resource, with separate checked and
TRUST replay environments. Tests that previously checked replay still check it.
Importer tests materialize the resource into a temporary file and derive expected
declaration counts from that export.
Committed `test-data/arena`, kernel reference files and `Nat.add_succ.ndjson` run
in CI. The reducer namespace prints a skip for its optional small export while running
all its other assertions. Optional fixture namespaces also print a reason when
run directly without their exports.

CircleCI runs four independent `medium` containers (2 vCPU, 4 GiB), each with a
1 GiB test heap and 8 MiB thread stacks. A separate `test-contracts` job runs the existing package and
experimental contracts via `bin/run-unittests contracts`. Both jobs gate deployment.
Running `bin/run-unittests` locally runs all four groups and then the contracts.
Use `ANSATZ_STORE_DIR` pointing at an empty directory to reproduce store-free CI.

The EPL module `modules/clj-core` has its own jobs: `test-clj-core` runs the module's tests and
builds its release bytes, and `test-clj-core-gate-<profile>` (jvm112, jvm113, bb, js, nbb) runs
the model-corpus gate for one host profile each, in parallel (`bin/run-clj-core-checks
--no-gate` / `--gate <profile>`). Locally `./bin/run-clj-core-checks` runs everything. When the
harness results change, `bb conformance` in `tools/clj-hosts` refreshes the numbers of
`modules/clj-core/doc/conformance.md`.

## Persisted discrimination keys

All users of the shared discrimination-key encoder follow one wire policy:
`ansatz.discr-key-encoding/write-version` is 2 and `readable-versions` is
`#{1 2}`. Missing metadata means the pre-offset encoding 1. Unknown versions
fail explicitly. Readers query the encoding recorded by the actual artifact;
loading or rebuilding a catalogue never relabels old paths as new ones.

The importer versions both `:recall-keys` and `:simp-keys` entry collections;
materialized simp/recall trie roots carry `:key-encoding`. Catalogue key datoms
are versioned paths and each durable secondary-index root records its encoding.
Old unversioned catalogue roots and datoms remain encoding 1. An index rejects
mixed encodings once it contains keys. For expression queries use
`recall/recall-names`, `catalogue/recall-expr-names`,
`catalogue/simp-expr-names`, or `index.discr/query-key` with its index argument;
these select the stored encoding. Generated query envelopes carry the version
so an incompatible precomputed query fails instead of silently losing results.

Existing stores and catalogues need no re-import for compatibility. Re-import
is recommended to obtain encoding 2's offset/numeral indexing for inherited
rules; rebuild the catalogue from the newly imported artifacts too. Rebuilding
only a catalogue from old artifacts deliberately retains encoding 1.

Instance keys use a separate encoder and the existing `:dt-version` registry
field (currently 2). Stale instance entries are recomputed from their declaration
before use, and the bundle's instance TSV contains names/priorities, not keys.
Grind/ematch indices and proof-session caches are built in memory; no shared
DiscrTree key paths are present in their store or bundle inputs. ConstantInfo,
expression/name/level PSS keys and bundle digests have their own store/bundle
formats and do not use this search-key encoder.
