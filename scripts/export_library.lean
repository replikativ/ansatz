-- The library exporter of scripts/setup-mathlib.sh: upstream lean4export's `Main.lean` (pinned
-- LEAN4EXPORT_TAG) with one addition, the declarations of the imported unification hints.
--
-- setup-mathlib.sh builds it against the pinned lean4export checkout WITHOUT modifying that
-- checkout: the tracked sources are copied to a producer directory and this file replaces its
-- `Main.lean` (scripts/generate-bundle.py does the same for the bundle's exporter).
--
-- Why: Meta/UnificationHint.lean's unificationHintExtension holds the hint DECLARATIONS of every
-- imported global `@[unification_hint]` (Init/Hints.lean's `Not p =?= p → False`, Mathlib's
-- `unif_hint`s). An unnamed `unif_hint` gets a hygienic name (`hint._@.Init.Hints.…`), which
-- upstream filters out with `isInternal`, and nothing depends on a hint, so the export lacks the
-- declarations while scripts/dump_attrs.lean emits their `unification-hint` rows. With
-- `--unification-hints` those declarations are exported AFTER everything upstream exports, so
-- the output is upstream's, byte for byte, followed by the hint declarations (and whatever
-- else they reach that upstream's filter left out).
import Export
open Lean Meta
open Std (HashMap)

/-- Meta/UnificationHint.lean unificationHintExtension: the declarations of the imported global
`@[unification_hint]` entries, in module order (as scripts/export_bundle_equations.lean and
scripts/dump_attrs.lean read them). Scoped entries are left out, as dump_attrs.lean does. -/
def unificationHintRoots (env : Environment) : Array Name := Id.run do
  let mut names := #[]
  for modIdx in [0:env.header.moduleNames.size] do
    for entry in unificationHintExtension.ext.getModuleEntries env modIdx do
      if let .global e := entry then
        names := names.push e.val
  return names

/-- `--<key>=<n>` among the options, if given. -/
def natOption (opts : List String) (key : String) : Option Nat :=
  opts.findSome? fun o =>
    if o.startsWith s!"--{key}=" then (toString (o.drop (key.length + 3))).toNat? else none

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (opts, args) := args.partition (fun s => s.startsWith "--" && s.length ≥ 3)
  let hints := opts.contains "--unification-hints"
  -- `--expr-capacity=<n>` / `--name-capacity=<n>`: pre-size the exporter's visited-expression and
  -- visited-name maps (upstream: 10M and 200k). Performance only: an index is the map's SIZE at
  -- insertion (Export.lean getIdx), so the output does not depend on the capacity. For Mathlib
  -- (~107M expressions) the upstream map is rehashed at 12.6M, 25M, 50M and 100M entries, and a
  -- rehash hashes every key; an imported Expr lives in its module's mmapped .olean, so once those
  -- pages are evicted (a machine without ~6 GB to spare for them) each rehash faults the whole
  -- library back in at random — hours instead of minutes.
  let exprCap := natOption opts "expr-capacity"
  let nameCap := natOption opts "name-capacity"
  let opts := opts.filter fun o => o != "--unification-hints" &&
    !o.startsWith "--expr-capacity=" && !o.startsWith "--name-capacity="
  -- upstream Main.lean from here on, plus the hint roots after its constants
  let (imports, constants) := args.span (· != "--")
  let imports := imports.toArray.map fun mod => { module := Syntax.decodeNameLit ("`" ++ mod) |>.get! }
  let env ← importModules imports {}
  let constants := match constants.tail? with
    | some cs => cs.map fun c => Syntax.decodeNameLit ("`" ++ c) |>.get!
    | none    => env.constants.toList.map Prod.fst |>.filter (!·.isInternal)
  let constants := if hints then constants ++ (unificationHintRoots env).toList else constants
  -- M.run with the upstream State defaults, apart from the requested capacities
  let init : _root_.State := {}
  let init := match exprCap with
    | some n => { init with visitedExprs := HashMap.emptyWithCapacity n }
    | none => init
  let init := match nameCap with
    | some n => { init with visitedNames := HashMap.emptyWithCapacity n |>.insert .anonymous 0 }
    | none => init
  StateT.run' (s := init) <| ReaderT.run (r := { env }) do
    let _ ← initState env opts
    dumpMetadata
    for c in constants do
      modify (fun st => { st with noMDataExprs := {} })
      dumpConstant c
