import Lean

/-!
# Exhaustive axiom audit

Run with `lake env lean --run verification/Axioms.lean` from the project root.
An optional output path receives a machine-readable report on success.
The verification script follows the path with the library roots from Lake.
The release check in `scripts/verify.py` builds all current sources first,
running this program alone audits the existing compiled objects.
Every project module is imported with its private data. Lean's environment
identifies the owning module of each declaration, including private helpers
and kernel-generated declarations. The project may use only `propext`,
`Classical.choice`, and `Quot.sound`. Both public bounds must be theorems
defined in the upper-bound library.

Adapted from PolaronFormalization/Lower-bounds-excitation-spectrum,
verification/Axioms.lean (Apache-2.0), for the upper-bound project.
-/

open Lean System

namespace AxiomAudit

private def allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

private def bounds : Array Name :=
  #[`ExcitationUpperBound.excitation_upper_bound,
    `ExcitationUpperBound.excitation_upper_bound_zero]

private def defaultRoots : Array Name :=
  #[`MathPhys, `Froehlich, `StrongCoupling, `ExcitationUpperBound]

/-- Discover all source modules, including modules omitted from an umbrella. -/
private partial def collectModules (path : FilePath) (modulePrefix : Name) : IO (Array Name) := do
  let mut modules := #[]
  for entry in ← path.readDir do
    if ← entry.path.isDir then
      modules := modules ++ (← collectModules entry.path (modulePrefix.str entry.fileName))
    else if entry.path.extension == some "lean" then
      let some stem := entry.path.fileStem
        | throw <| IO.userError s!"Cannot determine module name for {entry.path}"
      modules := modules.push (modulePrefix.str stem)
  return modules

private def sourceModules (roots : Array Name) : IO (Array Name) := do
  let mut modules := #[]
  for root in roots do
    let path := FilePath.mk root.toString
    unless ← path.isDir do
      throw <| IO.userError s!"Missing library source directory: {path}"
    unless ← (path.withExtension "lean").pathExists do
      throw <| IO.userError s!"Missing library root module: {root}"
    modules := modules.push root ++ (← collectModules path root)
  return modules.qsort Name.lt

private def checkBound (target : Name) : CoreM Unit := do
  let env ← getEnv
  let some owner := env.getModuleIdxFor? target
    | throwError "Missing theorem: {target}"
  let some moduleName := env.header.moduleNames[owner.toNat]?
    | throwError "Cannot determine source module of {target}"
  unless (`ExcitationUpperBound).isPrefixOf moduleName do
    throwError "Expected {target} in the upper-bound library, found {moduleName}"
  let some (.thmInfo _) := env.checked.get.find? target
    | throwError "Expected theorem: {target}"
  pure ()

/-- Check every kernel declaration belonging to one of the source modules. -/
private def check (roots modules : Array Name) : CoreM Nat := do
  let env ← getEnv
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError "Source module was not imported: {moduleName}"
  let moduleSet := Std.HashSet.ofArray modules
  for m in env.header.moduleNames do
    if (`verification).isPrefixOf m then
      throwError "Production libraries import verification module {m}"
    if roots.any (·.isPrefixOf m) &&
        !moduleSet.contains m then
      throwError "Production libraries import untracked mathematical module {m}"
  for target in bounds do checkBound target
  let count ← env.constants.foldM (init := 0) fun count name _ => do
    let some owner := env.getModuleIdxFor? name
      | throwError "Imported declaration has no recorded module: {name}"
    let some moduleName := env.header.moduleNames[owner.toNat]?
      | throwError "Module data is unavailable for declaration: {name}"
    unless moduleSet.contains moduleName do
      return count
    let some info := env.checked.get.find? name
      | throwError "Kernel declaration is unavailable: {name} in {moduleName}"
    if info matches .axiomInfo _ then
      throwError "Library introduces an axiom: {name} in {moduleName}"
    if info.isUnsafe then
      throwError "Unsafe library declaration: {name} in {moduleName}"
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name} in {moduleName}: {unexpected}"
    return count + 1
  if count == 0 then
    throwError "No library declarations were audited"
  return count

/-- Loading Lean's environment extensions executes trusted compiler initializers.
This IO entry point is not imported by the mathematical libraries. -/
unsafe def run (roots : Array Name) (output : Option FilePath) : IO Unit := do
  let modules ← sourceModules roots
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let imports := modules.map fun n => ({ module := n, importAll := true } : Import)
  let env ← importModules imports {} (loadExts := true) (level := .private)
  let context : Core.Context := {
    fileName := "verification/Axioms.lean"
    fileMap := FileMap.ofString ""
    options := ({} : Options).set `maxRecDepth (10000 : Nat) }
  let count ← (check roots modules).toIO' context { env }
  if let some path := output then
    IO.FS.writeFile path <| (Json.mkObj [
      ("status", toJson ("passed" : String)),
      ("declarations", toJson count),
      ("main_theorems", toJson (bounds.map Name.toString)),
      ("source_modules", toJson modules.size),
      ("modules", toJson (modules.map Name.toString)),
      ("allowed_axioms", toJson (allowed.map Name.toString))]).pretty ++ "\n"
  IO.println s!"Axiom audit passed: {count} declarations in {modules.size} source modules."
  IO.println "Allowed axioms: propext, Classical.choice, Quot.sound."

end AxiomAudit

unsafe def main (args : List String) : IO UInt32 := do
  try
    let output := args.head?.map System.FilePath.mk
    let roots := if args.tail.isEmpty then AxiomAudit.defaultRoots
                 else args.tail.toArray.map fun r => Name.str .anonymous r
    AxiomAudit.run roots output
    return 0
  catch error =>
    IO.eprintln s!"Axiom audit failed: {error}"
    return 1
