/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Lean

public section

/-!
# Qatlib Kernel Environment Soundness & Axiom Auditor (`lake exe audit`)

Loads the compiled `Qatlib` artifacts into the Lean 4 kernel environment through
`lake -q --no-build lean` and runs `Lean.collectAxioms` over the transitive
axiom closure of every public and private project declaration.

- Full audit (`lake exe audit`) imports every module inventoried under `Qatlib/`.
- Targeted audit (`lake exe audit Qatlib.Foundations.Foo ...`) audits named
  `Qatlib` modules after they have been built.
- The audit is deliberately full in CI; it does not accept a cache hit or a
  source delta as proof that only a subset needs checking.
- Add `--keep-probe` to retain the generated audit source for inspection.

## Why Kernel-Level `.olean` Auditing Instead of Source Text Search (`grep sorry`)?
In Lean 4, a proof can silently depend on `sorryAx` or unverified computation
axioms without the word `sorry` or `axiom` appearing in the `.lean` source text.
Inspecting the compiled kernel environment with `collectAxioms` provides a
kernel-level guarantee that every audited declaration depends exclusively on
Lean's three standard foundational axioms: `propext`, `Classical.choice`, and
`Quot.sound`.
-/

open System

def buildHarnessSource (importMods : Array String) (isTargeted : Bool) : String :=
  let importBlock := "\n".intercalate (importMods.toList.map (s!"import all {·}"))
  -- A giant Lean List literal costs elaboration time proportional to its deeply
  -- nested syntax. Serialize the same exact inventory and parse it at runtime.
  let moduleInventory := reprStr ("\n".intercalate importMods.toList)
  s!"module

import Lean
{importBlock}

set_option maxHeartbeats 0

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let isTargeted : Bool := {if isTargeted then "true" else "false"}
  let auditedModules : List Name := ({moduleInventory} : String).splitOn \"\\n\" |>.map String.toName
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for modName in auditedModules do
    if (env.getModuleIdx? modName).isNone then
      throwError s!\"AXIOM_AUDIT_ERROR: missing Qatlib module '\{modName}'\"
  let mut checked : Nat := 0
  let mut publicChecked : Nat := 0
  let mut privateChecked : Nat := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    -- Imported project dependencies are part of the selected closure too.
    let inScope := (`Qatlib).isPrefixOf modName
    unless inScope do continue
    for name in data.constNames do
      checked := checked + 1
      if isPrivateName name then
        privateChecked := privateChecked + 1
      else
        publicChecked := publicChecked + 1
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError s!\"AXIOM_AUDIT_ERROR: unexpected axiom '\{axiomName}' in declaration '\{name}' (module \{modName})\"
  if checked == 0 then
    throwError \"AXIOM_AUDIT_ERROR: no Qatlib declarations audited\"
  if !isTargeted && publicChecked == 0 then
    throwError \"AXIOM_AUDIT_ERROR: no public Qatlib declarations audited\"
  if !isTargeted && privateChecked == 0 then
    throwError \"AXIOM_AUDIT_ERROR: no private Qatlib declarations audited\"
  IO.println s!\"SORRY_FREE_OK declarations=\{checked}\"
  IO.println s!\"AXIOM_AUDIT_OK modules=\{auditedModules.length} declarations=\{checked} public=\{publicChecked} private=\{privateChecked}\"
"

private def rootAuditModules : IO (Array String) := do
  let source ← IO.FS.readFile "Qatlib.lean"
  let input := Lean.Parser.mkInputContext source "Qatlib.lean"
  let (header, _, messages) ← Lean.Parser.parseHeader input
  if messages.hasErrors then
    throw <| IO.userError "AXIOM_AUDIT_ERROR: errors while parsing Qatlib import header"
  let mut imports := #["Qatlib"]
  if let `(Lean.Parser.Module.header| $[module]? $[prelude]? $importsStx*) := header then
    for stx in importsStx do
      if let `(Lean.Parser.Module.import| $[public]? $[meta]? import $[all]? $mod) := stx then
        imports := imports.push mod.getId.toString
  else
    throw <| IO.userError "AXIOM_AUDIT_ERROR: cannot parse Qatlib import header"
  return imports

private def libraryAuditModules : IO (Array String) := do
  let dir : FilePath := "Qatlib"
  let files ← (← dir.walkDir).filterM fun file => do
    return file.extension == some "lean" && !(← file.isDir)
  if files.isEmpty then
    throw <| IO.userError "AXIOM_AUDIT_ERROR: no Qatlib Lean sources found"
  let files := files.qsort (fun a b => a.toString < b.toString)
  files.mapM fun file => do
    let modName ← Lean.moduleNameOfFileName file none
    unless (`Qatlib).isPrefixOf modName do
      throw <| IO.userError s!"AXIOM_AUDIT_ERROR: {file} is outside the Qatlib library"
    return modName.toString

private def assertLibraryInventory (rootImports libraryMods : Array String) : IO Unit := do
  let expected := (#["Qatlib"] ++ libraryMods).qsort (fun a b => a < b)
  let actual := rootImports.qsort (fun a b => a < b)
  if expected != actual then
    let missing := expected.filter (fun modName => !actual.contains modName)
    let extra := actual.filter (fun modName => !expected.contains modName)
    throw <| IO.userError
      s!"AXIOM_AUDIT_ERROR: Qatlib.lean inventory mismatch; missing=[{String.intercalate ", " missing.toList}] extra=[{String.intercalate ", " extra.toList}]"

private def moduleSourceExists (moduleName : String) : IO Bool := do
  let path : FilePath := String.intercalate "/" (moduleName.splitOn ".")
  (path.withExtension "lean").pathExists

def main (args : List String) : IO UInt32 := do
  let modArgs := (args.filter (fun a => !a.startsWith "-")).toArray
  let isTargeted := !modArgs.isEmpty && !(modArgs.contains "Qatlib")
  for moduleName in modArgs do
    unless moduleName == "Qatlib" || moduleName.startsWith "Qatlib." do
      throw <| IO.userError
        s!"AXIOM_AUDIT_ERROR: targeted audit expects a Qatlib module, found '{moduleName}'"
    unless ← moduleSourceExists moduleName do
      throw <| IO.userError
        s!"AXIOM_AUDIT_ERROR: missing Qatlib source for module '{moduleName}'"

  let importMods ← if isTargeted then
    pure modArgs
  else
    let libraryMods ← libraryAuditModules
    let rootImports ← rootAuditModules
    assertLibraryInventory rootImports libraryMods
    pure rootImports
  let keepProbe := args.contains "--keep-probe"

  IO.println s!"=== Running Kernel Environment Soundness & Axiom Audit (scope={if isTargeted then "selected" else "full"}) ==="
  let tmpDir : FilePath := ".lake" / "qatlas-tmp"
  IO.FS.createDirAll tmpDir
  let stamp ← IO.monoNanosNow
  let probeFile := tmpDir / s!"axiom_audit_{stamp}.lean"
  IO.FS.writeFile probeFile (buildHarnessSource importMods isTargeted)
  if keepProbe then IO.println s!"AXIOM_AUDIT_PROBE {probeFile}"
  try
    let child ← IO.Process.spawn {
      cmd := "lake"
      args := #["-q", "--no-build", "lean", probeFile.toString]
      stdin := .inherit
      stdout := .inherit
      stderr := .inherit
    }
    let rc ← child.wait
    unless keepProbe do
      try IO.FS.removeFile probeFile catch _ => pure ()
    return rc
  catch e =>
    unless keepProbe do
      try IO.FS.removeFile probeFile catch _ => pure ()
    IO.eprintln s!"AXIOM_AUDIT_ERROR: failed to execute lake --no-build lean: {e}"
    return 1
