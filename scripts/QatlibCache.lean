/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

/-!
# Prepare the library for a standard Lake build

A bare `lake exe cache get` in this checkout requests both Mathlib and
the Archive module used by Qatlib before restoring the library artifacts.
Explicit arguments pass through to Mathlib. A downstream package controls its own
cache policy. The qualified Mathlib executable always selects Mathlib alone.
-/

public section

private def runLake (args : Array String) : IO UInt32 := do
  let child ← IO.Process.spawn { cmd := "lake", args := args }
  child.wait

private def isLibraryRoot : IO Bool := do
  let cwd ← IO.FS.realPath (← IO.currentDir)
  let expected := cwd / ".lake" / "build" / "bin"
  unless ← expected.isDir do return false
  let here ← IO.FS.realPath (← IO.appPath)
  unless here.parent == some (← IO.FS.realPath expected) do return false
  unless ← (cwd / "Qatlib.lean").pathExists do return false
  unless ← (cwd / "scripts" / "QatlibCache.lean").pathExists do return false
  (cwd / "lake-cache.toml").pathExists

def main (args : List String) : IO UInt32 := do
  let prepare ← if args == ["get"] && (← IO.getEnv "LAKE_ARTIFACT_CACHE") != some "false" then
      isLibraryRoot
    else pure false
  let roots := if prepare then #["get", "Mathlib"] else args.toArray
  let status ← runLake (#["exe", "mathlib/cache"] ++ roots)
  if status != 0 || !prepare then return status
  IO.println "Preparing the Physlib and Qatlib caches for the default Qatlib build."
  runLake #["exe", "get_cache", "--after-mathlib"]
