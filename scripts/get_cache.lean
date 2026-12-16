/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Lean.Elab.ParseImportsFast

public section
open IO Process

def runCmd (cmd : String) (args : Array String) (env : Array (String × Option String) := #[])
    (cwd : Option System.FilePath := none) : IO UInt32 := do
  let child ← spawn {
    cwd := cwd
    cmd := cmd
    args := args
    env := env
    stdin := .inherit
    stdout := .inherit
    stderr := .inherit
  }
  child.wait

def configValue (cfg : String) (key : String) : Option String := do
  let line ← (cfg.splitOn "\n").find? fun line =>
    line.trimAscii.toString.startsWith (key ++ " = \"")
  let value := line.trimAscii.toString.drop (key.length + 4) |>.toString
  if value.endsWith "\"" then some (value.dropEnd 1).toString else none

def gitRaw (repo : System.FilePath) (args : Array String) : IO (Option String) := do
  let result ← IO.Process.output { cmd := "git", args := #["-C", repo.toString] ++ args }
  return if result.exitCode == 0 then some result.stdout else none

def gitOutput (repo : System.FilePath) (args : Array String) : IO String := do
  return (← gitRaw repo args).getD "" |>.trimAscii.toString

def sha256Hex (input : String) : IO String := do
  for (cmd, args) in #[ ("sha256sum", #[]), ("shasum", #["-a", "256"]) ] do
    try
      let res ← IO.Process.output { cmd := cmd, args := args } (some input)
      if res.exitCode == 0 then
        let hex := (res.stdout.trimAscii.toString.splitOn " ").headD ""
        if hex.length == 64 then return hex
    catch _ => pure ()
  return ""

def inputTree (repo : System.FilePath) (paths : Array String) : IO String := do
  -- git rev-parse emits one trailing newline; hash those exact bytes, matching Python.
  let raw? ← gitRaw repo (#["rev-parse"] ++ paths.map ("HEAD:" ++ ·))
  match raw? with
  | some raw => sha256Hex raw
  | none => pure ""

def writeCurlRc (tmpDir : System.FilePath) (auth? : Option String) : IO Unit := do
  let auth := auth?.map (fun key => s!"aws-sigv4 = \"aws:amz:auto:s3\"\nuser = \"{key}\"\n") |>.getD ""
  IO.FS.writeFile (tmpDir / ".curlrc") (auth ++
    "connect-timeout = 15\nmax-time = 120\nspeed-time = 20\nspeed-limit = 1024\nretry = 2\nretry-delay = 1\n")

def manifestHasEntries (path : System.FilePath) : IO Bool := do
  let contents ← IO.FS.readFile path
  let nonEmpty := contents.splitOn "\n" |>.filter fun line => !line.trimAscii.isEmpty
  return nonEmpty.length >= 2

def runLakeManifestGet (pkg repoSlug : String)
    (cfgPath manifest : System.FilePath) (auth? : Option String) (lazyFetch : Bool) : IO UInt32 := do
  let args := if lazyFetch then
      #["cache", "add", manifest.toString, s!"--package={pkg}", s!"--repo={repoSlug}", "--service=qatlib-r2"]
    else #["cache", "get", manifest.toString, s!"--package={pkg}", s!"--repo={repoSlug}"]
  IO.FS.withTempDir fun tmpDir => do
    writeCurlRc tmpDir auth?
    runCmd "lake" args #[ ("LAKE_CONFIG", some cfgPath.toString), ("CURL_HOME", some tmpDir.toString) ]

def fetchRepoCache (pkg repoSlug tcDir : String) (repo cfgPath : System.FilePath)
    (inputPaths : Array String) (keyEnv : String := "LAKE_CACHE_KEY")
    (lazyFetch := false) : IO UInt32 := do
  unless ← cfgPath.pathExists do
    IO.println s!"Note: {pkg} cache configuration unavailable; compile locally."
    return 1
  let cfg ← IO.FS.readFile cfgPath
  let auth? := (← IO.getEnv keyEnv).filter (!·.trimAscii.isEmpty) <|> configValue cfg "s3Auth"
  let endpoint := (configValue cfg "revisionEndpoint").getD "https://lake-cache.quantum-atlas.ai/revisions"
  let rev ← gitOutput repo #["rev-parse", "HEAD"]
  let ancestors ← if lazyFetch then pure "" else gitOutput repo #["rev-list", "--max-count=25", "HEAD~1"]
  let keys ← do
    let mut out := if rev.isEmpty then #[] else #[rev]
    let tree ← inputTree repo inputPaths
    unless tree.isEmpty do out := out.push s!"inputs/{tree}"
    for anc in ancestors.splitOn "\n" do
      let a := anc.trimAscii.toString
      unless a.isEmpty do out := out.push a
    pure out
  IO.FS.withTempDir fun tmpDir => do
    writeCurlRc tmpDir auth?
    let env := #[ ("LAKE_CONFIG", some cfgPath.toString), ("CURL_HOME", some tmpDir.toString) ]
    let manifest := tmpDir / "outputs.jsonl"
    let canonicalBase := s!"{endpoint}/{repoSlug}/tc/{tcDir}"
    let tryBase (base : String) : IO Bool := do
      for key in keys do
        -- A failed curl may leave an existing output file untouched. Remove it
        -- first so a previous key cannot be mistaken for this response.
        if ← manifest.pathExists then
          try IO.FS.removeFile manifest catch _ => pure ()
        let result ← output { cmd := "curl", args := #["--fail", "--silent", "--location", "--output", manifest.toString,
          s!"{base}/{key}.jsonl"], env := env }
        if result.exitCode == 0 then
          try
            let metadata ← manifest.metadata
            if metadata.byteSize > 0 && (← manifestHasEntries manifest) then
              if (← runLakeManifestGet pkg repoSlug cfgPath manifest auth? lazyFetch) == 0 then return true
          catch _ => pure ()
      return false
    if ← tryBase canonicalBase then return 0
    if lazyFetch then
      IO.eprintln "No cache mapping for this revision or source tree. Use --source to compile explicitly."
      return 1
    IO.println s!"Note: No usable {pkg} cache found; lake build will compile locally."
    return 1

def runLakeScopeGet (pkg scope : String) (cfgPath : System.FilePath) : IO UInt32 :=
  IO.FS.withTempDir fun tmpDir => do
    writeCurlRc tmpDir none
    runCmd "lake" #["cache", "get", s!"--package={pkg}", s!"--scope={scope}"]
      #[ ("LAKE_CONFIG", some cfgPath.toString), ("CURL_HOME", some tmpDir.toString) ]

private def archiveModule := "Archive.Sensitivity"

-- Mathlib's cache only relocates modules rooted at Mathlib. Extract Archive
-- from its owning package, with the outer workspace and its locked dependencies.
private def fetchArchive : IO UInt32 := do
  let root ← IO.currentDir
  let pkg := root / ".lake" / "packages" / "mathlib"
  let mut env : Array (String × Option String) := #[]
  if let some dir ← IO.getEnv "MATHLIB_CACHE_DIR" then
    if !dir.isEmpty && !(System.FilePath.mk dir).isAbsolute then
      env := env.push ("MATHLIB_CACHE_DIR", some (root / dir).toString)
  let binary := if System.Platform.isWindows then "cache.exe" else "cache"
  let client := pkg / ".lake" / "build" / "bin" / binary
  -- The preceding qualified invocation built this client. Retain the outer
  -- Lake environment and avoid loading a second workspace in the dependency.
  runCmd client.toString #["get", archiveModule] env (some pkg)

private structure Closure where
  seen : Std.HashSet String := {}
  math : Std.HashSet String := {}
  phys : Std.HashSet String := {}
  count : Nat := 0

private def validTarget (name : String) : Bool :=
  name.startsWith "Qatlib." && (name.splitOn ".").all fun part =>
    !part.isEmpty && part.toList.all fun c => c.isAlphanum || c == '_' || c == '\''

private def closureOf (root : System.FilePath) (targets : Array String) : IO Closure := do
  let mut work := targets
  let mut closure : Closure := {}
  while !work.isEmpty do
    let name := work.back!
    work := work.pop
    if closure.seen.contains name then continue
    closure := { closure with seen := closure.seen.insert name }
    let lib := (name.splitOn ".").headD ""
    if #["Init", "Lean", "Std", "Lake"].contains lib then continue
    let base ← if lib == "Qatlib" then do
        closure := { closure with count := closure.count + 1 }
        pure root
      else if #["Physlib", "PhyslibAlpha", "QuantumInfo"].contains lib then do
        closure := { closure with phys := closure.phys.insert name }
        pure ((← IO.currentDir) / ".lake" / "packages" / "Physlib")
      else if name == archiveModule then do
        -- Restore its imports from the outer workspace first. In particular,
        -- transitive packages such as Batteries belong to the outer project.
        closure := { closure with math := closure.math.insert name }
        pure ((← IO.currentDir) / ".lake" / "packages" / "mathlib")
      else do
        closure := { closure with math := closure.math.insert name }
        continue
    if name.contains '/' || name.contains '\\' then
      throw <| IO.userError s!"Invalid module path: {name}"
    let file := base / ((name.replace "." "/") ++ ".lean")
    let header ← Lean.parseImports' (← IO.FS.readFile file) file.toString
    for imp in header.imports do
      work := work.push imp.module.toString
  return closure

private def focused (mode : String) (names : List String) : IO UInt32 := do
  let whole := names == ["Qatlib"]
  if names.isEmpty || (!whole && !names.all validTarget) || (whole && mode == "--only") then
    IO.eprintln "Expected one or more exact Qatlib.Module names. Use --source Qatlib for the entire library."
    return 2
  let cwd ← IO.currentDir
  let root := if ← (cwd / "Qatlib.lean").pathExists then cwd else cwd / ".lake" / "packages" / "Qatlib"
  let targets := names.toArray
  let imports ← closureOf root targets
  IO.println s!"Qatlib modules: {imports.count}, Physlib modules: {imports.phys.size}, Mathlib cache roots: {imports.math.size}"
  if mode == "--plan" then return 0
  let tcRaw := (← IO.FS.readFile "lean-toolchain").trimAscii.toString
  let math := imports.math.toArray.qsort (· < ·)
  -- The upstream cache client computes hashes for the entire Mathlib tree.
  -- Reuse an already prepared checkout after Lake checks the exact roots.
  let ready ← if math.isEmpty then pure true else do
    let lib := cwd / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean"
    if ← lib.pathExists then
      pure ((← checkRoots math #[]) == 0)
    else
      pure false
  unless ready do
    -- Avoid command-line size limits for broad selections.
    let regular := math.filter (· != archiveModule)
    let args := if whole || (String.intercalate " " regular.toList).utf8ByteSize > 24000 then
        #["Mathlib"]
      else regular
    if (← runCmd "lake" (#["exe", "mathlib/cache", "get"] ++ args)) != 0 then
      IO.eprintln "Mathlib cache fetch failed. Stopping before building the target."
      return 1
    if math.contains archiveModule then
      if (← fetchArchive) != 0 then
        IO.eprintln "Archive dependency unavailable. Stopping before building Qatlib."
        return 1
  unless imports.phys.isEmpty do
    let cfg := cwd / ".lake" / "packages" / "Physlib" / "lake-cache.toml"
    let tc := (tcRaw.replace "/" "-").replace ":" "-"
    let args := #["cache", "get", "--package=Physlib", s!"--scope=physlib-master/{tc}/physlib", "--mappings-only"]
    let env := #[("LAKE_CONFIG", some cfg.toString)]
    if (← runCmd "lake" args env) != 0 then return 1
    if (← checkRoots imports.phys.toArray env) != 0 then
      IO.eprintln "Physlib dependency missing. Stopping before building the target."
      return 1
  let buildTargets := if whole then targets else targets.map ("+" ++ ·)
  if mode == "--source" then
    unless ready do
      if (← checkRoots math #[]) != 0 then
        IO.eprintln "Mathlib dependency missing. Stopping before compiling Qatlib."
        return 1
    -- Keep Lake's incremental traces but ignore Qatlib artifact mappings, even on a warm host.
    return ← runCmd "lake" (#["--no-cache", "build"] ++ buildTargets) #[("LAKE_ARTIFACT_CACHE", some "false")]
  let cfg := root / "lake-cache.toml"
  let tc := (tcRaw.replace "/" "--").replace ":" "---"
  let rc ← fetchRepoCache "Qatlib" "quantum-atlas-ai/qatlib" tc root cfg
    #["Qatlib", "Qatlib.lean", "lakefile.toml", "lean-toolchain", "lake-manifest.json"] (lazyFetch := true)
  if rc != 0 then return rc
  let result ← runCmd "lake" (#["--no-build", "build"] ++ buildTargets) #[("LAKE_CONFIG", some cfg.toString)]
  if result != 0 then
    IO.eprintln "Requested artifacts unavailable. Retry or explicitly use --source with the same targets."
  return result
where
  checkRoots (roots : Array String) (env : Array (String × Option String)) : IO UInt32 := do
    let size := if System.Platform.isWindows then 100 else max 1 roots.size
    for index in [:(roots.size + size - 1) / size] do
      let i := index * size
      let batch := (roots.extract i (i + size)).map ("+" ++ ·)
      let rc ← runCmd "lake" (#["--no-build", "build"] ++ batch) env
      if rc != 0 then return rc
    return 0

def main (args : List String) : IO UInt32 := do
  if let mode :: names := args then
    if ["--plan", "--only", "--source"].contains mode then return ← focused mode names
  let afterMathlib := args == ["--after-mathlib"]
  if !afterMathlib && (args.any fun arg => !["--no-mathlib", "--no-physlib", "--no-qatlib"].contains arg) then
    IO.eprintln "Usage: lake exe get_cache [--plan|--only|--source Qatlib.Module ...] or [--no-mathlib] [--no-physlib] [--no-qatlib]"
    return 2
  let skipMathlib := args.contains "--no-mathlib"
  let skipPhyslib := args.contains "--no-physlib"
  let skipQatlib := args.contains "--no-qatlib"
  unless skipMathlib do
    println! "=== [1/3] Fetching upstream Mathlib cache ==="
    let rc ← if afterMathlib then pure 0 else runCmd "lake" #["exe", "mathlib/cache", "get", "Mathlib"]
    if rc != 0 then
      IO.eprintln "Warning: Mathlib cache unavailable; compile locally."
    else if (← fetchArchive) != 0 then
      if afterMathlib then return 1
      IO.eprintln "Warning: Archive cache unavailable; compile locally."
  let tcRaw ← IO.FS.readFile "lean-toolchain"
  let tcRaw := tcRaw.trimAscii.toString
  let tcDir := (tcRaw.replace "/" "--").replace ":" "---"
  let tcLegacy := (tcRaw.replace "/" "-").replace ":" "-"
  let cwd ← IO.currentDir
  unless skipPhyslib do
    println! "=== [2/3] Fetching upstream Physlib build cache ==="
    let cfg := cwd / ".lake" / "packages" / "Physlib" / "lake-cache.toml"
    if ← cfg.pathExists then
      let rc ← runLakeScopeGet "Physlib" (s!"physlib-master/{tcLegacy}/physlib") cfg
      if rc != 0 then IO.eprintln "Warning: Physlib cache unavailable; compile locally."
  unless skipQatlib do
    println! "=== [3/3] Fetching Qatlib build cache ==="
    let dir ← if (← (cwd / "Qatlib.lean").pathExists) then pure cwd else pure (cwd / ".lake" / "packages" / "Qatlib")
    let cfg := dir / "lake-cache.toml"
    if ← cfg.pathExists then
      let rc ← fetchRepoCache "Qatlib" "quantum-atlas-ai/qatlib" tcDir dir cfg
        #["Qatlib", "Qatlib.lean", "lakefile.toml", "lean-toolchain", "lake-manifest.json"]
      if rc != 0 then IO.println "Note: No prebuilt Qatlib cache found; lake build will compile locally."
  return 0
