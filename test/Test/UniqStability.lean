import Malgo.Core.Prelude
import Malgo.Core.SExpr
import Malgo.Core.Module
import Malgo.Core.Features
import Malgo.Core.Monad
import Malgo.Core.Interface
import Malgo.Parser.Pass
import Malgo.Query
import Malgo.Query.Engine
import Malgo.Sequent.Core.Join

/-! Regression gate for deterministic `Uniq` assignment and `.mlgi` reuse
(malgo#508).

The synthetic modules live under a scratch directory inside the workspace
mirror and are removed before/after every scenario. `.mlgi` artifacts are
gitignored, so the with/without-artifact scenario materializes and cleans
them itself.

Scenarios:
1. Swapping the order of two imports yields the same linked-program dump.
2. Running with `.mlgi` artifacts present yields the same dump as running
   without them; a fresh `.mlgi` is actually read back, while a stale one
   (wrong closure digest) is ignored, including an unchanged importer whose
   dependency source changed.
3. Adding an unrelated definition does not change the dump of existing
   definitions.
4. A base `CompileError` escaping a scoped action still restores the
   previous uniq scope and counter. -/

namespace Malgo.Test.UniqStability

open Malgo

private def flag : Flag :=
  { target := .eval, evalMode := .smallStep, useInfer := false, programArgs := [] }

private def features : FeatureFlags := FeatureFlags.ofList [.malgo2025]

private def sourceDir : System.FilePath := System.FilePath.mk ".malgo-work/uniq-stability-tmp"

private def baseSource : String :=
  "def base = { x -> x }\n"

private def otherSource : String :=
  "def other = { y -> y }\n"

private def mainSourceBaseOther : String :=
  "module {..} = import \"./Base.mlg\"\n" ++
  "module {..} = import \"./Other.mlg\"\n" ++
  "def helper = { h -> base(h) }\n" ++
  "def main = { z -> helper(other(z)) }\n"

private def mainSourceOtherBase : String :=
  "module {..} = import \"./Other.mlg\"\n" ++
  "module {..} = import \"./Base.mlg\"\n" ++
  "def helper = { h -> base(h) }\n" ++
  "def main = { z -> helper(other(z)) }\n"

private def mainSourceWithUnrelated : String :=
  "module {..} = import \"./Base.mlg\"\n" ++
  "module {..} = import \"./Other.mlg\"\n" ++
  "def unrelated = { q -> base(q) }\n" ++
  "def helper = { h -> base(h) }\n" ++
  "def main = { z -> helper(other(z)) }\n"

private def baseSources (mainText : String) : List (String × String) :=
  [ ("Base.mlg", baseSource),
    ("Other.mlg", otherSource),
    ("Main.mlg", mainText) ]

private def writeSources (sources : List (String × String)) : IO Unit := do
  IO.FS.createDirAll sourceDir
  for (name, text) in sources do
    IO.FS.writeFile (sourceDir / name) text

private def removeDirBestEffort (p : System.FilePath) : IO Unit := do
  try IO.FS.removeDirAll p catch _ => pure ()

private def cleanArtifacts (ws : Workspace) : IO Unit :=
  removeDirBestEffort (ws.dir.toFilePath / sourceDir)

private def cleanAll (ws : Workspace) : IO Unit := do
  removeDirBestEffort sourceDir
  cleanArtifacts ws

private def parseModuleName (ws : Workspace) (path : System.FilePath) : IO ModuleName := do
  let text ← IO.FS.readFile path
  let (result, _) ← Malgo.Parser.pass ws path text
  match result with
  | .error e => throw (IO.userError s!"parse failed for {path}: {e.render}")
  | .ok parsed => return parsed.moduleName

private def linkedProgram (ws : Workspace) (entry : System.FilePath) :
    IO Sequent.Core.Join.Program := do
  let entryName ← parseModuleName ws entry
  let db ← Malgo.Query.newQueryDB
  MalgoM.run flag features (Malgo.Query.Engine.fetchLinkedProgram ws db entryName)

private def existingDefinitionsDump (program : Sequent.Core.Join.Program)
    (names : List String) : String :=
  Malgo.sShow { program with
    definitions := program.definitions.filter fun d => names.contains d.name.name }

private def artifactFile (ws : Workspace) (sourcePath : System.FilePath) (ext : String) :
    IO System.FilePath := do
  let mn ← parseModuleName ws sourcePath
  let ap ← ws.getModulePath mn
  pure ((ap.targetPath.replaceExtension ext).toFilePath)

/-- Run a gate check, printing `ok`/`FAIL` and returning 1 on failure. -/
private def check (label : String) (cond : Bool) : IO Nat := do
  if cond then
    IO.println s!"ok Malgo.UniqStability/{label}"
    return 0
  else
    IO.println s!"FAIL Malgo.UniqStability/{label}"
    return 1

def run : IO Nat := do
  let ws ← Workspace.setup
  let mainPath := sourceDir / "Main.mlg"
  let mut failed := 0
  let mut total := 0

  -- 1. Import order must not affect any deterministic uniq.
  cleanAll ws
  writeSources (baseSources mainSourceBaseOther)
  let pBaseOther ← linkedProgram ws mainPath
  let dumpBaseOther := Malgo.sShow pBaseOther
  cleanAll ws
  writeSources (baseSources mainSourceOtherBase)
  let pOtherBase ← linkedProgram ws mainPath
  let dumpOtherBase := Malgo.sShow pOtherBase
  total := total + 1
  failed := failed + (← check "import-order" (dumpBaseOther == dumpOtherBase))

  -- 2a. A fresh .mlgi artifact is read back without renaming the module.
  cleanAll ws
  writeSources (baseSources mainSourceBaseOther)
  let basePath := sourceDir / "Base.mlg"
  let baseName ← parseModuleName ws basePath
  let baseArtifact ← ws.getModulePath baseName
  let sentinel : Interface :=
    { moduleName := baseName,
      exportedIdentList := ["sentinel"],
      sourceDigest := interfaceDigest baseSource [] }
  Resource.save baseArtifact ".mlgi" sentinel
  let dbFresh ← Malgo.Query.newQueryDB
  let gotFresh ← MalgoM.run flag {} (Malgo.Query.Engine.fetchInterface ws dbFresh baseName)
  total := total + 1
  failed := failed + (← check "mlgi-readback"
    (gotFresh.exportedIdentList.contains "sentinel" &&
      !gotFresh.exportedIdentList.contains "base"))

  -- 2b. An outdated .mlgi (wrong sourceDigest) is ignored and re-renamed.
  let stale : Interface := { sentinel with sourceDigest := "stale" }
  Resource.save baseArtifact ".mlgi" stale
  let dbStale ← Malgo.Query.newQueryDB
  let gotStale ← MalgoM.run flag {} (Malgo.Query.Engine.fetchInterface ws dbStale baseName)
  total := total + 1
  failed := failed + (← check "mlgi-stale-ignored"
    (gotStale.exportedIdentList.contains "base" &&
      !gotStale.exportedIdentList.contains "sentinel"))

  -- 2c. Results match with and without .mlgi present, and the artifacts are
  -- actually written on the first run.
  cleanAll ws
  writeSources (baseSources mainSourceBaseOther)
  let pWithout ← linkedProgram ws mainPath
  let dumpWithout := Malgo.sShow pWithout
  let baseMlgi ← artifactFile ws basePath ".mlgi"
  let otherMlgi ← artifactFile ws (sourceDir / "Other.mlg") ".mlgi"
  let mainMlgi ← artifactFile ws mainPath ".mlgi"
  let artifactsWritten ← do
    let a ← baseMlgi.pathExists
    let b ← otherMlgi.pathExists
    let c ← mainMlgi.pathExists
    pure (a && b && c)
  total := total + 1
  failed := failed + (← check "mlgi-written" artifactsWritten)
  let pWith ← linkedProgram ws mainPath
  let dumpWith := Malgo.sShow pWith
  total := total + 1
  failed := failed + (← check "mlgi-without-vs-with" (dumpWithout == dumpWith))

  -- 2d. An unchanged module's .mlgi is invalidated when a dependency's
  -- source changes (dependency digests are part of the freshness digest).
  cleanAll ws
  writeSources (baseSources mainSourceBaseOther)
  let _ ← linkedProgram ws mainPath
  let mainName ← parseModuleName ws mainPath
  let mainArtifact ← ws.getModulePath mainName
  let oldMainInf : Interface ← Resource.load mainArtifact ".mlgi"
  let mainSentinel : Interface := { oldMainInf with exportedIdentList := ["sentinel"] }
  Resource.save mainArtifact ".mlgi" mainSentinel
  writeSources [("Base.mlg", baseSource ++ "def extra = { e -> e }\n")]
  let dbDepChange ← Malgo.Query.newQueryDB
  let gotDepChange ← MalgoM.run flag {}
    (Malgo.Query.Engine.fetchInterface ws dbDepChange mainName)
  total := total + 1
  failed := failed + (← check "mlgi-dep-stale-ignored"
    (!gotDepChange.exportedIdentList.contains "sentinel" &&
      gotDepChange.sourceDigest != mainSentinel.sourceDigest))

  -- 2e. A base CompileError escaping a scoped outer-transformer action
  -- must still restore the previous scope and counter.
  let restored ← MalgoM.run flag {} do
    let before ← freshUniq "before"
    let inner : ExceptT String MalgoM Unit := withUniqScope "inner" do
      let _ ← freshUniq "inner"
      liftM (throw { passName := "test", message := "boom" } : MalgoM Unit)
    let _ ← try
        (inner.run : MalgoM (Except String Unit))
      catch _ =>
        pure (Except.ok ())
    let after ← freshUniq "after"
    pure (before, after)
  total := total + 1
  failed := failed + (← check "scope-restored-on-base-error"
    (restored.1.defn == "" && restored.1.origin == "before_0" &&
      restored.2.defn == "" && restored.2.origin == "after_1"))

  -- 3. Adding an unrelated definition must not disturb existing definitions.
  cleanAll ws
  writeSources (baseSources mainSourceBaseOther)
  let pBefore ← linkedProgram ws mainPath
  let existingBefore := existingDefinitionsDump pBefore ["helper", "main"]
  cleanAll ws
  writeSources (baseSources mainSourceWithUnrelated)
  let pAfter ← linkedProgram ws mainPath
  let existingAfter := existingDefinitionsDump pAfter ["helper", "main"]
  total := total + 1
  failed := failed + (← check "unrelated-definition" (existingBefore == existingAfter))

  cleanAll ws
  IO.println s!"=== uniq-stability {total - failed}/{total} passed ==="
  return failed

end Malgo.Test.UniqStability
