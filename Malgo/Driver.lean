import Malgo.Core.Monad
import Malgo.Core.Module
import Malgo.Parser.Pass
import Malgo.Parser.Prim
import Malgo.Rename.Pass
import Malgo.Sequent.Fun
import Malgo.Sequent.ToFun
import Malgo.Sequent.ToCore
import Malgo.Sequent.Core.Full
import Malgo.Sequent.Core.Flat
import Malgo.Sequent.Core.Join
import Malgo.Sequent.Eval
import Malgo.Sequent.BigStepEval
import Malgo.Query
import Malgo.Query.Engine
import Malgo.Backend.Go
import Malgo.Backend.Go.Toolchain

/-! A direct, in-memory compile pipeline up to Rename.

It implements the two queries the renamer needs — `RenamedModule` and
`ModuleInterface` — as a memoized recursive `loadInterface` callback, plus a
`buildInterface`.

Uniq isolation: pre-built `Builtin`/`Prelude` interfaces are built in
separate `MalgoM` runs and shared through the interface cache, so a
testcase's own `Id`s start at uniq 0; `loadInterface` returns a cached
interface without re-renaming. -/

namespace Malgo.Driver

open Malgo Malgo.Syntax Malgo.Rename Malgo.Parser

/-- Shared, memoized interface cache. Keyed by `ModuleName`; the same module
can be reached both by `.artifact` path (testcase imports) and by
`.moduleName` name (Prelude's `import Builtin`), so pre-built entries are
stored under both keys (see `prebuildInterface`). -/
abbrev InterfaceCache := IO.Ref (Std.TreeMap ModuleName Interface)

instance : Inhabited CompileError := ⟨{ passName := "", message := "" }⟩
/-- Lets the recursive `partial def loadInterface` synthesize its fixpoint;
the witness is a `throw`, never evaluated on the success path. -/
instance {α} : Inhabited (MalgoM α) := ⟨throw default⟩

/-- Project the renamer's final `RnState` into the `Interface` the renamer
consumes for imports. `infixInfo` is re-keyed from resolved `Id` to raw
name. -/
def buildInterface (moduleName : ModuleName) (rnState : RnState) : Interface :=
  { moduleName,
    infixInfo := rnState.infixInfo.foldl (fun acc id v => acc.insert id.name v) {},
    dependencies := rnState.dependencies,
    exportedIdentList := rnState.exportedIdentifiers,
    exportedTypeIdentList := rnState.exportedTypeIdentifiers }

private def parseError (e : PError) : CompileError :=
  { passName := "Parser", message := e.render, range? := none }

/-- Memoized `loadInterface` callback. On a cache miss it resolves the module
path, parses, recursively renames (which itself may call `loadInterface` for
nested imports), builds the interface, and caches it under the queried
name.

The recursive rename consumes uniqs from the current `MalgoM` run, matching
the on-demand `RenamedModule` path (used only when no pre-built
interface is cached). -/
partial def loadInterface (ws : Workspace) (cache : InterfaceCache) (modName : ModuleName) :
    MalgoM Interface := do
  match (← cache.get).get? modName with
  | some inf => return inf
  | none =>
    let apath ← ws.getModulePath modName
    let path := apath.originPath.toFilePath
    let text ← IO.FS.readFile path
    match ← Malgo.Parser.pass ws path text with
    | (.error e, _) => throw (parseError e)
    | (.ok parsed, _) =>
      let (_, rnState) ← Malgo.Rename.pass (loadInterface ws cache) (parsed, genBuiltinRnEnv)
      let inf := buildInterface parsed.moduleName rnState
      cache.modify (·.insert modName inf)
      return inf

/-- Parse + rename a source file directly: the top-level module is not
routed through the interface cache; only its imports are. -/
def compileToRenamed (ws : Workspace) (cache : InterfaceCache) (path : System.FilePath) :
    MalgoM (Module .rename × RnState) := do
  let text ← IO.FS.readFile path
  match ← Malgo.Parser.pass ws path text with
  | (.error e, _) => throw (parseError e)
  | (.ok parsed, _) => Malgo.Rename.pass (loadInterface ws cache) (parsed, genBuiltinRnEnv)

/-- Pre-build a module's interface and store it in the cache under both its
`.artifact` module name and its bare `.moduleName <digest>` alias, so later
`loadInterface` lookups hit regardless of how the importer names it. Run in
a uniq-isolated `MalgoM.run` so the pre-built module contributes no uniqs to
importers. -/
def prebuildInterface (ws : Workspace) (cache : InterfaceCache) (path : System.FilePath) :
    MalgoM Unit := do
  let text ← IO.FS.readFile path
  match ← Malgo.Parser.pass ws path text with
  | (.error e, _) => throw (parseError e)
  | (.ok parsed, _) =>
    let (_, rnState) ← Malgo.Rename.pass (loadInterface ws cache) (parsed, genBuiltinRnEnv)
    let inf := buildInterface parsed.moduleName rnState
    cache.modify (·.insert parsed.moduleName inf)
    cache.modify (·.insert (.moduleName parsed.moduleName.digest) inf)

/-! ## Lowering to the sequent IRs (single module, unlinked)

ToFun → ToCore → Flat → Join for one module, without cross-module
linking. -/

/-- Parse + rename + ToFun. -/
def compileToFun (ws : Workspace) (cache : InterfaceCache) (path : System.FilePath) :
    MalgoM Malgo.Sequent.Fun.Program := do
  let (renamed, _) ← compileToRenamed ws cache path
  Malgo.Sequent.ToFun.pass renamed.moduleName renamed.moduleDefinition

/-- All three Core-level IRs for one module, plus the module name and
dependency list needed for linking and eval. -/
structure AllIR where
  moduleName : ModuleName
  dependencies : List ModuleName
  core : Malgo.Sequent.Core.Full.Program
  flat : Malgo.Sequent.Core.Flat.Program
  join : Malgo.Sequent.Core.Join.Program

/-- Parse + rename + ToFun + ToCore + Flat + Join, keeping every stage. -/
def compileToJoin (ws : Workspace) (cache : InterfaceCache) (path : System.FilePath) :
    MalgoM AllIR := do
  let (renamed, rnState) ← compileToRenamed ws cache path
  let mn := renamed.moduleName
  let fn ← Malgo.Sequent.ToFun.pass mn renamed.moduleDefinition
  let core ← Malgo.Sequent.ToCore.toCore mn fn
  let flat ← Malgo.Sequent.Core.Flat.flatProgram mn core
  let join ← Malgo.Sequent.Core.Join.joinProgram mn flat
  pure { moduleName := mn, dependencies := rnState.dependencies.toList, core, flat, join }

/-! ## Linking (direct in-memory linking, no artifacts)

`linkPrograms` links a fixed `[builtin, prelude, program]` list for the
golden gates, with each precompiled once in a uniq-isolated run. The CLI's
`compileAndEval` instead resolves and links an arbitrary dependency closure
through `Malgo.Query.Engine.fetchLinkedProgram`. -/

/-- Concatenate Join programs, dependencies first. -/
def linkPrograms (progs : List Malgo.Sequent.Core.Join.Program) :
    Malgo.Sequent.Core.Join.Program :=
  { definitions := progs.flatMap (·.definitions), dependencies := [] }

/-- Deposit a module's source into the workspace mirror. Bare-name imports
(`import Builtin`) resolve by searching the mirror, so evaluating
`runtime/malgo/Builtin.mlg` once seeds it for later runs. Resolves `modName`
via the workspace (works for both `.artifact`- and `.moduleName`-keyed
modules). -/
private def seedMirrorFor (ws : Workspace) (modName : ModuleName) : IO Unit := do
  let ap ← ws.getModulePath modName
  let target := ap.targetPath.toFilePath
  IO.FS.createDirAll (target.parent.getD (System.FilePath.mk "."))
  -- Atomic tmp+rename via a uniquely-named temp file (same pattern as
  -- `Resource.save`): concurrent `malgo eval` runs must not observe a
  -- half-written mirror or race for the same temp filename.
  let bytes ← IO.FS.readBinFile ap.originPath.toFilePath
  let mut written := false
  for n in [0:1000] do
    let tmp := System.FilePath.mk s!"{target}.{n}.tmp"
    let handle? ← try
        some <$> IO.FS.Handle.mk tmp .writeNew
      catch _ => pure none
    if let some handle := handle? then
      try
        handle.write bytes
        handle.flush
        IO.FS.rename tmp target
      catch e =>
        try IO.FS.removeFile tmp catch _ => pure ()
        throw e
      written := true
      break
  unless written do
    throw (IO.userError s!"seedMirrorFor: could not create a temp file for {target}")

/-- CLI entry for `malgo eval --target eval`: compile through the query
engine (`Malgo.Query.Engine.fetchLinkedProgram` — each dependency is
parsed/renamed/lowered once and persisted as `.sqt`) and run the interpreter
on real handles.

The top-level file is parsed directly and its module seeded into the
engine's `cacheParsedModule` under its resolved name, so
`fetchLinkedProgram` starts from a cache hit.

`compileAndEval`/`compileGo`/`compileToNativeExecutable` share this
parse+link+seed sequence through `linkForCli`. -/
private def linkForCli (ws : Workspace) (path : System.FilePath) :
    MalgoM (ModuleName × Malgo.Sequent.Core.Join.Program) := do
  let db ← MalgoM.io Malgo.Query.newQueryDB
  let text ← MalgoM.io (IO.FS.readFile path)
  match ← Malgo.Parser.pass ws path text with
  | (.error e, _) => throw (parseError e)
  | (.ok parsed, flags) =>
    addFeatures flags
    MalgoM.io (db.cacheParsedModule.modify (·.insert parsed.moduleName parsed))
    let linked ← Malgo.Query.Engine.fetchLinkedProgram ws db parsed.moduleName
    -- Seed the `.mlg` mirror for every module the query touched (top module
    -- + transitive deps) so a later, separate `malgo eval` invocation's
    -- bare-name imports can find them — orthogonal to the `.sqt`/`.mlgi`
    -- artifacts the query engine persists.
    let touched := (← MalgoM.io db.cacheRenamedModule.get).keys
    for m in touched do
      MalgoM.io (seedMirrorFor ws m)
    pure (parsed.moduleName, linked)

def compileAndEval (flag : Flag) (path : System.FilePath) : IO UInt32 := do
  let ws ← Workspace.setup
  MalgoM.run flag {} do
    let (moduleName, linked) ← linkForCli ws path
    let handlers := Malgo.Sequent.Eval.Handlers.real flag.programArgs
    match flag.evalMode with
    | .smallStep => Malgo.Sequent.Eval.evalProgram moduleName handlers linked
    | .bigStep => Malgo.Sequent.BigStepEval.bigStepEvalProgram moduleName handlers linked

/-- CLI entry for `malgo eval --target go`: link exactly as
`compileAndEval` but, instead of interpreting, lower the linked Join program
straight to Go source text and print it. `Malgo.Backend.Go.compileToGo` is
the whole backend. -/
def compileGo (flag : Flag) (path : System.FilePath) : IO UInt32 := do
  let ws ← Workspace.setup
  MalgoM.run flag {} do
    let (moduleName, linked) ← linkForCli ws path
    let goText ← Malgo.Backend.Go.compileToGo moduleName linked
    MalgoM.io (IO.print goText)
  return 0

/-- CLI entry for `malgo compile SOURCE -o OUT [--target go]`: link, lower
to Go source text, and invoke the Go toolchain to produce a native executable
at `OUT`. The toolchain keeps its build cache under the workspace dir and
leaves the generated source next to `OUT` for inspection. -/
def compileToNativeExecutable (flag : Flag) (path : System.FilePath)
    (outPath : System.FilePath) (optMode : Malgo.Backend.OptMode) : IO UInt32 := do
  let ws ← Workspace.setup
  MalgoM.run flag {} do
    let (moduleName, linked) ← linkForCli ws path
    match flag.target with
    | .go =>
      let goText ← Malgo.Backend.Go.compileToGo moduleName linked
      MalgoM.io (Malgo.Backend.Go.Toolchain.buildExecutable
        (toString ws.dir) goText outPath.toString optMode)
    | .eval =>
      throw { passName := "Driver",
              message := "eval is not a native compilation target" }
  return 0

end Malgo.Driver
