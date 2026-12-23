import Malgo.Driver
import Malgo.Debug.PrettyIR

/-! Drive a single `.mlg` file through the compilation pipeline from Parse
through Join IR, capturing each stage's rendered text
(`Malgo.Debug.PrettyIR`). Used by the debug trace tool and its golden tests.

The pass sequence matches the production query engine without discarding
intermediate values. Only the target module's own definitions are traced (no
Builtin/Prelude linking), since dependencies would bury the interesting diff
in Prelude noise. -/

namespace Malgo.Debug.Pipeline

open Malgo

/-- One pipeline stage: its label and its Malgo-ish rendered text. -/
structure Stage where
  name : String
  rendered : String

/-- Prebuilt interfaces for the trace tool, memoized process-wide. `runTrace`
needs the traced module's unique identifiers to start at 0, so Builtin and
Prelude interfaces are pre-built once, each in its own `MalgoM.run` (so their
internal uniqs never touch the traced module's counter) and shared via the
interface cache. -/
initialize prebuiltRef : IO.Ref (Option (Std.TreeMap ModuleName Malgo.Rename.Interface)) ←
  IO.mkRef none

private def tracePrebuildFlag : Flag :=
  { target := .eval, evalMode := .smallStep, useInfer := false, programArgs := [] }

private def getPrebuiltInterfaces : IO (Std.TreeMap ModuleName Malgo.Rename.Interface) := do
  match ← prebuiltRef.get with
  | some c => return c
  | none =>
    let ws ← Workspace.setup
    let cache ← IO.mkRef ({} : Std.TreeMap ModuleName Malgo.Rename.Interface)
    MalgoM.run tracePrebuildFlag {} (Malgo.Driver.prebuildInterface ws cache "runtime/malgo/Builtin.mlg")
    MalgoM.run tracePrebuildFlag {} (Malgo.Driver.prebuildInterface ws cache "runtime/malgo/Prelude.mlg")
    let c ← cache.get
    prebuiltRef.set (some c)
    return c

/-- Run `srcPath` through the pipeline, rendering every stage. `useInfer`/
`malgo2025` mirror the `malgo eval` flags and drive the branch decisions
directly; the ambient `FeatureFlags` is set to match for any pass that
consults it. -/
def runTrace (srcPath : System.FilePath) (useInfer : Bool) (malgo2025 : Bool) :
    IO (List Stage) := do
  let ws ← Workspace.setup
  let flag : Flag :=
    { target := .eval, evalMode := .smallStep, useInfer, programArgs := [] }
  let features : FeatureFlags := if malgo2025 then FeatureFlags.ofList [.malgo2025] else {}
  MalgoM.run flag features do
    let text ← IO.FS.readFile srcPath
    let srcModulePath ← ws.parseArtifactPathFromPwd srcPath
    Resource.save srcModulePath ".mlg" (← IO.FS.readBinFile srcPath)
    match ← Malgo.Parser.pass ws srcPath text with
    | (.error e, _) => throw ({ passName := "Parser", message := e.render, range? := none } : CompileError)
    | (.ok parsed, _) => do
      let cache : Malgo.Driver.InterfaceCache ← IO.mkRef (← MalgoM.io getPrebuiltInterfaces)
      let (renamedModule, _) ←
        Malgo.Rename.pass (Malgo.Driver.loadInterface ws cache) (parsed, Malgo.Rename.genBuiltinRnEnv)
      let mn := renamedModule.moduleName
      let renamedBindGroup := renamedModule.moduleDefinition
      let elaborated ← if malgo2025 then Elaborate.pass mn renamedBindGroup else pure renamedBindGroup
      let bindGroup ← if useInfer then
          let (bg, _) ← Infer.pass mn ({} : Infer.TyEnv) elaborated
          pure bg
        else pure elaborated
      let fun_ ← Malgo.Sequent.ToFun.pass mn bindGroup
      let core ← Malgo.Sequent.ToCore.toCore mn fun_
      let flat ← Malgo.Sequent.Core.Flat.flatProgram mn core
      let joined ← Malgo.Sequent.Core.Join.joinProgram mn flat
      pure <|
        [ { name := "Parse", rendered := PrettyIR.renderParsedModule parsed },
          { name := "Rename", rendered := PrettyIR.renderBindGroup renamedBindGroup } ] ++
        (if malgo2025 then [{ name := "Elaborate", rendered := PrettyIR.renderBindGroup elaborated }] else []) ++
        [ { name := "ToFun", rendered := PrettyIR.renderFun fun_ },
          { name := "ToCore", rendered := PrettyIR.renderCoreFull core },
          { name := "Flat", rendered := PrettyIR.renderFlat flat },
          { name := "Join", rendered := PrettyIR.renderJoin joined } ]

end Malgo.Debug.Pipeline
