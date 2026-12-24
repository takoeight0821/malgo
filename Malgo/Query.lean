import Std.Data.TreeMap
import Malgo.Core.Prelude
import Malgo.Core.Module
import Malgo.Core.Interface
import Malgo.Syntax.Ast
import Malgo.Rename.RnState
import Malgo.Sequent.Core.Join
import Malgo.Infer.Pass

/-! The query database: a `QueryDB` of `IO.Ref` caches (one per query
kind) and the in-memory source registry. The query handlers live in
`Malgo/Query/Engine.lean`.

`cacheInferredModule` is populated only when `Flag.useInfer` is set; see
`fetchInferredModule`/`buildDepsEnv` in `Malgo/Query/Engine.lean`.
`buildInterface` lives here because it projects `RnState`, while
`Interface.lean` stays free of the rename layer. -/

namespace Malgo.Query

open Malgo Malgo.Syntax Malgo.Rename

/-- Per-query-kind `IO.Ref` caches plus the in-memory source registry.
`cacheLinkedProgram` holds the linked program (dependencies concatenated);
the single-module program is the `.sqt` artifact on disk. -/
structure QueryDB where
  cacheParsedModule : IO.Ref (Std.TreeMap ModuleName (Module .parse))
  cacheRenamedModule : IO.Ref (Std.TreeMap ModuleName (Module .rename × RnState))
  cacheModuleInterface : IO.Ref (Std.TreeMap ModuleName Interface)
  cacheLinkedProgram : IO.Ref (Std.TreeMap ModuleName Sequent.Core.Join.Program)
  /-- Each module uses `TyEnv` (inference results). -/
  cacheInferredModule : IO.Ref (Std.TreeMap ModuleName Malgo.Infer.TyEnv)
  /-- In-memory source registry; populated by `updateSource` (e.g. from LSP). -/
  sourceMap : IO.Ref (Std.TreeMap ModuleName (System.FilePath × String))

/-- Create a fresh empty `QueryDB`. -/
def newQueryDB : IO QueryDB := do
  return {
    cacheParsedModule := ← IO.mkRef {},
    cacheRenamedModule := ← IO.mkRef {},
    cacheModuleInterface := ← IO.mkRef {},
    cacheLinkedProgram := ← IO.mkRef {},
    cacheInferredModule := ← IO.mkRef {},
    sourceMap := ← IO.mkRef {} }

/-- A `QueryDB` sharing an existing interface cache, so prebuilt interfaces
are preserved. -/
def QueryDB.ofInterfaceCache (cache : IO.Ref (Std.TreeMap ModuleName Interface)) : IO QueryDB := do
  return {
    cacheParsedModule := ← IO.mkRef {},
    cacheRenamedModule := ← IO.mkRef {},
    cacheModuleInterface := cache,
    cacheLinkedProgram := ← IO.mkRef {},
    cacheInferredModule := ← IO.mkRef {},
    sourceMap := ← IO.mkRef {} }

/-- Project the renamer's final `RnState` into the `Interface` importers
consume. `infixInfo` is re-keyed from resolved `Id` to raw name. -/
def buildInterface (moduleName : ModuleName) (rnState : RnState)
    (sourceDigest : String := "") : Interface :=
  { moduleName,
    infixInfo := rnState.infixInfo.foldl (fun acc id v => acc.insert id.name v) {},
    dependencies := rnState.dependencies,
    exportedIdentList := rnState.exportedIdentifiers,
    exportedTypeIdentList := rnState.exportedTypeIdentifiers,
    sourceDigest }

end Malgo.Query
