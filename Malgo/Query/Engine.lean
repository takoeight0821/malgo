import Std.Data.TreeMap
import Std.Data.TreeSet
import Malgo.Core.Prelude
import Malgo.Core.Monad
import Malgo.Core.Module
import Malgo.Core.Interface
import Malgo.Query
import Malgo.Parser.Pass
import Malgo.Rename.RnEnv
import Malgo.Rename.Pass
import Malgo.Elaborate.Pass
import Malgo.Sequent.ToFun
import Malgo.Sequent.ToCore
import Malgo.Sequent.Core.Flat
import Malgo.Sequent.Core.Join
import Malgo.Sequent.Core.Json
import Malgo.Infer.Pass

/-! The memoized query handlers over a `QueryDB`, plus reverse-dependency
invalidation (`reverseDepClosure`, `invalidateModule`, `updateSource`).

- An interface miss first checks the on-disk `.mlgi`: it is reused when its
  `sourceDigest` matches the current source plus the current source digests
  of its dependency closure, and otherwise the module is renamed in-run and
  a fresh `.mlgi` is written. Because `Uniq` values are scoped
  deterministically, a reused interface cannot shift an importer's names
  across invocations.
- `.sqt` linking is self-contained: `fetchLinkedProgram` renders each
  transitive dependency once (memoized), saves its single-module `.sqt`
  before linking, then `linkDeps` loads those `.sqt` files back and
  concatenates them, exercising the Join codec end-to-end.
- Inference is gated behind `useInfer`: `fetchLinkedProgram` only calls
  `buildDepsEnv`/`Malgo.Infer.pass` when `(← getFlag).useInfer` is set;
  `fetchInferredModule` populates `cacheInferredModule` on that path. -/

namespace Malgo.Query.Engine

open Malgo Malgo.Query Malgo.Rename Malgo.Syntax
open Malgo.Sequent

instance {α} : Inhabited (MalgoM α) := ⟨throw { passName := "Query.Engine", message := "uninhabited" }⟩
instance : Inhabited (Std.TreeSet ModuleName) := ⟨{}⟩

private def parseError (e : Parser.PError) : CompileError :=
  { passName := "Parser", message := e.render, range? := none }

/-- Read source text for a module: in-memory registry first, then disk. -/
def fetchSource (ws : Workspace) (db : QueryDB) (modName : ModuleName) :
    MalgoM (System.FilePath × String) := do
  match (← db.sourceMap.get).get? modName with
  | some result => return result
  | none =>
    let modPath ← ws.getModulePath modName
    let path := modPath.originPath.toFilePath
    return (path, ← IO.FS.readFile path)

/-- Digest of the module's own source plus the current source digest of
its dependency closure, used to validate `.mlgi` freshness. A dependency
change can alter infix/export information carried by an unchanged module's
interface, so it must invalidate that module's artifact too. -/
private def fetchInterfaceDigest (ws : Workspace) (db : QueryDB) (modName : ModuleName)
    (deps : Std.TreeSet ModuleName) : MalgoM String := do
  let (_, text) ← fetchSource ws db modName
  let depDigests ← deps.toList.mapM fun dep => do
    let (_, depText) ← fetchSource ws db dep
    pure (dep.toStr, sourceDigest depText)
  pure (interfaceDigest text depDigests)

/-- Load a module's `.mlgi` only when it exists and matches the current
source text. Corrupt or outdated artifacts are ignored (and overwritten on
the next successful rename). -/
private def loadFreshInterface (ws : Workspace) (db : QueryDB) (modName : ModuleName) :
    MalgoM (Option Interface) := do
  let path? ← try
    pure (some (← ws.getModulePath modName))
  catch _ =>
    pure none
  match path? with
  | none => pure none
  | some path =>
    let target := (path.targetPath.replaceExtension ".mlgi").toFilePath
    if !(← target.pathExists) then return none
    let loaded? ← try
      let inf : Interface ← Resource.load path ".mlgi"
      pure (some inf)
    catch _ =>
      pure none
    match loaded? with
    | none => pure none
    | some inf =>
      let fresh? ← try
        let digest ← fetchInterfaceDigest ws db modName inf.dependencies
        pure (if inf.sourceDigest == digest then some inf else none)
      catch _ =>
        pure none
      pure fresh?

/-- Best-effort `.mlgi` write (see the module note). Only a
failure to resolve the module path is swallowed; a real `Resource.save`
failure (disk full, permission error, a codec bug) propagates. -/
private def saveInterfaceBestEffort (ws : Workspace) (modName : ModuleName) (inf : Interface) :
    MalgoM Unit := do
  let path? ← try
    pure (some (← ws.getModulePath modName))
  catch _ =>
    pure none
  match path? with
  | some path => Resource.save path ".mlgi" inf
  | none => pure ()

/-- Parsed AST for a module. -/
partial def fetchParsedModule (ws : Workspace) (db : QueryDB) (modName : ModuleName) :
    MalgoM (Module .parse) := do
  match (← db.cacheParsedModule.get).get? modName with
  | some m => return m
  | none =>
    let (path, text) ← fetchSource ws db modName
    match ← Malgo.Parser.pass ws path text with
    | (.error e, _) => throw (parseError e)
    | (.ok parsed, flags) =>
      addFeatures flags
      db.cacheParsedModule.modify (·.insert modName parsed)
      return parsed

mutual

/-- Renamed AST + `RnState`. Builds and caches the interface, then writes it
to `.mlgi` for future invocations (validated by `sourceDigest` on read). -/
partial def fetchRenamedModule (ws : Workspace) (db : QueryDB) (modName : ModuleName) :
    MalgoM (Module .rename × RnState) := do
  match (← db.cacheRenamedModule.get).get? modName with
  | some result => return result
  | none =>
    let parsed ← fetchParsedModule ws db modName
    let result ← Malgo.Rename.pass (fetchInterface ws db) (parsed, genBuiltinRnEnv)
    let digest ← fetchInterfaceDigest ws db modName result.2.dependencies
    db.cacheRenamedModule.modify (·.insert modName result)
    -- Use the parsed module's own name so External Ids match a direct
    -- compile regardless of the alias the query key used.
    let inf := buildInterface parsed.moduleName result.2 digest
    db.cacheModuleInterface.modify (·.insert modName inf)
    saveInterfaceBestEffort ws modName inf
    return result

/-- Interface for a module. A cache hit returns immediately; a miss renames
in-run (see the module note). The fallback keys the interface by the renamed
module's own name, like `fetchRenamedModule`, so an alias-keyed query never
produces an interface with the wrong exported name. -/
partial def fetchInterface (ws : Workspace) (db : QueryDB) (modName : ModuleName) :
    MalgoM Interface := do
  match (← db.cacheModuleInterface.get).get? modName with
  | some inf => return inf
  | none =>
    match ← loadFreshInterface ws db modName with
    | some inf =>
      db.cacheModuleInterface.modify (·.insert modName inf)
      return inf
    | none =>
      let (renamed, rnState) ← fetchRenamedModule ws db modName
      match (← db.cacheModuleInterface.get).get? modName with
      | some inf => return inf
      | none =>
        let digest ← fetchInterfaceDigest ws db modName rnState.dependencies
        return buildInterface renamed.moduleName rnState digest

end

/-- Load dependency programs from disk and merge into a single linked program.
Each dependency's single-module `.sqt` is loaded and its definitions
concatenated after the module's own definitions. `Toplevels` folds `insert`
over this list, so on a qualified-name collision the last occurrence wins;
own-first/deps-last means a dependency's definition would win. Dependencies
are deduped by `ArtifactPath` so a file reached through two `ModuleName`
aliases is loaded and linked once. -/
def linkDeps (ws : Workspace) (dependencies : Std.TreeSet ModuleName)
    (program : Sequent.Core.Join.Program) : MalgoM Sequent.Core.Join.Program := do
  let dedupedDeps ← ws.dedupeByArtifactPath dependencies
  let deps ← dedupedDeps.mapM fun dep => do
    let path ← ws.getModulePath dep
    (Resource.load path ".sqt" : IO Sequent.Core.Join.Program)
  pure {
    definitions := program.definitions ++ deps.flatMap (·.definitions),
    dependencies := [] }

mutual

/-- Union each dependency's exported `TyEnv`. Each result covers signatures,
foreigns, data constructors, and inferred bare definitions. Two dependencies
exporting the same `Id` throw, even if the values agree. Dependencies are
resolved to `ArtifactPath` and deduped first, so one file reached through a
`.moduleName` alias and an `.artifact` alias is folded once, while two
different files exporting the same `Id` still throw. Which alias remains as
the representative does not affect the environment, since interfaces are
keyed by the renamed module's own name. -/
partial def buildDepsEnv (ws : Workspace) (db : QueryDB) (deps : Std.TreeSet ModuleName) :
    MalgoM Malgo.Infer.TyEnv := do
  let dedupedDeps ← ws.dedupeByArtifactPath deps
  dedupedDeps.foldlM (init := ({} : Malgo.Infer.TyEnv)) fun acc dep => do
    let depEnv ← fetchInferredModule ws db dep
    let collisions := depEnv.foldl (fun ks k _ => if acc.contains k then k :: ks else ks) []
    unless collisions.isEmpty do
      let msg := s!"buildDepsEnv: dependency {dep.toStr} redefines names already exported by " ++
        s!"an earlier dep: {collisions.map Malgo.Id.toText}"
      throw { passName := "Query.Engine", message := msg }
    pure (depEnv.foldl (fun m k v => m.insert k v) acc)

/-- Inferred `TyEnv` for a module: rename → buildDepsEnv → elaborate
(malgo2025) → infer → export only the entries this module contributes
(`finalEnv \ depsEnv`). -/
partial def fetchInferredModule (ws : Workspace) (db : QueryDB) (modName : ModuleName) :
    MalgoM Malgo.Infer.TyEnv := do
  match (← db.cacheInferredModule.get).get? modName with
  | some result => return result
  | none =>
    let (renamed, rnState) ← fetchRenamedModule ws db modName
    let mn := renamed.moduleName
    let depsEnv ← buildDepsEnv ws db rnState.dependencies
    let bindGroup ← if (← Malgo.hasFeature .malgo2025)
      then Malgo.Elaborate.pass mn renamed.moduleDefinition
      else pure renamed.moduleDefinition
    let (_, finalEnv) ← Malgo.Infer.pass mn depsEnv bindGroup
    let exported := finalEnv.foldl (fun m k v => if depsEnv.contains k then m else m.insert k v) {}
    db.cacheInferredModule.modify (·.insert modName exported)
    return exported

end

/-- Linked Join program for a module: rename → elaborate (malgo2025) →
[infer if `useInfer`] → ToFun → ToCore → Flat → Join → save `.sqt` → link
the transitive dependency closure. -/
partial def fetchLinkedProgram (ws : Workspace) (db : QueryDB) (modName : ModuleName) :
    MalgoM Sequent.Core.Join.Program := do
  match (← db.cacheLinkedProgram.get).get? modName with
  | some p => return p
  | none =>
    let (renamed, rnState) ← fetchRenamedModule ws db modName
    let mn := renamed.moduleName
    -- Elaborate (codata desugaring), gated on the malgo2025 feature, then
    -- optionally infer, before lowering.
    let bindGroup ← if (← Malgo.hasFeature .malgo2025)
      then Malgo.Elaborate.pass mn renamed.moduleDefinition
      else pure renamed.moduleDefinition
    let bindGroup' ← if (← getFlag).useInfer then do
        let importedEnv ← buildDepsEnv ws db rnState.dependencies
        let (bg, _) ← Malgo.Infer.pass mn importedEnv bindGroup
        pure bg
      else pure bindGroup
    let fn ← Sequent.ToFun.pass mn bindGroup'
    let core ← Sequent.ToCore.toCore mn fn
    let flat ← Sequent.Core.Flat.flatProgram mn core
    let program ← Sequent.Core.Join.joinProgram mn flat
    -- Save the single-module program, then ensure every dependency's `.sqt`
    -- exists (each module rendered once) before linkDeps reads them back.
    let path ← ws.getModulePath modName
    Resource.save path ".sqt" program
    for dep in rnState.dependencies.toList do
      let _ ← fetchLinkedProgram ws db dep
    let linked ← linkDeps ws rnState.dependencies program
    db.cacheLinkedProgram.modify (·.insert modName linked)
    return linked

/-! ## Invalidation -/

/-- Register an in-memory source for a module. -/
def updateSource (db : QueryDB) (modName : ModuleName) (path : System.FilePath) (text : String) :
    IO Unit :=
  db.sourceMap.modify (·.insert modName (path, text))

/-- Every key `depsOf` maps. `reverseDepClosureGo`'s `acc`/`frontier`/`next`
sets are always drawn from this fixed universe, which is what makes
termination provable: `acc`'s complement within it can only shrink. -/
private def depsUniverse (depsOf : Std.TreeMap ModuleName (Std.TreeSet ModuleName)) :
    Std.TreeSet ModuleName :=
  depsOf.foldl (init := (∅ : Std.TreeSet ModuleName)) fun s m _ => s.insert m

/-- One step of the reverse-dependency BFS: every module (other than
`target`, not already in `acc`) whose own deps intersect `frontier`.
Factored out of `reverseDepClosureGo` so its termination proof can name
this computation directly instead of re-deriving it from an inline
`let`. -/
private def nextOf (depsOf : Std.TreeMap ModuleName (Std.TreeSet ModuleName))
    (target : ModuleName) (acc frontier : Std.TreeSet ModuleName) : Std.TreeSet ModuleName :=
  depsOf.foldl (init := (∅ : Std.TreeSet ModuleName)) fun s m ds =>
    if m != target && !acc.contains m && ds.toList.any frontier.contains
    then s.insert m else s

private theorem mem_nextOf_elim (depsOf : Std.TreeMap ModuleName (Std.TreeSet ModuleName))
    (target : ModuleName) (acc frontier : Std.TreeSet ModuleName) {x : ModuleName}
    (hx : x ∈ nextOf depsOf target acc frontier) :
    ∃ p ∈ depsOf.toList,
      (p.1 != target && !acc.contains p.1 && p.2.toList.any frontier.contains) = true ∧
        compare p.1 x = .eq := by
  unfold nextOf at hx
  rw [Std.TreeMap.foldl_eq_foldl_toList] at hx
  rcases mem_foldl_filter_insert _ x depsOf.toList (∅ : Std.TreeSet ModuleName) hx with h1 | h2
  · simp at h1
  · exact h2

/-- Every module `nextOf` adds is a key of `depsOf`, hence in
`depsUniverse`. -/
private theorem next_subset_universe (depsOf : Std.TreeMap ModuleName (Std.TreeSet ModuleName))
    (target : ModuleName) (acc frontier : Std.TreeSet ModuleName) {x : ModuleName}
    (hx : x ∈ nextOf depsOf target acc frontier) :
    x ∈ depsUniverse depsOf := by
  obtain ⟨p, hp, _hpc, hpx⟩ := mem_nextOf_elim depsOf target acc frontier hx
  have hkey : p.1 ∈ depsUniverse depsOf := by
    unfold depsUniverse
    rw [Std.TreeMap.foldl_eq_foldl_toList]
    exact mem_foldl_insert_forward p.1 depsOf.toList (∅ : Std.TreeSet ModuleName) p hp
      Std.ReflCmp.compare_self
  exact (Std.TreeSet.mem_congr hpx).mp hkey

/-- Every module `nextOf` adds is disjoint from the current `acc` (the
filter's own `!acc.contains m` guard). -/
private theorem next_disjoint_acc (depsOf : Std.TreeMap ModuleName (Std.TreeSet ModuleName))
    (target : ModuleName) (acc frontier : Std.TreeSet ModuleName) {x : ModuleName}
    (hx : x ∈ nextOf depsOf target acc frontier) :
    x ∉ acc := by
  obtain ⟨p, _hp, hpc, hpx⟩ := mem_nextOf_elim depsOf target acc frontier hx
  have hnc : ¬ acc.contains p.1 := by
    have h := hpc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [h.1.2]
  rw [Std.TreeSet.mem_iff_contains, ← Std.TreeSet.contains_congr hpx]
  simpa using hnc

/-- The decreasing measure `reverseDepClosureGo`'s termination proof
needs: adding a nonempty, `acc`-disjoint `next` (drawn from the fixed
`depsUniverse`) strictly shrinks `acc`'s complement within that universe.
Built from `Std.TreeSet.size_lt_of_forall_mem_of_not_mem` (`Prelude.lean`)
with `next`'s own witness element as the one known shrinking point. -/
private theorem depsUniverse_diff_acc_union_next_lt
    (depsOf : Std.TreeMap ModuleName (Std.TreeSet ModuleName))
    (target : ModuleName) (acc frontier : Std.TreeSet ModuleName)
    (hne : ¬ (nextOf depsOf target acc frontier).isEmpty) :
    (depsUniverse depsOf \ (acc.union (nextOf depsOf target acc frontier))).size <
      (depsUniverse depsOf \ acc).size := by
  have hne' : (nextOf depsOf target acc frontier).isEmpty = false := by
    cases h : (nextOf depsOf target acc frontier).isEmpty with
    | true => exact absurd h hne
    | false => rfl
  obtain ⟨x, hxnext⟩ := Std.TreeSet.isEmpty_eq_false_iff_exists_mem.mp hne'
  have hxu : x ∈ depsUniverse depsOf := next_subset_universe depsOf target acc frontier hxnext
  have hxacc : x ∉ acc := next_disjoint_acc depsOf target acc frontier hxnext
  have hxdiff : x ∈ depsUniverse depsOf \ acc := Std.TreeSet.mem_diff_iff.mpr ⟨hxu, hxacc⟩
  refine Std.TreeSet.size_lt_of_forall_mem_of_not_mem
    (s := depsUniverse depsOf \ (acc.union (nextOf depsOf target acc frontier)))
    (t := depsUniverse depsOf \ acc) (x := x) ?_ hxdiff ?_
  · intro y hy
    rw [Std.TreeSet.mem_diff_iff] at hy ⊢
    refine ⟨hy.1, ?_⟩
    intro hyacc
    exact hy.2 (Std.TreeSet.mem_union_of_left hyacc)
  · rw [Std.TreeSet.mem_diff_iff]
    intro hcon
    exact hcon.2 (Std.TreeSet.mem_union_of_right hxnext)

/-- Transitive set of modules depending on `target`, from a forward dep-edge
map `M ↦ M's deps`. Excludes `target`. Pure and unit-testable without a
populated `QueryDB`.

Terminates because `depsUniverse depsOf \ acc` strictly shrinks whenever
`nextOf` is nonempty (`depsUniverse_diff_acc_union_next_lt`), and
`frontier.size` strictly shrinks to 0 on the one further step where
`nextOf` is empty (`acc` unchanged, `frontier` becomes that empty
`next`) — a lexicographic pair of the two. -/
private def reverseDepClosureGo (depsOf : Std.TreeMap ModuleName (Std.TreeSet ModuleName))
    (target : ModuleName) (acc frontier : Std.TreeSet ModuleName) : Std.TreeSet ModuleName :=
  if frontier.isEmpty then acc
  else
    let next := nextOf depsOf target acc frontier
    reverseDepClosureGo depsOf target (acc.union next) next
termination_by ((depsUniverse depsOf \ acc).size, frontier.size)
decreasing_by
  rename_i hfrontier
  simp only [Bool.not_eq_true] at hfrontier
  cases hemp : (nextOf depsOf target acc frontier).isEmpty with
  | false =>
    apply Prod.Lex.left
    exact depsUniverse_diff_acc_union_next_lt depsOf target acc frontier (by simp [hemp])
  | true =>
    have hle1 : (depsUniverse depsOf \ (acc.union (nextOf depsOf target acc frontier))).size ≤
        (depsUniverse depsOf \ acc).size := by
      apply Std.TreeSet.size_le_of_forall_mem
      intro y hy
      rw [Std.TreeSet.mem_diff_iff] at hy ⊢
      exact ⟨hy.1, fun hcon => hy.2 (Std.TreeSet.mem_union_of_left hcon)⟩
    have hle2 : (depsUniverse depsOf \ acc).size ≤
        (depsUniverse depsOf \ (acc.union (nextOf depsOf target acc frontier))).size := by
      apply Std.TreeSet.size_le_of_forall_mem
      intro y hy
      rw [Std.TreeSet.mem_diff_iff] at hy ⊢
      refine ⟨hy.1, ?_⟩
      intro hcon
      rcases Std.TreeSet.mem_union_iff.mp hcon with hcon | hcon
      · exact hy.2 hcon
      · rw [Std.TreeSet.isEmpty_iff_forall_not_mem] at hemp
        exact hemp y hcon
    have heq : (depsUniverse depsOf \ (acc.union (nextOf depsOf target acc frontier))).size =
        (depsUniverse depsOf \ acc).size := Nat.le_antisymm hle1 hle2
    rw [heq]
    apply Prod.Lex.right
    have hnsize : (nextOf depsOf target acc frontier).size = 0 := by
      rw [Std.TreeSet.isEmpty_eq_size_eq_zero] at hemp
      simpa using hemp
    have hfsize : frontier.size ≠ 0 := by
      intro hz
      rw [Std.TreeSet.isEmpty_eq_size_eq_zero, hz] at hfrontier
      simp at hfrontier
    omega

def reverseDepClosure (depsOf : Std.TreeMap ModuleName (Std.TreeSet ModuleName))
    (target : ModuleName) : Std.TreeSet ModuleName :=
  reverseDepClosureGo depsOf target {} (({} : Std.TreeSet ModuleName).insert target)

/-- Invalidate `modName` and every cached module that transitively depends on
it. Reverse-dep edges are reconstructed from `cacheRenamedModule` (each
entry's `RnState.dependencies`). -/
def invalidateModule (db : QueryDB) (modName : ModuleName) : IO Unit := do
  let renamed ← db.cacheRenamedModule.get
  let depsOf : Std.TreeMap ModuleName (Std.TreeSet ModuleName) :=
    renamed.foldl (init := {}) fun acc m (_, st) => acc.insert m st.dependencies
  let victims := (reverseDepClosure depsOf modName).insert modName
  for m in victims.toList do
    db.cacheParsedModule.modify (·.erase m)
    db.cacheRenamedModule.modify (·.erase m)
    db.cacheModuleInterface.modify (·.erase m)
    db.cacheLinkedProgram.modify (·.erase m)
    db.cacheInferredModule.modify (·.erase m)

/-! ## `reverseDepClosure` unit checks -/

namespace RdepGuards

/-! `reverseDepClosure` decides what the LSP invalidates when a file changes;
getting it wrong means either stale results or invalidating the world. The
cyclic case is the one `reverseDepClosureGo`'s `termination_by` already
proves terminating; these pin that it also returns the right answer. -/

private def mn (s : String) : ModuleName := .moduleName s
private def a := mn "A"
private def b := mn "B"
private def c := mn "C"
private def d := mn "D"
private def e := mn "E"

private def deps (xs : List (ModuleName × List ModuleName)) :
    Std.TreeMap ModuleName (Std.TreeSet ModuleName) :=
  xs.foldl (init := {}) (fun m (k, vs) => m.insert k (Std.TreeSet.ofList vs))

-- Nothing imports A.
#guard reverseDepClosure (deps [(a, []), (b, [])]) a == ({} : Std.TreeSet ModuleName)

-- B imports A, so invalidating A must reach B.
#guard reverseDepClosure (deps [(a, []), (b, [a])]) a == Std.TreeSet.ofList [b]

-- C -> B -> A: C must be reached even though it never names A.
#guard reverseDepClosure (deps [(a, []), (b, [a]), (c, [b])]) a == Std.TreeSet.ofList [b, c]

-- The target itself is excluded; `invalidateWithRdeps` adds it separately.
#guard reverseDepClosure (deps [(a, [b]), (b, [])]) b == Std.TreeSet.ofList [a]

-- A sibling subtree (E -> D) must not be dragged in.
#guard reverseDepClosure (deps [(a, []), (b, [a]), (d, []), (e, [d])]) a
  == Std.TreeSet.ofList [b]

-- Defensive: a cycle must neither loop nor over-report.
#guard reverseDepClosure (deps [(a, [b]), (b, [a])]) a == Std.TreeSet.ofList [b]

end RdepGuards

end Malgo.Query.Engine
