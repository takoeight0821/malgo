import Malgo.Core.Prelude
import Malgo.Core.Module
import Malgo.Core.Uniq
import Malgo.Core.Features

/-! `Monad` and its effect stack
(`Reader Flag / State Uniq / Features / State Pragma / Workspace / IOE`).
All mutable state lives in `IO.Ref`s inside `Ctx`; per-pass errors are
wrapped into `CompileError` by `Malgo.Pass.wrapError`. -/

namespace Malgo

/-- Uniform compile error: every pass renders its own error type into
this record (the existential is only ever shown). -/
structure CompileError where
  passName : String
  message : String
  range? : Option Range := none

def CompileError.render (e : CompileError) : String :=
  match e.range? with
  | some r => s!"{pretty r}: [{e.passName}] {e.message}"
  | none => s!"[{e.passName}] {e.message}"

structure Ctx where
  flag : Flag
  workspace : Workspace
  uniqRef : IO.Ref Nat
  uniqScopeRef : IO.Ref String
  featuresRef : IO.Ref FeatureFlags
  pragmaRef : IO.Ref Pragma

abbrev MalgoM := ReaderT Ctx (EIO CompileError)

namespace MalgoM

/-- Lift IO, converting unexpected IO errors into a `CompileError`. -/
def io (act : IO α) : MalgoM α := fun _ =>
  act.toEIO fun e => { passName := "io", message := toString e }

instance : MonadLift IO MalgoM := ⟨io⟩

def run (flag : Flag) (features : FeatureFlags) (act : MalgoM α) : IO α := do
  let ctx : Ctx := {
    flag
    workspace := ← Workspace.setup
    uniqRef := ← IO.mkRef 0
    uniqScopeRef := ← IO.mkRef ""
    featuresRef := ← IO.mkRef features
    pragmaRef := ← IO.mkRef {}
  }
  (ReaderT.run act ctx).toIO fun e => IO.userError e.render

end MalgoM

def getFlag : MalgoM Flag :=
  return (← read).flag

def getWorkspace : MalgoM Workspace :=
  return (← read).workspace

private def saveUniqState : MalgoM (String × Nat) := do
  let ctx ← read
  pure (← ctx.uniqScopeRef.get, ← ctx.uniqRef.get)

private def setUniqScopeAndReset (scope : String) : MalgoM Unit := do
  let ctx ← read
  ctx.uniqScopeRef.set scope
  ctx.uniqRef.set 0

private def restoreUniqState (saved : String × Nat) : MalgoM Unit := do
  let ctx ← read
  ctx.uniqScopeRef.set saved.1
  ctx.uniqRef.set saved.2

/-- Run a `MalgoM` action with a fresh deterministic uniq scope. The counter
starts at 0 and the previous scope/counter are restored on both success and
`CompileError`, so nested work (loading a dependency interface during
Rename, for instance) cannot shift the enclosing definition's names. -/
def withUniqScopeMalgo {α : Type} (scope : String) (act : MalgoM α) : MalgoM α := do
  let old ← saveUniqState
  setUniqScopeAndReset scope
  let res ← try
      pure (Except.ok (← act) : Except CompileError α)
    catch e =>
      pure (Except.error e : Except CompileError α)
  restoreUniqState old
  match res with
  | .ok r => pure r
  | .error e => throw e

/-- Monads that can run an action inside a fresh deterministic uniq scope.
The base `MalgoM` instance restores on every error path; outer transformer
layers lift the operation so their own errors (which are values, not thrown
through `MalgoM`) pass through unchanged while base `CompileError`s still
restore the scope. -/
class MonadUniqScope (m : Type → Type) [Monad m] where
  withUniqScopeImpl : {α : Type} → String → m α → m α

instance (priority := high) : MonadUniqScope MalgoM where
  withUniqScopeImpl := withUniqScopeMalgo

instance (priority := low) {ε : Type} [Monad m] [MonadUniqScope m] :
    MonadUniqScope (ExceptT ε m) where
  withUniqScopeImpl scope act :=
    ExceptT.mk (MonadUniqScope.withUniqScopeImpl scope act.run)

instance (priority := low) {σ : Type} [Monad m] [MonadUniqScope m] :
    MonadUniqScope (StateT σ m) where
  withUniqScopeImpl scope act :=
    StateT.mk fun s => MonadUniqScope.withUniqScopeImpl scope (act.run s)

instance (priority := low) {ρ : Type} [Monad m] [MonadUniqScope m] :
    MonadUniqScope (ReaderT ρ m) where
  withUniqScopeImpl scope act :=
    fun r => MonadUniqScope.withUniqScopeImpl scope (act r)

/-- Run `act` with a fresh deterministic uniq scope. The counter starts at 0
and the previous scope/counter are restored afterwards, so nested work
(loading a dependency interface during Rename, for instance) cannot shift
the enclosing definition's names. Works in any monad built from `MalgoM`
with `ReaderT`/`StateT`/`ExceptT` layers. -/
def withUniqScope {m : Type → Type} [Monad m] [MonadUniqScope m]
    {α : Type} (scope : String) (act : m α) : m α :=
  MonadUniqScope.withUniqScopeImpl scope act

/-- Mint a scoped uniq from its origin name and the intra-definition counter. -/
def freshUniq (name : String) : MalgoM Uniq := do
  let ctx ← read
  let scope ← ctx.uniqScopeRef.get
  let n ← ctx.uniqRef.modifyGet fun u => (u, u + 1)
  pure { defn := scope, origin := s!"{name}_{n}" }

def getFeatureFlags : MalgoM FeatureFlags := do
  (← read).featuresRef.get

def hasFeature (f : Feature) : MalgoM Bool := do
  return (← getFeatureFlags).contains f

def addFeatures (flags : FeatureFlags) : MalgoM Unit := do
  (← read).featuresRef.modify (·.union flags)

def insertPragmas (name : ModuleName) (values : List String) : MalgoM Unit := do
  (← read).pragmaRef.modify (Pragma.insert name values)

end Malgo
