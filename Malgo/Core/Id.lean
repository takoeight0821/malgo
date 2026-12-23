import Malgo.Core.Prelude
import Malgo.Core.Module
import Malgo.Core.Uniq
import Malgo.Core.SExpr
import Malgo.Core.Monad

/-! Resolved identifiers. -/

namespace Malgo

/-- Identifier sort. `internal`/`temporal` carry the deterministic `Uniq`
that scopes them to a definition. -/
inductive IdSort where
  | external
  | internal (uniq : Uniq)
  | temporal (uniq : Uniq)
  deriving BEq, Ord, Repr

instance : Pretty IdSort := ⟨fun s => (repr s).pretty⟩

structure Id where
  name : String
  moduleName : ModuleName
  sort : IdSort
  deriving BEq, Ord, Repr

namespace Id

instance : Pretty Id where
  pretty i :=
    match i.sort with
    | .external => i.name
    | .internal uniq => s!"#[{pretty i.moduleName} {i.name} {pretty uniq}]"
    | .temporal uniq => s!"$[{pretty i.moduleName} {i.name} {pretty uniq}]"

instance : ToSExpr Id where
  toSExpr i :=
    match i.sort with
    | .external => .atom (.symbol i.name)
    | .internal uniq => .atom (.symbol s!"#{i.moduleName.digest}.{i.name}_{pretty uniq}")
    | .temporal uniq => .atom (.symbol s!"${i.moduleName.digest}.{i.name}_{pretty uniq}")

def toText (i : Id) : String :=
  match i.sort with
  | .external => s!"{i.moduleName.toStr}.{i.name}"
  | .internal uniq => s!"{i.moduleName.toStr}.#{i.name}_{pretty uniq}"
  | .temporal uniq => s!"{i.moduleName.toStr}.${i.name}_{pretty uniq}"

def isExternal (i : Id) : Bool :=
  i.sort matches .external

end Id

/-- `Meta` pairs an `Id` with pass-specific metadata. The metadata field
is called `meta`, but `meta` is a keyword in Lean, hence `info`. -/
structure Meta (α : Type u) where
  info : α
  id : Id
  deriving BEq, Repr

instance : Pretty (Meta α) := ⟨fun m => pretty m.id⟩

instance : ToSExpr (Meta α) := ⟨fun m => toSExpr m.id⟩

def newTemporalId (moduleName : ModuleName) (name : String) : MalgoM Id := do
  return { name, moduleName, sort := .temporal (← freshUniq name) }

def newInternalId (moduleName : ModuleName) (name : String) : MalgoM Id := do
  return { name, moduleName, sort := .internal (← freshUniq name) }

def newExternalId (moduleName : ModuleName) (name : String) : Id :=
  { name, moduleName, sort := .external }

end Malgo
