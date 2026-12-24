import Malgo.Core.Prelude

/-! Deterministic unique identifiers.

A `Uniq` is scoped to the definition that minted it (`defn`) and records
where inside that definition it came from (`origin`, including the
intra-definition counter). Nothing depends on how many names earlier
definitions, earlier modules, or earlier invocations consumed, so the same
source always produces the same identifiers. -/

namespace Malgo

/-- A deterministic fresh-name token: definition scope plus origin. -/
structure Uniq where
  defn : String
  origin : String
  deriving BEq, Ord, Repr

instance : Pretty Uniq := ⟨fun u => s!"{u.defn}.{u.origin}"⟩

end Malgo
