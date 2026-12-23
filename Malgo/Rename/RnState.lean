import Std.Data.TreeMap
import Std.Data.TreeSet
import Malgo.Core.Id
import Malgo.Core.Module
import Malgo.Syntax.Extension

/-! The mutable state threaded through the renamer. -/

namespace Malgo.Rename

open Malgo Malgo.Syntax

/-- Renamer state. `infixInfo` is keyed by the resolved `Id`; the
exported-name lists hold raw names and are built in reverse registration
order. -/
structure RnState where
  infixInfo : Std.TreeMap Id (Assoc × Int) := {}
  dependencies : Std.TreeSet ModuleName := {}
  exportedIdentifiers : List String := []
  exportedTypeIdentifiers : List String := []

end Malgo.Rename
