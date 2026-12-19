import Malgo.Debug.Fingerprint
import Malgo.Sequent.Core.Flat
import Malgo.Sequent.Core.Join

namespace Malgo.Test.Fingerprint

open Malgo.Debug.Fingerprint
open Malgo.Sequent.Core

private def r0 : Range := ⟨SourcePos.initial "", SourcePos.initial ""⟩

private def nm (s : String) : Malgo.Sequent.Fun.Name :=
  { name := s, moduleName := .moduleName "t", sort := .external }

#guard fingerprintFlat
    { definitions := [{ range := r0, name := nm "f", ret := nm "r",
                         body := .cut (.var r0 (nm "x")) (.finish r0) }],
      dependencies := [] }
  == "cuts=1 definitions=1 finishes=1 vars=1"

-- Join's `Cut` consumer is a `Name`, so it contributes no `finishes`/`labels`.
#guard fingerprintJoin
    { definitions := [{ range := r0, name := nm "f", ret := nm "r",
                         body := .cut (.var r0 (nm "x")) (nm "k") }],
      dependencies := [] }
  == "cuts=1 definitions=1 vars=1"

#guard fingerprintFlat { definitions := [], dependencies := [] } == ""

end Malgo.Test.Fingerprint
