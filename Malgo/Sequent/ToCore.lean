import Malgo.Core.Prelude
import Malgo.Core.Id
import Malgo.Core.Module
import Malgo.Core.Monad
import Malgo.Sequent.Fun
import Malgo.Sequent.Core.Full
import Malgo.Sequent.SaturateCtor

/-! Compiler behavior: the CPS conversion from the Fun
IR into the sequent-calculus Core (Full) IR.

`toCore` runs `saturateProgram` (pure) first so saturated constructor
applications never reach CPS conversion in curried form, then CPS-converts
each definition, minting a fresh `return` continuation per definition.

Effect mapping: the `State Uniq` + `Reader ModuleName` (no errors,
`ErrorType = Void`) becomes `MalgoM` with the `ModuleName` threaded
explicitly. -/

namespace Malgo.Sequent.ToCore

open Malgo
open Malgo.Sequent.Fun (Name)
open Malgo.Sequent.SaturateCtor (saturateProgram)

namespace F
export Malgo.Sequent.Fun (Expr Branch Program)
end F

namespace C
export Malgo.Sequent.Core.Full (Producer Consumer Statement Branch Definition Program)
end C

/-- Supports `partial def`s returning `MalgoM α` (inhabited via the monad's
error branch). -/
instance : Inhabited CompileError := ⟨{ passName := "", message := "" }⟩

mutual

partial def toStatement (mn : ModuleName) (expr : F.Expr) (consumer : C.Consumer) :
    MalgoM C.Statement := do
  match expr with
  | .«let» range name value body => do
    let body' ← toStatement mn body consumer
    toStatement mn value (.«then» range name body')
  | .apply range f args => do
    let args' ← args.mapM (toProducer mn)
    toStatement mn f (.apply range args' [consumer])
  | .project range e field => toStatement mn e (.project range field consumer)
  | .primitive range op args => do
    let args' ← args.mapM (toProducer mn)
    pure (.primitive range op args' consumer)
  | .select range scrutinee branches => do
    let branches' ← branches.mapM (convertBranch mn consumer)
    toStatement mn scrutinee (.select range branches')
  | .invoke range name => pure (.invoke range name consumer)
  | .fix range name e => do
    -- `label k e`: bind `k` to the current consumer value itself, so the
    -- captured continuation is the real (re-runnable) consumer closure,
    -- uniformly in statement and producer position.
    let body ← toStatement mn e consumer
    pure (.cut (.mu range name body) consumer)
  | _ => do
    let p ← toProducer mn expr
    pure (.cut p consumer)

partial def toProducer (mn : ModuleName) : F.Expr → MalgoM C.Producer
  | .var range name => pure (.var range name)
  | .literal range lit => pure (.literal range lit)
  | .construct range tag arguments => do
    let ps ← arguments.mapM (toProducer mn)
    pure (.construct range tag ps [])
  | .lambda range params body => do
    let ret ← newTemporalId mn "return"
    let body' ← toStatement mn body (.label range ret)
    pure (.lambda range (params ++ [ret]) body')
  | .object range fields => do
    let fields' ← fields.mapM (fun (k, e) => do
      let ret ← newTemporalId mn "return"
      let body ← toStatement mn e (.label range ret)
      pure (k, ret, body))
    pure (.object range fields')
  | e@(.fix range _ _) => do
    let ret ← newTemporalId mn "return"
    let s ← toStatement mn e (.label range ret)
    pure (.«do» range ret s)
  | e@(.«let» range _ _ _) => do
    let ret ← newTemporalId mn "return"
    let s ← toStatement mn e (.label range ret)
    pure (.«do» range ret s)
  | e@(.apply range _ _) => do
    let ret ← newTemporalId mn "return"
    let s ← toStatement mn e (.label range ret)
    pure (.«do» range ret s)
  | e@(.project range _ _) => do
    let ret ← newTemporalId mn "return"
    let s ← toStatement mn e (.label range ret)
    pure (.«do» range ret s)
  | e@(.primitive range _ _) => do
    let ret ← newTemporalId mn "return"
    let s ← toStatement mn e (.label range ret)
    pure (.«do» range ret s)
  | e@(.select range _ _) => do
    let ret ← newTemporalId mn "return"
    let s ← toStatement mn e (.label range ret)
    pure (.«do» range ret s)
  | e@(.invoke range _) => do
    let ret ← newTemporalId mn "return"
    let s ← toStatement mn e (.label range ret)
    pure (.«do» range ret s)

partial def convertBranch (mn : ModuleName) (consumer : C.Consumer) :
    F.Branch → MalgoM C.Branch
  | .branch range pattern body => do
    let body' ← toStatement mn body consumer
    pure (.branch range pattern body')

end

def convertDefinition (mn : ModuleName) :
    Range × Name × F.Expr → MalgoM C.Definition
  | (range, name, body) => do
    let ret ← newTemporalId mn "return"
    let body' ← toStatement mn body (.label range ret)
    pure { range, name, ret, body := body' }

/-- Saturate constructor call spines, then CPS-convert every definition. -/
def toCore (mn : ModuleName) (program : F.Program) : MalgoM C.Program := do
  let definitions ← (saturateProgram program).definitions.mapM (convertDefinition mn)
  pure { definitions, dependencies := program.dependencies }

end Malgo.Sequent.ToCore
