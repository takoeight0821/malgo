import Std.Data.HashMap
import Std.Data.TreeMap
import Std.Data.TreeSet
import Std.Data.TreeMap.Raw
import Malgo.Core.Prelude
import Malgo.Core.Id
import Malgo.Core.Module
import Malgo.Core.Monad
import Malgo.Core.Pass
import Malgo.Core.SExpr
import Malgo.Sequent.Fun
import Malgo.Sequent.Core.Join

/-! The small-step CPS interpreter for the Join IR.

Consumer closures are defunctionalized into `ConsumerK` because a closure
type would occur negatively in `Value`: the shapes are `run` (`fromConsumer
env k`), `writeSlot` (the `Mu` producer's slot), `writeSlotOpt`
(`matchExpand`'s slot), and `bigStep`. Mutable references become integer
slots in a store held outside `Value` (`EvalCtx.slots`).

`EvalM := ReaderT EvalCtx (ExceptT EvalError IO)`: the current `Env` is an
explicit parameter, while toplevels, handlers, and the store live in
`EvalCtx`. The only uniq minted is `finish` in `evalProgram` (in `MalgoM`,
before dropping into `EvalM`). -/

namespace Malgo.Sequent.Eval

open Malgo
open Malgo.Sequent.Fun (Name Literal Tag Pattern)

abbrev JProducer := Malgo.Sequent.Core.Join.Producer
abbrev JConsumer := Malgo.Sequent.Core.Join.Consumer
abbrev JStatement := Malgo.Sequent.Core.Join.Statement
abbrev JBranch := Malgo.Sequent.Core.Join.Branch
abbrev JProgram := Malgo.Sequent.Core.Join.Program

def jstmtRange (s : JStatement) : Range := Malgo.Sequent.Core.Join.Statement.range s
def jprodRange (p : JProducer) : Range := Malgo.Sequent.Core.Join.Producer.range p

/-! ## Values (defunctionalized consumers, IORef-free) -/

mutual

inductive Value where
  | immediate (lit : Literal)
  | struct (tag : Tag) (values : List Value)
  | function (env : Env) (params : List Name) (statement : JStatement)
  | record (env : Env) (fields : List (String × Name × JStatement))
  | consumer (k : ConsumerK)

/-- Defunctionalized consumer closure. `run` is `fromConsumer env k`;
`writeSlot`/`writeSlotOpt` write to an integer store slot (the `Mu` ref and
`matchExpand`'s `Maybe` ref respectively). Both writes are the same store
operation; the `Opt` variant differs only in how its slot is seeded
(absent, meaning `Nothing`) and read at the allocation site.

`bigStep` is the fourth shape, built only by `Malgo.Sequent.BigStepEval`
(the `mkConsumerValue` closure over a result slot + captured env + consumer
AST). BigStepEval interprets it in its own mutual block; the arm in
`applyConsumerK` below exists because `BigStepEval` reuses the small-step
`matchPat`/`matchExpand`, whose `Expand` path drives the small-step
`evalStatement` over a record env that (in a big-step run) may hold
`bigStep` consumers. -/
inductive ConsumerK where
  | run (env : Env) (k : JConsumer)
  | writeSlot (slot : Nat)
  | writeSlotOpt (slot : Nat)
  | bigStep (slot : Nat) (env : Env) (k : JConsumer)

/-- Evaluation environment. `localBindings` keys are dense `Nat` indices
interned from the program's `Id`s at link time (the fast path); externals
are an ascending assoc list (a bundled `Std.TreeMap` cannot nest in an
inductive; the unbundled `.Raw` variant is used for locals). -/
inductive Env where
  | mk (localBindings : Std.TreeMap.Raw Nat Value) (externalBindings : List (Id × Value))
       (keys : Std.TreeMap Name Nat)

end

instance : Inhabited Value := ⟨.struct .tuple []⟩
instance : Inhabited Env := ⟨.mk {} [] {}⟩

/-! ## Value equality, zero test, text rendering -/

/-- Structural equality on `Immediate`/`Struct` only; `False` otherwise. -/
partial def valueEq : Value → Value → Bool
  | .immediate a, .immediate b => a == b
  | .struct a as, .struct b bs =>
    a == b && as.length == bs.length && (as.zip bs).all (fun (x, y) => valueEq x y)
  | _, _ => false

instance : BEq Value := ⟨valueEq⟩

def isZeroValue : Value → Bool
  | .immediate (.int32 n) => n == 0
  | .immediate (.int64 n) => n == 0
  | .immediate (.float n) => n == 0
  | .immediate (.double n) => n == 0
  | _ => false

/-- Convert any value to a text representation for printing. Floats render
via `Malgo.showFloat`/`Malgo.showFloat32` (see their docstrings for
limits). -/
partial def valueToText : Value → String
  | .immediate (.int32 n) => toString n.toInt
  | .immediate (.int64 n) => toString n.toInt
  | .immediate (.float f) => Malgo.showFloat32 f
  | .immediate (.double d) => Malgo.showFloat d
  | .immediate (.char c) => String.singleton c
  | .immediate (.string s) => s
  | .struct .tuple [] => "{}"
  | .struct .tuple values => "{" ++ String.intercalate ", " (values.map valueToText) ++ "}"
  | .struct (.tag name) [] => name
  | .struct (.tag name) values => name ++ "(" ++ String.intercalate ", " (values.map valueToText) ++ ")"
  | .function .. => "<function>"
  | .record .. => "<record>"
  | .consumer .. => "<consumer>"

/-! ## Errors -/

inductive EvalError where
  | undefinedVariable (range : Range) (name : Name)
  | expectConsumer (range : Range) (value : Value)
  | expectFunction (range : Range) (value : Value)
  | expectRecord (range : Range) (value : Value)
  | expectNumber (range : Range) (value : Value)
  | noSuchField (range : Range) (field : String) (value : Value)
  | noMatch (range : Range) (value : Value)
  | primitiveNotImplemented (range : Range) (name : String) (values : List Value)
  | invalidArguments (range : Range) (name : String) (values : List Value)
  /-- `malgo_panic`: a fatal, uncatchable error carrying a user-supplied
  message (Builtin.mlg's `panic : String -> a`). Not control-flow like
  `exitSuccess`/`exitWith` below -- the Go backend likewise treats this as
  an error (stderr + exit(1)), so it belongs with the other `EvalError`
  cases and terminates via the same throw-and-render path as `noMatch`.
  Carries no `range`, unlike most `EvalError` cases above (same shape as
  `exitSuccess`/`exitWith` below): `panic` is a shared Malgo-level wrapper
  (`runtime/malgo/Builtin.mlg`'s `def panic = { (String# message) ->
  malgo_panic message }`), so `fetchPrimitive`'s call-site range is always
  that wrapper's own foreign-import declaration, never the caller's actual
  `panic(...)` site -- reporting it would be actively misleading, not
  merely imprecise. -/
  | panic (message : String)
  /-- the `div`/`mod` throw a divide-by-zero `ArithException`;
  `Int.fdiv/fmod` would silently yield 0/`a`. -/
  | divideByZero (range : Range)
  /-- Control-flow, not an error: `malgo_exit_success`; it throws
  `ExitSuccess` exception; `IO.Process.exit` would kill the whole host
  process (including the golden test runner). `evalProgram` catches this
  and treats it as successful termination. -/
  | exitSuccess
  /-- Control-flow, not an error: `malgo_exit_with_code`. Same rationale as
  `exitSuccess` -- calling `IO.Process.exit` directly here would kill the
  golden test runner's single shared process, not just the Malgo program
  being interpreted. `evalProgram`/`bigStepEvalProgram` catch this and
  return the code as their own result, so `Driver.compileAndEval` can pass
  it through as the CLI's real process exit code. -/
  | exitWith (code : Int32)

instance : Inhabited Range := ⟨{ start := SourcePos.initial "", stop := SourcePos.initial "" }⟩
instance : Inhabited Id := ⟨{ name := "", moduleName := .moduleName "", sort := .external }⟩
instance : Inhabited EvalError := ⟨.noMatch default default⟩

/-- Error messages. Values are rendered via `valueToText`; the embeds
`show value` (its derived `Show`) instead, so error strings are not
byte-parity — no golden exercises an eval error, so this is intentional. -/
def EvalError.render : EvalError → String
  | .undefinedVariable _ name => s!"Undefined variable: {pretty name}"
  | .expectConsumer _ value => s!"Expecting a consumer, but got: {valueToText value}"
  | .expectFunction _ value => s!"Expecting a function, but got: {valueToText value}"
  | .expectRecord _ value => s!"Expecting a record, but got: {valueToText value}"
  | .expectNumber _ value => s!"Expecting a number, but got: {valueToText value}"
  | .noSuchField _ field value => s!"No such field: {field} in {valueToText value}"
  | .noMatch _ value => s!"No match for {valueToText value}"
  | .primitiveNotImplemented _ name values =>
    s!"Primitive {name} is not implemented for " ++
      String.intercalate ", " (values.map valueToText)
  | .invalidArguments _ name values =>
    s!"Invalid arguments for {name}: " ++
      String.intercalate ", " (values.map valueToText)
  | .divideByZero _ => "divide by zero"
  | .panic message => s!"panic: {message}"
  | .exitSuccess => "ExitSuccess"
  | .exitWith code => s!"ExitWith {code}"

def EvalError.rangeOf : EvalError → Option Range
  | .undefinedVariable r _ => some r
  | .expectConsumer r _ => some r
  | .expectFunction r _ => some r
  | .expectRecord r _ => some r
  | .expectNumber r _ => some r
  | .noSuchField r _ _ => some r
  | .noMatch r _ => some r
  | .primitiveNotImplemented r _ _ => some r
  | .invalidArguments r _ _ => some r
  | .divideByZero r => some r
  | .panic _ => none
  | .exitSuccess => none
  | .exitWith _ => none

/-! ## Handlers and the evaluation context -/

/-- IO surface the primitives use. Two smart constructors below: `real`
(process handles) and `buffered` (in-memory stdin + stdout accumulator ref)
— the golden tests need in-process stdout capture. -/
structure Handlers where
  stdin : IO (Option Char)
  stdout : Char → IO Unit
  stderr : Char → IO Unit
  arguments : List String

/-- Read one UTF-8 codepoint from stdin; I/O errors read as EOF, like
the `getChar \`catch\` \(_ :: IOException) -> Nothing`. A malformed
lead byte falls back to its Latin-1 interpretation rather than aborting. -/
private def readCharUtf8 : IO (Option Char) := do
  try
    let stdin ← IO.getStdin
    let head ← stdin.read 1
    if head.size == 0 then return none
    let b0 := head[0]!
    let extra :=
      if b0.toNat < 0x80 then 0
      else if b0.toNat < 0xC0 then 0  -- stray continuation byte
      else if b0.toNat < 0xE0 then 1
      else if b0.toNat < 0xF0 then 2
      else 3
    if extra == 0 then
      return some (Char.ofNat b0.toNat)
    let rest ← stdin.read (USize.ofNat extra)
    match String.fromUTF8? (head ++ rest) with
    | some s => return s.toList.head?
    | none => return some (Char.ofNat b0.toNat)
  catch _ =>
    return none

/-- Process-handle handlers. -/
def Handlers.real (arguments : List String) : Handlers where
  stdin := readCharUtf8
  stdout := fun c => do (← IO.getStdout).putStr (String.singleton c)
  stderr := fun c => do (← IO.getStderr).putStr (String.singleton c)
  arguments := arguments

/-- In-memory handlers for golden capture. Returns the handlers plus the
stdout accumulator ref (read after the run). `stderr` goes to a separate,
discarded ref, exactly mirroring the test harness
(`runEvalWithStdin`), and `arguments` defaults to `[]`. -/
def Handlers.buffered (input : String) : IO (Handlers × IO.Ref String) := do
  let inRef ← IO.mkRef input.toList
  let outRef ← IO.mkRef ""
  let errRef ← IO.mkRef ""
  let handlers : Handlers :=
    { stdin := do
        match ← inRef.get with
        | [] => return none
        | c :: cs => inRef.set cs; return (some c)
      stdout := fun c => outRef.modify (·.push c)
      stderr := fun c => errRef.modify (·.push c)
      arguments := [] }
  return (handlers, outRef)

/-- Toplevel definitions, keyed by name (the `Toplevels`). -/
abbrev Toplevels := Std.TreeMap Name (Name × JStatement)

structure EvalCtx where
  slots : IO.Ref (Std.HashMap Nat Value)
  nextSlot : IO.Ref Nat
  handlers : Handlers
  toplevels : Toplevels

abbrev EvalM := ReaderT EvalCtx (ExceptT EvalError IO)

/-! ## Environment -/

def Env.localBindings : Env → Std.TreeMap.Raw Nat Value
  | .mk l _ _ => l

def Env.externalBindings : Env → List (Id × Value)
  | .mk _ e _ => e

def Env.keys : Env → Std.TreeMap Name Nat
  | .mk _ _ k => k

def Env.nameKey (env : Env) (n : Name) : Option Nat :=
  match n.sort with
  | .internal _ => env.keys.get? n
  | .temporal _ => env.keys.get? n
  | .external => none

def emptyEnv (keys : Std.TreeMap Name Nat := {}) : Env := .mk {} [] keys

/-- Insert into an ascending assoc list keyed by `Id`, overwriting an
existing key. -/
def insertExternal (k : Id) (v : Value) : List (Id × Value) → List (Id × Value)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    match compare k k' with
    | .lt => (k, v) :: (k', v') :: rest
    | .eq => (k, v) :: rest
    | .gt => (k', v') :: insertExternal k v rest

def extendEnv (name : Name) (value : Value) (env : Env) : Env :=
  match env.nameKey name with
  | some key => .mk (env.localBindings.insert key value) env.externalBindings env.keys
  | none => .mk env.localBindings (insertExternal name value env.externalBindings) env.keys

/-- Batch extend. `foldr` so the first pair wins on a duplicate key. -/
def extendEnv' (pairs : List (Name × Value)) (env : Env) : Env :=
  pairs.foldr (fun (n, v) e => extendEnv n v e) env

def lookupEnv (env : Env) (range : Range) (name : Name) : EvalM Value :=
  match env.nameKey name with
  | some key =>
    match env.localBindings.get? key with
    | some v => pure v
    | none =>
      match env.externalBindings.find? (fun (k, _) => k == name) with
      | some (_, v) => pure v
      | none => throw (.undefinedVariable range name)
  | none =>
    match env.externalBindings.find? (fun (k, _) => k == name) with
    | some (_, v) => pure v
    | none => throw (.undefinedVariable range name)

def lookupToplevel (range : Range) (name : Name) : EvalM (Name × JStatement) := do
  match (← read).toplevels.get? name with
  | some v => pure v
  | none => throw (.undefinedVariable range name)

/-! ## Store (defunctionalized IORefs) -/

def freshSlot : EvalM Nat := do
  (← read).nextSlot.modifyGet (fun n => (n, n + 1))

def storeSet (slot : Nat) (v : Value) : EvalM Unit := do
  (← read).slots.modify (·.insert slot v)

def storeGet? (slot : Nat) : EvalM (Option Value) := do
  return (← (← read).slots.get).get? slot

/-! ## Record/codata field lookup and record-expand intersection -/

def lookupField (k : String) : List (String × Name × JStatement) → Option (Name × JStatement)
  | [] => none
  | (k', v) :: rest => if k == k' then some v else lookupField k rest

/-- Ascending intersection of an `Expand` pattern's fields with a record's
fields in ascending key order. -/
def intersectFields :
    List (String × Pattern) → List (String × Name × JStatement) →
    List (String × Pattern × Name × JStatement)
  | [], _ => []
  | (k, pat) :: ps, fields =>
    match lookupField k fields with
    | some (name, stmt) => (k, pat, name, stmt) :: intersectFields ps fields
    | none => intersectFields ps fields

/-! ## IO helpers -/

def putTextTo (stream : Char → IO Unit) (text : String) : IO Unit :=
  text.toList.forM stream

partial def readAllContents (h : Handlers) (acc : List Char) : IO (List Char) := do
  match ← h.stdin with
  | some c => readAllContents h (c :: acc)
  | none => return acc.reverse

partial def readLineChars (h : Handlers) (acc : List Char) : IO (List Char) := do
  match ← h.stdin with
  | some '\n' => return acc.reverse
  | some c => readLineChars h (c :: acc)
  | none => return acc.reverse

/-! ## Arithmetic and comparison primitives -/

def addValue (range : Range) : Value → Value → EvalM Value
  | .immediate (.int32 a), .immediate (.int32 b) => pure (.immediate (.int32 (a + b)))
  | .immediate (.int64 a), .immediate (.int64 b) => pure (.immediate (.int64 (a + b)))
  | .immediate (.float a), .immediate (.float b) => pure (.immediate (.float (a + b)))
  | .immediate (.double a), .immediate (.double b) => pure (.immediate (.double (a + b)))
  | a, b => throw (.invalidArguments range "malgo_add" [a, b])

def subValue (range : Range) : Value → Value → EvalM Value
  | .immediate (.int32 a), .immediate (.int32 b) => pure (.immediate (.int32 (a - b)))
  | .immediate (.int64 a), .immediate (.int64 b) => pure (.immediate (.int64 (a - b)))
  | .immediate (.float a), .immediate (.float b) => pure (.immediate (.float (a - b)))
  | .immediate (.double a), .immediate (.double b) => pure (.immediate (.double (a - b)))
  | a, b => throw (.invalidArguments range "malgo_sub" [a, b])

def mulValue (range : Range) : Value → Value → EvalM Value
  | .immediate (.int32 a), .immediate (.int32 b) => pure (.immediate (.int32 (a * b)))
  | .immediate (.int64 a), .immediate (.int64 b) => pure (.immediate (.int64 (a * b)))
  | .immediate (.float a), .immediate (.float b) => pure (.immediate (.float (a * b)))
  | .immediate (.double a), .immediate (.double b) => pure (.immediate (.double (a * b)))
  | a, b => throw (.invalidArguments range "malgo_mul" [a, b])

/-- Integer division/modulo use floor semantics (`Int.fdiv`/`Int.fmod`) to
match the `div`/`mod`; Lean's native `Int./` truncates toward zero. -/
def divValue (range : Range) : Value → Value → EvalM Value
  | .immediate (.int32 a), .immediate (.int32 b) =>
    if b == 0 then throw (.divideByZero range)
    else pure (.immediate (.int32 (Int32.ofInt (Int.fdiv a.toInt b.toInt))))
  | .immediate (.int64 a), .immediate (.int64 b) =>
    if b == 0 then throw (.divideByZero range)
    else pure (.immediate (.int64 (Int64.ofInt (Int.fdiv a.toInt b.toInt))))
  | .immediate (.float a), .immediate (.float b) => pure (.immediate (.float (a / b)))
  | .immediate (.double a), .immediate (.double b) => pure (.immediate (.double (a / b)))
  | a, b => throw (.invalidArguments range "malgo_div" [a, b])

def modValue (range : Range) : Value → Value → EvalM Value
  | .immediate (.int32 a), .immediate (.int32 b) =>
    if b == 0 then throw (.divideByZero range)
    else pure (.immediate (.int32 (Int32.ofInt (Int.fmod a.toInt b.toInt))))
  | .immediate (.int64 a), .immediate (.int64 b) =>
    if b == 0 then throw (.divideByZero range)
    else pure (.immediate (.int64 (Int64.ofInt (Int.fmod a.toInt b.toInt))))
  | a, b => throw (.invalidArguments range "malgo_mod" [a, b])

def negValue (range : Range) : Value → EvalM Value
  | .immediate (.int32 a) => pure (.immediate (.int32 (-a)))
  | .immediate (.int64 a) => pure (.immediate (.int64 (-a)))
  | .immediate (.float a) => pure (.immediate (.float (-a)))
  | .immediate (.double a) => pure (.immediate (.double (-a)))
  | a => throw (.invalidArguments range "malgo_neg" [a])

def eqValue (_range : Range) (a b : Value) : EvalM Value :=
  pure (.immediate (.int32 (if a == b then 1 else 0)))

def neValue (_range : Range) (a b : Value) : EvalM Value :=
  pure (.immediate (.int32 (if a != b then 1 else 0)))

private def boolI32 (b : Bool) : Value := .immediate (.int32 (if b then 1 else 0))

/-- Undo `Prelude.mlg`'s `joinWithNul`: each element is followed by a NUL
terminator rather than separated by one, so splitting on NUL and dropping
the final piece recovers the original list without special-casing the
empty-blob case -- `"".splitOn "\x00" = [""]`, and `dropLast` on that is
`[]`, matching zero arguments; `"\x00".splitOn "\x00" = ["", ""]`, and
`dropLast` on that is `[""]`, matching one empty-string argument. -/
private def splitNulTerminated (s : String) : List String :=
  (s.splitOn "\x00").dropLast

/-- Box a raw value as its `Builtin.mlg` ADT (`Int32# n`/`String# s`), the
runtime representation `(Int32# x)`/`(String# x)` patterns expect. Every
other foreign import returns the raw, unboxed form and leaves boxing to a
Malgo-level wrapper (e.g. `readFile = { (String# path) -> String# (readFile# path) }`)
-- but a tuple's own components have no such unboxed form to defer to, so a
primitive that returns one directly must box them itself. -/
private def boxInt32 (n : Int32) : Value := .struct (.tag "Int32#") [.immediate (.int32 n)]
private def boxString (s : String) : Value := .struct (.tag "String#") [.immediate (.string s)]

def ltValue (range : Range) : Value → Value → EvalM Value
  | .immediate (.int32 a), .immediate (.int32 b) => pure (boolI32 (a.toInt < b.toInt))
  | .immediate (.int64 a), .immediate (.int64 b) => pure (boolI32 (a.toInt < b.toInt))
  | .immediate (.float a), .immediate (.float b) => pure (boolI32 (a < b))
  | .immediate (.double a), .immediate (.double b) => pure (boolI32 (a < b))
  | a, b => throw (.invalidArguments range "malgo_lt" [a, b])

def leValue (range : Range) : Value → Value → EvalM Value
  | .immediate (.int32 a), .immediate (.int32 b) => pure (boolI32 (a.toInt ≤ b.toInt))
  | .immediate (.int64 a), .immediate (.int64 b) => pure (boolI32 (a.toInt ≤ b.toInt))
  | .immediate (.float a), .immediate (.float b) => pure (boolI32 (a ≤ b))
  | .immediate (.double a), .immediate (.double b) => pure (boolI32 (a ≤ b))
  | a, b => throw (.invalidArguments range "malgo_le" [a, b])

def gtValue (range : Range) : Value → Value → EvalM Value
  | .immediate (.int32 a), .immediate (.int32 b) => pure (boolI32 (a.toInt > b.toInt))
  | .immediate (.int64 a), .immediate (.int64 b) => pure (boolI32 (a.toInt > b.toInt))
  | .immediate (.float a), .immediate (.float b) => pure (boolI32 (a > b))
  | .immediate (.double a), .immediate (.double b) => pure (boolI32 (a > b))
  | a, b => throw (.invalidArguments range "malgo_gt" [a, b])

def geValue (range : Range) : Value → Value → EvalM Value
  | .immediate (.int32 a), .immediate (.int32 b) => pure (boolI32 (a.toInt ≥ b.toInt))
  | .immediate (.int64 a), .immediate (.int64 b) => pure (boolI32 (a.toInt ≥ b.toInt))
  | .immediate (.float a), .immediate (.float b) => pure (boolI32 (a ≥ b))
  | .immediate (.double a), .immediate (.double b) => pure (boolI32 (a ≥ b))
  | a, b => throw (.invalidArguments range "malgo_ge" [a, b])

def binaryPrim (range : Range) (name : String) (f : Range → Value → Value → EvalM Value) :
    List Value → EvalM Value
  | [a, b] => f range a b
  | values => throw (.invalidArguments range name values)

def unaryPrim (range : Range) (name : String) (f : Range → Value → EvalM Value) :
    List Value → EvalM Value
  | [a] => f range a
  | values => throw (.invalidArguments range name values)

def ternaryPrim (range : Range) (name : String)
    (f : Range → Value → Value → Value → EvalM Value) : List Value → EvalM Value
  | [a, b, c] => f range a b c
  | values => throw (.invalidArguments range name values)

def toStringPrim (range : Range) (name : String) : List Value → EvalM Value
  | [.immediate (.int32 n)] => pure (.immediate (.string (toString n.toInt)))
  | [.immediate (.int64 n)] => pure (.immediate (.string (toString n.toInt)))
  | [.immediate (.float n)] => pure (.immediate (.string (Malgo.showFloat32 n)))
  | [.immediate (.double n)] => pure (.immediate (.string (Malgo.showFloat n)))
  | [.immediate (.string s)] => pure (.immediate (.string s))
  | values => throw (.invalidArguments range name values)

/-- Parse an integer with full input consumption. Leading whitespace,
parentheses, a minus sign, and hexadecimal or octal prefixes are accepted;
trailing input is rejected. -/
private partial def parseIntAux : List Char → Option (Int × List Char)
  | cs =>
    let cs := cs.dropWhile Char.isWhitespace
    match cs with
    | '(' :: rest => do
      let (n, rest') ← parseIntAux rest
      match rest'.dropWhile Char.isWhitespace with
      | ')' :: rest'' => some (n, rest'')
      | _ => none
    | '-' :: rest => do
      let rest := rest.dropWhile Char.isWhitespace
      let (n, rest') ← readsUnsigned rest
      some (-n, rest')
    | cs => readsUnsigned cs
where
  digitsIn (base : Nat) (isDigit : Char → Bool) (toVal : Char → Nat) (cs : List Char) :
      Option (Int × List Char) :=
    let (ds, rest) := (cs.takeWhile isDigit, cs.dropWhile isDigit)
    if ds.isEmpty then none
    else some ((ds.foldl (fun acc c => acc * base + toVal c) 0 : Nat), rest)
  readsUnsigned : List Char → Option (Int × List Char)
    | '0' :: x :: rest =>
      if x == 'x' || x == 'X' then
        digitsIn 16 (fun c => c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f'))
          (fun c => if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10)
          rest
      else if x == 'o' || x == 'O' then
        digitsIn 8 (fun c => '0' ≤ c && c ≤ '7') (fun c => c.toNat - '0'.toNat) rest
      else
        digitsIn 10 Char.isDigit (fun c => c.toNat - '0'.toNat) ('0' :: x :: rest)
    | cs => digitsIn 10 Char.isDigit (fun c => c.toNat - '0'.toNat) cs

def parseInt (s : String) : Option Int :=
  match parseIntAux s.toList with
  | some (n, []) => some n
  | _ => none

/-- Convert a codepoint to a character. Values outside `0..0x10FFFF` and
surrogate codepoints are rejected because Lean `Char` cannot represent them. -/
private def intToChar (range : Range) (prim : String) (values : List Value) (n : Int) :
    EvalM Char :=
  if n < 0 || n > 0x10FFFF || !(n.toNat.isValidChar) then
    throw (.invalidArguments range prim values)
  else
    pure (Char.ofNat n.toNat)

/-- Char at a codepoint index (`malgo_string_at`). -/
def stringAtImpl (range : Range) (i : Int64) (s : String) : EvalM Value :=
  let idx := i.toInt
  if idx ≥ 0 ∧ idx.toNat < s.length then
    match s.toList[idx.toNat]? with
    | some c => pure (.immediate (.char c))
    | none => throw (.invalidArguments range "malgo_string_at" [.immediate (.int64 i), .immediate (.string s)])
  else throw (.invalidArguments range "malgo_string_at" [.immediate (.int64 i), .immediate (.string s)])

/-! ## Primitive dispatch (`fetchPrimitive`) -/

def fetchPrimitive (range : Range) (name : String) (values : List Value) : EvalM Value := do
  if name == "malgo_unsafe_cast" then unaryPrim range name (fun _ v => pure v) values
  else if name.startsWith "malgo_add_" then binaryPrim range name addValue values
  else if name.startsWith "malgo_sub_" then binaryPrim range name subValue values
  else if name.startsWith "malgo_mul_" then binaryPrim range name mulValue values
  else if name.startsWith "malgo_div_" then binaryPrim range name divValue values
  else if name.startsWith "malgo_mod_" then binaryPrim range name modValue values
  else if name.startsWith "malgo_neg_" then unaryPrim range name negValue values
  else if name.startsWith "malgo_eq_" then binaryPrim range name eqValue values
  else if name.startsWith "malgo_ne_" then binaryPrim range name neValue values
  else if name.startsWith "malgo_lt_" then binaryPrim range name ltValue values
  else if name.startsWith "malgo_le_" then binaryPrim range name leValue values
  else if name.startsWith "malgo_gt_" then binaryPrim range name gtValue values
  else if name.startsWith "malgo_ge_" then binaryPrim range name geValue values
  else if name.startsWith "malgo_" && name.endsWith "to_string" then toStringPrim range name values
  else
    let h := (← read).handlers
    match name with
    | "malgo_print_string" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.string text) => do putTextTo h.stdout text; pure (.struct .tuple [])
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_newline" =>
      unaryPrim range name (fun _ _ => do h.stdout '\n'; pure (.struct .tuple [])) values
    | "malgo_print_char" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.char c) => do h.stdout c; pure (.struct .tuple [])
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_get_contents" =>
      unaryPrim range name (fun _ _ => do
        let cs ← readAllContents h []
        pure (.immediate (.string (String.ofList cs)))) values
    | "malgo_string_append" =>
      binaryPrim range name (fun _ a b => match a, b with
        | .immediate (.string a), .immediate (.string b) => pure (.immediate (.string (a ++ b)))
        | _, _ => throw (.invalidArguments range name [a, b])) values
    | "malgo_string_length" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.string s) => pure (.immediate (.int64 (Int64.ofNat s.length)))
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_string_at" =>
      binaryPrim range name (fun _ a b => match a, b with
        | .immediate (.int64 i), .immediate (.string s) => stringAtImpl range i s
        | _, _ => throw (.invalidArguments range name [a, b])) values
    | "malgo_string_cons" =>
      binaryPrim range name (fun _ a b => match a, b with
        | .immediate (.char c), .immediate (.string s) =>
          pure (.immediate (.string (String.ofList (c :: s.toList))))
        | _, _ => throw (.invalidArguments range name [a, b])) values
    | "malgo_substring" =>
      ternaryPrim range name (fun _ a b c => match a, b, c with
        | .immediate (.string s), .immediate (.int64 start), .immediate (.int64 e) =>
          let st := start.toInt.toNat
          let len := (e.toInt - start.toInt).toNat
          pure (.immediate (.string (String.ofList ((s.toList.drop st).take len))))
        | _, _, _ => throw (.invalidArguments range name [a, b, c])) values
    | "malgo_string_reverse" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.string s) => pure (.immediate (.string (String.ofList s.toList.reverse)))
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_print" =>
      unaryPrim range name (fun _ v => do
        putTextTo h.stdout (valueToText v); pure (.struct .tuple [])) values
    | "malgo_str_len" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.string s) => pure (.immediate (.int64 (Int64.ofNat s.length)))
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_str_at" =>
      binaryPrim range name (fun _ a b => match a, b with
        | .immediate (.string s), .immediate (.int64 i) => stringAtImpl range i s
        | _, _ => throw (.invalidArguments range name [a, b])) values
    | "malgo_str_sub" =>
      ternaryPrim range name (fun _ a b c => match a, b, c with
        | .immediate (.string s), .immediate (.int64 start), .immediate (.int64 len) =>
          pure (.immediate (.string (String.ofList ((s.toList.drop start.toInt.toNat).take len.toInt.toNat))))
        | _, _, _ => throw (.invalidArguments range name [a, b, c])) values
    | "malgo_str_to_int" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.string s) =>
          match parseInt s with
          | some n => pure (.immediate (.int64 (Int64.ofInt n)))
          | none => throw (.invalidArguments range name [v])
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_int_to_str" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.int64 n) => pure (.immediate (.string (toString n.toInt)))
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_rune_to_str" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.char c) => pure (.immediate (.string (String.singleton c)))
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_int_to_rune" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.int64 n) => do pure (.immediate (.char (← intToChar range name [v] n.toInt)))
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_rune_to_int" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.char c) => pure (.immediate (.int64 (Int64.ofNat c.toNat)))
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_is_digit" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.char c) => pure (boolI32 c.isDigit)
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_is_lower" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.char c) => pure (boolI32 c.isLower)
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_is_upper" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.char c) => pure (boolI32 c.isUpper)
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_is_alphanum" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.char c) => pure (boolI32 c.isAlphanum)
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_char_ord" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.char c) => pure (.immediate (.int32 (Int32.ofNat c.toNat)))
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_int32_t_to_char" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.int32 n) => do pure (.immediate (.char (← intToChar range name [v] n.toInt)))
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_read_file" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.string path) => do
          let contents ← IO.FS.readFile (System.FilePath.mk path)
          pure (.immediate (.string contents))
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_write_file" =>
      binaryPrim range name (fun _ a b => match a, b with
        | .immediate (.string path), .immediate (.string content) => do
          IO.FS.writeFile (System.FilePath.mk path) content
          pure (.struct .tuple [])
        | _, _ => throw (.invalidArguments range name [a, b])) values
    | "malgo_get_line" =>
      unaryPrim range name (fun _ _ => do
        let cs ← readLineChars h []
        pure (.immediate (.string (String.ofList cs)))) values
    | "malgo_get_args" =>
      unaryPrim range name (fun _ _ =>
        pure (.immediate (.string (String.intercalate "\n" h.arguments)))) values
    | "malgo_panic" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.string message) => throw (.panic message)
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_exit_success" =>
      unaryPrim range name (fun _ _ => throw .exitSuccess) values
    | "malgo_exit_with_code" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.int32 code) => throw (.exitWith code)
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_has_env" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.string name) => do
          let value ← IO.getEnv name
          pure (boolI32 value.isSome)
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_get_env" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.string name) => do
          let value ← IO.getEnv name
          pure (.immediate (.string (value.getD "")))
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_stderr_string" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.string text) => do putTextTo h.stderr text; pure (.struct .tuple [])
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_run_process" =>
      binaryPrim range name (fun _ a b => match a, b with
        | .immediate (.string cmd), .immediate (.string argsBlob) => do
          let args := splitNulTerminated argsBlob
          let result ← IO.Process.output { cmd, args := args.toArray }
          pure (.struct .tuple
            [ boxInt32 (Int32.ofNat result.exitCode.toNat),
              boxString result.stdout,
              boxString result.stderr ])
        | _, _ => throw (.invalidArguments range name [a, b])) values
    | "malgo_string_to_int32" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.string s) =>
          match parseInt s with
          | some n => pure (.immediate (.int32 (Int32.ofInt n)))
          | none => throw (.invalidArguments range name [v])
        | _ => throw (.invalidArguments range name [v])) values
    | "malgo_string_to_int64" =>
      unaryPrim range name (fun _ v => match v with
        | .immediate (.string s) =>
          match parseInt s with
          | some n => pure (.immediate (.int64 (Int64.ofInt n)))
          | none => throw (.invalidArguments range name [v])
        | _ => throw (.invalidArguments range name [v])) values
    | _ => throw (.primitiveNotImplemented range name values)

/-! ## The evaluator -/

mutual

partial def jump (env : Env) (range : Range) (name : Name) (value : Value) : EvalM Unit := do
  match ← lookupEnv env range name with
  | .consumer k => applyConsumerK k value
  | _ => throw (.expectConsumer range value)

partial def applyConsumerK : ConsumerK → Value → EvalM Unit
  | .run env k, value => evalConsumer env k value
  | .writeSlot slot, value => storeSet slot value
  | .writeSlotOpt slot, value => storeSet slot value
  -- Reached only when BigStepEval's `matchExpand` (shared `matchPat`) drives
  -- this small-step evalStatement over a big-step record env; drive the
  -- consumer for its effects. The captured slot is irrelevant on that path
  -- (nothing reads it), so the two evaluators stay observationally equal.
  | .bigStep _ env k, value => evalConsumer env k value

partial def evalStatement (env : Env) : JStatement → EvalM Unit
  | .cut (.mu _ name stmt) consumer => do
    let consumerValue ← lookupEnv env (jstmtRange stmt) consumer
    evalStatement (extendEnv name consumerValue env) stmt
  | .cut producer consumer => do
    let value ← evalProducer env producer
    jump env (jprodRange producer) consumer value
  | .join _ label consumer statement => do
    let value := Value.consumer (.run env consumer)
    evalStatement (extendEnv label value env) statement
  | .primitive range name producers consumer => do
    let vals ← producers.mapM (evalProducer env)
    let result ← fetchPrimitive range name vals
    jump env range consumer result
  | .invoke range name consumer => do
    let (ret, statement) ← lookupToplevel range name
    let covalue ← lookupEnv env range consumer
    evalStatement (extendEnv ret covalue env) statement
  | .externalCall range name producers consumer => do
    let vals ← producers.mapM (evalProducer env)
    let result ← fetchPrimitive range name vals
    jump env range consumer result
  | .binOp range op lhs rhs consumer => do
    let l ← evalProducer env lhs
    let r ← evalProducer env rhs
    let result ← fetchPrimitive range op [l, r]
    jump env range consumer result
  | .ifz _ cond thenB elseB => do
    let c ← evalProducer env cond
    if isZeroValue c then evalStatement env thenB else evalStatement env elseB

partial def evalProducer (env : Env) : JProducer → EvalM Value
  | .var range name => lookupEnv env range name
  | .literal _ literal => pure (.immediate literal)
  | .construct range tag producers consumers => do
    let ps ← producers.mapM (evalProducer env)
    let cs ← consumers.mapM (lookupEnv env range)
    pure (.struct tag (ps ++ cs))
  | .lambda _ parameters statement => pure (.function env parameters statement)
  | .object _ fields => pure (.record env fields)
  | .mu _ name stmt => do
    let slot ← freshSlot
    storeSet slot (.struct .tuple [])
    evalStatement (extendEnv name (.consumer (.writeSlot slot)) env) stmt
    return (← storeGet? slot).getD (.struct .tuple [])

partial def evalConsumer (env : Env) : JConsumer → Value → EvalM Unit
  | .label range label, given => do
    match ← lookupEnv env range label with
    | .consumer k => applyConsumerK k given
    | covalue => throw (.expectConsumer range covalue)
  | .apply range producers consumers, given => do
    let ps ← producers.mapM (evalProducer env)
    let cs ← consumers.mapM (lookupEnv env range)
    match given with
    | .function fenv parameters statement =>
      evalStatement (extendEnv' (parameters.zip (ps ++ cs)) fenv) statement
    | .consumer k =>
      -- Applying a captured continuation (`goto(v, k)`): abortive jump.
      -- The return consumer in `consumers` is discarded.
      match ps with
      | [value] => applyConsumerK k value
      | _ => throw (.expectFunction range given)
    | _ => throw (.expectFunction range given)
  | .project range field consumer, given => do
    let covalue ← lookupEnv env range consumer
    match given with
    | .record renv fields =>
      match lookupField field fields with
      | some (name, statement) => evalStatement (extendEnv name covalue renv) statement
      | none => throw (.noSuchField range field given)
    | _ => throw (.expectRecord range given)
  | .«then» _ name statement, given =>
    evalStatement (extendEnv name given env) statement
  | .finish _, _ => pure ()
  | .select range branches, given => selectGo env range given branches

partial def selectGo (env : Env) (range : Range) (given : Value) : List JBranch → EvalM Unit
  | [] => throw (.noMatch range given)
  | .branch _ pattern statement :: rest => do
    match ← matchPat env pattern given with
    | some bindings => evalStatement (extendEnv' bindings env) statement
    | none => selectGo env range given rest

partial def matchPat (env : Env) : Pattern → Value → EvalM (Option (List (Name × Value)))
  | .pvar _ name, value => pure (some [(name, value)])
  | .pliteral _ lit, .immediate lit' => pure (if lit == lit' then some [] else none)
  | .destruct _ tag pats, .struct tag' values =>
    if tag == tag' then matchMany env pats values else pure none
  | .expand _ patterns, .record renv fields =>
    matchExpand renv (intersectFields patterns fields)
  | _, _ => pure none

partial def matchMany (env : Env) : List Pattern → List Value → EvalM (Option (List (Name × Value)))
  | [], [] => pure (some [])
  | p :: ps, v :: vs => do
    match ← matchPat env p v with
    | none => pure none
    | some bindings =>
      match ← matchMany env ps vs with
      | none => pure none
      | some rest => pure (some (bindings ++ rest))
  | _, _ => pure none

partial def matchExpand (renv : Env) :
    List (String × Pattern × Name × JStatement) → EvalM (Option (List (Name × Value)))
  | [] => pure (some [])
  | (_, pattern, retName, statement) :: rest => do
    let slot ← freshSlot
    evalStatement (extendEnv retName (.consumer (.writeSlotOpt slot)) renv) statement
    match ← storeGet? slot with
    | none => pure none
    | some v =>
      match ← matchPat renv pattern v with
      | none => pure none
      | some bindings =>
        match ← matchExpand renv rest with
        | none => pure none
        | some restB => pure (some (bindings ++ restB))

end

/-! ## Link-time environment-key interning -/

/-- Collect every `Id` that can be bound or looked up in a Join program. -/
private partial def collectPattern (p : Pattern) (acc : Std.TreeSet Name) : Std.TreeSet Name :=
  match p with
  | .pvar _ n => acc.insert n
  | .pliteral .. => acc
  | .destruct _ _ ps => ps.foldl (fun a p => collectPattern p a) acc
  | .expand _ fields => fields.foldl (fun a (_, p) => collectPattern p a) acc

mutual

private partial def collectProducer (p : JProducer) (acc : Std.TreeSet Name) : Std.TreeSet Name :=
  match p with
  | .var _ n => acc.insert n
  | .literal .. => acc
  | .construct _ _ ps cs => cs.foldl (fun a n => a.insert n) (ps.foldl (fun a p => collectProducer p a) acc)
  | .lambda _ names s => collectStatement s (names.foldl (fun a n => a.insert n) acc)
  | .object _ fields => fields.foldl (fun a (_, n, s) => collectStatement s (a.insert n)) acc
  | .mu _ n s => collectStatement s (acc.insert n)

private partial def collectConsumer (c : JConsumer) (acc : Std.TreeSet Name) : Std.TreeSet Name :=
  match c with
  | .label _ n => acc.insert n
  | .apply _ ps cs => cs.foldl (fun a n => a.insert n) (ps.foldl (fun a p => collectProducer p a) acc)
  | .project _ _ ret => acc.insert ret
  | .«then» _ n s => collectStatement s (acc.insert n)
  | .finish _ => acc
  | .select _ branches => branches.foldl (fun a b => collectBranch b a) acc

private partial def collectStatement (s : JStatement) (acc : Std.TreeSet Name) : Std.TreeSet Name :=
  match s with
  | .cut p c => (collectProducer p acc).insert c
  | .join _ n c s => collectStatement s (collectConsumer c (acc.insert n))
  | .primitive _ _ ps ret => (ps.foldl (fun a p => collectProducer p a) acc).insert ret
  | .invoke _ n ret => (acc.insert n).insert ret
  | .externalCall _ _ ps ret => (ps.foldl (fun a p => collectProducer p a) acc).insert ret
  | .binOp _ _ l r ret => (collectProducer r (collectProducer l acc)).insert ret
  | .ifz _ cond t e => collectStatement e (collectStatement t (collectProducer cond acc))

private partial def collectBranch (b : JBranch) (acc : Std.TreeSet Name) : Std.TreeSet Name :=
  match b with
  | .branch _ pat s => collectStatement s (collectPattern pat acc)

end

/-- Intern all internal/temporal `Id`s in a linked program to dense keys,
sorted by `Id` so the assignment is deterministic. -/
def buildEnvKeys (program : JProgram) (extra : Name) : Std.TreeMap Name Nat :=
  let names := program.definitions.foldl (fun acc d =>
    collectStatement d.body (acc.insert d.ret |>.insert d.name)) (Std.TreeSet.empty.insert extra)
  names.toList.zipIdx.foldl (fun m (n, i) => m.insert n i) {}

/-! ## Program entry -/

/-- `evalProgram`/`EvalPass.runPassImpl`. Locates `main` among the
toplevels (ascending name order),
mints the single `finish` continuation, and runs the interpreter, bridging
`EvalError` into `CompileError`.

The synthetic entry statement is:
`Join finish (Finish) (Join return (Apply [Construct Tuple [] []] [finish]) body)`.

Returns the process exit code the CLI should use (0 on normal completion or
`malgo_exit_success`, the given code on `malgo_exit_with_code`) rather than
`Unit`, so `Driver.compileAndEval` can thread it through as the real exit
status instead of hardcoding 0. -/
def evalProgram (moduleName : ModuleName) (handlers : Handlers) (program : JProgram) :
    MalgoM UInt32 := do
  let toplevels : Toplevels :=
    program.definitions.foldl (fun m d => m.insert d.name (d.ret, d.body)) {}
  match toplevels.toList.find? (fun (k, _) => k.name == "main") with
  | none => pure 0  -- No main function
  | some (_, (ret, statement)) => do
    let finish ← withUniqScope s!"Eval/{moduleName.digest}" do
      newTemporalId moduleName "finish"
    let slots ← IO.mkRef (∅ : Std.HashMap Nat Value)
    let nextSlot ← IO.mkRef 0
    let ctx : EvalCtx := { slots, nextSlot, handlers, toplevels }
    let r := jstmtRange statement
    let entry : JStatement :=
      .join r finish (.finish r)
        (.join r ret (.apply r [.construct r .tuple [] []] [finish]) statement)
    let keys := buildEnvKeys program finish
    let result ← MalgoM.io (((evalStatement (emptyEnv keys) entry).run ctx).run)
    match result with
    | .ok () => pure 0
    | .error .exitSuccess => pure 0  -- malgo_exit_success: clean termination
    | .error (.exitWith code) => pure code.toUInt32  -- malgo_exit_with_code
    | .error e => throw { passName := "Eval", message := e.render, range? := e.rangeOf }

end Malgo.Sequent.Eval
