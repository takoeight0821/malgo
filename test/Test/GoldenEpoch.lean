import Malgo.Driver
import Malgo.Query
import Malgo.Query.Engine
import Malgo.Sequent.Eval

/-! Canonical corpus manifest for the golden-epoch differential check
(#522).

`emitManifest` compiles every testcase, every example, and the two
runtime modules through Parse → Rename → Elaborate → Infer → ToFun →
ToCore → Flat → Join (plus Eval for the testcases the eval harness
supports) and prints one line per case/stage:

    <case>\t<stage>\t<escaped canonical text>

The canonical text is the stage's `sShow` dump with layout whitespace
collapsed and internal/temporal identifiers alpha-renamed by first
occurrence (`#Mod.name_origin` / `$Mod.name_origin` become `#0`, `$1`,
…), so uniq assignment and pretty-printing layout do not register as
changes. `scripts/golden-epoch.py` hashes these lines into per-stage
digests and a Merkle-style root; the root and epoch live in
`golden_version.txt`, and epoch changes are logged in
`golden_log.txt`.

Infer is driven through the query engine (`fetchInferredModule`, with
`malgo2025` on, mirroring the infer gate) and pinned as the exported
type environment. There is no Refine pass in the current pipeline, so
there is no refine stage to pin. Examples and runtime modules get no
Eval stage: several perform IO or read the environment, and their
observable behaviour is already pinned where it matters (the Forth
gate, cli-gate, go-golden). -/

namespace Malgo.Test.GoldenEpoch

open Malgo

private def flag : Flag :=
  { target := .eval, evalMode := .smallStep, useInfer := false, programArgs := [] }

private def inferFlag : Flag := { flag with useInfer := true }

private def malgo2025 : FeatureFlags := FeatureFlags.ofList [.malgo2025]

/-! ## Canonicalisation -/

private def isIdChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '/' || c == '-'

/-- Alpha-rename internal/temporal identifier tokens (`#…`/`$…` atoms
containing a `.`, as produced by `Id`'s `ToSExpr`) and inference
metavariables (`_t123`) by first occurrence, and collapse layout
whitespace outside string literals. String contents are preserved
byte-for-byte. -/
def canonicalize (s : String) : String := Id.run do
  let mut out : Array Char := #[]
  let mut names : Std.HashMap String String := {}
  let mut next := 0
  let mut inString := false
  let mut escaped := false
  let mut pendingSpace := false
  let chars := s.toList.toArray
  let mut i := 0
  while i < chars.size do
    let c := chars[i]!
    if inString then
      out := out.push c
      if escaped then escaped := false
      else if c == '\\' then escaped := true
      else if c == '"' then inString := false
      i := i + 1
    else if c == '"' then
      if pendingSpace && !out.isEmpty then out := out.push ' '
      pendingSpace := false
      inString := true
      out := out.push c
      i := i + 1
    else if c.isWhitespace then
      pendingSpace := true
      i := i + 1
    else if (c == '#' || c == '$') && i + 1 < chars.size && isIdChar chars[i + 1]! then
      -- Consume the whole identifier token.
      let mut j := i + 1
      while j < chars.size && isIdChar chars[j]! do
        j := j + 1
      let token := String.ofList (chars.extract i j).toList
      if pendingSpace && !out.isEmpty then out := out.push ' '
      pendingSpace := false
      if token.contains '.' then
        match names.get? token with
        | some renamed => out := out ++ renamed.toList.toArray
        | none =>
          let renamed := s!"{c}{next}"
          next := next + 1
          names := names.insert token renamed
          out := out ++ renamed.toList.toArray
      else
        out := out ++ token.toList.toArray
      i := j
    else if c == '_' && i + 2 < chars.size && chars[i + 1]! == 't' && chars[i + 2]!.isDigit then
      let mut j := i + 2
      while j < chars.size && chars[j]!.isDigit do
        j := j + 1
      let token := String.ofList (chars.extract i j).toList
      if pendingSpace && !out.isEmpty then out := out.push ' '
      pendingSpace := false
      match names.get? token with
      | some renamed => out := out ++ renamed.toList.toArray
      | none =>
        let renamed := s!"_t{next}"
        next := next + 1
        names := names.insert token renamed
        out := out ++ renamed.toList.toArray
      i := j
    else
      if pendingSpace && !out.isEmpty then out := out.push ' '
      pendingSpace := false
      out := out.push c
      i := i + 1
  return String.ofList out.toList

#guard canonicalize "(cut $Fib.x_0 (var $Fib.x_0 $Fib.y_1))" == "(cut $0 (var $0 $1))"
#guard canonicalize "(a   \"x  y\"  b)" == "(a \"x  y\" b)"
#guard canonicalize "#tag (apply #Mod.f_0)" == "#tag (apply #0)"

/-- Escape canonical text for one manifest line. -/
def escape (s : String) : String :=
  s.replace "\\" "\\\\" |>.replace "\n" "\\n" |>.replace "\t" "\\t" |>.replace "\r" "\\r"

/-! ## Corpus -/

structure CorpusCase where
  id : String
  path : System.FilePath
  eval : Bool

private def enumerateMlg (dir : System.FilePath) : IO (List String) := do
  let entries ← dir.readDir
  let names := entries.toList.filterMap fun e =>
    if e.fileName.endsWith ".mlg" then (System.FilePath.mk e.fileName).fileStem else none
  return (names.toArray.qsort (· < ·)).toList

/-- Testcases the eval harness cannot run (mirrors
`Malgo.Test.evalHarnessUnsupported` in `Test.Main`; kept in sync by
hand because that list lives in the driver module). -/
private def evalUnsupported : List String :=
  ["TaggedRecordCrossModuleUse", "TaggedRecordDiamondUse", "Panic", "CondPanic", "PanicNamedImport"]

def corpus : IO (List CorpusCase) := do
  let testcases ← enumerateMlg "test/testcases/malgo"
  let examples ← enumerateMlg "examples/malgo"
  return ([ { id := "runtime/Builtin", path := "runtime/malgo/Builtin.mlg", eval := false },
      { id := "runtime/Prelude", path := "runtime/malgo/Prelude.mlg", eval := false } ]
    ++ testcases.map (fun n =>
        { id := s!"testcase/{n}", path := s!"test/testcases/malgo/{n}.mlg",
          eval := !evalUnsupported.contains n })
    ++ examples.map (fun n =>
        { id := s!"example/{n}", path := s!"examples/malgo/{n}.mlg", eval := false }))

/-! ## Per-case pipeline -/

initialize prebuiltRef : IO.Ref (Option (Std.TreeMap ModuleName Malgo.Rename.Interface)) ←
  IO.mkRef none

private def getPrebuilt : IO (Std.TreeMap ModuleName Malgo.Rename.Interface) := do
  match ← prebuiltRef.get with
  | some c => return c
  | none =>
    let ws ← Workspace.setup
    let cache ← IO.mkRef ({} : Std.TreeMap ModuleName Malgo.Rename.Interface)
    MalgoM.run flag {} (Malgo.Driver.prebuildInterface ws cache "runtime/malgo/Builtin.mlg")
    MalgoM.run flag {} (Malgo.Driver.prebuildInterface ws cache "runtime/malgo/Prelude.mlg")
    let c ← cache.get
    prebuiltRef.set (some c)
    return c

structure CaseResult where
  stages : List (String × String)
  moduleName : Option ModuleName
  join : Option Malgo.Sequent.Core.Join.Program

/-- Compile one case through every stage, capturing each stage's dump.
A failure pins the error text for that stage and every later stage. -/
private def compileCase (path : System.FilePath) : IO CaseResult := do
  let stageNames := ["parse", "rename", "elaborate", "tofun", "core", "flat", "join"]
  try
    let ws ← Workspace.setup
    let cache ← IO.mkRef (← getPrebuilt)
    MalgoM.run flag malgo2025 do
      let text ← IO.FS.readFile path
      match ← Malgo.Parser.pass ws path text with
      | (.error e, _) =>
        let msg := s!"ERROR: {e.render}"
        return { stages := stageNames.map (·, msg), moduleName := none, join := none }
      | (.ok parsed, _) =>
        let (renamed, _) ←
          Malgo.Rename.pass (Malgo.Driver.loadInterface ws cache)
            (parsed, Malgo.Rename.genBuiltinRnEnv)
        let mn := renamed.moduleName
        let elaborated ← Malgo.Elaborate.pass mn renamed.moduleDefinition
        let fn ← Malgo.Sequent.ToFun.pass mn elaborated
        let core ← Malgo.Sequent.ToCore.toCore mn fn
        let flat ← Malgo.Sequent.Core.Flat.flatProgram mn core
        let joined ← Malgo.Sequent.Core.Join.joinProgram mn flat
        let stages : List (String × String) :=
          [ ("parse", sShow parsed), ("rename", sShow renamed),
            ("elaborate", sShow elaborated), ("tofun", sShow fn),
            ("core", sShow core), ("flat", sShow flat), ("join", sShow joined) ]
        return { stages, moduleName := some mn, join := some joined }
  catch e =>
    let msg := s!"ERROR: {toString e}"
    return { stages := stageNames.map (·, msg), moduleName := none, join := none }

/-! ## Infer stage (query engine, shared DB so Builtin/Prelude infer once) -/

private def seedParsed (ws : Workspace) (db : Malgo.Query.QueryDB) (path : System.FilePath) :
    MalgoM (Malgo.Syntax.Module .parse) := do
  let text ← MalgoM.io (IO.FS.readFile path)
  match ← Malgo.Parser.pass ws path text with
  | (.error e, _) =>
    throw ({ passName := "Parser", message := e.render, range? := none } : CompileError)
  | (.ok parsed, flags) =>
    addFeatures flags
    MalgoM.io (db.cacheParsedModule.modify (·.insert parsed.moduleName parsed))
    return parsed

private def inferStage (ws : Workspace) (db : Malgo.Query.QueryDB)
    (path : System.FilePath) : IO String := do
  try
    MalgoM.run inferFlag malgo2025 do
      ws.registerModule (.moduleName "Builtin")
        (← ws.parseArtifactPathFromPwd "runtime/malgo/Builtin.mlg")
      ws.registerModule (.moduleName "Prelude")
        (← ws.parseArtifactPathFromPwd "runtime/malgo/Prelude.mlg")
      let parsed ← seedParsed ws db path
      let env ← Malgo.Query.Engine.fetchInferredModule ws db parsed.moduleName
      let entries := env.toList.map fun (id, scheme) =>
        (id.toText, s!"{id.toText} = {repr scheme}")
      let sorted := (entries.toArray.qsort (fun a b => a.1 < b.1)).toList
      return String.intercalate "\n" (sorted.map (·.2))
  catch e => return s!"ERROR: {toString e}"

/-! ## Eval stage -/

private def evalStage (builtin prel : Malgo.Sequent.Core.Join.Program)
    (result : CaseResult) : IO String := do
  match result.moduleName, result.join with
  | some mn, some joined =>
    try
      let linked := Malgo.Driver.linkPrograms [builtin, prel, joined]
      let (handlers, outRef) ← Malgo.Sequent.Eval.Handlers.buffered "Hello\n"
      let _ ← MalgoM.run flag {} (Malgo.Sequent.Eval.evalProgram mn handlers linked)
      outRef.get
    catch e => return s!"ERROR: {toString e}"
  | _, _ => return "ERROR: no join program"

/-! ## Manifest emission -/

/-- Print the canonical corpus manifest to stdout, one
`case<TAB>stage<TAB>escaped-canonical-text` line per case/stage, in
deterministic (corpus, stage) order. -/
def emitManifest : IO UInt32 := do
  let cases ← corpus
  let ws ← Workspace.setup
  let db ← Malgo.Query.newQueryDB
  -- Runtime joins first: the eval stage links against them.
  let builtinResult ← compileCase "runtime/malgo/Builtin.mlg"
  let preludeResult ← compileCase "runtime/malgo/Prelude.mlg"
  let builtinJoin := builtinResult.join.getD { definitions := [], dependencies := [] }
  let preludeJoin := preludeResult.join.getD { definitions := [], dependencies := [] }
  for c in cases do
    let result ←
      if c.id == "runtime/Builtin" then pure builtinResult
      else if c.id == "runtime/Prelude" then pure preludeResult
      else compileCase c.path
    let infer ← inferStage ws db c.path
    let mut stages := result.stages
    -- Insert infer after elaborate, matching pipeline order.
    stages := stages.take 3 ++ [("infer", infer)] ++ stages.drop 3
    if c.eval then
      stages := stages ++ [("eval", ← evalStage builtinJoin preludeJoin result)]
    for (stage, text) in stages do
      IO.println s!"{c.id}\t{stage}\t{escape (canonicalize text)}"
  return 0

end Malgo.Test.GoldenEpoch
