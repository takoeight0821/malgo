-- Core types and compiler utilities
import Malgo.Core.Prelude
import Malgo.Core.Path
import Malgo.Core.SExpr
import Malgo.Core.Module
import Malgo.Core.Features
import Malgo.Core.Monad
import Malgo.Core.Pass
import Malgo.Core.Id
import Malgo.Core.Interface

-- Syntax and frontend passes
import Malgo.Data.Graph
import Malgo.Data.ShowFloat
import Malgo.Syntax.Extension
import Malgo.Syntax.Ast
import Malgo.Parser.Prim
import Malgo.Parser.CStyle
import Malgo.Parser.Pass
import Malgo.Rename.RnEnv
import Malgo.Rename.RnState
import Malgo.Rename.Pass
import Malgo.Elaborate.Pass

-- Sequent intermediate representations and lowering passes
import Malgo.Sequent.Fun
import Malgo.Sequent.Core.Common
import Malgo.Sequent.Core.Full
import Malgo.Sequent.Core.Flat
import Malgo.Sequent.Core.Join
import Malgo.Sequent.Core.Normalize
import Malgo.Sequent.Core.Escape
import Malgo.Sequent.ToFun
import Malgo.Sequent.SaturateCtor
import Malgo.Sequent.ReuseSpecialize
import Malgo.Sequent.ToCore
import Malgo.Sequent.Core.Json
import Malgo.Sequent.Eval
import Malgo.Sequent.BigStepEval

-- Type inference and query engine
import Malgo.Infer.Constraint
import Malgo.Infer.Unify
import Malgo.Infer.Pass
import Malgo.Query
import Malgo.Query.Engine

-- Code generation backends
import Malgo.Backend.Scheme
import Malgo.Backend.Zig.Ir
import Malgo.Backend.Zig.Stage
import Malgo.Backend.Zig.ClosureConv
import Malgo.Backend.Zig.Peephole
import Malgo.Backend.Zig.Perceus
import Malgo.Backend.Zig.Reuse
import Malgo.Backend.Zig.Runtime
import Malgo.Backend.Zig.Toolchain
import Malgo.Backend.Zig.RcCheck
import Malgo.Backend.Zig.Emit
import Malgo.Backend.Zig
import Malgo.Backend.OptMode
import Malgo.Backend.Go.Runtime
import Malgo.Backend.Go
import Malgo.Backend.Go.Toolchain

-- Diagnostics and debugging
import Malgo.Lint.Diagnostic
import Malgo.Lint.Traversal
import Malgo.Lint.Rule
import Malgo.Lint.Rules
import Malgo.Lint.Pass
import Malgo.Driver
import Malgo.Debug.DiffView
import Malgo.Debug.PrettyIR
import Malgo.Debug.Fingerprint
import Malgo.Debug.Pipeline
import Malgo.Debug.MetPage
import Malgo.Debug.Doc
