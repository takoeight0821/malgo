# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What is Malgo?

Malgo is a statically typed functional programming language with an interpreter and a Go backend, written in Lean 4. Source files use the `.mlg` extension.

## Build, Test, and Development Commands

```bash
mise run setup            # Install elan (toolchain pinned by lean-toolchain)
mise run build            # lake build
mise run test             # Run the test suite
mise run test -- --match Parser   # Run cases matching "Parser"
mise run test -- --update # Regenerate golden outputs in place
mise run exec -- eval examples/malgo/Hello.mlg
```

The compiler lands at `.lake/build/bin/malgo`.

## Project Structure

- `Malgo/` - the compiler (modules `Malgo.*`)
- `Malgo/Core/` - compiler-wide types and utilities
- `Malgo/Syntax/` - the phase-indexed surface AST and syntax extensions
- `Malgo/Parser/` - source parsing and parser passes
- `Malgo/Rename/` - name resolution and rename state
- `Malgo/Elaborate/` - codata elaboration passes
- `Malgo/Infer/` - constraint-based type inference
- `Malgo/Sequent/` - functional, core, flat, and join intermediate representations
- `Malgo/Query.lean` and `Malgo/Query/` - query database and memoized compilation engine
- `Malgo/Backend/` - Go code generation
- `Malgo/Lint/` - linter rules, traversal, and diagnostics
- `Malgo/Debug/` - IR debugging and fingerprint utilities
- `Malgo/Cli.lean` - CLI argument parsing and command dispatch
- `Malgo/Debug/Fingerprint.lean` - IR fingerprints used by debugging and tests
- `Main.lean` - thin executable entry point for the CLI
- `test/Test/Main.lean` - the whole test suite: golden cases plus the
  non-golden gates (infer, ir-invariants, parser-surface, panic-gate,
  primitive-coverage)
- `test/fixtures/malgo/` - focused Malgo inputs for compiler checks
- `runtime/malgo/` - Malgo runtime/stdlib (`Builtin.mlg`, `Prelude.mlg`)
- `runtime/go/runtime.go` - the Go backend's runtime
- `examples/malgo/` - Sample `.mlg` programs
- `test/testcases/` - Shared backend and self-hosting test corpus
- `.golden/` - Golden test outputs

## Compilation Pipeline Architecture

The pipeline is orchestrated in `Malgo/Driver.lean`:

```
Source (.mlg)
    ↓
ParserPass → RenamePass → [InferPass] → [RefinePass]
    ↓
ToFunPass → ToCorePass → FlatPass → JoinPass
    ↓
EvalPass (Interpreter) | GoPass (--target go / malgo compile --target go)
```

**Note**: InferPass and RefinePass can be skipped for fast evaluation without type checking.

The compiler currently has no optimization passes; a clean pipeline is kept
so optimizations can be reintroduced incrementally and measured.

### Go Backend (native executables)

`malgo compile --target go SOURCE [-o OUT] [--opt ...]` compiles via Go to a
native executable (Go pinned in `mise.toml`). There is no intermediate IR and
no closure conversion: `Malgo.Backend.Go.compileToGo` lowers Join IR straight
to Go text, which is the whole backend.

```
Join IR → Normalize (Mu/Label elimination) → Go text → go build
```

Go has real closures and a GC, so no ANF, lambda lifting, captures array,
reference counting, or leak check is needed.

- Values: every concrete type in a `Value` is one machine word (`*Int32`,
  `*Str`, `Fn`, …) so putting one into the interface never allocates; a bare
  `string` would be two words and allocate on every conversion. Small
  `int32`s (`-128..1024`) are interned so they cost no allocation.
- The backend is CPS with a trampoline: a generated function returns an
  `Action`, and `run` dispatches it in a loop. Go has no guaranteed tail calls,
  so keeping calls in the trampoline is what keeps the native stack flat.
- `Str` caches its codepoint length and an all-ASCII flag — two scalars, so
  no extra allocation.
- A generated function takes two positional `Value` parameters, not an
  `args []Value` slice: no slice header per dispatch and no bounds check per
  argument. `Action` carries the same two slots and no argument count, since
  each function knows its own arity.
- **Record fields are an ascending `[]NamedField` slice, never a map.** Go
  randomizes map iteration order, so a map would make output nondeterministic.
- `forceField` (a nested `run`) is the only place native stack grows with
  nesting. It is reached from `Pattern.expand` alone; `Consumer.project` is a
  terminator and needs none.
- Toolchain: `GOTOOLCHAIN=local` plus an old `go` directive in the generated
  `go.mod`, so a build never downloads a toolchain; the program imports only
  the standard library, so nothing is fetched. The generated source is left at
  `OUT.go` for inspection.
- Gates: `bash scripts/go-golden.sh` (every interpreter golden case, plus a panic gate),
  `bash scripts/go-deep-recursion.sh`, and `bash scripts/json-check.sh`. The
  deep-recursion gate checks that the trampoline keeps the native stack flat.
- **After editing `runtime/go/runtime.go`, run `mise run bust-runtime`** —
  Lake does not reliably track the `include_str` that embeds it, so `lake
  build` can report success while the binary keeps emitting the previous
  runtime text. CI also does this unconditionally in `lean-go-golden`,
  `lean-selfhost`, and `l2-build`.
- Primitive coverage is checked mechanically: the `primitive-coverage` gate
  greps the embedded runtime for `func <name>(`, so a missing primitive fails
  the test suite rather than only a golden diff. This works because the Go
  runtime names each function after the `foreign import` it serves.
- The interpreter (`Malgo.Sequent.Eval`) is the semantic oracle: any observable
  divergence in the Go backend is a bug, matched against `Eval.lean`.

### Intermediate Representations

All under `Malgo/`.

| IR | Module | Purpose |
|----|--------|---------|
| Fun IR | `Sequent/Fun.lean` | Functional, close to AST |
| Core IR | `Sequent/Core/Full.lean` | Sequent calculus, explicit control |
| Flat IR | `Sequent/Core/Flat.lean` | No nested computations |
| Join IR | `Sequent/Core/Join.lean` | Normalized, explicit join points (final) |

### Key Modules

- `Malgo.Driver` - Pipeline orchestration
- `Malgo.Syntax.Ast` - Phase-indexed AST
- `Malgo.Core.Pass` - Compiler pass abstraction
- `Malgo.Parser.*` - Parsing (CStyle grammar; the historical Regular-syntax parser was removed)
- `Malgo.Rename.*` - Name resolution and desugaring
- `Malgo.Sequent.Eval` - Interpreter for Join IR
- `Malgo.Core.Monad` - `MalgoM`, the compiler's monad (`ReaderT Ctx (EIO CompileError)`)
- `Malgo.Core.Features` - Feature flag system

## Self-Hosting Levels

Malgo has two self-hosting levels:

| Level | Description | Script | CI job(s) |
|-------|-------------|--------|--------|
| Level 1 | The Malgo evaluator written in Malgo (`runtime/malgo/compiler/`) evaluates arbitrary Malgo programs | `scripts/selfhost-golden.sh` | `lean-selfhost` |
| Level 2 | Level 1 evaluator evaluates `Main.mlg` which evaluates a Malgo program (metacircular interpreter) | `scripts/selfhost-level2.sh` | `l2-build` + `l2-case` (matrix) |

**Level 2 runs all five cases on master pushes and manual dispatches, and one case
(`Fib`) on a pull request that touches the Go backend, `runtime/go/`,
`runtime/malgo/`, the L2 harness, or `lean.yml`** — the inputs Level 2 has that
Level 1 does not. `LEAN_SELFHOST_L2=1` in `ci-gates.env` is the kill switch;
the `l2` step of the `gates` job decides the rest and publishes it as
`l2Run`/`l2Cases`. To keep every CI job under 10 minutes, `l2-build` compiles
the evaluator once (~3 min) and uploads it as an artifact, and `l2-case` runs
one case per job from that artifact, each on its own runner.

Level 1 and Level 2 both run on the **Go backend**: `Main.mlg` is compiled to
a native binary with `malgo compile --target go --opt release-fast` and that
binary is the evaluator. `selfhost-golden.sh` always uses Go (with explicit
`--target go`).

```bash
# Level 1: ./malgoc <testcase.mlg>
bash scripts/selfhost-golden.sh

# Level 2: ./malgoc runtime/malgo/compiler/Main.mlg <testcase.mlg>
# In level 2, the inner Main.mlg's applyBuiltin "getRawArgs" drops the first
# arg (which is Main.mlg's own path) so that the inner sees only the test case
# argument. parseIntString32/64 are added to the inner evaluator's makeBaseEnv
# so that the inner Lexer can tokenize integer literals when evaluating
# nested Malgo sources.
bash scripts/selfhost-level2.sh

# Building the evaluator and running cases can be split, which is how CI keeps
# any one job under 10 minutes -- see the header of selfhost-level2.sh for
# BUILD_ONLY / EVAL_BIN / L2_CASES.
BUILD_ONLY=1 bash scripts/selfhost-level2.sh
EVAL_BIN=.malgo-work/malgoc L2_CASES=Fib bash scripts/selfhost-level2.sh
```

## Coding Style

- **Module naming**: `Malgo.Foo.Bar` → `Malgo/Foo/Bar.lean`
- Prefer `def`/`abbrev` over `partial def`; a `partial def` is a place a
  termination argument was skipped, and #379 tracks the ones that block
  proofs.
- `#guard` for build-time assertions is the house style for pure functions;
  a gate in `test/Test/Main.lean` for anything needing `IO`/`MalgoM`.

## Testing

- One executable: `test/Test/Main.lean`, run by `mise run test`.
- Golden tests under `.golden/`, as
  `<Group>/<Case>/golden`. `mise run test -- --update` rewrites them;
  a mismatch also drops an `actual` next to the `golden`.
- Filter with `-- --match PATTERN` (matches `Group/Case`).

## Commits & PRs

- Conventional Commits format (see `.gitmessage`)
- Example: `feat(parser): support C-style apply`
- Quality gate: `mise run test`

## History

Malgo was written in Haskell until 2026-07, and that implementation was the
semantic oracle while the Lean 4 port was built against it. It has been
removed; `PORTING.md` records the module-by-module mapping and why the
retirement criteria were overridden.

These documents record the state at the time they were written, and some
describe the Haskell period: the dated files under `docs/plans/`,
Historical reports and measurement notes under `bench/` (everything
except `fixtures/`), and the milestone tables in
`PORTING.md` and `README.md`. Leave existing ones as written — do not
"correct" them to the current layout. New plans go in `docs/plans/` as new
dated files (see the `design` skill).

## Agent skills

### Issue tracker

Issues live as GitHub Issues in this repo (`gh` CLI). See `docs/agents/issue-tracker.md`.

### Triage labels

Default five-role vocabulary (`needs-triage`, `needs-info`, `ready-for-agent`, `ready-for-human`, `wontfix`). See `docs/agents/triage-labels.md`.

### Domain docs

Single-context layout: `CONTEXT.md` at the repo root. Design decisions are
synthesized in the workspace wiki. See `docs/agents/domain.md`.
