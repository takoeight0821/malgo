# malgo

[![Ask DeepWiki](https://deepwiki.com/badge.svg)](https://deepwiki.com/malgo-lang/malgo)
[![CI](https://github.com/malgo-lang/malgo/actions/workflows/lean.yml/badge.svg)](https://github.com/malgo-lang/malgo/actions/workflows/lean.yml)

A statically typed functional programming language.

## Requirements

* [elan](https://github.com/leanprover/elan) to install the Lean toolchain pinned by `lean-toolchain`
* Go to compile with `--target go`

Tool versions are pinned in `mise.toml`.

## Installation

```sh
git clone https://github.com/malgo-lang/malgo
cd malgo
lake build
```

The compiler lands at `.lake/build/bin/malgo`.

## Directory Structure

A brief overview of the main directories and files:

```
Malgo/                 # Compiler modules, written in Lean 4
  Core/                # Compiler-wide types and utilities
  Syntax/Ast.lean      # Phase-indexed surface AST
  Parser/Pass.lean     # Source parsing entry point
  Rename/              # Name resolution and RnState
  Elaborate/Pass.lean  # Codata elaboration
  Infer/               # Constraint-based type inference
  Sequent/             # Functional and sequent intermediate representations
  Query.lean, Query/   # Query database and memoized compilation engine
  Backend/             # Go backend
  Lint/                # Linter passes and diagnostics
  Debug/               # IR debugging and fingerprint utilities
  Cli.lean             # CLI implementation
Main.lean              # CLI executable entry point
test/
  Test/                # Lean test modules and test runner
  fixtures/malgo/      # Focused Malgo inputs for compiler tests
  testcases/           # Shared backend and self-hosting test corpus
.golden/              # Remaining file goldens (diagnostics, Lint, Eval/Forth stdout, PrettyIR specimens)
golden_version.txt    # Golden epoch and corpus root (cache of golden_log.txt tail)
golden_log.txt        # Append-only audit log of compilation-result changes
docs/                 # Documentation and references
examples/malgo/       # Example Malgo source files
runtime/malgo/        # Runtime, standard library, and self-hosted compiler
runtime/go/           # Go backend runtime
scripts/              # Development and CI scripts
bench/                # Benchmarks and performance fixtures
editors/vscode/       # Visual Studio Code extension
```

## Usage

The CLI provides interpreter and backend evaluation, native compilation,
source linting, and a compiler trace:

```sh
malgo eval SOURCE [--target eval|go] [--eval-mode smallstep|bigstep]
malgo compile SOURCE [-o OUT] [--target go] [--opt debug|release-safe|release-fast]
malgo lint SOURCE [--deny-warnings]
malgo debug-trace SOURCE [-o trace.html] [--infer] [--malgo2025]
```

For example, the following command evaluates a source file with the interpreter:

```sh
malgo eval examples/malgo/Hello.mlg --target eval
```

## Language reference

See [docs/language.md](docs/language.md) for notes on the semantics of the
surface language, currently covering `label` and `goto`.

## Examples

The `examples/malgo/` directory contains a variety of example programs demonstrating Malgo's features. Here are some highlights:

### Hello, world
File: `examples/malgo/Hello.mlg`
```malgo
module {..} = import "../../runtime/malgo/Builtin.mlg"
module {..} = import "../../runtime/malgo/Prelude.mlg"

def main = {
  putStrLn "Hello, world!"
}
```

### Fibonacci number
File: `examples/malgo/Fib.mlg`
```malgo
module {..} = import "../../runtime/malgo/Builtin.mlg"
module {..} = import "../../runtime/malgo/Prelude.mlg"

infix 4 (<=)
def (<=) = { x y -> leInt32 x y }

infixl 6 (+)
def (+) = { x y -> addInt32 x y }

infixl 6 (-)
def (-) = { x y -> subInt32 x y }

def fib = { n ->
  if (n <= 1)
    { 1 }
    { fib (n - 1) + fib (n - 2) }
}

def main = {
  fib 5 |> toStringInt32 |> putStrLn
}
```

### List operations
File: `examples/malgo/List.mlg`
```malgo
module {..} = import "../../runtime/malgo/Builtin.mlg"
module {..} = import "../../runtime/malgo/Prelude.mlg"

infix 4 (<=)
def (<=) : Int32 -> Int32 -> Bool
def (<=) = {x y -> leInt32 x y}

infixl 6 (+)
def (+) : Int32 -> Int32 -> Int32
def (+) = {x y -> addInt32 x y}

infixl 6 (-)
def (-) : Int32 -> Int32 -> Int32
def (-) = {x y -> subInt32 x y}

def map : (a -> b) -> List a -> List b
def map =
  { _ Nil -> Nil,
    f (Cons x xs) -> Cons (f x) (map f xs)
  }

def sum : List Int32 -> Int32
def sum =
  { Nil -> 0,
    Cons x xs -> x + sum xs
  }

-- [0 .. n]
def below : Int32 -> List Int32
def below = { n ->
  if (n <= 0)
     { [0] }
     { Cons n (below (n - 1)) }
}

def main = {
  sum (map (addInt32 1) (below 10))
    |> toStringInt32
    |> putStrLn
}
```

### Lisp interpreter

https://github.com/malgo-lang/minilisp


## For Developers

This project uses [mise](https://github.com/jdx/mise) for managing development tools and tasks. The `mise.toml` file defines tool versions and common development workflows.

### Toolchain
- **Lean 4** (via elan; version pinned by `lean-toolchain`)
- **Go** (pinned in `mise.toml`; the native backend's toolchain)
- **watchexec** (for file watching)
- **git-chglog** (for changelog generation)

### Common Tasks
Run these with `mise run <task>`:

- `setup` — Install elan.
- `build` — Build the compiler (`lake build`).
- `test` — Run the test suite. Filter with `-- --match <pattern>`.
- `exec` — Run the compiler (`-- eval examples/malgo/Hello.mlg`).
- `cli-gate` — Drive the CLI over the whole corpus.
- `go-golden` — Compare backend output with the interpreter.
- `golden-epoch-check` — Check the corpus root and epoch log against the current compilation result.
- `golden-manifest` — Emit the canonical corpus manifest used by golden-epoch checking.
- `golden-update`, `golden-update-match` — Regenerate the remaining file goldens under `.golden/`.
- `selfhost-golden`, `selfhost-level2` — Run the two self-hosting levels.
- `lint-sources` — Lint every `.mlg` under `examples/`, `test/testcases/` and `runtime/`.
- `go-deep-recursion` — Verify backend recursion behavior.
- `changelog` — Generate the changelog using `git-chglog`.

See `mise.toml` for more details and customization.

### Golden epoch

Compilation results for the whole testcase/example corpus are pinned by a
hash root and an epoch, not by stored IR dumps: a change to the result must
be declared by bumping the epoch and appending a digest to `golden_log.txt`.
See [docs/golden-epoch.md](docs/golden-epoch.md) for the workflow.

## Release Workflow

- **Labels:** Use PR labels `breaking`, `feat`, `fix` following Conventional Commits to drive semantic version bumps.
- **Auto-labeling:** PRs are auto-labeled from commit messages via CI.
- **Release PR:** On pushes to `master`, CI computes the next version, creates a draft GitHub Release, and opens a `release/vX.Y.Z` PR.
- **Publish:** Merging a `release/*` PR to `master` tags the commit and publishes the GitHub Release.
- **Notes:** Releases use generated notes; excluded labels: `duplicate`, `invalid`. (The workflow's exclusion list also names `skip-changelog`, but no such label exists, so it never matches.)

The workflows in `.github/workflows/` define the current release steps and
label handling.

To create labels via GitHub CLI:

```bash
gh label create breaking --description "Major version bump (breaking change)" --color D93F0B
gh label create feat --description "Minor version bump (feature)" --color 0E8A16
gh label create fix --description "Patch version bump (fix)" --color FBCA04
```
