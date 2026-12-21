#!/usr/bin/env bash
# Deep-recursion regression gate for the Go backend.
#
# The pipeline is CPS: every call is a tail call, and Go does not guarantee
# tail calls. Emitting them as native calls means
# nothing returns until the program exits, so the stack grows by a frame per
# reduction step. Go grows stacks by copying rather than crashing at a fixed
# size, but only up to `debug.SetMaxStack`'s 1GB default -- and
# `BenchFibDeep.mlg` is ~18.8 million dispatches, which under a native-call
# convention would need well past that. `run`'s trampoline makes native stack
# O(1) in reduction steps.
#
# If the trampoline ever regresses -- a statement that emits a native call
# again, a helper that dispatches instead of returning an Action -- this is
# the only thing that catches it. Every golden-sweep case is shallow.
#
# Go prints "fatal error: goroutine stack exceeds ..." and exits 2.
#
# Env knobs (all optional):
#   MALGO             path to the malgo executable (default: the Lean build)
#   GO_BIN_DIR        directory containing the go binary, prepended to PATH
#   COMPILE_TIMEOUT   seconds allowed for `malgo compile` (default: 120)
#   CASE_TIMEOUT      seconds allowed for running the compiled binary (default: 60)
set -u

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT" || exit 1

MALGO="${MALGO:-.lake/build/bin/malgo}"
COMPILE_TIMEOUT="${COMPILE_TIMEOUT:-120}"
CASE_TIMEOUT="${CASE_TIMEOUT:-60}"

if [ -n "${GO_BIN_DIR:-}" ]; then
  export PATH="$GO_BIN_DIR:$PATH"
fi

if ! command -v go >/dev/null 2>&1; then
  echo "go not found on PATH (set GO_BIN_DIR or run 'mise install' / activate mise)." >&2
  exit 1
fi

if [ ! -x "$MALGO" ]; then
  echo "malgo executable not found at '$MALGO' (set MALGO, or run 'lake build' at the repository root)." >&2
  exit 1
fi

SRC="bench/fixtures/BenchFibDeep.mlg"
EXPECTED="75025"

# Same workspace seeding as go-golden.sh: bare-name imports inside Prelude.mlg
# resolve only via the .malgo-work mirror, empty on a fresh checkout.
for module in Builtin Prelude Either; do
  "$MALGO" eval "runtime/malgo/$module.mlg" >/dev/null 2>&1
done

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

echo "=== compiling $SRC (--target go --opt release-fast) ==="
if ! timeout "$COMPILE_TIMEOUT" "$MALGO" compile --target go "$SRC" \
     -o "$WORK/fibdeep" --opt release-fast; then
  echo "FAIL: malgo compile failed" >&2
  exit 1
fi

echo "=== running (a stack-overflow fatal error here means the trampoline regressed) ==="
set +e
actual="$(timeout "$CASE_TIMEOUT" "$WORK/fibdeep" 2>"$WORK/stderr")"
status=$?
set -e

if [ "$status" -eq 124 ]; then
  echo "FAIL: timed out after ${CASE_TIMEOUT}s" >&2
  exit 1
fi
if [ "$status" -ne 0 ]; then
  echo "FAIL: exited $status (2 with 'goroutine stack exceeds' on stderr means the" >&2
  echo "      native stack grew with reduction steps again)" >&2
  sed -n '1,5p' "$WORK/stderr" >&2
  exit 1
fi
if [ "$actual" != "$EXPECTED" ]; then
  echo "FAIL: expected '$EXPECTED', got '$actual'" >&2
  exit 1
fi

echo "=== deep recursion OK: $actual ==="
