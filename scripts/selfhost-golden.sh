#!/usr/bin/env bash
set -euo pipefail

ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$ROOT"

MALGO=${MALGO:-.lake/build/bin/malgo}
CASE_TIMEOUT=${CASE_TIMEOUT:-20}
PRECOMPILE_TIMEOUT=${PRECOMPILE_TIMEOUT:-180}
KEEP_WORK=${KEEP_WORK:-0}
PARALLEL_JOBS=${PARALLEL_JOBS:-$(nproc 2>/dev/null || echo 4)}
MALGO_WORK_DIR=${MALGO_WORK_DIR:-.malgo-work}

timestamp() {
  date '+%Y-%m-%d %H:%M:%S'
}

log() {
  printf '[%s] %s\n' "$(timestamp)" "$*"
}

if [[ "$KEEP_WORK" != "1" ]]; then
  log "cleaning work directory: $MALGO_WORK_DIR"
  rm -rf "$MALGO_WORK_DIR"
fi

if [[ ! -x "$MALGO" ]]; then
  echo "malgo executable not found at '$MALGO' (set MALGO, or run 'lake build' at the repository root)." >&2
  exit 1
fi

precompile=(
  runtime/malgo/Builtin.mlg
  runtime/malgo/Prelude.mlg
  runtime/malgo/Either.mlg
  runtime/malgo/compiler/AST.mlg
  runtime/malgo/compiler/Token.mlg
  runtime/malgo/compiler/Diagnostic.mlg
  runtime/malgo/compiler/Lexer.mlg
  runtime/malgo/compiler/Parser.mlg
  runtime/malgo/compiler/Value.mlg
  runtime/malgo/compiler/Eval.mlg
  runtime/malgo/compiler/FunIR.mlg
  runtime/malgo/compiler/Rename.mlg
  runtime/malgo/compiler/ToFun.mlg
  runtime/malgo/compiler/Main.mlg
)

for file in "${precompile[@]}"; do
  start=$SECONDS
  log "precompile start: $file"
  if ! timeout "$PRECOMPILE_TIMEOUT" "$MALGO" eval "$file" </dev/null >/dev/null; then
    log "precompile failed: $file"
    exit 1
  fi
  elapsed=$((SECONDS - start))
  log "precompile done: $file (${elapsed}s)"
done

log "precompile phase complete (${#precompile[@]} files)"

NATIVE_MAIN="$MALGO_WORK_DIR/malgoc"
mkdir -p "$MALGO_WORK_DIR"
if ! command -v zig >/dev/null 2>&1; then
  echo "zig not found on PATH (set ZIG_BIN_DIR or run 'mise install' / activate mise)." >&2
  exit 1
fi
log "compiling Main.mlg to a native binary via the Zig backend"
if ! "$MALGO" compile runtime/malgo/compiler/Main.mlg -o "$NATIVE_MAIN" --opt release-fast; then
  log "native compilation failed"
  exit 1
fi
log "native compilation done"

# Not `mapfile`: it is a bash 4 builtin, and macOS still ships bash 3.2, so
# this gate could not run at all on a Mac.
#
# TaggedRecordCrossModuleDef.mlg defines no `main` -- it's a library
# companion imported (unqualified) by TaggedRecordCrossModuleUse.mlg, which
# defines its own `main`, so this file can't have one too. The primary Lean
# interpreter treats a missing main as a silent no-op (empty golden), but
# the self-hosted evaluator errors on it, so it's excluded here the same way
# test/Test/Main.lean's evalHarnessUnsupported excludes its companion.
# TaggedRecordDiamondDef.mlg/TaggedRecordDiamondMid.mlg are the same shape,
# one hop further (see evalHarnessUnsupported's doc comment). Their "Use"
# companions (TaggedRecordCrossModuleUse.mlg, TaggedRecordDiamondUse.mlg)
# don't need a skip_cases entry here -- both are already absent from
# .golden/Malgo.Sequent.Eval (evalHarnessUnsupported excludes them there),
# and this script discovers its case list from exactly that directory (the
# `find` below), so it never sees either name in the first place. Their
# real multi-module linking is verified separately, against the actual CLI
# (which -- unlike this script and the Lean-side harness -- follows imports
# transitively rather than through a fixed module list): see
# scripts/cli-gate.sh's diamond-use check.
skip_cases=("TaggedRecordCrossModuleDef" "TaggedRecordDiamondDef" "TaggedRecordDiamondMid")

cases=()
while IFS= read -r case_name; do
  skip=0
  for skip_case in "${skip_cases[@]}"; do
    [[ "$case_name" == "$skip_case" ]] && skip=1
  done
  [[ "$skip" -eq 1 ]] && continue
  cases+=("$case_name")
done < <(find .golden/Malgo.Sequent.Eval -mindepth 1 -maxdepth 1 -type d -exec basename {} \; | sort)
total_cases=${#cases[@]}
log "starting golden checks: ${total_cases} cases (parallelism: ${PARALLEL_JOBS})"

result_dir=$(mktemp -d)
trap 'rm -rf "$result_dir"' EXIT

# Run each test case in a background subshell, throttled to PARALLEL_JOBS
# concurrent workers. Results are written to per-case temp files and
# aggregated after all workers finish.
active_jobs=0
for i in "${!cases[@]}"; do
  dir="${cases[$i]}"
  index=$((i + 1))
  src="test/testcases/malgo/$dir.mlg"
  expected=".golden/Malgo.Sequent.Eval/$dir/golden"
  result_file="$result_dir/$i"

  if [[ ! -f "$src" ]]; then
    echo "skip" > "$result_file"
    continue
  fi

  (
    case_start=$SECONDS
    log "[$index/$total_cases] start: $dir"
    out=$(mktemp)
    err=$(mktemp)
    if printf 'Hello\n' | timeout "$CASE_TIMEOUT" "$NATIVE_MAIN" "$src" >"$out" 2>"$err"; then
      case_elapsed=$((SECONDS - case_start))
      if cmp -s "$out" "$expected"; then
        log "[$index/$total_cases] pass: $dir (${case_elapsed}s)"
        echo "pass" > "$result_file"
      else
        log "[$index/$total_cases] fail(mismatch): $dir (${case_elapsed}s)"
        first=$(head -n 1 "$out")
        [[ -n "$first" ]] || first="<empty>"
        printf '%s\001mismatch\001%s\n' "$dir" "$first" > "$result_file"
      fi
    else
      status=$?
      case_elapsed=$((SECONDS - case_start))
      if [[ $status -eq 124 ]]; then
        log "[$index/$total_cases] fail(timeout): $dir (${case_elapsed}s)"
        printf '%s\001timeout\001<timeout>\n' "$dir" > "$result_file"
      else
        first=$(head -n 1 "$err")
        [[ -n "$first" ]] || first=$(head -n 1 "$out")
        [[ -n "$first" ]] || first="<empty>"
        log "[$index/$total_cases] fail(error $status): $dir (${case_elapsed}s)"
        printf '%s\001error\001%s\n' "$dir" "$first" > "$result_file"
      fi
    fi
    rm -f "$out" "$err"
  ) &
  active_jobs=$((active_jobs + 1))
  if [[ $active_jobs -ge $PARALLEL_JOBS ]]; then
    wait -n 2>/dev/null || wait
    active_jobs=$((active_jobs - 1))
  fi
done
wait

log "golden checks complete"

pass=0
fail=0
timeout_count=0
printed=0
max_print=${MAX_FAILURES:-40}

for i in "${!cases[@]}"; do
  result_file="$result_dir/$i"
  [[ -f "$result_file" ]] || continue
  result=$(< "$result_file")
  case "$result" in
    pass)
      pass=$((pass + 1))
      ;;
    skip)
      ;;
    *)
      fail=$((fail + 1))
      dir=$(cut -d $'\001' -f1 <<< "$result")
      kind=$(cut -d $'\001' -f2 <<< "$result")
      msg=$(cut -d $'\001' -f3 <<< "$result")
      if [[ "$kind" == "timeout" ]]; then
        timeout_count=$((timeout_count + 1))
        reason="TIMEOUT :: <timeout>"
      elif [[ "$kind" == "mismatch" ]]; then
        reason="MISMATCH :: $msg"
      else
        reason="ERR :: $msg"
      fi
      if [[ $printed -lt $max_print ]]; then
        printf '%s :: %s\n' "$dir" "$reason"
        printed=$((printed + 1))
      fi
      ;;
  esac
done

printf 'PASS: %s\nFAIL: %s\nTIMEOUT: %s\n' "$pass" "$fail" "$timeout_count"

# Self-hosted panic-import gate (regression test for malgo#452, not part of
# the golden sweep above -- see below for why). `panic` is a Builtin.mlg
# wrapper around the `malgo_panic` foreign primitive
# (`def panic = { (String# message) -> malgo_panic message }`), but under
# self-hosting `import Builtin.mlg` substitutes a synthetic roster
# (`makeBaseEnv` in Eval.mlg) instead of actually evaluating that file's
# source (see `isPreloadedImport`'s doc comment there) -- so a wrapper
# defined there needs its own entry mirrored into that roster, or it comes
# back `undefined: panic` after a normal import. `Panic`/`CondPanic` cover
# a wildcard import (`module {..} = import ...`); `PanicNamedImport` covers
# the named form (`module {panic} = import ...`), which resolves through a
# different code path in Eval.mlg's import machinery
# (`extendImportOnlyDirect`'s per-name `envLookup` vs `mergeEnvs`).
#
# Not part of the golden sweep above because `panic` *by design* never
# returns normally (mirroring the Lean interpreters' `PanicGate` in
# `test/Test/Main.lean`, whose `evalHarnessUnsupported` excludes these same
# three cases from ever getting a `.golden/Malgo.Sequent.Eval/*` entry --
# which is also why the sweep above, which discovers its cases by listing
# that directory, never runs them). Unlike the Lean/Zig/Scheme backends,
# the self-hosted evaluator's `Main.mlg` always exits 0 and reports the
# panic on stdout (`"Runtime error: " ++ msg`), so this checks stdout
# content, not exit status.
panic_fail=0
panic_scenarios=(
  $'Panic\001before panic\001panic: malgo#426 regression check'
  $'CondPanic\001before cond\001panic: no branch'
  $'PanicNamedImport\001before panic\001panic: malgo#452 named-import regression check'
)
for entry in "${panic_scenarios[@]}"; do
  case_name=$(cut -d $'\001' -f1 <<< "$entry")
  expected_stdout_line=$(cut -d $'\001' -f2 <<< "$entry")
  expected_message=$(cut -d $'\001' -f3 <<< "$entry")
  src="test/testcases/malgo/$case_name.mlg"
  expected=$(printf '%s\nRuntime error: %s\n' "$expected_stdout_line" "$expected_message")
  out=$(mktemp)
  err=$(mktemp)
  if printf 'Hello\n' | timeout "$CASE_TIMEOUT" "$NATIVE_MAIN" "$src" >"$out" 2>"$err"; then
    actual=$(< "$out")
    if [[ -s "$err" ]]; then
      log "panic gate FAIL: $case_name wrote to stderr unexpectedly ($(printf '%q' "$(< "$err")"))"
      panic_fail=1
    elif [[ "$actual" == "$expected" ]]; then
      log "panic gate pass: $case_name"
    else
      log "panic gate FAIL: $case_name (want: $(printf '%q' "$expected"), got: $(printf '%q' "$actual"))"
      panic_fail=1
    fi
  else
    log "panic gate FAIL: $case_name exited nonzero unexpectedly"
    panic_fail=1
  fi
  rm -f "$out" "$err"
done
if [[ $panic_fail -eq 0 ]]; then
  log "panic gate: ${#panic_scenarios[@]}/${#panic_scenarios[@]} passed"
fi

# One extra serial run of the evaluator already built above, instrumented, to gate
# the selfhost-l1 counters (#399). Costs ~1s: this is the tier #385's own baseline
# reading came from, and the sweep above is parallel so its wall clock is
# meaningless while counters from a single serial run are not. Only total_allocs /
# dispatches / force_depth_max are gated -- see scripts/perf-baseline.sh for why
# reuse_hits is reported instead.
BASELINE="${BASELINE:-bench/perf-baseline.json}"
perf_fail=0
if [[ $fail -eq 0 ]] && [[ -f "$BASELINE" ]] && command -v jq >/dev/null 2>&1; then
  log "measuring selfhost-l1 counters"
  stats_file=$(mktemp)
  if MALGO_RC_STATS=1 timeout "$CASE_TIMEOUT" "$NATIVE_MAIN" \
       test/testcases/malgo/Fib.mlg >/dev/null 2>"$stats_file"; then
    stats_line=$(grep '^MALGO-STATS:' "$stats_file" | tail -n 1)
    case "$stats_line" in
      ''|*'?'*)
        log "perf gate: unusable MALGO-STATS line ('$stats_line')"
        perf_fail=1
        ;;
      *)
        for field in total_allocs dispatches force_depth_max; do
          actual_v=$(sed -n "s/.*$field=\([0-9]*\).*/\1/p" <<< "$stats_line")
          base_v=$(jq -r --arg f "$field" '.tiers["selfhost-l1"].counters[$f] // empty' "$BASELINE")
          if [[ -z "$base_v" ]]; then
            log "perf gate: no selfhost-l1 baseline for $field -- skipping"
          elif [[ "$field" == "force_depth_max" && "$actual_v" -ne "$base_v" ]]; then
            log "perf gate FAIL: force_depth_max changed ($base_v -> $actual_v); see #382"
            perf_fail=1
          elif [[ "$field" != "force_depth_max" && "$actual_v" -gt "$base_v" ]]; then
            log "perf gate FAIL: $field rose ($base_v -> $actual_v, +$((actual_v - base_v)))"
            perf_fail=1
          elif [[ "$actual_v" -lt "$base_v" ]]; then
            log "perf gate: $field improved ($base_v -> $actual_v) -- record with 'mise run perf-baseline -- --tier=selfhost-l1 --update'"
          fi
        done
        ;;
    esac
  else
    log "perf gate: instrumented selfhost-l1 run failed -- not gating"
  fi
  rm -f "$stats_file"
else
  [[ -f "$BASELINE" ]] || log "perf gate: no $BASELINE -- skipping"
fi

[[ $fail -eq 0 && $perf_fail -eq 0 && $panic_fail -eq 0 ]]
