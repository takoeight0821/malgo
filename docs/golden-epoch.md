# Golden epoch: differential checking of compilation results

Malgo does not pin the full IR dump of every testcase and example as a
golden file. Instead, the compilation result of the whole corpus is
reduced to a hash (the *root*), and a change to that result must be
declared by increasing the *epoch*. This keeps an unintended change to
any pass detectable across every case and stage, without turning every
pass change into a multi-thousand-line golden diff.

The design and its motivation are recorded in
[#522](https://github.com/takoeight0821/malgo/issues/522); the
PrettyIR granularity reduction that preceded it is
[#520](https://github.com/takoeight0821/malgo/issues/520).

## How it works

The test binary emits a *canonical corpus manifest*: one
`case<TAB>stage<TAB>canonical text` line per case and stage.

- Corpus: every file under `test/testcases/`, every example under
  `examples/malgo/`, and the runtime modules `Builtin.mlg` and
  `Prelude.mlg`. Adding or removing a corpus file changes the result
  and therefore the root.
- Stages: Parse, Rename, Elaborate, Infer, ToFun, ToCore, Flat, and
  Join, plus Eval for the testcases the eval harness supports.
  Examples and runtime modules get no Eval stage, because several
  perform IO or read the environment; their observable behaviour is
  pinned by the Forth, cli, and Go gates instead.
- Canonicalisation: each stage dump has layout whitespace collapsed,
  internal/temporal identifiers alpha-renamed by first occurrence, and
  inference metavariables renumbered. Uniq assignment and
  pretty-printing layout therefore do not register as changes, while
  any change to the structure or to string contents does.

`scripts/golden-epoch.py` hashes each manifest line with SHA-256 and
combines the leaf hashes into a Merkle-style root. Two files at the
repository root record the result:

- `golden_log.txt` is the authoritative, append-only audit log. Each
  epoch appends one entry with the new root, the base root, the
  generated change summary, and a human-written rationale. Past
  entries are never edited.
- `golden_version.txt` is a cache of the log's tail, holding `epoch`,
  `root`, and `canonical-format` for quick checking. The checker
  verifies that it agrees with the log.

The discipline is:

- If the compilation result changes, the epoch must increase by
  exactly one and a digest summary must be appended to
  `golden_log.txt`.
- If the epoch does not change, the root must not change either. A
  root change without an epoch bump is a failure, not something to
  silence by editing the root by hand.
- Invariant gates (`ir-invariants`, infer, panic, parity, and the
  rest of `mise run test`) are not waived by an epoch bump. An epoch
  declares that the result changed; it does not declare that a broken
  invariant is acceptable.

## Day-to-day workflow

### The result does not change

Most changes need nothing: do not touch `golden_version.txt` or
`golden_log.txt`. Verify locally with:

```sh
mise run golden-epoch-check
```

This rebuilds the manifest for the current tree and checks the root,
the log tail, and epoch ordering. It does not compare against a base
commit; for that, pass the base files to the script as shown below.

### The result changes intentionally

Generate a manifest for the merge-base with your target branch and one
for your head, inspect the digest, then bump:

```sh
# Base manifest, from a worktree at the merge-base
git worktree add /tmp/malgo-base "$(git merge-base HEAD origin/master)"
(cd /tmp/malgo-base && lake build test && .lake/build/bin/test --golden-manifest > /tmp/base-manifest.tsv)

# Head manifest
lake build test
.lake/build/bin/test --golden-manifest > /tmp/head-manifest.tsv
# (equivalently: mise run golden-manifest > /tmp/head-manifest.tsv,
# once the build is up to date)

# What changed?
python3 scripts/golden-epoch.py digest \
  --base-manifest /tmp/base-manifest.tsv \
  --head-manifest /tmp/head-manifest.tsv

# Declare it: epoch + 1, root updated, log entry appended
python3 scripts/golden-epoch.py bump \
  --base-manifest /tmp/base-manifest.tsv \
  --head-manifest /tmp/head-manifest.tsv \
  --rationale "why the compilation result changes" \
  --pr 123

# Verify against the base epoch files as well
python3 scripts/golden-epoch.py check \
  --manifest /tmp/head-manifest.tsv \
  --base-version /tmp/malgo-base/golden_version.txt \
  --base-log /tmp/malgo-base/golden_log.txt

git worktree remove /tmp/malgo-base
```

Read the digest before bumping. It reports the changed cases and
stages, counts by stage, and — separately, because a change to
observable behaviour matters most — the cases whose Eval output
changed, plus a representative token-level diff. If the digest shows
changes you did not intend, fix the change instead of bumping.

The `rationale` is the human part of the log entry: say why the result
changes, not merely that it does. The generated summary records how
much changed; the rationale records whether it should have.

Two consequences of the append-only log:

- If two branches both bump to the same epoch, the second to merge
  conflicts. That is intentional: rebase onto the merged epoch,
  regenerate the base and head manifests, and bump again so the digest
  is computed against the result that actually landed.
- Never edit or delete a past log entry to resolve a conflict.
  Regenerate the new entry instead.

Changing the canonicalisation itself (in `test/Test/GoldenEpoch.lean`
or `scripts/golden-epoch.py`) changes every root. Treat it as an
intentional result change: bump `canonical-format` in the script,
bump the epoch, and explain the format change in the rationale. Note
that a digest across a format change compares texts in two different
canonical forms, so expect it to be noisy.

## Remaining file goldens

Not everything moved to the epoch. The file goldens under `.golden/`
that remain are the ones a human should read in full:

- error diagnostics,
- Lint output,
- Eval and Forth stdout,
- PrettyIR representatives, as a human-readable specimen of each stage.

Update them with the usual golden tooling, and review the diff:

```sh
mise run test -- --update                 # rewrite in place
mise run golden-update-match PATTERN      # only matching Group/Case
mise run golden-update                    # regenerate and commit
```

Note that these are not independent of the epoch: if an Eval golden
changes because the program's output changed, the manifest's Eval
stage changes too, and the epoch must be bumped as above. Conversely,
a PrettyIR specimen can change with the renderer alone, without any
change to the canonical result.

The former dump goldens (representative Parser/Rename/Elaborate/ToFun
dumps, all ToCore Join dumps, and the flat/join fingerprints) are
deregistered: the epoch manifest pins every case at every stage, which
is strictly more coverage than the fingerprints gave. BigStepEval
goldens are replaced by a small-step/big-step parity assertion in the
test suite.

## Debugging a changed result

Dumps are not stored, but they are reproducible from the code at any
commit:

- `digest` (above) names the changed cases and stages and shows a
  representative diff. Start there.
- For a specific case, generate base and head manifests and compare
  the lines for that case and stage. The canonical text is a
  normalised S-expression dump, not pretty output, but it is exact.
- For a human-readable view of one program's stages, use
  `malgo debug-trace SOURCE` (see [met-tool.md](met-tool.md)), which
  renders each stage and the diffs between adjacent stages. Run it at
  the base and head commits to see what a pass change did.

## Current status

The epoch check currently runs locally (`mise run golden-epoch-check`
and the script commands above); it is not yet wired as a CI gate, and
the digest is not yet posted to pull requests automatically. Until
that lands, run the check yourself before pushing a change that might
affect compilation results, and paste the digest into the PR
description when you bump the epoch.

Some deregistered dump golden files may still be present under
`.golden/` pending deletion. They are not read by the test suite; do
not update them.
