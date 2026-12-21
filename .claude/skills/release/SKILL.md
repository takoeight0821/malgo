---
name: release
description: >
  Curate release notes for the auto-generated malgo release PR, update the draft
  GitHub Release and PR body, merge the release PR, and monitor publishing of the
  GitHub Release. Use when the user asks to prepare or publish a release, tidy or
  update release notes, merge a release/* PR, or watch a release workflow.
  Trigger phrases include "リリースして", "リリースノートを整理して",
  "リリースPRをマージして", "リリースを監視して", "release this", and
  "update release notes".
---

# Release Skill

Run from the repository root of `takoeight0821/malgo`.

This repository has two release workflows:

- `.github/workflows/create-release-pr.yml` — on pushes to `master`, computes the
  next semver tag, creates a draft GitHub Release with generated notes, and opens
  or updates a `release/vX.Y.Z` PR.
- `.github/workflows/release.yml` — when a `release/*` PR is merged, creates and
  pushes the tag, then publishes the draft GitHub Release.

The generated notes are a chronological PR list. They can include work that was
later removed or superseded before the release, so curate the notes to describe
the **final state relative to the previous tag**.

## Prerequisites

1. Ensure the working tree is clean and `master` is up to date:
   ```bash
   git status --short
   git fetch origin master --tags
   ```
2. Confirm `gh` is authenticated:
   ```bash
   gh auth status
   ```
3. Do not let unrelated commits land on `master` while editing release notes:
   a new push to `master` recreates the draft release and overwrites the
   auto-generated PR body.

## 1. Locate the release PR and draft release

```bash
gh pr list --state open --json number,title,headRefName,body \
  --jq '.[] | select(.headRefName | startswith("release/"))'
gh release list --json tagName,name,isDraft,publishedAt \
  --jq '.[] | select(.isDraft)'
```

Identify:

- `PR` — the release PR number (e.g. `438`)
- `TAG` — the release tag from the branch/title (e.g. `v5.0.0`)
- `PREV` — the previous semver tag:
  ```bash
  git tag -l | grep -E '^v?[0-9]+\.[0-9]+\.[0-9]+$' | sort -V | tail -n 1
  ```

If the release PR is missing, report that the create-release-pr workflow may not
have run and stop rather than inventing a release.

## 2. Gather changes since the previous release

```bash
git log --reverse --format='%h %s' "$PREV"..origin/master
```

For PR numbers not present in the squash-merge subject, or when labels/context
are needed:

```bash
gh pr view <number> --json title,labels,body
```

Also check the generated PR body and draft release body for the current list.

## 3. Curate the release notes

Write the notes to a temporary file (for example
`/tmp/release-notes-${TAG}.md`). Follow this structure:

```markdown
## Highlights

- 3–5 top user-facing changes, with PR links in `(#NNN)` form.

## ⚠ Breaking Changes

- Removed or changed behavior, syntax, CLI, or packaging.

## Features

- New user-visible capabilities.

## Bug Fixes

- User-visible fixes and test/CI gates that prevent regressions.

## Refactoring, Docs, and CI

- Internal refactors, documentation, CI, and summarized dependency bumps.

**Full Changelog**: https://github.com/takoeight0821/malgo/compare/PREV...TAG
```

Curation rules:

- Describe the final state of `TAG` compared with `PREV`, not every intermediate
  commit.
- Drop changes that were added and then removed or reverted within the same
  release range. Mention the final removal/replacement in Breaking Changes
  instead. For example, v5.0.0 initially restored the Chez Scheme backend and
  added Zig performance work, then removed both Zig and Scheme backends before
  release; those intermediate entries were omitted and the removal was listed
  as breaking.
- Fold superseded follow-up PRs into one clear statement.
- Use PR links `(#NNN)` rather than long URLs, except the Full Changelog link.
- Summarize routine Dependabot/action bumps instead of listing every bump.
- Keep Highlights short and concrete; put details in the sections below.
- Use the repository's language (English) unless the user asks otherwise.

## 4. Update both the draft release and the PR body

The draft release is what gets published, but the PR body is what reviewers read.
Update both from the same notes file.

```bash
gh release edit "$TAG" --notes-file "/tmp/release-notes-${TAG}.md"
```

Build the PR body preserving the release PR template:

```bash
NOTES_FILE="/tmp/release-notes-${TAG}.md"
BODY_FILE="/tmp/pr-${PR}-body.md"

{
  printf '## Release %s\n\n' "$TAG"
  printf 'This PR prepares the release of %s.\n\n' "$TAG"
  printf '### Release notes\n\n'
  cat "$NOTES_FILE"
  printf '\n---\n\n'
  printf '**Note**: This PR was automatically generated; release notes were curated manually.\n'
} > "$BODY_FILE"

gh pr edit "$PR" --body-file "$BODY_FILE"
```

Verify both were updated before proceeding:

```bash
gh release view "$TAG" --json isDraft,name,body --jq '{isDraft,name,first:(.body|split("\n")[:5])}'
gh pr view "$PR" --json body --jq '{first:(.body|split("\n")[:8])}'
```

## 5. Pre-merge checks and approval gate

Check the release PR and the latest `master` CI:

```bash
gh pr view "$PR" --json mergeable,mergeStateStatus,statusCheckRollup
gh run list --branch master --limit 5
```

- Do not merge if any required check is failing or still running.
- Release PRs are often empty commits and may have no checks of their own; in
  that case confirm the latest `master` CI run is green.
- Ensure `mergeable` is `MERGEABLE`; stop and report if it conflicts.

Before merging, present the curated notes and CI status to the user and get
approval. Skip this confirmation only when the user explicitly asked to run the
whole release through merge/publish in the same request.

## 6. Merge the release PR

This repository allows **squash merges only**. Set the squash commit subject
explicitly so `.github/workflows/create-release-pr.yml`'s skip guard matches the
merge commit and does not open a duplicate release PR:

```bash
gh pr merge "$PR" --squash --delete-branch \
  --subject "chore(release): prepare ${TAG}" \
  --body ""
```

The subject must contain `chore(release): prepare v...` exactly.

## 7. Monitor the Release workflow

Merging the PR triggers `.github/workflows/release.yml` via the `pull_request`
closed event. Locate the run for `release/${TAG}` and watch it:

```bash
run_id=""
for i in $(seq 1 30); do
  run_id=$(gh run list --workflow=release.yml --event pull_request --limit 20 \
    --json databaseId,headBranch \
    --jq --arg b "release/${TAG}" \
    '[.[] | select(.headBranch == $b)][0].databaseId // empty')
  [ -n "$run_id" ] && break
  sleep 5
done

if [ -z "$run_id" ]; then
  echo "Release workflow run not found"
else
  gh run watch "$run_id" --exit-status
fi
```

If the workflow fails, inspect the failed logs and report the cause:

```bash
gh run view "$run_id" --log-failed
```

Do not silently retry a failed release; report it and let the user decide whether
to rerun (`gh run rerun "$run_id" --failed`) or fix the workflow.

## 8. Verify publication

Confirm the tag exists and the release is no longer a draft:

```bash
git ls-remote --tags origin "refs/tags/${TAG}"
gh release view "$TAG" --json tagName,isDraft,publishedAt,url,body \
  --jq '{tagName,isDraft,publishedAt,url,first:(.body|split("\n")[:5])}'
```

Confirm:

- `isDraft` is `false`
- `publishedAt` is set
- the release URL is available
- the published body starts with the curated notes (the workflow uses
  `gh release edit --draft=false`, so it preserves the draft body)
- no duplicate draft release or release PR was created:
  ```bash
  gh pr list --state open --json number,title,headRefName \
    --jq '.[] | select(.headRefName | startswith("release/"))'
  gh release list --json tagName,isDraft --jq '.[] | select(.isDraft)'
  ```

Report the final tag, release URL, published timestamp, and workflow conclusion.
