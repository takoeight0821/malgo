#!/usr/bin/env python3
"""Golden-epoch differential checking (#522).

The corpus manifest is emitted by the test binary
(`lake test -- --golden-manifest`): one `case<TAB>stage<TAB>canonical`
line per case/stage, canonicalised in Lean (alpha-renamed identifiers,
collapsed layout). This script hashes the manifest into per-stage
digests and a Merkle-style root, and enforces the epoch discipline:

- `golden_version.txt` holds `epoch`, `root`, `canonical-format`.
  It is a cache of the tail of `golden_log.txt`, which is the
  authoritative append-only audit log.
- If the root changes, the epoch must increase by exactly one and a
  digest summary must be appended to `golden_log.txt` (`bump`).
- If the epoch does not change, the root must not change either.

Commands:
  root    --manifest FILE
  init    --manifest FILE --rationale TEXT [--pr N]
  check   --manifest FILE [--base-version FILE] [--base-log FILE]
  digest  --base-manifest FILE --head-manifest FILE
  bump    --base-manifest FILE --head-manifest FILE --rationale TEXT [--pr N]
"""

import argparse
import difflib
import hashlib
import sys
from pathlib import Path

VERSION_FILE = Path("golden_version.txt")
LOG_FILE = Path("golden_log.txt")
CANONICAL_FORMAT = 1


def unescape(text: str) -> str:
    out = []
    i = 0
    while i < len(text):
        if text[i] == "\\" and i + 1 < len(text):
            nxt = text[i + 1]
            out.append({"n": "\n", "t": "\t", "r": "\r", "\\": "\\"}.get(nxt, nxt))
            i += 2
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def read_manifest(path: str) -> dict[tuple[str, str], str]:
    entries: dict[tuple[str, str], str] = {}
    for line in Path(path).read_text().splitlines():
        if not line:
            continue
        case, stage, text = line.split("\t", 2)
        entries[(case, stage)] = unescape(text)
    return entries


def leaf_hash(case: str, stage: str, text: str) -> bytes:
    return hashlib.sha256(f"{case}\0{stage}\0{text}".encode()).digest()


def merkle_root(entries: dict[tuple[str, str], str]) -> str:
    level = [leaf_hash(case, stage, entries[(case, stage)])
             for (case, stage) in sorted(entries)]
    if not level:
        return hashlib.sha256(b"").hexdigest()
    while len(level) > 1:
        nxt = []
        for i in range(0, len(level), 2):
            left = level[i]
            right = level[i + 1] if i + 1 < len(level) else left
            nxt.append(hashlib.sha256(left + right).digest())
        level = nxt
    return level[0].hex()


def parse_kv(text: str) -> dict[str, str]:
    result = {}
    for line in text.splitlines():
        if ": " in line and not line.startswith(" "):
            key, value = line.split(": ", 1)
            result[key.strip()] = value.strip()
    return result


def read_version(path: Path = VERSION_FILE) -> dict[str, str]:
    return parse_kv(path.read_text())


def log_entries(text: str) -> list[dict[str, str]]:
    entries = []
    current: list[str] = []
    for line in text.splitlines():
        if line.startswith("epoch: ") and current:
            entries.append(parse_kv("\n".join(current)))
            current = [line]
        else:
            current.append(line)
    if any(line.strip() for line in current):
        entries.append(parse_kv("\n".join(current)))
    return [e for e in entries if "epoch" in e]


def write_version(epoch: int, root: str) -> None:
    VERSION_FILE.write_text(
        f"epoch: {epoch}\nroot: {root}\ncanonical-format: {CANONICAL_FORMAT}\n")


def digest_lines(base: dict, head: dict) -> tuple[list[str], dict]:
    keys = sorted(set(base) | set(head))
    changed = [k for k in keys if base.get(k) != head.get(k)]
    changed_cases = sorted({case for case, _ in changed})
    eval_changed = sorted({case for case, stage in changed if stage == "eval"})
    by_stage: dict[str, int] = {}
    for _, stage in changed:
        by_stage[stage] = by_stage.get(stage, 0) + 1
    stats = {
        "changed_cases": changed_cases,
        "changed_stages": len(changed),
        "eval_changed": eval_changed,
        "by_stage": by_stage,
    }
    lines = [
        f"changed: {len(changed_cases)} cases, {len(changed)} stages",
        "by-stage: " + (", ".join(f"{s}={by_stage[s]}" for s in sorted(by_stage)) or "none"),
        f"eval-changed: {len(eval_changed)} cases"
        + (f" ({', '.join(eval_changed)})" if eval_changed else ""),
    ]
    if changed_cases:
        lines.append("cases: " + ", ".join(changed_cases))
    # Representative semantic diff: first changed non-eval stage,
    # token-level, truncated.
    for case, stage in changed:
        if stage == "eval":
            continue
        base_tokens = base.get((case, stage), "").split(" ")
        head_tokens = head.get((case, stage), "").split(" ")
        diff = list(difflib.unified_diff(
            [" ".join(base_tokens[i:i + 12]) for i in range(0, len(base_tokens), 12)],
            [" ".join(head_tokens[i:i + 12]) for i in range(0, len(head_tokens), 12)],
            fromfile=f"base {case} {stage}", tofile=f"head {case} {stage}",
            lineterm="", n=2))
        lines.append(f"representative diff ({case} {stage}):")
        lines.extend(diff[:60])
        if len(diff) > 60:
            lines.append(f"... ({len(diff) - 60} more diff lines)")
        break
    return lines, stats


def cmd_root(args) -> int:
    print(merkle_root(read_manifest(args.manifest)))
    return 0


def cmd_init(args) -> int:
    root = merkle_root(read_manifest(args.manifest))
    write_version(1, root)
    entry = [
        "epoch: 1",
        f"root: {root}",
        "base-root: none",
    ]
    if args.pr:
        entry.append(f"pr: #{args.pr}")
    entry += [
        "changed: initial epoch",
        "eval-changed: 0 cases",
        "summary: |",
        "  Initial golden epoch. Corpus manifest over all testcases,",
        "  examples, and runtime modules; see #522.",
        "rationale: |",
        f"  {args.rationale}",
        "",
    ]
    LOG_FILE.write_text("\n".join(entry))
    print(f"initialised epoch 1 root {root}")
    return 0


def cmd_check(args) -> int:
    entries = read_manifest(args.manifest)
    root = merkle_root(entries)
    version = read_version()
    errors = []
    if version.get("root") != root:
        errors.append(
            f"golden_version.txt root {version.get('root')} != computed root {root}; "
            "the compilation result changed without an epoch bump "
            "(run scripts/golden-epoch.py bump) or the root was not updated")
    if version.get("canonical-format") != str(CANONICAL_FORMAT):
        errors.append(
            f"canonical-format {version.get('canonical-format')} != {CANONICAL_FORMAT}")
    log_text = LOG_FILE.read_text()
    entries_log = log_entries(log_text)
    if not entries_log:
        errors.append("golden_log.txt has no entries")
    else:
        tail = entries_log[-1]
        if tail.get("epoch") != version.get("epoch") or tail.get("root") != version.get("root"):
            errors.append(
                "golden_log.txt tail does not match golden_version.txt "
                f"(log epoch {tail.get('epoch')} root {tail.get('root')}, "
                f"version epoch {version.get('epoch')} root {version.get('root')})")
        epochs = [int(e["epoch"]) for e in entries_log]
        if epochs != list(range(1, len(epochs) + 1)):
            errors.append(f"golden_log.txt epochs are not 1..n in order: {epochs}")
    if args.base_log:
        base_log = Path(args.base_log).read_text()
        if base_log.strip():
            if not log_text.startswith(base_log):
                errors.append("golden_log.txt is not append-only against the base")
            base_entries = log_entries(base_log)
            if len(entries_log) not in (len(base_entries), len(base_entries) + 1):
                errors.append(
                    f"golden_log.txt gained {len(entries_log) - len(base_entries)} "
                    "entries; expected 0 or 1")
    if args.base_version:
        base_version = parse_kv(Path(args.base_version).read_text())
        if base_version:
            base_epoch = int(base_version["epoch"])
            epoch = int(version["epoch"])
            if epoch == base_epoch and version.get("root") != base_version.get("root"):
                errors.append(
                    "root changed but epoch did not increase; "
                    "declare the change with scripts/golden-epoch.py bump")
            elif epoch == base_epoch + 1:
                pass
            elif epoch != base_epoch:
                errors.append(
                    f"epoch moved {base_epoch} -> {epoch}; expected {base_epoch} "
                    f"or {base_epoch + 1}")
    for error in errors:
        print(f"FAIL golden-epoch: {error}", file=sys.stderr)
    if errors:
        return 1
    print(f"ok golden-epoch epoch {version.get('epoch')} root {root}")
    return 0


def cmd_digest(args) -> int:
    base = read_manifest(args.base_manifest)
    head = read_manifest(args.head_manifest)
    lines, _ = digest_lines(base, head)
    print("\n".join(lines))
    return 0


def cmd_bump(args) -> int:
    base = read_manifest(args.base_manifest)
    head = read_manifest(args.head_manifest)
    base_root = merkle_root(base)
    head_root = merkle_root(head)
    if base_root == head_root:
        print("FAIL golden-epoch: root unchanged; nothing to bump", file=sys.stderr)
        return 1
    version = read_version()
    if version.get("root") != base_root:
        print(
            f"FAIL golden-epoch: golden_version.txt root {version.get('root')} "
            f"!= base manifest root {base_root}; bump against the merge-base manifest",
            file=sys.stderr)
        return 1
    epoch = int(version["epoch"]) + 1
    lines, stats = digest_lines(base, head)
    entry = [
        f"epoch: {epoch}",
        f"root: {head_root}",
        f"base-root: {base_root}",
    ]
    if args.pr:
        entry.append(f"pr: #{args.pr}")
    entry.append(
        f"changed: {len(stats['changed_cases'])} cases, {stats['changed_stages']} stages")
    entry.append(
        "by-stage: " + ", ".join(
            f"{s}={stats['by_stage'][s]}" for s in sorted(stats["by_stage"])))
    entry.append(f"eval-changed: {len(stats['eval_changed'])} cases")
    entry.append("summary: |")
    for line in lines[:3]:
        entry.append(f"  {line}")
    entry.append("rationale: |")
    entry.append(f"  {args.rationale}")
    entry.append("")
    with LOG_FILE.open("a") as f:
        f.write("\n".join(entry))
    write_version(epoch, head_root)
    print("\n".join(lines))
    print(f"bumped to epoch {epoch} root {head_root}")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("root"); p.add_argument("--manifest", required=True)
    p.set_defaults(func=cmd_root)
    p = sub.add_parser("init"); p.add_argument("--manifest", required=True)
    p.add_argument("--rationale", required=True); p.add_argument("--pr", type=int)
    p.set_defaults(func=cmd_init)
    p = sub.add_parser("check"); p.add_argument("--manifest", required=True)
    p.add_argument("--base-version"); p.add_argument("--base-log")
    p.set_defaults(func=cmd_check)
    p = sub.add_parser("digest")
    p.add_argument("--base-manifest", required=True)
    p.add_argument("--head-manifest", required=True)
    p.set_defaults(func=cmd_digest)
    p = sub.add_parser("bump")
    p.add_argument("--base-manifest", required=True)
    p.add_argument("--head-manifest", required=True)
    p.add_argument("--rationale", required=True); p.add_argument("--pr", type=int)
    p.set_defaults(func=cmd_bump)
    args = parser.parse_args()
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
