# Error fixtures

The `error` mode in `scripts/cli-gate.sh` includes a testcase only when it
has a companion `<name>.mlg.expect` sidecar. The sidecar names the expected
failure phase: `parse`, `rename`, `eval`, or `type`.

The gate runs each fixture with `malgo eval --infer FILE` and checks for a
nonzero exit status. It does not compare diagnostic text. Fixtures without
an `.expect` sidecar are not part of this mode.
