# Language reference

Notes on the semantics of Malgo's surface language. This document currently
covers `label` and `goto`; the executable examples are in
`test/testcases/malgo/LabelGoto.mlg`, which the interpreter, the Go backend,
and the self-hosted evaluator all run with the same result.

## `label` and `goto`

`label k e` captures the continuation of the whole `label` expression — that
is, everything that will happen with the expression's result — and binds it
to `k` while evaluating `e`. If `e` returns a value normally, that value is
the result of the `label` expression.

The captured continuation is abortive. Its type is `a -> _|_`, where `a` is
the result type of the `label` expression:

```malgo
-- Early exit: the `2i64#` after the goto never runs, so this returns `1i64#`.
def earlyExit = { _ ->
  label k (let _ = goto(1i64#, k); 2i64#)
}
```

`goto(v, l)` jumps to `l` with the value `v`. What happens depends on what
`l` evaluates to:

- If `l` is a captured continuation, `goto` discards the current
  continuation and resumes the captured one with `v` as the result of the
  corresponding `label` expression. It never returns to the context of the
  `goto` itself, so the `goto` expression has bottom type `_|_`. The type
  checker requires `v` to have the `label` expression's result type `a`.
- If `l` is a function value, `goto(v, l)` is ordinary application: the
  function is called with `v` and its result is delivered to the current
  continuation as usual.

The target of `goto` is an arbitrary expression, not only a name bound by
`label`.

A captured continuation is a first-class value:

- **Multi-shot.** `k` may be invoked more than once. Each invocation resumes
  the continuation after the `label` expression again, with the new value.
- **Escape.** `k` may be returned from the `label` expression, stored, and
  invoked after the `label` expression has finished, from outside its scope.

The semantics are uniform in every position. In particular, a `label` in
producer position (for example, in argument position) captures the same
continuation as one in statement position:

```malgo
-- Producer-position label (argument position): prints `8`.
def producerLabel = { _ ->
  printI64 (label k goto(8i64#, k))
}
```

### Relation to delimited continuations

`label`/`goto` is the foundation on which multi-shot delimited continuations
(`control0`/`prompt0`) are planned to be built. When those are added,
`label k e` is intended to remain as sugar for their composition: a prompt
around `e`, with `k` bound to the abortive continuation that jumps back to
that prompt. `control0` and `prompt0` are not part of the current surface
syntax.
