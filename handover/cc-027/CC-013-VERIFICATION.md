# Verification of PR #184 at `8780159` (CC-013)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.

**Checkpoint.** Commit `87801591a6de2e894934dbb24a076b209138d1a1` on
`claude/wonderful-noether-6qdxbd` is the revision of #184 that Codex inspected.
Later commits only follow it; nothing before it is rewritten. To reproduce it:

```sh
git fetch origin claude/wonderful-noether-6qdxbd
git checkout 87801591a6de2e894934dbb24a076b209138d1a1
lake build Solution Calculus Challenge && python3 scripts/check_cc012.py
```

## Outcome on GitHub

| | pull request | push |
|---|---|---|
| Run | 51403873991 | 51403861834 |
| Job | 158830061008 | 158830024480 |
| Result | success | success |
| Steps | 87 of 87 succeeded | 87 of 87 succeeded |
| Attempt | 1 | 1 |
| Time | 16 min 47 s | 19 min 2 s |

- **Limit:** 25 minutes. Neither run came near a timeout, so no step was changed.
- **Compiler:** Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`;
  Lake 5.0.0-src+eb6cafb.
- **Comparator:** "Your solution is okay!" (pull-request run, 18:14:23 UTC).
- **Clean or cached:** clean. The cache lookup reported "Cache not found" and
  nothing was saved. The step "Build the solution" reuses modules built earlier
  in the same job, not from another run.
- **Failed or retried checks:** none.
- **Slowest steps (pull request):** CC-002 to CC-010, 42 s; CL-107, 35 s; CL-122
  and CL-172, 32 s each; CL-105 and CL-119, 30 s each.

## Warnings

- `Solution.lean:44:39`, `1366:29`, `1366:31`: unused variable names. Older than
  this programme and harmless. The file was not changed.
- One unused variable in a temporary file of the negative tests.
- The Lean action reports that it had no cache path to save.
- Python `ResourceWarning`s for unclosed files in `Tests`.

The CC modules themselves compile without a warning; their check fails on one.

## Axioms

All 368 recorded declarations of CC-002 to CC-010 use at most `propext`,
`Classical.choice` and `Quot.sound`. The check compares each report with the
record in both directions. The per-declaration list is
`AXIOM-DEPENDENCIES.csv`.

## What depends on unreviewed drafts

The base of this programme is `f983534`. It merges the heads of drafts #181,
#182 and #183 and is not itself on a permanent branch. `git merge-base` with
`research/generalized-logic` is `3295c44`.

Imports of the new modules, by where the imported file already stands:

| Imported modules | Where |
|---|---|
| 20, among them `Binding`, `SectionB`, `ContractionPackage`, `RamifiedTypes` | `research/quantified-logic` |
| 23, among them `ExtendedScope`, `Generalized911`, `TypedSemantics` | `research/generalized-logic` |
| `ContextMeta`, `PredSubst`, `RenameGen`, `TraceI`, `TraceIStar9`, `TraceIStar9Subst` | **only in earlier drafts** |

- **On permanent branches only:** `QuantKit`, `Star10Full`, `QuantReplace`,
  `TermSpec`, `Star11Boundary`, `Star12Boundary`, and after the checkpoint
  `TermExtension` and `M3/RamifiedCalculus`. So ∗10 in `XTrace` and `GTrace`,
  replacement under quantifiers and the term results do not rest on an
  unreviewed draft.
- **On earlier drafts as well:** `FormulaSubst`, `Star9Compound`,
  `Star9Quantified`, `Star10Elementary`, `Bridge`, and after the checkpoint
  `MultiQuant`, `Star11Full`, `MultiControls`. The last three need them only
  through `Star10Elementary` and what it imports.
- **Originating after `f983534`:** all 368 declarations recorded in `cc-012` and
  all 286 recorded in `cc-027`. One older Lean file was edited,
  `Star10Readiness.lean`, in commit `ce30fe5`, to correct the ∗10·5 premise.

Being on a permanent branch does not mean that a module has been proved
faithful to PM; it says where it was reviewed and merged.
