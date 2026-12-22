# Programme II verification results

Recorded by Claude on 22 Dec 2026. Lean 4.35.0 (elan). Provisional, pending review by Codex.

## CI (GitHub Actions, `comparator.yml`)

Every Programme II draft PR (#125–#134) had both checks succeed on its current head when last read, including `verify.sh`, which the workflow runs (checked on the M2 branches). #111 stays red by design (∗2·33 fixture clash, a decision for Codex and Jack). #128 is documentation only.

## Local checks

For each module: rebuild its imports with `lake env lean -o .lake/build/lib/lean/Research/M2/<M>.olean Research/M2/<M>.lean` in dependency order, then run `lake env lean Research/M2/<Module>.lean`. No module reported `error` or `sorry`. All 59 axiom lines are listed in VERIFIED-DECLARATIONS.csv:

| PR | Module | Declarations | Axiom-free |
|---|---|---|---|
| #125 | Solution.lean (PM_2_38, PM_4_2) | 2 | 2 |
| #126 | ExistentialUniform | 8 | 0 |
| #127 | DefinitionTests | 15 | 10 |
| #129 | Star93Pilot | 4 | 4 |
| #130 | Star951 | 5 | 5 |
| #131 | TraceSoundness | 7 | 4 |
| #132 | Star931Extended | 7 | 4 |
| #133 | BindingExamples | 4 | 4 |
| #134 | Conservativity | 7 | 5 |

## Limitations

- **Local `verify.sh`:** it fails here, because its bwrap sandbox cannot bind-mount a symlinked `.lake` ("Can't bind mount"). It was not run locally; CI runs it.
- **Shared `.lake`:** worktrees share one build directory, so each module was checked right after rebuilding its own stack.
- **Gutenberg:** returned 403 through the proxy. No transcription was re-fetched.
