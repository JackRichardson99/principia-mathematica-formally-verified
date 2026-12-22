# Claude handover log

Cumulative record of Claude's assignments on this project from 22 December 2026, for Jack Richardson and for review by Codex. Every entry is provisional. Nothing here declares a milestone complete or publishes a conclusion. Starting state and evidence are in [BASELINE-RECONCILIATION.md](BASELINE-RECONCILIATION.md).

## Working rules in force

Jack's instructions of 22 December 2026: dedicated branches and draft PRs only; no merges into `main`, force-pushes or branch deletions; no `sorry`, `admit`, new axioms or weakened statements; keep Lean verification, transcription, reconstruction, modern proof and interpretation distinct; record suspected errors rather than correcting the text silently; use scans for notation; record exact commands and results. The local AGENTS.md asks for Principia publication at milestones; Jack's later instruction not to publish takes precedence, so proposed Principia updates are written below instead.

## Environment

- Lean 4.35.0 (`eb6cafb7`), from the GitHub release archive, linked with `elan toolchain link` because `release.lean-lang.org` is refused by this session's network.
- `bwrap` (bubblewrap) is not installed, so `lake comparator` and therefore `bash verify.sh` cannot complete locally. Comparator evidence comes from GitHub CI. Installing bubblewrap here awaits Jack's yes.

## Assignment log

### Task 01 · Baseline reconciliation · 22 Dec 2026

- Branch `docs/baseline-reconciliation` from `main` 18a14c9. Adds BASELINE-RECONCILIATION.md and this file. No Lean, ledger or script changes.
- Verification on `main`: `lake build` succeeded; `lake env lean Solution.lean` gave 197 no-axiom lines and 5 classical semantic results; `python3 scripts/check_ledger.py` reported 189/189 and 6 definitions; `python3 -m unittest discover -s Tests` ran 16 tests OK. `verify.sh` stopped at the comparator (no `bwrap`).
- Findings that change later work: #84's role check fails against S1's eight new declarations; #83 and #20 give conflicting accounts of ∗3·3; `verification/section-a-controls` has no PR and conflicts with S4 and S2; #43's CI awaits maintainer approval; #10 is superseded except four documentation lines.

### Assignment 2 · H2 calculus specification · in progress

- Branch `audit/section-a-calculus-specification`, commit 6ff4b7b on 18a14c9. Adds `Tests/Lean/CalculusSpec.lean` and `scripts/check_calculus_spec.sh`.
- Local run: `bash scripts/check_calculus_spec.sh` passed. The specification holds in Calculus, Challenge and Solution, and each of six built mutations of Calculus.lean (reversed implication, substitution ignoring σ, changed minor premise of mp, reassociated ∗1·5, an extra schema, an extra connective) fails with exactly one named error.
- Open: wire into CI; human approval of the specification against Vol. I pp. 95–102.

## Outstanding questions for Jack

1. May I install bubblewrap in this cloud session so that `bash verify.sh`, including the comparator, runs locally?
2. #43 (skishore23) needs a maintainer to approve its workflow run before CI evidence exists.

## Proposed Principia updates (not posted)

- **Research notes:** none yet; a note on the baseline would only restate this file.
- **Exposition:** none.
- **Paper:** none.
- **Lean ledger:** none; no new verified declarations.
- **Discussion:** whether the comparator compares theorem statements syntactically, which decides whether ∗3·1 and ∗3·11 keep their unexpanded form on the Solution side.
- **Project status:** the page cites #96, #41 and #97 as the latest drafts; GitHub now reaches #106, #69 and #107. The formalization stage is blocked by the platform's Challenge.lean size limit, not by verification.
