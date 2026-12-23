# Verification baseline (CC-045)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.

**Commit:** `329404c47907622b0d5b8a0cb82a8b7f1442e35c`, the head of draft PR #184 when
CC-045 began. Everything in `handover/cc-065` was built on it.

## CI on that commit

| Check | Event | Run | Result |
|---|---|---|---|
| Comparator | pull request | 51431043456 (check 158923777410) | success, 20:29–20:41 UTC |
| Quantifier and ramified calculi | pull request | 51431043456 (check 158923777852) | success, 20:29–20:31 |
| Comparator | push | 51431036366 (check 158923754966) | success, 20:29–20:50 |
| Quantifier and ramified calculi | push | 51431036366 (check 158923754580) | success, 20:29–20:31 |

No review comment and no merge conflict at that time.

## Theorem inventory

| Record | Modules | Theorems | No axiom | propext | propext, Quot.sound | with Classical.choice | Quot.sound |
|---|---|---|---|---|---|---|---|
| `cc-012` | 11 | 368 | 196 | 30 | 58 | 84 | 0 |
| `cc-027` | 5 | 286 | 71 | 23 | 74 | 116 | 2 |
| `cc-044` | 11 | 370 | 120 | 49 | 156 | 42 | 3 |
| **baseline** | **27** | **1024** | 387 | 102 | 288 | 242 | 5 |
| `cc-065` (new) | 14 | 354 | 79 | 35 | 144 | 86 | 10 |

The axioms are Lean's own three. The axioms *of the calculi* (comprehension,
reducibility) are not Lean axioms. They are a predicate `Ax` in the type of each
derivation, so a theorem shows in its statement what it rests on.

Section A is counted apart: 206 ledger entries, 189 of 189 targets
(`check_ledger.py`); 2384 declarations in `semantic_regression.py`.

## Limitations at the baseline

1. No independent review of any CC assignment has been recorded.
2. The countermodels restricted functions of order 1 only, so nothing was known
   about reducibility for functions of functions.
3. Three propositions of ∗13 were missing: ∗13·192, ·21, ·22.
4. No conservativity theorem, in either direction.
5. "Predicative" was read by order alone; bound function variables of every order
   were allowed, against PM p. 173.
6. Church (1976) was known at second hand only.
7. Four open M2 questions (`XTrace`/`GTrace`, ∗9·31, ∗9·21–·521, `TTrace`).

What became of 2 to 7 is in `CC-065-HANDOVER.md`.
