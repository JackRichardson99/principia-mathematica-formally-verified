# ∗9 with ∗9·1 for elementary functions only (CC-129 to CC-135)

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Nothing here has been independently verified.** Draft only, started from `dac647e`, the head of
PR #188. No existing Lean file was changed: `Trace`, `XTrace` and `GTrace` are as they were, and `Trace`
stays the broader calculus for comparison. No new primitive proposition is added anywhere. The
theorems are about calculi defined in Lean, not about PM itself.

## 1. Results

| | Outcome | Lean |
|---|---|---|
| CC-129 | The restricted calculus `Hist`: the rules of `Trace`, with ∗9·1 at elementary functions only | `HTrace`, `trace_iff`, `hist_trace` |
| CC-130 | The print uses ∗9·11 once, in ∗9·31, at an elementary function. In Lean, every use in `Trace` is elementary; only `GTrace` and its variants go further | `STAR-911-USES.csv` |
| CC-131 | **∗9·21 is not derivable in `Hist`.** Its printed proof uses ∗9·1 at a function with (∃y) in it, line (3) | `not_921`, `printed_921` |
| CC-132 | **∗9·22 is not derivable in `Hist`**, for the same reason, independently of ∗9·21 | `not_922`, `printed_922` |
| CC-133 | **∗9·31 is not derivable in `Hist`**, by the printed route or any other | `not_931`, `not_931_stage`, `histX_931` |
| CC-134 | 130 propositions of ∗9 to ∗11, each decided, for elementary letters: 32 in `Hist`, 98 not | `HistTable.lean`, `STAR-9-10-11-DEPENDENCIES.csv` |
| CC-135 | **Generalized ∗9·1 is not admissible in `Hist`.** The extension is conservative exactly for formulas whose prefix is ∀…∀ or ∀…∀∃ | `not_91`, `hist_iff` |

"Not derivable" is a theorem in each case, not a failed search. It holds for the calculus as defined in §2.

## 2. The calculi

| | ∗9·1 at | definitions ∗9·01 to ∗9·08 |
|---|---|---|
| `Hist` | elementary matrices | as in `Trace` |
| `Stage` | those, and (∃y).elementary | as in `Trace` |
| `HistX` | elementary matrices | ∗9·03 to ∗9·06 with any side formula, as in `XTrace` |
| `Trace` | every matrix | as before |

∗9·11 is for elementary matrices in all four. `Hist` is the calculus of CC-129. `Stage` and `HistX` are there
only to show which single relaxation brings a proposition back. The evidence for the restriction, and
the evidence against it, is in `HISTORICAL-READING.md`.

## 3. Why

Drawing the quantifiers of a formula to the front by ∗9·01 to ∗9·08, ∀ before ∃ as ∗9·07 and ∗9·08 say,
gives a prefix (`pre`) that no definitional step changes. The elementary propositions have none,
∗9·1 and ∗9·11 at elementary functions give one ∃, and detachment and generalization
never produce a second ∃ or a ∀ after the first (`hist_low`). ∗9·21 and ∗9·22 have the prefix ∀∃∃, ∗9·31 has ∀∃∀.

The number of ∃ in the prefix (`cnt`) does not depend on the order. So ∗9·21, ∗9·22 and ∗9·3 stay
underivable in `HistX` (`histX_cnt`). ∗9·31 has one ∃ only, and there it returns by its printed lines, which
cite ∗9·03 with (∃z).φz as side formula and do not use ∗9·1 at all (`histX_931`).

Conversely, a theorem of `GTrace` with prefix ∀…∀∃ has an elementary disjunction of instances that is a tautology
(`herbrand`), and ∗9·11 at elementary functions folds it up again (`collapse`). That is `hist_iff`:
over a context with a supply of names, for well-typed p with no idle quantifier,
`Hist` proves p if and only if `GTrace` proves p and `low (pre p) = true`.

## 4. Answers for CC-135

- **Admissible?** No. No instance of ∗9·1, or of ∗9·11, at a function that contains a quantifier
  is derivable, even in `HistX` (`not_91`, `not_911`).
- **Conservative?** Over all formulas, no: ∗9·21 separates them. Over elementary propositions, yes
  (`elementary_conservative`), and over all formulas of prefix ∀…∀ or ∀…∀∃ (`trace_conservative`). Beyond those
  `Hist` proves nothing.
- With ∗9·1 also at (∃y).elementary: exactly the theorems with prefix ∀…∀, ∀…∀∃ or ∀…∀∃∃ (`stage_iff`).

## 5. The dependency table (CC-134)

One row for each entry of ∗9 to ∗11, 155 with rules, definitions and typing statements.

| | in `Hist` | needs more; `Stage` suffices | needs more than `Stage` |
|---|---|---|---|
| ∗9 (29) | 25 | ∗9·21, ∗9·22, ∗9·3 | ∗9·31 |
| ∗10 (49) | ∗10·1, ·12, ·24, ·26, ·31, ·311, ·53 | 18 | 24 |
| ∗11 (52) | none | ∗11·1, ·26, ·36, ·61 | 48 |

- **Generalized ∗9·1.** 96 of the 98 are not in `HistX` either. The two exceptions are ∗9·31
  and ∗10·52 (`histX_1052`), where wider scope definitions are enough.
- **Generalized ∗9·11.** None of the 130 needs it when the letters are elementary: each is then in `XTrace`
  by earlier results. With quantified letters, 24 are proved so far only in `GTrace`, which has it.
  Whether those 24 need it is part of the open question `XTrace` against `GTrace`.
- **Printed routes.** 25 entries are theorems of `Hist` although their printed proofs pass through ∗9·21 or
  ∗9·22. Their proofs would have to be changed, not their statements. The other way round, 15 entries are
  outside `Hist` although no printed citation leads to ∗9·21, ∗9·22, ∗9·3 or ∗9·31. There the strength enters
  through ∗1 to ∗5 applied to quantified propositions, which the print does not cite by number.
- **Equivalences.** Most of ∗10 fails as an equivalence and holds in `Hist` as two implications. The
  column "halves" gives each half.

The table concerns ∗10 and ∗11 as derived from ∗9. In the alternative method of ∗10 (p. 144)
∗10·1, ∗10·11 and ∗10·12 are primitive and ∗9·1 is not used, so nothing here applies to it.

## 6. Limits

1. `Hist` is one pass of the process of ∗9: from elementary to first-order propositions. PM says (p. 136, p. 142) that
   the process can be repeated for further apparent variables. Repeating it means taking ∗9·1 again
   at functions that are no longer elementary. How far that differs from `Trace` is a matter of reading.
2. ∀ before ∃ is what ∗9·07 and ∗9·08 print. `HistX` drops that order; its exact strength is open.
3. All letters of the table are elementary. Quantified letters are covered only by the general theorems of §3.

## 7. Files

| File | |
|---|---|
| `Research/M2/HistTrace.lean` | CC-129 to CC-133. The calculi, prefix and count, what is not derivable |
| `Research/M2/HistConservative.lean` | CC-135. `hist_iff` |
| `Research/M2/HistStage.lean` | `stage_iff`, the printed lines of ∗9·21, ∗9·22, ∗9·31, and ∗10·52 |
| `Research/M2/HistTable.lean` | CC-134. One verdict theorem for each entry, written by `scripts/hist_table.py` |
| `STAR-9-10-11-DEPENDENCIES.csv` | CC-134. The table |
| `STAR-911-USES.csv` | CC-130. Written by `scripts/star911_uses.lean` from the compiled proofs |
| `HISTORICAL-READING.md` | the evidence on p. 134 to p. 144 |
| `OPEN-AND-FAILED.md` | what is open, what was tried |
| `VERIFIED-DECLARATIONS.csv` | 490 theorems with their axioms |

## 8. Suggested order of review

1. `HISTORICAL-READING.md` against the page images, and the definition of `HTrace`.
2. `pre`, `mix` and `hist_low`, on paper.
3. `hist_iff`, with `Valid`, `herbrand` and `collapse`.
4. `printed_921` against p. 139 and `histX_931` against p. 140.
5. The statement of `stage_iff`, then a few rows of the table.

## 9. Reproduction

As in `handover/cc-120/REPRODUCTION-INSTRUCTIONS.md`, and then `python3 scripts/hist_table.py --check` and
`lake env lean --run scripts/star911_uses.lean`. `check_cc012.py`, `check_handover_names.py` and the hash check
read this directory too. No check was removed or relaxed.
