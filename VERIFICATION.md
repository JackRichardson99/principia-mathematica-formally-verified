# Reproducing the Lean verification

## Current scope

On `main` at [`18a14c9`](https://github.com/JackRichardson99/principia-mathematica-formally-verified/commit/18a14c93ed0c2667229beca59f119d443aba0fb3) the [comparator run](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50578686073) passed on 20 December 2026 with 191 theorem targets and six definitions. Since 31 December 2026 `main` also holds provisional work on ∗9 to ∗37, with its own checks in the same workflow and in `dependency-graph.yml`. It is outside this count. [GitHub Actions](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions) has the run for each later revision.

How the scope grew: at the 18 December 2026 baseline, [the main-branch comparator run](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50397559691) succeeded at `c5a9c94`. The configuration includes 67 numbered ∗2 theorem targets plus two controls/editorial targets, and ∗2·33 as a separate definition. The [chapter report](CHAPTER-2.md) explains the historical review limits. The current configuration adds all 26 ∗3, all 58 ∗4 and all 38 ∗5 theorem entries and the definitions ∗3·01, ∗3·02, ∗4·01, ∗4·02 and ∗4·34, for 191 theorem targets and six definitions; see [CHAPTER-3-PILOT.md](CHAPTER-3-PILOT.md), [CHAPTER-3.md](CHAPTER-3.md), [CHAPTER-4.md](CHAPTER-4.md) and [CHAPTER-5.md](CHAPTER-5.md). The derived rules in `Principia.Rule` are not targets; they are checked through the targets that use them. The table below retains the early pilot targets as historical examples, not an exhaustive count; consult `comparator.json` for the full target list.

## Local checks

On Linux with Git, elan, Python 3, bubblewrap and working user namespaces, run `bash verify.sh` in a clean checkout. For compilation alone use `lake build`. Lake uses the pinned Lean release with no external Lean dependencies.

| Comparator target in Principia | Scope |
|---|---|
| detach | Modern detachment control from M1a |
| PM_2_01 | Taut with the repeated formula ¬p. (p. 104) |
| PM_2_02 | Add with ¬p as the new disjunct. (p. 104) |
| PM_2_1 | Unfold implication in identity ∗2·08. (p. 105) |
| PM_2_11 | Apply Perm to ∗2·1 by schematic detachment. (p. 105) |
| PM_2_12 | Instantiate ∗2·11 at ¬p and read the result via ∗1·01. (p. 105) |
| PM_2_13 | Lift ∗2·12 at ¬p by Sum and detach ∗2·11. (p. 106) |
| PM_2_14 | Permute ∗2·13 and unfold the implication. (p. 106) |
| PM_2_16 | Compose double-negation introduction with ∗2·03 via ∗2·05. (p. 107) |
| PM_2_17 | Permute via ∗2·03 then eliminate double negation by ∗2·14. (p. 108) |
| PM_2_15 | Print order: ∗2·12 and Syll, ∗2·03, then ∗2·14 and Syll. (p. 106) |
| PM_2_03 | Perm applied to two negated expressions (p. 104) |
| PM_2_04 | Exchange from Assoc |
| PM_2_06 | Corrected syllogism |
| E001_printed | Editorial proof of the summary variant, see [E-001](M1c.md) |
| PM_2_05 | Syllogism from Sum |
| PM_2_07 | Repeated disjunction from Add |
| PM_2_08 | Identity in the elementary fragment |

## Ledger consistency

Run `python3 scripts/check_ledger.py` and `python3 -m unittest discover -s Tests` to reconcile claimed numbered targets and definitions with the CSV, verify that historical dependency references exist, and exclude controls from theorem counts. These checks validate metadata, not proofs. The comparator and axiom reports remain mandatory.

Both modules are self-contained for Principia. The script compares their initial definitions byte for byte with Calculus.lean before building.

Read [the source report](M1b.md) and audit [Calculus.lean](Calculus.lean) before comparing the reference terms in Challenge with Solution. The comparator checks the listed declarations. Substitution, the semantic bridge, soundness and the interpretation example receive build checks and axiom reports. Review the actual proof lines separately.

The five primitive schemata are constructors. Their presence alone does not settle ∗1·72 or the interpretation of real variables. The historical targets, substitution and the control must be axiom-free. The semantic comparison uses classical logic. The script resolves external kernel paths from Lean and runs the comparator. Two temporary solutions must each compile and fail comparison for the changed declaration: one changes the conclusion of the detachment control to p, the other restates the last theorem of Challenge.lean, found at run time, as p ⊃ p. Nothing can depend on the last theorem, so the second control keeps compiling as chapters are added. The theorem targets are read from comparator.json, so the list is maintained in one place. Lean tests reject a wrong instance, mismatched detachment and use of the p. 104 proof for the p. 103 target.

Record the commit, run URL and targets together. A passing run covers that revision only. Apache-2.0 applies to the original verification code as detailed in NOTICE. ChatGPT drafted this work at Jack Richardson’s request. Claude later revised ∗2·15 and ∗2·67, added the second negative control and wrote the Bernays research proof.
