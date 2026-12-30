# Section A · The theory of deduction · Close report

**Volume I, Part I, Section A, ∗1–∗5, pp. 95–131 · 18 December 2026 · Issue [#7](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/7) · Status: machine-checked, historical review pending**

Every one of the 189 numbered theorem entries of Section A has a Lean derivation in the elementary calculus, checked by Lean, Nanoda and Con-Ron against a challenge statement. This report closes M1's proof work. It gives the census of all 206 entries, the evidence for the checks, the open source questions and the limits of the model. **It does not claim that Section A is historically reviewed, and it says nothing about the rest of Volume I.**

## Census of the 206 entries

| Chapter | Pages | Theorems | Definitions | Primitive propositions | Primitive rules | Total |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| ∗1 | 95–101 | 0 | 1 | 5 | 5 | 11 |
| ∗2 | 102–113 | 67 | 1 | 0 | 0 | 68 |
| ∗3 | 114–119 | 26 | 2 | 0 | 0 | 28 |
| ∗4 | 120–127 | 58 | 3 | 0 | 0 | 61 |
| ∗5 | 128–131 | 38 | 0 | 0 | 0 | 38 |
| **Section A** | | **189** | **7** | **5** | **5** | **206** |

Status in the [ledger](ledger/ledger-m1.csv):

- **189 theorems `proved`.** Each is a comparator target with a derivation in `Solution.lean`. ∗3·03 is counted here, although it is a rule in form; see [CHAPTER-3-PILOT.md](CHAPTER-3-PILOT.md).
- **6 definitions `landed`.** ∗2·33, ∗3·01, ∗3·02, ∗4·01, ∗4·02 and ∗4·34 are compared as definitions.
- **10 ∗1 entries `stated`.** ∗1·01 is the definition `imp` in the shared calculus. The five primitive propositions are the constructors of `Derives`. ∗1·1 and ∗1·11 are detachment. ∗1·7 and ∗1·71 hold by construction of `Formula`.
- **1 entry `todo`.** ∗1·72 is modeled by schemata and substitution, with no declaration of its own.

See [CHAPTER-1.md](CHAPTER-1.md) for the ∗1 dispositions.

## Evidence

- **Configuration.** [comparator.json](comparator.json) lists 191 theorem targets: the 189 numbered theorems, the detachment control `detach` and the editorial variant `E001_printed`. It also lists six definitions. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`, and `verify.sh` refuses to run if that list changes.
- **Axioms.** Lean reports that every theorem target, and the substitution metatheorem `instantiate`, depends on no axioms at all.
- **Controls.** Two temporary solutions must compile and fail comparison. One changes the conclusion of `detach`. The other restates the last theorem target, currently ∗5·75, as p ⊃ p.
- **Runs.** On the branch of [PR #13](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/13), the Comparator workflow passed on the revision that completed ∗5 ([run 50404387551](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50404387551), commit `5c7e97b`). [GitHub Actions](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/workflows/comparator.yml) holds the run for each later revision. The PR was merged on 20 December 2026 and the [run on the merge commit `18a14c9`](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50578686073) passed.
- **Metadata.** `python3 scripts/check_ledger.py` reports 189/189 numbered theorem targets, 2 controls and 6 definitions, and checks that no printed citation in `deps_pm` points forward.

## Fidelity of the proofs

A comparator pass shows that each derivation proves its challenge statement. It does not show that the derivation follows the printed demonstration. Each chapter report classifies its proofs against the printed citations, which come from PM-MATS.

| Chapter | Report | Follows the printed citations | Supplies steps | Equivalent form of a citation | Different route |
| --- | --- | ---: | ---: | ---: | ---: |
| ∗2 | [CHAPTER-2.md](CHAPTER-2.md) | 60 | 7 | — | 0 |
| ∗3·03 | [CHAPTER-3-PILOT.md](CHAPTER-3-PILOT.md) | — | — | — | — |
| ∗3·1–∗3·48 | [CHAPTER-3.md](CHAPTER-3.md) | 11 | 5 | 9 | 0 |
| ∗4 | [CHAPTER-4.md](CHAPTER-4.md) | 44 | 12 | 1 | 1 |
| ∗5 | [CHAPTER-5.md](CHAPTER-5.md) | 13 | 25 | 0 | 0 |

The ∗2 report judges each local demonstration; see it for the sources it used. The pilot reconstructs the derived rule ∗3·03 and is not classified on this scale. **These counts are of 31 December 2026.** At the close of the proof work, on 18 December, 24 routes differed from the print (4, 7 and 13) and 13 used an equivalent form (7, 1 and 5). An AI-assisted [comparison with the 1910 images](SECTION-A-COLLATION.md) of 121 routes followed, and 67 proofs of Section A were then revised. The revisions preserve all 189 numbered statements. Of the 67, 30 change their sets of numbered dependencies. 27 of those gain citations from the corrected ledger, and none loses one that it used before. Several others make the printed line divisions or the order of the demonstration clearer, and the rest only set out the same argument more fully. Codex, another AI, read all 67 in their old and new form, from the files and without running Lean. It found none circular or weaker than before.

The chapter reports, also AI-drafted, now class one route as different, ∗4·32, where an argument about implications stands in place of the cited ∗4·12. That is a count of classifications. ∗4·73, ∗5·3 and ∗5·35 are unchanged proofs that were classed anew, and more than one demonstration stays historically uncertain. At ∗5·54, for example, the proof uses ∗2·16 while the ledger keeps ∗2·03. Independent review is open for all of it.

## Source questions

Resolved discrepancies are recorded in [ledger-m1.md](ledger/ledger-m1.md):

- **Genuine 1910 print errors.** E-001 (∗2·06 in the summary, p. 103), E-002 (∗2·52, p. 112) and E-003 (∗3·03, p. 116).
- **Transcription errors in Wikisource.** E-004–E-007.
- **Transcription error in Gutenberg.** E-008, at ∗1·4.

Still open:

- **∗2·8.** Both transcriptions cite ∗2·38 in the second step, but the dependency index omits it. Check against the scan.
- **Readings of scope dots** that a reviewer should confirm against the scans:
  - the left grouping of ∗2·33, confirmed in two transcriptions but used throughout;
  - ∗4·87 as a product of three adjacent equivalences;
  - ∗5·53, with left-grouped triple disjunction and product;
  - ∗5·75, with its two scope levels.
- **The printed Errata.** Items touching Section A, and the E-008 Gutenberg slips, are not yet folded into the errata ledger.
- **Second edition.** The second-edition pages for ∗3–∗5 have not been collated.

## Limits of the model

- **Elementary propositions only.** `Formula` has numbered propositional variables, negation and disjunction. There are no individuals, propositional functions, apparent variables or types. The results say nothing about ∗9 and beyond, and PM's own notes to ∗4·78 and ∗4·79 warn that some analogues fail for classes.
- **Real variables by syntax.** Identification of real variables (∗1·11, ∗1·72) is modeled by a shared environment and exact matching in detachment, not by a type discipline.
- **Assertion.** The model does not distinguish asserting a proposition from asserting a propositional function.
- **Soundness is classical.** `Principia.sound` reads formulas classically. The historical derivations use no axioms, but the check that the primitives are not too strong uses Lean's classical logic.
- **Derived rules.** The unnumbered steps the authors use, such as Syll, Comp and the replacement of equivalents, are proved once as rules in `Principia.Rule` and then applied. A reader of a Lean proof sees the rule name, not the expanded chain.

## What remains for M1

- [ ] Independent historical review of ∗2–∗5 against the 1910 scans, starting with ∗4·32 and the 67 rewritten proofs.
- [ ] Review the ∗1 dispositions ([issue #2](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/2)).
- [ ] Resolve the ∗2·8 citation and confirm the scope-dot readings listed above.
- [ ] Fold the printed Errata into the errata ledger.
- [x] Add the run on the merge commit ([run 50578686073](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50578686073)).

**AI assistance.** Claude (Claude Code) wrote this report at Jack Richardson's request. The ∗2 proofs and earlier metadata were drafted with ChatGPT under the project owner's direction.
