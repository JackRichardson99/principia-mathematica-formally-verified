# ∗3·3 (Exp): dependency reconciliation (CL-127)

Status: provisional, pending independent review by Codex. 23 December 2026.

The ledger's `deps_pm` for ∗3·3 cited ∗2·03, while the Lean proof uses ∗2·15 and ∗2·17. This record separates the four kinds of dependency involved, shows which reading of the printed citation is correct, and records the one metadata correction made.

## The four layers

| Layer | ∗3·3 | Source |
| --- | --- | --- |
| Printed citations | [Id.(∗3·01)], [Transp], [Id.(∗1·01)], [Comm], [Transp]; the steps are joined by Syll | 1910 p. 117, as recorded by the repository's facsimile review (CHAPTER-3.md, note on ∗3·3; Wikisource djvu page 139). Not re-read in this session, because Wikisource cannot be reached from here. |
| Editorial annotation (PM-MATS, original `deps_pm`) | ∗1·01 ∗1·11 ∗2·03 ∗2·04 ∗2·05 ∗2·08 ∗3·01 | `ledger/ledger-m1.csv` before this change, filled 2026-12-16 from PM-MATS `pmdata.json` |
| Direct Lean dependencies | ∗2·04 ∗2·05 ∗2·08 ∗2·15 ∗2·17 | `python3 scripts/dependency_layers.py 3.3` (uses `scripts/lean_refs.py`) |
| Transitive Lean dependencies | ∗1·2 ∗1·3 ∗1·4 ∗1·5 ∗1·6 ∗2·03 ∗2·04 ∗2·05 ∗2·07 ∗2·08 ∗2·1 ∗2·11 ∗2·12 ∗2·13 ∗2·14 ∗2·15 ∗2·17 | same command, `closure` line |

∗1·01, ∗1·11 and ∗3·01 are left out of the two Lean layers, as in the chapter reports: they are the definitions of ⊃ and the product, and detachment.

## What the printed "Transp" can be

Transp is the printed name of ∗2·03, ∗2·15, ∗2·16 and ∗2·17 (1910 p. 103). The printed demonstration uses it twice, and gives no number either time. Writing X for ∼p ∨ ∼q:

- line 2 goes from ∼X ⊃ r to ∼r ⊃ X;
- line 5 goes, under p, from ∼r ⊃ ∼q to q ⊃ r.

`Research/SectionA/Star33Dependencies.lean` proves, for arbitrary formulas, that line 2 is an instance of ∗2·15 and of no other member of Transp, and that line 5 is an instance of ∗2·17 and of no other member. The comparison is equality of `Formula` terms, so the definitions of ⊃ and the product are already unfolded. The two positive results use no axioms. The six exclusions use `propext` and `Quot.sound`, through `simp`.

So PM-MATS's ∗2·03 is not the proposition used at either Transp step. It is a transitive dependency only: the Lean proofs of ∗2·15 and ∗2·17 use ∗2·03, and the ledger's PM-MATS entries for ∗2·15 and ∗2·17 list it as well. The original value also lists one Transp proposition for two printed Transp steps.

## Correction made

`ledger/ledger-m1.csv`, row ∗3.3, `deps_pm`:

- before: `*1.01 *1.11 *2.03 *2.04 *2.05 *2.08 *3.01`
- after: `*1.01 *1.11 *2.04 *2.05 *2.08 *2.15 *2.17 *3.01`

The row's `errata` field now ends with a note that points here. The reference count reported by `scripts/check_ledger.py` goes from 560 to 561. README.md and `ledger/ledger-m1.md` say so.

What is kept unchanged:

- The original PM-MATS value, above and in git history (`fb3bef9` and earlier).
- The "Printed citations (PM-MATS)" column of CHAPTER-3.md. It reports what PM-MATS gives, so it still reads ∗2·03. The classification there already reads "Variant (Transp as ∗2·15 and ∗2·17)".
- The printed text. Nothing here changes what PM prints. The correction concerns only which numbered proposition the name "Transp" stands for at each step.

## Same pattern elsewhere (not corrected)

∗3·37 shows the same pattern: `deps_pm` has ∗2·03, and the Lean proof uses ∗2·16 for the printed Transp (CHAPTER-3.md: "Variant (Transp is ∗2·16)"). It was not part of this assignment, so it is left unchanged. The same Lean check would settle it. Other named citations with several readings (Syll, Simp, Transp) may hide similar cases among the 26 entries that CL-012 listed with an unused printed citation.

## Commands

```
python3 scripts/dependency_layers.py 3.3
lake env lean Research/SectionA/Star33Dependencies.lean
python3 scripts/check_ledger.py
```
