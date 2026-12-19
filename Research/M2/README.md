# M2 census and design questions

**Volume I, Part I, Sections B and C, ∗9–∗14 and ∗20–∗25 · Issue [#8](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/8) · Status: preliminary census from PM-MATS; no design chosen**

This note starts the M2 design spike. It counts the entries M2 covers, shows which Section A results they rely on, and sets out the encoding questions that need the project lead's decision. **It is not a ledger and makes no coverage claim.** The counts come from the PM-MATS dependency data (`pmdata.json` from [ui-libraries/principia](https://github.com/ui-libraries/principia)), the same source as the ∗1–∗5 `deps_pm` column, and have not been checked against the scans. PM-MATS pages follow its own pagination, which for Section A runs a few pages behind the 1910 print, so the page ranges are left out here.

## Census

The chapter titles are given from memory and should be confirmed against the scan when the ledger is built. The column headed *nt* counts entries that PM-MATS marks as having no proof text in its data (`Pp(nt)` or `Thm(nt)`).

| Chapter | Section | Title | Entries | Definitions | Primitive propositions | Theorems | nt |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| ∗9 | B | Extension of the theory of deduction from lower to higher types of propositions | 49 | 10 | 6 | 33 | 9 |
| ∗10 | B | Theory of propositions containing one apparent variable | 56 | 3 | 0 | 53 | 5 |
| ∗11 | B | Theory of two apparent variables | 61 | 6 | 0 | 55 | 4 |
| ∗12 | B | The hierarchy of types and the axiom of reducibility | 2 | 0 | 2 | 0 | 0 |
| ∗13 | B | Identity | 28 | 3 | 0 | 25 | 0 |
| ∗14 | B | Descriptions | 51 | 4 | 0 | 47 | 0 |
| ∗20 | C | General theory of classes | 66 | 11 | 0 | 55 | 4 |
| ∗21 | C | General theory of relations | 58 | 10 | 0 | 48 | 4 |
| ∗22 | C | Calculus of classes | 79 | 7 | 0 | 72 | 0 |
| ∗23 | C | Calculus of relations | 79 | 6 | 0 | 73 | 0 |
| ∗24 | C | The universal class, the null class, and the existence of classes | 73 | 3 | 0 | 70 | 0 |
| ∗25 | C | The universal relation, the null relation, and the existence of relations | 73 | 3 | 0 | 70 | 0 |
| **Total** | | | **675** | **66** | **8** | **601** | **26** |

What the data does not settle:

- **∗10.** PM-MATS lists no primitive propositions in ∗10 and marks ∗10·11, ∗10·121, ∗10·122 and ∗10·13 as `Thm(nt)`. In the print, ∗10 sets out its own primitive propositions as an alternative to ∗9. The ledger must classify these from the scan, not from PM-MATS.
- **∗12.** Only the two axioms of reducibility, ∗12·1 and ∗12·11, are listed.
- **∗23 and ∗25.** PM-MATS records no citations for any of their 152 entries, so their dependencies must be transcribed from the demonstrations.

## What M2 needs from Section A

PM-MATS records 658 citations from ∗9–∗25 to 88 distinct entries of ∗1–∗5. The most cited are ∗1·11 (165), ∗4·22 (90), ∗2·03 (28), ∗1·01 (24), ∗4·2 (22), ∗3·26 (19), ∗2·06 (19), ∗4·01 (19) and ∗3·43 (13). An encoding for M2 must therefore make the Section A results available for propositions that contain apparent variables, not only for elementary ones. In PM this is the work of ∗9, which extends the theory of deduction from elementary propositions to propositions of higher type.

## Reliance on reducibility

The table counts entries whose transitive citations, as recorded by PM-MATS, reach ∗12·1 or ∗12·11. The figures are lower bounds, since ∗23 and ∗25 have no recorded citations.

| Chapter | Entries | Reach ∗12·1 or ∗12·11 |
| --- | ---: | ---: |
| ∗9–∗11 | 166 | 0 |
| ∗13 | 28 | 20 |
| ∗14 | 51 | 32 |
| ∗20 | 66 | 45 |
| ∗21 | 58 | 30 |
| ∗22 | 79 | 31 |
| ∗24 | 73 | 66 |

∗9–∗11 do not use reducibility at all. From ∗13 onwards most entries do, through identity (∗13·01 is defined by predicative functions) and the contextual definitions of descriptions and classes.

## Design questions for the project lead

These are the choices issue #8 asks to make explicit before any encoding is chosen. None is decided here.

1. **∗9 or ∗10 as the base.** PM offers two treatments of apparent variables. ∗9 extends the elementary calculus to first-order propositions, with primitive propositions ∗9·1–∗9·15. ∗10 takes propositional functions and the universal quantifier as primitive. In the PM-MATS data, almost every entry of ∗10 and ∗11 also reaches the ∗9 primitives, so a faithful encoding may need both and a proof that they agree.
2. **Types and orders.** A simple type theory, with Lean types for individuals and for functions of each type, is far easier to build. The ramified hierarchy, with orders inside each type, is what ∗12 describes. With reducibility, the ramified system collapses much of the order structure. The choice decides whether ∗12·1 and ∗12·11 are theorems of the encoding or postulates.
3. **Reducibility as a named postulate.** If reducibility is assumed, it should be a hypothesis carried by the theorems that use it, not a Lean `axiom`, so that the axiom report keeps showing exactly what each theorem depends on. The current `permitted_axioms` boundary in `verify.sh` should not be widened for it.
4. **Deep or shallow embedding.** Section A uses a deep embedding: formulas are data and derivability is an inductive predicate. M2 could keep that and add binders, which requires a treatment of substitution and capture. Or it could interpret propositional functions as Lean functions, which makes quantifiers easy but makes it harder to show that a proof follows the printed one.
5. **Real and apparent variables.** ∗1·11 and ∗1·72 were modeled by a shared environment (see [CHAPTER-1.md](../../CHAPTER-1.md)). M2 needs an explicit account of the difference between a real variable, asserted for any value, and an apparent one, bound by a quantifier, because ∗9·13 and ∗10·11 turn the first into the second.
6. **Classes and descriptions.** ∗14 and ∗20 define descriptions and classes contextually, as incomplete symbols. An encoding can follow that literally, by translating each use away, or introduce them as objects and prove the contextual definitions as equivalences. The first is more faithful. The second is easier to use.

## Next steps

- [ ] Build the ledger rows for ∗9–∗14 from the scans, with 1910 pages, in the format of `ledger/ledger-m1.csv`.
- [ ] Record the design decision for each question above, with the rejected options and the trade-offs, before writing Lean.
- [ ] Prototype the chosen encoding on ∗9·1–∗9·15 and a few theorems of ∗10.

**AI assistance.** Claude (Claude Code) compiled this census from the PM-MATS data and drafted the questions at Jack Richardson's request. Every figure needs checking against the scans before it is used for a claim.
