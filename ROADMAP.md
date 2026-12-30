# Research programme roadmap

**30 December 2026 · Draft checkpoint.** Section A remains the merged baseline. [∗37](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/245) at `b7be7dd` reports six definitions and 132 proved propositions. The [graph](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/246) at `1bb2f87` covers 902 routes across ∗14, ∗20–∗25 and ∗30–∗37. Of these, 322 are EXACT, 191 EXACT-ANALOGUE, 30 RECONSTRUCTED, 351 PARTIAL and 8 UNRESOLVED. These provisional classifications concern local historical fidelity. Neither draft has independent verification.

The ten readings that depend on pp. 272 and 308 await independent comparison with the first edition. Without those readings the ∗37 count of PARTIAL routes rises from 69 to 79.

[Project overview](README.md) · [Method](METHOD.md) · [Research index](Research/README.md) · [Live issues](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues)

This roadmap is a planning document, not a verification certificate. It preserves the definitions of M1–M9 in the existing overview. Effort ranges are provisional person-hours of remaining research (not booked work or measured agent time); review and hard proof problems may exceed them. Actual hours are not known for past sessions.

## Baseline — 20 December 2026

At [`18a14c9`](https://github.com/JackRichardson99/principia-mathematica-formally-verified/commit/18a14c93ed0c2667229beca59f119d443aba0fb3), the merge of [#13](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/13), the [Comparator run](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50578686073) is successful. The Section A CSV contains 206 entries and 560 historical dependency references. Its 189 `proved` theorem rows are the 189 numbered theorem targets in `comparator.json`; the two other theorem targets are controls or editorial readings. Six definitions are compared separately.

| Chapter | Numbered items | Theorem targets checked | Remaining theorem entries | Non-theorem entries |
| --- | ---: | ---: | ---: | ---: |
| ∗1 — primitive ideas | 11 | 0 | 0 | 11 |
| ∗2 — immediate consequences | 68 | 67 | 0 | 1 |
| ∗3 — logical product | 28 | 26 | 0 | 2 |
| ∗4 — equivalence and formal rules | 61 | 58 | 0 | 3 |
| ∗5 — miscellaneous | 38 | 38 | 0 | 0 |
| **Section A** | **206** | **189** | **0** | **17** |

The 189 theorem entries include ∗3·03, a meta-rule in form. All 189 are machine-checked, not independently adjudicated as historically faithful. See the [close report](SECTION-A.md). Of 11 ∗1 entries, the ledger records ten `stated` and one `todo` (∗1·72, modeled without a declaration of its own); see the [∗1 representation audit](CHAPTER-1.md). Do not count them as new theorems.

## M1 — Volume I, Section A (proofs merged, review open)

| Task | Issue | State | Remaining estimate | Dependency / exit condition |
| --- | --- | --- | ---: | --- |
| M1a — harden reproducibility | [#1](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/1) | Working infrastructure; improvements proposed | 2–4 h | Green clean-checkout comparator and metadata validation; no changed coverage |
| ∗1 — foundation review | [#2](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/2) | Dispositions proposed in [CHAPTER-1.md](CHAPTER-1.md); review pending | 4–8 h | Explain each primitive/rule and its limitations |
| ∗2 — historical review | [#3](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/3) | Proofs checked; editorial review open | 8–16 h | Visual collation and direct/expanded/alternative audit |
| ∗3·01–03 pilot | [#4](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/4) | Merged; independent review pending | 3–6 h | Explicit definitions and rule, ∗3·03 derivation and E-003 report |
| Remaining ∗3 | [#5](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/5) | All 25 machine-checked ([CHAPTER-3.md](CHAPTER-3.md)); [first AI-assisted collation](SECTION-A-COLLATION.md) done, independent review pending | 12–24 h | Pilot and required ∗1–∗2 results |
| ∗4 | [#6](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/6) | All 58 machine-checked ([CHAPTER-4.md](CHAPTER-4.md)); [first AI-assisted collation](SECTION-A-COLLATION.md) done, independent review pending | 28–56 h | Relevant ∗3 and earlier dependencies |
| ∗5 / Section A close | [#7](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/7) | All 38 machine-checked ([CHAPTER-5.md](CHAPTER-5.md)); close report in [SECTION-A.md](SECTION-A.md); first AI-assisted collation done, independent review pending | 20–40 h | Relevant ∗1–∗4 dependencies; 206-entry disposition |
| **M1 subtotal** | | | **77–154 h** | Includes remaining infrastructure and editorial work |

The estimates date from 18 December, before the ∗3–∗5 proofs were finished, and have not been revised. They are planning assumptions, not promises.

## Later milestones

| Milestone | First-edition scope | Gate | Planning estimate |
| --- | --- | --- | --- |
| M2 | I · ∗9–∗14, ∗20–∗25 | M1 report; explicit foundational encoding decision | 8–16 h design spike [#8](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/8), started in [Research/M2](Research/M2/README.md); **in draft**, see below |
| M3 | I · ∗30–∗38, ∗40–∗43 | Stable relation/class layer | TBD after source census |
| M4 | I · ∗50–∗56, ∗60–∗65, ∗70–∗74 | Stable relational operations | TBD |
| M5 | I · ∗80–∗85, ∗88 | Explicit multiplicative axiom; dependence vs necessity | TBD |
| M6 | I · ∗90–∗97 | Inductive relation architecture; Volume I report | TBD |
| M7 | II | Volume I interface and full source inventory | TBD |
| M8 | III | Volume II interface and full source inventory | TBD |
| M9 | Second-edition new introduction and appendices/revisions | Baseline editions and textual variation register | TBD |

### M2 in draft — 29 December 2026

Draft pull requests now reach every chapter of M2, ∗9–∗14 and ∗20–∗25; ∗9·6 to ∗9·63 are only partly formalized. They are provisional, not merged and not independently verified. The [review package](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/f59946952189634242d5d3e332ba6be122039442/handover/cc-190/CC-190-REVIEW-PACKAGE.md) ([#227](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/227)) is the place to start, and the [tracker](VOLUME-I-TRACKER.md#where-each-part-stands) lists the pull requests by chapter. Before M2 can close:

- the definitions of the calculi need review, since every result in the drafts depends on them;
- the encoding is still to be settled. The reading of ∗9·1 used for now is a provisional working choice, and the alternatives are kept;
- the 91 routes classed PARTIAL and the one UNRESOLVED need a disposition;
- the page readings need a second reader and, at a few places, a second copy of the first edition;
- the drafts need to be joined and merged. No single branch holds all of them.

∗30, the start of M3, is in draft in [#229](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/229): all 31 propositions, 25 routes EXACT and 6 PARTIAL, on the same provisional footing.

The first-edition body remains the formalization base; log variants alongside propositions now, rather than delaying them until M9. Milestone ranges preserve gaps in the original numbering and are not a claim of complete coverage of any omitted matter. Each milestone begins with a census and ends with a reproducible release candidate and independent editorial review.

## Next steps

1. Independent review of Section A, beginning with the 24 routes that differ from the printed ones.
2. Review the drafts of ∗9–∗25 in the order given in §10 of the [review package](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/f59946952189634242d5d3e332ba6be122039442/handover/cc-190/CC-190-REVIEW-PACKAGE.md), then ∗30.
3. Decide which drafts to merge, and in what order.
4. Inventory each chapter of ∗31–∗38 from the printed pages before its proofs are attempted.

[Research tracking and governance](Research/Methodology/README.md) specifies review states, working issue fields and release gates. AI assistance: ChatGPT drafted this roadmap under the project lead's direction. Claude brought it up to date on 29 and 30 December 2026.
