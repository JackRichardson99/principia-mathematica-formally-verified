# Research programme roadmap

[Project overview](README.md) · [Method](METHOD.md) · [Research index](Research/README.md) · [Live issues](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues)

## Volume I schedule and release criteria

**Estimated release window from a January 2027 restart: December 2027 to June 2028.** The original target of 17 December 2027 requires 50 uninterrupted working weeks from 4 January. Allowing 10–25 extra weeks for foundational revisions and independent review gives March–June 2028. These planning scenarios assume 10–20 focused hours per week and access to independent readers. No measured throughput supports a narrower forecast.

| Stage | Weeks | Earliest finish | Evidence required |
| --- | ---: | --- | --- |
| M1 · ∗1–∗5 | 4 | Jan 2027 | Review the 67 revised proofs first and record exceptions across all 189 theorem entries. |
| M2 · ∗9–∗14, ∗20–∗25 | 12 | Apr | Resolve or bound the partial ∗9·6–∗9·63 results. Document types, orders and reducibility across the 434 later propositions. |
| M3 · ∗30–∗38, ∗40–∗43 | 8 | Jun | Audit the 468 existing propositions. Inventory and reconstruct ∗38 and ∗40–∗43. |
| M4 · ∗50–∗56, ∗60–∗65, ∗70–∗74 | 9 | Aug | Check couples, relative types and similarity against the reviewed relation theory. |
| M5 · ∗80–∗85, ∗88 | 6 | Oct | Distinguish use of the multiplicative axiom from necessity. |
| M6 · ∗90–∗97 | 7 | Nov | Complete inductive relations and reconcile the Volume I inventory. |
| Release review | 4 | Dec | Independently replay a pinned revision and publish source comparisons, dependencies and all exceptions. |

Recalculate after four working weeks using hours per reviewed entry, disputed cases reopened, reviewer availability and the remaining source census. Delays to the restart shift these dates. Volumes II–III and the second-edition material remain unscheduled.

See the [evidence register](EVIDENCE.md) before repeating work. Earlier task estimates below are historical records and are excluded from the current forecast.

## Historical baseline — 20 December 2026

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
| M2 | I · ∗9–∗14, ∗20–∗25 | M1 report; explicit foundational encoding decision | 8–16 h design spike [#8](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/8), started in [Research/M2](Research/M2/README.md); **provisional work on `main`**, see below |
| M3 | I · ∗30–∗38, ∗40–∗43 | Stable relation/class layer | TBD after source census |
| M4 | I · ∗50–∗56, ∗60–∗65, ∗70–∗74 | Stable relational operations | TBD |
| M5 | I · ∗80–∗85, ∗88 | Explicit multiplicative axiom; dependence vs necessity | TBD |
| M6 | I · ∗90–∗97 | Inductive relation architecture; Volume I report | TBD |
| M7 | II | Volume I interface and full source inventory | TBD |
| M8 | III | Volume II interface and full source inventory | TBD |
| M9 | Second-edition new introduction and appendices/revisions | Baseline editions and textual variation register | TBD |

### M2 and M3, provisional — 31 December 2026

`main` now has work on every chapter of M2, ∗9–∗14 and ∗20–∗25; ∗9·6 to ∗9·63 are only partly formalized. It was merged on 31 December 2026 as provisional work and is not independently verified. Codex, another AI, reviewed the older work beneath the chapters, mainly its definitions, statements and assumptions: 3 of the 45 M2 files that the chapters use in full and the rest in part, and 38 M3 files in part. The other 65 M2 files are experimental, with selected statements reviewed and proofs not independently reviewed. [What was read, file by file](Research/REVIEW-STATUS.md). The [review package](handover/cc-190/CC-190-REVIEW-PACKAGE.md) is the place to start, and the [tracker](VOLUME-I-TRACKER.md#where-each-part-stands) lists the work by chapter. Before M2 can close:

- the definitions of the calculi need review, since every result depends on them;
- the encoding is still to be settled. The reading of ∗9·1 used for now is a provisional working choice, and the alternatives are kept;
- the 91 routes classed PARTIAL and the one UNRESOLVED need a disposition;
- the page readings need a second reader and, at a few places, a second copy of the first edition;
- the older work needs a full reading: Codex reviewed its statements and only part of its proofs.

M3 has begun, on the same provisional footing:

| Chapter | Propositions | EXACT | EXACT-ANALOGUE | RECONSTRUCTED | PARTIAL | UNRESOLVED | Pull request |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| ∗30 | 31 | 25 | 0 | 0 | 6 | 0 | [#229](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/229) |
| ∗31 | 25 | 9 | 2 | 0 | 14 | 0 | [#232](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/232) |
| ∗32 | 38 | 6 | 10 | 0 | 22 | 0 | [#234](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/234) |
| ∗33 | 69 | 7 | 7 | 6 | 48 | 1 | [#237](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/237) |
| ∗34 | 53 | 15 | 2 | 4 | 32 | 0 | [#239](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/239) |
| ∗35 | 97 | 20 | 13 | 0 | 58 | 6 | [#241](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/241) |
| ∗36 | 23 | 12 | 0 | 0 | 11 | 0 | [#243](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/243) |
| ∗37 | 132 | 35 | 28 | 0 | 69 | 0 | [#245](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/245) |

The first-edition body remains the formalization base; log variants alongside propositions now, rather than delaying them until M9. Milestone ranges preserve gaps in the original numbering and are not a claim of complete coverage of any omitted matter. Each milestone begins with a census and ends with a reproducible release candidate and independent editorial review.

## Next steps

1. Independent review of Section A, beginning with ∗4·32 and the 67 proofs rewritten since the close report.
2. Independent review of ∗9–∗25 in the order given in §10 of the [review package](handover/cc-190/CC-190-REVIEW-PACKAGE.md), then ∗30 to ∗37, with the proofs of ∗37 that Codex did not read first.
3. Decide on the pull requests that were left out: [#10](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/10), [#43](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/43), [#176](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/176) and [#192](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/192).
4. Inventory ∗38 from the printed pages before its proofs are attempted.

[Research tracking and governance](Research/Methodology/README.md) specifies review states, working issue fields and release gates. AI assistance: ChatGPT drafted this roadmap under the project lead's direction. Claude brought it up to date on 29 and 30 December 2026.
