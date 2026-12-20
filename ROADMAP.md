# Research programme roadmap

[Project overview](README.md) · [Method](METHOD.md) · [Research index](Research/README.md) · [Live issues](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues)

This roadmap is a planning document, not a verification certificate. It preserves the definitions of M1–M9 in the existing overview. Effort ranges are provisional person-hours of remaining research (not booked work or measured agent time); review and hard proof problems may exceed them. Actual hours are not known for past sessions.

## Baseline — 18 December 2026

At [c5a9c94](https://github.com/JackRichardson99/principia-mathematica-formally-verified/commit/c5a9c94), the [Comparator run](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50397559691) is successful. The Section A CSV contains 206 entries and 560 historical dependency references. Its 67 `proved` theorem rows match precisely the 67 numbered theorem targets in `comparator.json`; the two other theorem targets are controls/editorial readings. The definition ∗2·33 is separately compared.

| Chapter | Numbered items | Theorem targets checked | Remaining theorem entries | Non-theorem entries |
| --- | ---: | ---: | ---: | ---: |
| ∗1 — primitive ideas | 11 | 0 | 0 | 11 |
| ∗2 — immediate consequences | 68 | 67 | 0 | 1 |
| ∗3 — logical product | 28 | 26 | 0 | 2 |
| ∗4 — equivalence and formal rules | 61 | 58 | 0 | 3 |
| ∗5 — miscellaneous | 38 | 38 | 0 | 0 |
| **Section A** | **206** | **189** | **0** | **17** |

The 189 theorem entries include ∗3·03, a meta-rule in form. All 67 ∗2 theorem entries are machine-checked, not independently adjudicated as historically faithful. See [CHAPTER-2.md](CHAPTER-2.md). Of 11 ∗1 entries, the ledger records ten `stated` and one `todo` (∗1·72, modeled without a declaration of its own); see the [∗1 representation audit](CHAPTER-1.md). Do not count them as new theorems.

## Issue #4 pilot update — 18 December 2026

At candidate commit [`353a3f7`](https://github.com/JackRichardson99/principia-mathematica-formally-verified/commit/353a3f71c3aad796499754be803ee2da8baf8c41), [Comparator run 50372030948](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50372030948) passed. The ∗3 pilot adds two compared definitions and one checked derived rule, bringing the candidate to 68/189 theorem entries (35.98%). See [PR #10](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/10) and [the pilot report](CHAPTER-3-PILOT.md). The baseline above remains a snapshot of the original main revision; integration and independent source review are still pending.

On the branch of [PR #13](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/13), the other 25 ∗3 theorems, all 58 ∗4 theorems and all 38 ∗5 theorems are machine-checked as well, so Section A stands at 189/189 (100%). The table above counts that branch revision. See the [∗3](CHAPTER-3.md), [∗4](CHAPTER-4.md) and [∗5](CHAPTER-5.md) chapter reports: those proofs have not yet been collated against the page images.

## M1 — Volume I, Section A (current)

| Task | Issue | State at baseline | Remaining estimate | Dependency / exit condition |
| --- | --- | --- | ---: | --- |
| M1a — harden reproducibility | [#1](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/1) | Working infrastructure; improvements proposed | 2–4 h | Green clean-checkout comparator and metadata validation; no changed coverage |
| ∗1 — foundation review | [#2](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/2) | Dispositions proposed in [CHAPTER-1.md](CHAPTER-1.md); review pending | 4–8 h | Explain each primitive/rule and its limitations |
| ∗2 — historical review | [#3](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/3) | Proofs checked; editorial review open | 8–16 h | Visual collation and direct/expanded/alternative audit |
| ∗3·01–03 pilot | [#4](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/4) | Checked on [PR #10](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/10); independent review pending | 3–6 h | Explicit definitions and rule, ∗3·03 derivation and E-003 report |
| Remaining ∗3 | [#5](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/5) | All 25 machine-checked ([CHAPTER-3.md](CHAPTER-3.md)); collation against the scans pending | 12–24 h | Pilot and required ∗1–∗2 results |
| ∗4 | [#6](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/6) | All 58 machine-checked ([CHAPTER-4.md](CHAPTER-4.md)); collation against the scans pending | 28–56 h | Relevant ∗3 and earlier dependencies |
| ∗5 / Section A close | [#7](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/7) | All 38 machine-checked ([CHAPTER-5.md](CHAPTER-5.md)); close report in [SECTION-A.md](SECTION-A.md); collation pending | 20–40 h | Relevant ∗1–∗4 dependencies; 206-entry disposition |
| **M1 subtotal** | | | **77–154 h** | Includes remaining infrastructure and editorial work |

The estimates are planning assumptions, not promises. Re-estimate after the ∗3 pilot and record time actually spent in issue updates.

## Later milestones

| Milestone | First-edition scope | Gate | Planning estimate |
| --- | --- | --- | --- |
| M2 | I · ∗9–∗14, ∗20–∗25 | M1 report; explicit foundational encoding decision | 8–16 h design spike [#8](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/8), started in [Research/M2](Research/M2/README.md); proof effort TBD after census |
| M3 | I · ∗30–∗38, ∗40–∗43 | Stable relation/class layer | TBD after source census |
| M4 | I · ∗50–∗56, ∗60–∗65, ∗70–∗74 | Stable relational operations | TBD |
| M5 | I · ∗80–∗85, ∗88 | Explicit multiplicative axiom; dependence vs necessity | TBD |
| M6 | I · ∗90–∗97 | Inductive relation architecture; Volume I report | TBD |
| M7 | II | Volume I interface and full source inventory | TBD |
| M8 | III | Volume II interface and full source inventory | TBD |
| M9 | Second-edition new introduction and appendices/revisions | Baseline editions and textual variation register | TBD |

The first-edition body remains the formalization base; log variants alongside propositions now, rather than delaying them until M9. Milestone ranges preserve gaps in the original numbering and are not a claim of complete coverage of any omitted matter. Each milestone begins with a census and ends with a reproducible release candidate and independent editorial review.

## Next working session

1. Confirm the M1a branch comparator and ledger check, then record the exact run.
2. Audit the ∗1 rules implicated in ∗3·03, especially the interpretation of real variables.
3. Transcribe ∗3·01–03 and E-003 from the relevant page, checking scope and substitutions against both witnesses.
4. Encode definitions in both comparator modules and attempt ∗3·03 through the historical calculus. Keep a separate modern bridge and log any blocked route.
5. Update the ledger, comparator, verification script and issue with the exact outcome. Do not advance historical or machine status without the corresponding evidence.

[Research tracking and governance](Research/Methodology/README.md) specifies review states, working issue fields and release gates. AI assistance: ChatGPT drafted this roadmap under the project lead's direction.
