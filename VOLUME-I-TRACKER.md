# Volume I Formalization Tracker

**Section A · 67 of 189 theorems verified (35.45%) · 122 remaining**  
Last reviewed 18 December 2026. All 67 are in ∗2. Its 68th entry, ∗2·33, is a definition. Volume I as a whole has no audited denominator here.

> **Review update · 18 December 2026** — [PR #10](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/10) reports successful comparator checks for the ∗3 pilot. Independent review remains pending. The figures below reflect the dated Section A snapshot.

## Next session · M1f, logical products

- [ ] Compare ∗3·01 and ∗3·02 on [1910 printed p. 114](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/136) with the [Section A ledger](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/main/ledger/ledger-m1.csv). Record each entry’s kind, grouping and printed references.

- [ ] Encode both entries in the historical calculus. Keep formation rules and definitions outside the theorem count.

- [ ] Reconstruct ∗3·03 from its printed premises. Record the first missing inference or the checked proof and its direct dependencies.

- [ ] Run the comparator and negative control. Attach the revision, run link and axiom report before updating coverage.

- [ ] Review the second-edition scans on printed pp. 100, 102, 107 and 108, prioritizing ∗2·06 and ∗2·52.

**Session estimate · 4–6 hours** within M1. The first deliverable is a source-backed entry for each of the three ∗3 items, even if a proof remains open.

## What the evidence establishes

| Record | Status | Evidence and limits |
|---|---|---|
| M1a · Verification infrastructure | Passed in project record | The detachment test checks a modern interpretation. A deliberately changed conclusion compiled but failed comparison as intended. No historical theorem credit. |
| M1b–c · Identity and E-001 | Verified within ∗2 | ∗2·08 and ∗2·06 are included in 67. The [separate reading of E-001](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50232095135) adds no numbered theorem. |
| M1d · ∗1 | Calculus implemented | Calculus.lean contains the formula grammar, primitive schemata and detachment. Independent review of all 11 source entries remains unconfirmed. |
| M1e · ∗2 | 67 proofs plus one audited definition | [Run 31](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50315010145) passed according to the project notes. The [∗2·33 ledger audit](https://github.com/JackRichardson99/principia-mathematica-formally-verified/commit/fc42916417e89e05354f749c6c45df37bc7b5bde) resolved the earlier pending entry. Independent historical review remains open. |
| M1f–h · ∗3–∗5 | Planned | 28, 61 and 38 source entries respectively. The 127 entries include material other than the 122 remaining theorems. |

**Verification boundary.** I matched all 69 comparator theorem names to declarations in the [Principia project](https://principia-math.com/projects/a890ed7cabf3eb5973539b192e7845ed) on 18 December. Solution.lean contains 67 numbered ∗2 theorems and no visible sorry or admit. The two additional targets are detach and E001_printed. PM_2_33 appears in the definition list. The [research notes](https://principia-math.com/projects/a890ed7cabf3eb5973539b192e7845ed/notes) report acceptance by Lean, Nanoda and Con-Ron and rejection of the altered conclusion. This review inspected the files without rerunning the build.

## Proof dependencies and attempted strategies

The [chapter register](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/main/CHAPTER-2.md) covers all 68 entries. The table tracks places where source order, proof order or notation affects the reconstruction.

| Entry | Printed route or question | Lean result and remaining issue |
|---|---|---|
| ∗2·06 · E-001 | ∗2·04 and ∗2·05, then ∗1·11, give (p ⊃ q) ⊃ ((q ⊃ r) ⊃ (p ⊃ r)). | The marked reading ends in p ⊃ q. The same detachment fails there, but Add proves that reading separately. Derivability alone cannot decide the text. |
| ∗2·08 · Identity | In ∗2·05 substitute p ∨ p for q and p for r. Apply Taut, then ∗2·07, detaching each time. | Verified p ⊃ p. This tests the historical inference chain even though Lean can prove modern identity directly. |
| ∗2·15 | Preserve the printed order in the source ledger. | The proof uses the later ∗2·16 at ¬p. Recover a proof using only earlier results before claiming a faithful replay. |
| ∗2·33 · Triple disjunction | Read p ∨ q ∨ r as (p ∨ q) ∨ r. | Definition with no proof premises. ∗2·31 and ∗2·32 justify changes of grouping in opposite directions. |
| ∗2·43 | Test both scopes against ∗2·42. | Right nesting failed the type check. Unfolding supports (p ⊃ (p ⊃ q)) ⊃ (p ⊃ q). |
| ∗2·67 | Printed route cites ∗2·54 and ∗2·24. | Lean detaches ∗2·2 from an instance of ∗2·06. Replay the printed pair separately. |
| ∗2·83 → ∗2·85 → ∗2·86 | ∗2·83 uses ∗2·82 with ∗2·31–32 to regroup. ∗2·85 needs a common hypothesis. | Add supplies the missing hypothesis in ∗2·85. Substituting ¬p in ∗2·85 yields ∗2·86 by unfolding implication. |

**Proof fidelity · 58 direct, 7 with supplementary steps, 2 alternative.** Supplementary steps occur at ∗2·37, ∗2·38, ∗2·74, ∗2·75, ∗2·82, ∗2·83 and ∗2·85. The alternatives are ∗2·15 and ∗2·67. All three categories count toward Lean coverage.

## Original text and modern logic

| Distinction | Editorial decision |
|---|---|
| 1910 text and later witnesses | Use the [first edition](https://hdl.handle.net/2027/mdp.39015002922881) as the historical target. Preserve printed symbols, OCR, normalized formula and second-edition reading separately. For ∗2·52, substitution in ∗2·49 supports ¬p ⊃ ¬q. The unclear glyph still needs visual confirmation. |
| Assertion and truth | Formula represents syntax. Derives records which historical rules establish a formula. The separate holds interpretation evaluates it in Lean Prop. A semantic proof alone leaves the historical route open. |
| Implication and grouping | PM defines p ⊃ q by ¬p ∨ q. Lean’s function arrow has a different role. Expand punctuation into an explicit syntax tree before comparing formulas. |
| Types and assumptions | At ∗9 record admissible types and orders. At ∗12 expose reducibility explicitly. Track infinity and choice separately, including the formulations at ∗88. A proof using an assumption establishes sufficiency. Necessity needs a separate argument. |

## Volume I roadmap and remaining effort

The earlier proposal allowed about 50 working weeks. These **new planning estimates** assume 10–20 focused hours per week, including transcription, proof work and review. They exclude completed work. Re-estimate after ∗3 using actual hours and counts by entry type.

| Phase | Source range and completion test | Weeks | Hours |
|---|---|---:|---:|
| M1 · Finish Section A | ∗1–∗5. Audit primitives, close ∗3–∗5 and reconcile the 189-theorem ledger. | 6 | 60–120 |
| M2 · Quantification | ∗9–∗14. Check substitution, scope, types and reducibility against M1. | 10 | 100–200 |
| M3 · Classes | ∗20–∗25. Derive class operations using the M2 account of functions. | 6 | 60–120 |
| M4 · Relations | ∗30–∗43. Verify relation operations and descriptions with explicit class dependencies. | 7 | 70–140 |
| M5 · Further class and relation theory | ∗50–∗56. Check higher-order constructions against M3–M4. | 5 | 50–100 |
| M6 · Relational constructions | ∗60–∗74. Audit domain restrictions and composition against prior results. | 6 | 60–120 |
| M7 · Extended constructions | ∗80–∗88. Isolate assumptions behind the multiplicative axiom. | 5 | 50–100 |
| M8 · Final sections and audit | ∗90–∗97. Rebuild the volume, reconcile dependencies and publish an exceptions list for review. | 5 | 50–100 |
| Total planned | Later ranges follow the earlier eight-phase outline. Confirm their boundaries against the contents before scheduling individual proofs. | 50 | 500–1,000 |

## Session record

| Date | Evidence reviewed | Coverage change | Open handoff |
|---|---|---|---|
| 17 Dec 2026 | Initial ledger of 206 ∗1–∗5 entries | Inventory only | Establish a reproducible historical proof. |
| 18 Dec 2026 | Project notes, comparator configuration, Calculus.lean and Solution.lean | Baseline confirmed at 67/189. No new proofs in this review. | Begin ∗3·01–03. Keep scan review and alternative proofs open. |

**Reusable theorem record** · PM number and page · entry kind · diplomatic reading and normalized formula · printed premises · Lean declaration and actual premises · strategy and first failed inference · verification run and axioms · fidelity · next action.

**Session close** · Date and revision · hours spent · newly verified IDs · revised numerator and denominator · unresolved source readings · first task for the next session.

**Provenance** · *Use Principia as Source* established the first-edition target and early ledger. *Formalization Proposal* supplied the infrastructure milestones and planning horizon. *Finding Last Conversation* identified the chapter audit and remaining scan checks. The dated project records above take precedence over earlier progress snapshots.
