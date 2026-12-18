# Editorial and verification standard

[Project overview](README.md) · [Contribution template](CONTRIBUTING.md) · [Ledger](ledger/ledger-m1.csv)

This document describes the standard for the edition. Source mapping is established for Section A, and the existing Lean comparator checks the numbered ∗2 theorems. See the [roadmap](ROADMAP.md) for the current evidence and [research governance](Research/Methodology/README.md) for review and release conventions.

## How to record a proposition

1. **Locate it.** Record volume, edition, impression if known, printed page range, scan URL and image number. Distinguish the statement, its demonstration and earlier summaries. Keep identifiers as strings so ∗2·1 and ∗2·11 remain distinct.
2. **Transcribe it.** Preserve assertion signs, dots, variable names and spacing where significant. Store the normalized parse separately. Ask a second reader to check the scan.
3. **Reconstruct it.** Record item kind, Lean declaration, direct citations, inferred premises, substitutions and rule applications. Give definitions and primitive rules their own checks for faithful representation.
4. **Audit it.** Record the historical derivation’s assumptions and Lean’s axiom report independently. Record the proof file, revision, toolchain, build log, reviewer and any AI assistance.
5. **Compare it.** State the modern counterpart and interpretation theorem where justified. Attach a discrepancy record for each proposed change.

Track **source review**, **historical reconstruction** and **machine verification** separately. A section report counts inventoried, checked and unresolved items by kind. Every item needs a disposition. Only a successful check of the specified declaration supports a verification claim.

## Discrepancy register

**Preserve E-001 through E-008.** The repository records E-001–E-003 as print issues, E-004–E-007 as Wikisource issues and E-008 as a Gutenberg issue. Its review marks E-001–E-007 resolved. The printed errata and E-008 still need integration. The 42 populated `errata` cells include ordinary notes, so counting them as errors would inflate the total.

**First data repair** · At ∗2·52 (E-002, p. 112) the ledger says that `statement_pm` already contains a correction. Preserve that reading, add a literal transcription of the printed line and distinguish the handwritten mark on the scan. Link both readings to E-002. Check the effect on ∗2·521. Apply the same separation wherever a normalized statement incorporates an editorial choice.

The labels below identify review leads only. Check for overlap with existing records before assigning another E-number.

| ID | Location | Evidence and next check |
| --- | --- | --- |
| D001 | I, p. 103, line 7 | The printed errata list a change from “assumption” to “assertion”. Compare the uncorrected page with the errata leaf and preserve both readings. |
| D002 | I, p. 326, reference to ∗84·44 | Gutenberg’s transcriber flags a missing lemma. Inspect the cited page, ∗84 and later corrections before classifying the reference. |
| C001 | I, p. 105, after ∗2·06 | Documented convention for ∗1·11. Use as a control when reviewing apparent omissions. |

For each case preserve the printed claim, exact location, evidence, classification, proposed repair, effect on later results and reviewer. Separate typographical changes, ambiguous readings, proof gaps, invalid inferences and false statements. Identify earlier reports before claiming a discovery.

## Foundations and verification

**Historical dependencies.** At ∗9 model type and order restrictions. At ∗12 make reducibility explicit. Track infinity separately from choice and inspect the formulations in ∗88. A derivation establishes sufficiency. Necessity requires a separate argument relative to a named base theory, such as a countermodel or a reverse implication with an independence result.

**Lean dependencies.** Use explicit parameters or historical derivation rules for additional assumptions. Reject proof placeholders, hidden axioms and circular dependencies. Run `#print axioms` for every exported theorem. The permitted Lean axioms are `propext`, `Classical.choice` and `Quot.sound`. Report which occur. Independently replay computational claims.


## First acceptance test

**Lean test.** Represent variables, negation and disjunction as syntax. Define implication by expansion. Give each permitted inference a constructor or a checked derived rule. Account for substitution explicitly. Derive ∗2·05 and ∗2·07 from earlier items before closing the pilot. Check that a malformed substitution and an inference with mismatched premises both fail.

**Modern comparison.** The term `fun h => h` proves `p → p`. A bridge from the historical syntax also needs an interpretation of implication. Under a classical reading prove that the interpretation of ¬p ∨ q is equivalent to p → q. Record the classical principle used in that direction. Keep the proof of identity separate from the bridge.


## Reproducible checks

**Repository checklist** · [Machine Verification](https://principia-math.com/projects/a890ed7cabf3eb5973539b192e7845ed/forge)

1. Pin `lean-toolchain`, add a Lake project file and generate `lake-manifest.json` from a clean build.
2. Record the owner’s licence choice in a root `LICENSE`. Check source-image and transcription rights separately.
3. Add `formalization.yaml` and `comparator.json`. Identify the challenge module and the exact declarations under review. The module check is blocked until the configuration exists.
4. Add the comparator workflow, run it from a clean checkout and confirm that an intentionally incorrect solution fails. Record the successful commit, targets and run URL. A passing run covers only those targets.

Principia reads this external repository. Changes made solely in the platform editor do not update its GitHub workflow.

## Source guide

- [Volume I contents](https://en.wikisource.org/wiki/Russell_%26_Whitehead%27s_Principia_Mathematica) · ∗1 starts on p. 95, ∗2 on 102, ∗3 on 114, ∗4 on 120 and ∗5 on 128. Section B starts on 132. Review the summary and p. 94 alongside the numbered items.
- [Gutenberg, Volume I](https://www.gutenberg.org/files/78050/78050-h/78050-h.htm) · Consult the opening errata and closing transcriber’s notes. This text incorporates corrections. Use a first-edition page image to adjudicate disputed readings.
- [Iowa PM-MATS](https://principia.lib.uiowa.edu/) · Cross-check identifiers and section boundaries. Record the edition used by each witness.
- [Stanford Encyclopedia of Philosophy](https://plato.stanford.edu/entries/principia-mathematica/) · Background on ramification, competing interpretations and publication history.
- [Existing Lean 4 work](https://github.com/ndrwnaguib/principia) · Compare statement coverage, logical encoding and proof provenance before claiming novelty or reusing code.


**Edition policy.** Retain the first-edition body and original pagination for each volume. Log second-edition variants beside the affected entries. Reserve the new introduction and Appendices A, B and C for M9.
