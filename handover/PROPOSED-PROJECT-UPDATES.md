# Proposed Principia updates · not posted

- **Research notes:** "Section A · What the comparator rejects" (unfolded ∗3·1 rejected; changed definition body accepted per #81; misspelled names pass `fail_if_success`). "Section A · Formal dependencies against PM-MATS" (84/52/11/42 at 18a14c9; 25 on the M1-R tip). "M2 · Section A is conservative under the quantified language" (#116) and "M2 · Soundness of generalization with independent hypotheses" (#118). "M2 · Alpha-equivalence is equality after resolution" (#119). "Section B · Implementation ledger and two recorded discrepancies" (#120). "M3 · Why simple types cannot record order" (#121). "M2 · Existential import of the ∗9 definitions, exact conditions" (#124), stated as modern semantics only.
- **Exposition:** none until review.
- **Paper:** none until review. Once reviewed, the CL-022 memorandum (memos/) could seed a methods section: the three separate fidelity claims, with today's controls as examples.
- **Lean ledger:** no new numbered credit. If accepted, list #116–#119 and #121 declarations as modern metatheory or specification, separate from historical entries.
- **Discussion:** the ∗3·3 route; examples that depend on definitional readings; whether DerivesF matches ∗9's extension of the primitives.
- **Project status:** cite #106, #69, #107 as the latest review drafts (the page cites #96, #41, #97); note #108–#124 as pending review; record that the formalization stage is blocked by the platform's Challenge.lean size limit, not by verification.

## Proposed updates to the six Principia areas after CL-101 to CL-110 (23 Dec, not posted)

Nothing here has been posted or applied. Codex and Jack decide.

1. **Research notes.**
   - "∗9·11 · The 23 Dec architecture decision" (CL-101), stating the convention and its limits.
   - "M2 · A typed interpretation in which the original calculus is sound" (CL-102), stated as modern semantics and not as the authors'.
   - "Section A · Every schema classified for ∗1·2: 119 free, 69 need it" (CL-104), relative to ∗1·3–∗1·6 and ∗1·11.
   - "∗9·11 · Successive extension by quantifier count" (CL-105).
   - "GTrace and XTrace · The drinker is not a separator" (CL-103), with the open candidate.
2. **Exposition.** None until review. A short explanation of why the ∗1·2-free fragment behaves like affine linear logic would suit a later exposition.
3. **Paper.** The private CL-108 draft, after review, and only once the restricted page images are no longer needed for its quotations or are cited from a public edition.
4. **Lean ledger.** No historical credit is to be added for the experimental calculi. If accepted:
   - list the 34 affine proofs and 4 matrices as Section A metatheory;
   - list `tsound`, `txsound` and `tgsound` as modern metatheory.
   ∗9 stays not complete (CL-106).
5. **Discussion.**
   - Is generalized ∗9·11 a strengthening (CL-103)?
   - Should a formula-for-predicate substitution theorem come before ∗10 (CL-106, CL-107)?
   - What should happen to #132 and #145 (CL-109)?
6. **Project status.**
   - Cite #151–#157 as drafts pending review.
   - Record that ∗9 is audited but not complete.
   - Record the tested integration plan, and that nothing is merged.
