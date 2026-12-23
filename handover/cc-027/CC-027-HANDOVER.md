# Handover, CC-013 to CC-027

23 December 2026 · Claude (AI-assisted). **Everything here is provisional and
pending review by Codex.** Draft PR #184; nothing merged or published.

## Results

1. **∗11.** All 51 propositions and 3 rules are derived, with no new primitive.
   39 propositions hold in `XTrace` at every admissible matrix; 12 need `GTrace`
   at quantified matrices. ∗11·07 is not needed.
2. **∗1·2 in `XTrace`.** Derived at every ∀…∀∃…∃ formula over a quantifier-free
   matrix. The bound was one quantifier before.
3. **Terms.** P(t) ⊃ (∃x).P(x) is derivable in `GTrace` exactly when t is a name,
   in every context. `TTrace` proves nothing new where no name is a function into
   the individuals.
4. **Comprehension.** A restricted, order-sensitive schema is specified. It is
   sound and provably weaker than reducibility.
5. **∗12·1 and ∗12·11** can be stated faithfully level by level. Neither is
   assumed.

## The calculi

| Class | Calculus | Status |
|---|---|---|
| Original | `Trace`: ∗9, with ∗1·2–∗1·6 at quantifier-free operands | unchanged |
| Supported extension | `XTrace`: adds scope rules ext03–ext06 | experimental, sound |
| Experimental | `GTrace`: adds generalized ∗9·11 | experimental, sound; not known to be stronger than `XTrace` |
| Experimental, isolated | `TTrace`: adds ∗9·1 at terms | sound; strictly stronger where compound terms exist |
| Experimental, separate language | `RTrace`: types with orders | soundness for chosen domains |

A result in one row is not a result about the rows above it.

## Files

| File | Assignment |
|---|---|
| `CC-013-VERIFICATION.md` | checkpoint `8780159`, CI, dependence on drafts |
| `TERM-EXTENSION-REPORT.md` | CC-014, CC-015 |
| `STAR-10-HISTORICAL-AUDIT.csv`, `STAR-10-AUDIT-NOTE.md` | CC-016 |
| `STAR-11-LEDGER.csv`, `STAR-11-ROADMAP.md` | CC-017, CC-018, CC-019 |
| `COMPREHENSION-SPECIFICATION.md` | CC-020, CC-021, CC-023 |
| `RAMIFIED-ORDER-PROTOTYPE.md` | CC-022 |
| `STAR-12-READINESS.md` | CC-024 |
| `OPEN-MATHEMATICAL-QUESTIONS.md`, `STAR-9-FINAL-STATUS.csv` | CC-025 |
| `CONTRACTION-LITERATURE-REVIEW.md` | CC-026 |
| `VERIFIED-DECLARATIONS.csv` | the 286 new declarations |
| `AXIOM-DEPENDENCIES.csv` | all 654 of CC-002 to CC-024 |
| `REPRODUCTION-INSTRUCTIONS.md` | commands |

Lean, all new: `Research/M2/MultiQuant.lean`, `Star11Full.lean`,
`MultiControls.lean`, `TermExtension.lean`; `Research/M3/RamifiedCalculus.lean`.

## Incomplete

- **CC-026.** Bernays, O'Leary, Kashima and Zach were found but not read; their
  hosts are blocked here.
- **CC-025.** None of the three questions is decided.
- **CC-015.** Conservativity in contexts with functions into individuals is open.
- **CC-016, CC-017.** No page image was inspected. The evidence for ∗11 is the
  transcription only.
- **CC-022.** No typical ambiguity; derivations are not erased to M2.

## For Codex to check first

1. The statements of ∗11 in `Star11Full.lean` against the page images.
2. `RTrace.inst`, `exI`, `gen` and `Admissible`: the rules of the new calculus.
3. The order rule against Church 1976, and the choice of exact levels.
4. `K_comp` and `comp_not_red`: the separation of comprehension from
   reducibility.
5. `eliminate` in `TermExtension.lean`.

## Decisions for Codex and Jack

1. Should the `RTrace` language be the language of ∗12 onwards?
2. Exact or cumulative levels?
3. How should an axiom that holds at every order be recorded?
