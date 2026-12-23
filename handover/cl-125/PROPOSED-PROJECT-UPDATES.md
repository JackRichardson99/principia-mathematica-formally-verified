# Proposed project updates (CL-124)

**Proposals only. Nothing has been posted to Principia or published.** Each item is labelled:

- **Authoritative:** on main, or a decision already taken.
- **Experimental:** a draft PR on a research branch.
- **Awaiting verification:** needs Codex, a human reading, or a page-image check.

## Research Notes

- **Experimental.** The Section A classification relative to ∗1·2: 119 derivable, 69 not, 0 open, and the rule ∗3·03 derivable. Each case is checked in Lean against the ledger statement (#161).
- **Experimental.** Renaming theorem for the ∗9 trace. 25 of 26 fixed-variable entries now hold for arbitrary distinct names. They are still not schemata over formulas (#162).
- **Experimental.** Typed semantics: a typed model exists for every context, and the non-vacuity guard now covers typed soundness (#164).
- **Experimental, open.** Existential contraction: two more routes to CR ruled out; the question stays open (#165).
- **Experimental, awaiting verification.** ∗10·24 and ∗10·25 at every admissible body (#166). The readings are unchecked against the page images.

## Exposition

- **Awaiting verification.** A short account of what "contraction" means in *Principia*'s propositional calculus. It is the axiom ∗1·2 only, not structural contraction. The exact basis is ∗1·3 to ∗1·6 with modus ponens.
- **Awaiting verification.** A plain-language note that "general over names" is weaker than "general over formulas", and why.

## Paper

- **Awaiting verification.** The manuscript draft "The Deductive Role of Contraction in Whitehead and Russell's *Principia Mathematica*" is kept privately. Its literature review is incomplete, and no novelty claim is made. It is not for submission.

## Lean ledger

- **Experimental.** Add the CL-118 status "general over names" for 25 ∗9 entries. Keep "general schema" at 12 of 47.
- **Awaiting verification.** Record ∗2·38 (route from #125) and ∗4·2 ([Id.∗3·2]) as following the printed text, and ∗3·3 with both Id steps (stack 1).
- **Awaiting verification.** Note the discrepancy between the ledger's `deps_pm` for ∗3·3 (∗2·03) and the formal term (∗2·15 and ∗2·17), for a human reading of p. 117.

## Discussion

- **Decision needed.** Close #112 as superseded by #159? Closing needs approval.
- **Decision needed.** Restack #147 (semantic regression guards) onto the quantified chain, so that a non-experimental integration keeps the guard?
- **Decision needed.** Retire #144's duplicate supported calculus in favour of #145's copy, which needs no experimental module? This is the reverse of the direction #160 took, and would suit the proposed `research/quantified-logic` branch.
- **Decision needed.** Should replaced Section A routes be kept as theorems in `Research/SectionA/Alternatives.lean` (#159's convention), or as in-file `example`s?

## Project status

- **Authoritative.** Main is unchanged at `18a14c9`. #132 is closed as superseded, with its branch kept.
- **Experimental.** Both rehearsal branches are green: A has 29 steps, B has 60. The workflow consolidation keeps every check found on any open PR head except #132's.
- **Awaiting verification.** Independent review of everything above by Codex. No milestone is declared complete.
