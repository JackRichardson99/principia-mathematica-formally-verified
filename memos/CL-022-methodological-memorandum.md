# CL-022 · Methodological memorandum

Provisional, pending Codex's and Jack's review. This memorandum draws methodological lessons from the evidence gathered on 22 December 2026 (PRs #108–#121). It is interpretation, not a published conclusion, and it makes no claim about PM's text that was not checked against page images.

## 1. What "verified" means here

Lean checks that a term has a type. The project's claims are stronger: that the type says what PM says, and that the term follows PM's route. These are three separate claims, and the evidence so far shows each can fail on its own.

- **Statement fidelity.** The comparator rejects a changed theorem statement, even an unfolded definition (∗3·1 probe), but on `main` it did not check definition bodies (#81). A verified theorem can therefore sit on a definition that says something else. The calculus specification (#109) and statement-form checks (#110) cover part of this gap; a reviewed reading of the printed definitions covers the rest.
- **Route fidelity.** 52 of 189 Section A terms add steps beyond their PM-MATS citations, and 42 cite a proposition the term never uses (#115). Lean accepts all of them. A proof that checks is not thereby a reconstruction of the printed demonstration.
- **Test fidelity.** A `fail_if_success` negative test passes when the name inside it is misspelled (#114). A test that cannot fail is evidence of nothing. Negative tests need a stated reason for failure.

The project's five labels (verified by Lean, faithful transcription, reconstruction of the printed demonstration, modern alternative proof, historically informed interpretation) are the right vocabulary because these claims come apart.

## 2. Implicit inference

PM's demonstrations leave steps unstated: Syll is used without a PM-MATS citation in 24 Section A terms (∗2·05) and 16 more (∗2·06), and some printed routes chain identities that the text leaves as "Proof as above" (∗9·33). Making such steps explicit is editorial work. Each explicit step should be marked as supplied, and where two supplements are possible (∗3·3, #112; ∗4·71, #83) the choice should be recorded rather than settled silently.

## 3. Editorial intervention and errors

Three kinds of intervention have come up: correcting a comment that stands in the wrong place (SectionB `Trace.pm16`, #120), choosing between grouping conventions (∗2·33, #111), and choosing a definitional reading for an example (#50's ∗5·53). None is a correction of PM, and each has been recorded rather than made. The rule "never silently correct the original text" extends naturally to the formalization's own comments and fixtures.

## 4. Logicism and the type theory

Section A uses a propositional calculus that is neutral between interpretations. From ∗9 on, the formalization must commit to a theory of types. M2 uses simple types; #121 shows that simple types cannot record order. Any claim about PM's logicism that relies on M2 is therefore a claim about a simplified system. Where reducibility is needed, it should appear as an explicit hypothesis of the theorems that use it, so its role in each result stays visible.

## 5. Dependent type theory as a medium

Lean's metatheory (propext, choice, quotients) is classical and impredicative. The comparator permits exactly these three axioms, and Section A's 191 targets use none of them. Semantic results (soundness, consistency) do use them. This is acceptable only if each result says which side it is on; the axiom audit should stay part of every claim.

## 6. Validity and what counts as evidence

The strongest evidence gathered today is negative: mutations that the checks reject, controls that must fail, comparisons that show a disagreement. Positive builds only show that something checks. Future milestone claims should cite at least one control that would have failed had the claim been false.

## 7. Epistemic limits of this session

No page image was read. Wikisource refused this session, the stored Gutenberg copy ends before Section A, and no Muse archive was available. Every historical statement in #108–#121 is therefore either a citation copied from the repository or flagged as unchecked. Historical conclusions need a reader with the scans.
