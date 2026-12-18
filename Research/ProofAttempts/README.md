# Proof-attempt register

One record per difficult route, linked from the relevant GitHub issue. Include negative results; a dead end is useful research evidence only if the exact failing inference, attempted Lean term or counterexample is documented.

## Record template

- PM identifier, edition/page, and issue link
- Goal as printed; normalized goal and Lean statement
- Base revision, toolchain and permitted rules/assumptions
- Route A/B/C: intended intermediate claims, exact dependencies, checked code, outcome
- For each blocked route: the missing lemma or exact diagnostic, why it matters, and possible repair
- Distinguish mathematical impossibility, insufficient proof search, a representation mismatch, and unresolved source transcription
- New verified declarations with exact CI evidence; remaining obligations
- Fidelity classification, actual effort, contributors and next step

## Existing documented alternatives (not newly attempted here)

The [∗2 chapter report](../../CHAPTER-2.md) identified ∗2·15 and ∗2·67 as alternative routes. Both have since been reconstructed along the printed route at [ca248f3](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/ca248f326245794e07d19c1d118dac0336b34193/Solution.lean); neither printed route was blocked. Independent historical review of the revisions continues under [issue #3](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/3).

[∗3·03 logical-product pilot](../../CHAPTER-3-PILOT.md) — direct historical route, literal self-reference obstruction, and rejected modern shortcut; see [issue #4](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/4) and its pull request for machine evidence.

## ∗3–∗5: open printed routes (December 2026)

**Scope.** Vol. I, 1910, pp. 116–131; issues [#5](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/5), [#6](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/6), [#7](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/7). Toolchain `leanprover/lean4:v4.35.0`; rules are the five primitive schemata, detachment and the derived rules of `Principia.Rule`.

**Outcome.** Every ∗3–∗5 statement has a checked derivation, and no route was mathematically blocked. The proofs were written from the printed statements and the PM-MATS citation lists, without the page images. Where the citations made the printed route clear, the proof follows it. Six reconstructions were later rewritten that way (∗4·15, ∗5·5, ∗5·501, ∗5·55, ∗5·61, ∗5·63). Where they did not, the Lean proof takes a direct route.

**Classification of what remains.** The 24 entries below are open for **unresolved source transcription**, not for a representation mismatch or failed proof search. The printed demonstration is needed to know which intermediate claims the authors draw from the cited propositions. Each item gives the Lean route and the citations it does not use. The chapter reports have the full reference lists.

- ∗3·3: no ∗2·08 line; Transp as ∗2·15, ∗2·17.
- ∗3·44: does not use ∗3·3.
- ∗3·45: ∗2·16 and ∗2·38; no ∗2·08.
- ∗3·47: uses ∗3·26; does not use ∗3·03.
- ∗4·32: Simp and Comp on each side, not ∗4·11, ∗4·12, ∗4·15.
- ∗4·38: Simp, Comp and ∗3·47 directly, not ∗4·32.
- ∗4·39: Simp, Comp and ∗3·48 directly, not ∗4·32.
- ∗4·72: Add, ∗2·621 and ∗2·67, not the printed chain of equivalences.
- ∗4·73: ∗2·02 in place of ∗3·31.
- ∗4·78: regrouping by ∗2·31, ∗2·32, Assoc and ∗2·4, not the printed chain of equivalences.
- ∗4·79: ∗3·41, ∗3·42, ∗3·44 and Exp, not the printed chain through ∗4·78.
- ∗5·15: cases by ∗3·44, not distribution by ∗4·41.
- ∗5·16: ∗4·82, ∗4·83 and ∗2·65, not ∗4·51 and ∗4·65.
- ∗5·17: ∗4·51 and ∗2·53, not ∗4·63, ∗4·64 and ∗2·03.
- ∗5·18: from ∗5·15 and ∗5·16 without ∗5·17.
- ∗5·3: Comp and Simp, not ∗2·04.
- ∗5·31: ∗3·21 and Imp, not ∗2·04.
- ∗5·35: Comp, not ∗2·04.
- ∗5·36: Simp and Ass directly, not ∗4·38.
- ∗5·44: Comp and Exp directly, not ∗4·76, ∗5·3, ∗5·32.
- ∗5·54: ∗5·13 and ∗4·71, not ∗4·73 and ∗4·44.
- ∗5·7: Syll under the hypothesis and ∗4·37, not ∗4·74.
- ∗5·71: Transp and ∗2·56 under the hypothesis, not ∗4·4, ∗4·62 and ∗4·74.
- ∗5·75: ∗2·53, Imp, Add and Comp, not ∗4·77 and ∗5·6.

**Next step.** Transcribe each printed demonstration from the scan, write the Lean proof along it, and reclassify the entry. None of these needs a new primitive or a change to `Calculus.lean`.

## Infrastructure dead ends (December 2026)

- **Lean `v4.37.1`.** Its comparator rejects the current challenge with `Challenge definition is not sorried: 'Principia.PM_2_33'`, because `Challenge.lean` carries reference proofs and definitions instead of `sorry`. The project stays on `v4.35.0` until ∗2·33 and the challenge contract are reconsidered.
- **Negative control on ∗2·86.** `verify.sh` restated ∗2·86 as p ⊃ p to show that a changed conclusion is rejected. Once ∗5·41 cited ∗2·86, the mutated solution no longer compiled, so the control failed for the wrong reason. The control now restates the last theorem of `Challenge.lean`, found at run time, which nothing can depend on.
