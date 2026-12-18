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
