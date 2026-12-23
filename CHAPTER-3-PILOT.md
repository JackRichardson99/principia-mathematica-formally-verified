# Logical-product pilot — ∗3·01–03

**Issue:** [#4](https://github.com/JackRichardson99/principia-mathematica-formally-verified/issues/4) · **Base:** `a28a381f5fb5ecf7f5212262878d6b144d353d19` · **Toolchain:** `leanprover/lean4:v4.35.0-rc2` · **Author:** Jack Richardson (project lead; AI-assisted reconstruction).

## Source collation and scope

Whitehead and Russell, *Principia Mathematica*, Volume I, first edition (Cambridge, 1910), Part I, Section A, printed p. 116. [Page image and transcription (DjVu leaf 138)](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/138); [preceding discussion and primitive propositions](https://en.wikisource.org/wiki/Russell_%26_Whitehead%27s_Principia_Mathematica/Part_1/Section_A). Visual collation of p. 116 confirms the definitions, distinct φ and ψ, and the printed self-reference on line (3). Visual comparison with the project lead’s second-edition image (Volume I, printed p. 111, PDF p. 156) confirms the two definitions, the elementary restriction and the corrected citation in Dem. (3).

| Item | Normalized historical reading | Lean declaration | Kind |
| --- | --- | --- | --- |
| ∗3·01 | $p\\cdot q := \\neg(\\neg p\\lor\\neg q)$ | `PM_3_01` | Definition |
| ∗3·02 | $p\\supset q\\supset r := (p\\supset q)\\cdot(q\\supset r)$ | `PM_3_02` | Definition |
| ∗3·03 | From $\\vdash\\varphi p$ and $\\vdash\\psi p$, infer $\\vdash\\varphi p\\cdot\\psi p$, for elementary functions of elementary arguments | `PM_3_03` | Derived assertion rule (ledger theorem entry) |

∗3·02 is not $p\\supset(q\\supset r)$. It defines a conjunction of two implications. Neither definition introduces a primitive connective or constitutes a new theorem.

## Reconstruction of the printed demonstration

Write $P=\\varphi p$, $Q=\\psi p$, and $A=\\neg P\\lor\\neg Q$. Assume separate derivations of $P$ and $Q$.

| Line | Normalized expression | Source and implementation |
| ---: | --- | --- |
| 1 | $\\vdash A\\lor\\neg A$ | ∗1·7 and ∗1·72 permit construction of the elementary $A$; instantiate ∗2·11 at $A$. |
| 2 | $\\vdash P\\supset(Q\\supset\\neg A)$ | Detach ∗2·32 instantiated at $\\neg P,\\neg Q,\\neg A$ from (1); unfold ∗1·01. |
| 3 | $\\vdash P\\supset(Q\\supset(P\\cdot Q))$ | ∗3·01 by definitional equality (E-003). |
| Final | $\\vdash P\\cdot Q$ | Detach the first asserted schema by ∗1·11, then the second. |

The exact Lean statement is:

```lean
theorem Principia.PM_3_03 (p q : Formula)
    (hp : Derives p) (hq : Derives q) : Derives (PM_3_01 p q)
```

See [Solution.lean](Solution.lean) for typed intermediates and [Challenge.lean](Challenge.lean) for the compact term. No additional primitive rule is added. Historical immediate citations are ∗1·01, ∗1·7, ∗1·11, ∗1·72, ∗2·11, ∗2·32 and ∗3·01. The Lean proof uses existing declarations `PM_2_11`, `PM_2_32`, `Derives.mp`, `imp` and `PM_3_01`, including their transitive support.

## Editorial disposition E-003

First-edition Dem. (3) cites `(*3·03)`, the very rule under proof. Preserve that reading in the historical record; follow the second edition, which explicitly prints `(*3·01)` because (2) and (3) differ only by the logical-product abbreviation. The neighboring ∗3·1 and ∗3·11 explicitly use that definition. The correction removes the apparent cycle without importing a later proposition. This is a correction to a reference, not a claim that the rule's statement is false. No new discrepancy identifier is needed. The existing ledger notes the additional Gutenberg transcription corruption; it is not evidence against the print witness.

## Fidelity and attempted routes

- **A — direct historical reconstruction:** instantiated excluded middle, regrouping by ∗2·32, definitional conversion and two detachments. Implemented as above and machine-checked in the comparator run linked below.
- **B — literal self-citation:** inspected as printed. Its line (3) would require the conclusion-rule being defined; it is not a non-circular dependency. Definitional conversion via ∗3·01 supplies precisely what is needed. No failed Lean build is claimed for this source-level obstruction.
- **C — modern conjunction introduction:** considered as a comparison, not used as a proof. `And.intro` operates on Lean propositions and yields `p ∧ q`; here premises and conclusion are indexed by `Formula` under `Derives`. It cannot be substituted for the required historical rule. The modern implication/conjunction interpretation is a separate task; no failed proof-search run is claimed.

The distinct schematic formulas `p` and `q` represent elementary functions of the same real-variable environment, including common multi-variable schemata. Numbered variables, `neg` and `disj` give closure under ∗1·7 and ∗1·72 by construction; matching in `Derives.mp` models the restricted ∗1·11 detachment. This is an explicit modeling choice, not a general derivation of their type-identification principles. There is no separate object-level type or order, significance predicate, general function application, quantification, or assertion context. No claim is made that the result extends to non-elementary propositional functions.

**Classification.** E-003 is a documented inter-edition correction. The reconstruction follows the second-edition citation within the elementary schematic interpretation. The 1910 errata for pp. 14 and 91 concern separate passages.

## Verification evidence and follow-up

Machine verification: [push Comparator run 50372030948](https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/50372030948) at [`353a3f7`](https://github.com/JackRichardson99/principia-mathematica-formally-verified/commit/353a3f71c3aad796499754be803ee2da8baf8c41) completed successfully. The log reports no axioms for `PM_3_01`, `PM_3_02` and `PM_3_03`; both Con-Ron and Nanoda accepted the solution and the changed-conclusion control was rejected. Local metadata checks and all eight regression tests passed. This is a checked candidate, not an independent historical review or a merge into main.

The candidate adds one theorem target (the rule ∗3·03) and two definition targets to `comparator.json`. The audit requires axiom-free reports for the three additions; the unchanged control must still reject a changed theorem conclusion. At the base revision, 67/189 theorem entries and one definition are checked. The successful comparator at the candidate revision yields 68/189 theorem entries (35.98%), 121 remaining, with 70 total theorem targets including the two controls, and three compared definitions. These are branch-revision counts. Main continues at its prior checked count until integration; consult [PR #10](https://github.com/JackRichardson99/principia-mathematica-formally-verified/pull/10) for review.

- [ ] Independent review: examine the source image, E-003, ∗3·02's scope and the common-environment interpretation.
- [x] Visually collate second-edition p. 111. Line (3) cites ∗3·01.
- [ ] Resolve broader ∗1 representation questions under issue #2 before generalizing the rule.
- [ ] Continue ∗3·1 and later results under issue #5 only after the pilot clears its review gate. *Update:* at the project lead's request, ∗3·1–∗3·48 were machine-checked on the PR #13 branch before that review; see [CHAPTER-3.md](CHAPTER-3.md). The review gate still applies before merging.

Actual person-hours are not measured; the original estimate remains provisional.
