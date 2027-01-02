# Discussion notes for Section A

These examples are for questions about the reach of formal comparison. The central argument and replay instructions are in the [research note](README.md).

## Would equality of the reference sets settle the issue?

At [∗5·74, p. 131](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/153), both versions of the Lean proof refer to the same seven numbered results. The earlier proof reverses the component equivalences before combining them. The revision combines the instances in the displayed direction, then reverses the whole chain. The same resources support different orders of inference. Ask a reader to mark the first reversal in each proof. The lists alone cannot answer that question.

Compare `PM_5_74` in the [earlier](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/18a14c93ed0c2667229beca59f119d443aba0fb3/Solution.lean) and [integrated](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/6e09e76764ee7e3939bcc9a2c50367e78a5dee93/Solution.lean) solutions. At ∗4·4 the equal-set controls isolate a different choice, the point at which the two conclusions are conjoined. The additional citation-coverage test uses a larger set.

## How common are changes that a list would miss?

The [comparison script](check.py) examines 189 theorem entries among the 206 numbered entries in Section A. The remaining entries are definitions, primitive propositions and primitive rules. It discounts comments and whitespace, expands named rule helpers and omits definitions and detachment from each set. It counts a numbered reference once, regardless of repetitions.

| Comparison of 18a14c93 with 6e09e767 | Entries |
| --- | ---: |
| Same normalized proof body | 122 |
| Changed body and changed reference set | 30 |
| Changed body and unchanged reference set | 37 |
| Total | 189 |

Of 67 changed bodies, 37 retained their reference sets. A source edit may simply rename a variable. The 37 are candidates for inspection, not 37 proven changes of strategy. Compare the corresponding rows in the generated `comparison.csv` with the actual proofs. The earlier ∗3·24 implementation could be replaced in isolation. The scan found no direct numbered user of ∗3·24 in Section A. In contrast, ∗2·52 feeds ∗2·521, which feeds ∗5·13.

## What would a reader need to check?

For each step, record the direction of the implication, the immediate premises, the rule, the intermediate result and the next line that uses it. Distinguish what the page explicitly prints from supplied steps. Does this recover the difference at ∗5·74? What should an editor record when the order is left open by the source?
