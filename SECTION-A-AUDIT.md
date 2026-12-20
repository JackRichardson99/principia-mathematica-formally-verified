# Section A verification and first-edition evidence

## Facsimile checks

The following readings come from visual inspection of the page images linked under Image on Wikisource. The comparison uses the 1910 first edition, volume I. It covers four disputed or structurally important entries, not the entire volume or the second edition.

| Entry | Printed evidence | Decision |
| --- | --- | --- |
| ∗2·06 and E001 | The last letter in the [p. 103 synopsis](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/125) is obscured by a dark mark. The [p. 104 statement and demonstration](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/126) both end in p ⊃ r. | Retain r in PM_2_06. Treat q only as an editorial alternative. The scan does not establish the original letter underneath the mark. |
| ∗2·33 | [p. 109](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/131) introduces associativity via theorems. The definition on [p. 110](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/132) explicitly brackets the first two disjuncts. | Preserve (p ∨ q) ∨ r as syntax. Its equivalence to the other grouping does not make the two syntax trees equal. |
| ∗2·36 | [p. 110](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/132) gives q ⊃ r as premise. The Sum line ends with p ∨ r and the permutation produces r ∨ p. | Keep (q → r) → ((p ∨ q) → (r ∨ p)). |
| ∗2·52 | The [p. 112 scan](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/134) has a negation before p in the consequent, absent in the electronic transcription. The citation substitutes ¬p for p in ∗2·49. | Retain ¬(p → q) → (¬p → ¬q). Omitting the mark duplicates ∗2·51. |

## What verification checks

Run `bash verify.sh` in the Linux checkout with the pinned Lean toolchain and bubblewrap. The script extends the 191 ledger targets in memory with 11 modern controls. These controls carry no additional historical credit.

* The 191 original targets and six controls require an exact axiom-free report. The controls cover instantiation, left grouping, distinct syntax trees, substitution identity, composition and a simultaneous variable swap.
* Five semantic results (bridge, soundness, interpreted identity, consistency and non-derivability of variables) use the existing standard Lean axiom allowance. They cannot serve as dependencies of an axiom-free proof if they introduce axioms.
* A right-grouped definition breaks the reflexivity proof of grouping33. The concrete inequality checks syntax independently of truth values. Swapping variables distinguishes simultaneous replacement from iterated replacement.

The new reference proofs share proof steps with Solution. Agreement checks the statements against a fixed reference and does not constitute independent historical evidence.
