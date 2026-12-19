# E-001 · When a misprint is a theorem

**Volume I (1910), Section A · ∗2·06**

The [summary on p. 103](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/125) bears a handwritten correction. The earlier q is reconstructed from the ledger and the [errata for line 25](https://www.gutenberg.org/files/78050/78050-h/78050-h.htm). The annotation’s author is unknown. The [demonstration on p. 104](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/126) gives r. Parentheses below replace scope dots.

Write A = p ⊃ q, B = q ⊃ r and C = p ⊃ r.

| Witness | Reading | Declaration |
|---|---|---|
| Summary before correction | A ⊃ (B ⊃ A) | Principia.E001_printed |
| Corrected summary and demonstration | A ⊃ (B ⊃ C) | Principia.PM_2_06 |

## What the proof distinguishes

The first formula follows from Add (∗1·3, p. 100) with ¬B and A. It merely returns the first premise. This proof is editorial.

The second uses Assoc (∗1·5, p. 101), which exchanges the first two alternatives. Inserting ¬p and ¬q yields Comm (∗2·04) by ∗1·01. Substitute B, A and C in Comm. Its antecedent is B ⊃ (A ⊃ C), exactly ∗2·05. Detachment by ∗1·11 yields the second reading. The printed proof thus exchanges the premises as advertised in the summary.

Both whole formulas are valid. Their final consequents differ when p and r are true and q is false. The negative test in Solution.lean requires Lean to reject the very same final proof term against the summary target for arbitrary variables. This tests fidelity to a particular argument, not the impossibility of proving the misprint.

## Audit

Run bash verify.sh in a clean Linux checkout. When this note was written the comparator covered seven declarations, including the control and variant, of which five counted toward the historical ledger. It now covers 69 theorem targets and the definition ∗2·33; 67 of the targets count toward the ledger. See [comparator.json](comparator.json). The syntax and proof constructors remain explicit. Substitution and classical soundness now cover Assoc. The identity proof still uses its original rules. Independent historical review is pending. ChatGPT assisted with reconstruction, code and documentation.
