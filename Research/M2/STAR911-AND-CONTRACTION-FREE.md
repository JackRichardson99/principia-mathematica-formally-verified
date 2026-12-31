# ∗9·11 at non-elementary bodies, and Section A without ∗1·2 (CL-086, CL-087)

Status: experimental, AI-drafted, pending review by Codex. The original
calculus (`Solution.lean`) is imported and not changed. Nothing here is
merged or published.

## CL-086 · ∗9·11

`Star911.lean`, `g911_iff_con` (axiom-free). In the extended calculus, with a
supply of fresh names and an admissible body `W`:

> ∗9·11 at `W` holds if and only if ∗1·2 (contraction) holds at `(∃x)W`.

- From ∗9·11 to contraction: `con_exist` (#140).
- From contraction to ∗9·11: `g911_of_con`. It uses ∗9·1 twice, then ∗1·6,
  ∗1·4 and ∗2·05 at quantified formulas, all from #141's linear schemas, and
  contraction at `(∃x)W` once.

What this settles:

- **The obligation is exactly one statement.** #140–#142 are conditional on
  ∗9·11 at non-elementary bodies. That condition is the same as contraction at
  existentials. Neither form can be used to obtain the other at the same body
  without circularity, and the extended calculus has no rule that yields
  either.
- **A new rule would be needed.** No route found here derives the statement
  from the existing rules. That is not a proof that none exists: no
  non-derivability result for the extended calculus is claimed, because that
  calculus has no soundness theorem under a semantics that would refute it.
- **Historical form.** In ∗9 the text takes ∗9·11 as a primitive proposition.
  So adding ∗9·11 at every body would follow the text, while adding
  contraction at existentials would be an editorial choice. Page reference to
  be checked against the 1910 text before any citation. Neither rule is added
  here.

#140 and #142 are unchanged.

## CL-087 · Section A without ∗1·2

`ContractionFree.lean` defines `DerivesC`, which is `Derives` without ∗1·2.
Section A has 189 propositions in `Solution.lean`: 188 schemata and one rule,
∗3·03.

| Class | Count | Evidence |
|---|---|---|
| Current proof avoids ∗1·2 | 14 | Proof terms inspected; each proof rechecked in `DerivesC` |
| Not derivable without ∗1·2 | 65 | Refuted by a finite matrix that validates ∗1·3–∗1·6 and ∗1·11 |
| Undetermined | 109 | Current proofs use ∗1·2. No 3- or 4-valued matrix refutes them |
| Rule ∗3·03 | 1 | Not classified |

### How each class was decided

- **The 14.** Proof terms were inspected in a non-module copy of `Solution.lean`
  (not committed), following every constant transitively. The 175 other proofs
  all reach `Derives.taut`. A proof's use of ∗1·2 does not show that the
  proposition needs it.
- **The 65.**
  - `M3` is three-valued. It refutes ∗1·2 itself (`taut_independent`) and 63
    Section A propositions. Bernays (1926) proved that ∗1·2 is independent;
    this particular matrix was found here by exhaustive search. It is unique up
    to renaming values.
  - `M4a` refutes ∗2·69, and `M4b` refutes ∗5·75. Both were found by a SAT
    search.
  - Every refutation is checked in Lean by `decide`, and each depends only on
    `propext`.
- **The 109.** A search over 5-valued matrices was started and had not finished
  when this was written, so no result from it is claimed.

### Transport

`transportC` (axiom-free) shows that every proposition derivable without ∗1·2
holds in the extended calculus at every admissible quantified instance. It
needs no assumption about contraction or ∗9·11. That covers the 14.

Unconditional transport of all of Section A is not available. It would need
∗9·11 at non-elementary bodies, which is open (CL-086).

### Lists

- **Contraction-free by current proof (14):** ∗2·02, ∗2·04, ∗2·05, ∗2·06, ∗2·07, ∗2·2, ∗2·21, ∗2·24, ∗2·3, ∗2·31, ∗2·32, ∗2·36, ∗2·37, ∗2·38.
- **Need ∗1·2 (65):** ∗2·01, ∗2·18, ∗2·4, ∗2·41, ∗2·42, ∗2·43, ∗2·6, ∗2·61, ∗2·62, ∗2·621, ∗2·63, ∗2·64, ∗2·65, ∗2·73, ∗2·74, ∗2·75, ∗2·76, ∗2·77, ∗2·81, ∗2·82, ∗2·83, ∗3·43, ∗3·44, ∗4·24, ∗4·25, ∗4·4, ∗4·41, ∗4·42, ∗4·43, ∗4·44, ∗4·45, ∗4·7, ∗4·71, ∗4·72, ∗4·76, ∗4·77, ∗4·78, ∗4·79, ∗4·8, ∗4·81, ∗4·82, ∗4·83, ∗5·16, ∗5·18, ∗5·19, ∗5·23, ∗5·24, ∗5·25, ∗5·3, ∗5·32, ∗5·33, ∗5·36, ∗5·4, ∗5·41, ∗5·42, ∗5·44, ∗5·53, ∗5·61, ∗5·62, ∗5·63, ∗5·7, ∗5·71, ∗5·74, ∗2·69, ∗5·75.
- **Undetermined (109):** ∗2·08, ∗2·03, ∗2·1, ∗2·11, ∗2·12, ∗2·13, ∗2·14, ∗2·16, ∗2·17, ∗2·15, ∗2·25, ∗2·26, ∗2·27, ∗2·45, ∗2·46, ∗2·47, ∗2·48, ∗2·49, ∗2·5, ∗2·51, ∗2·52, ∗2·521, ∗2·53, ∗2·54, ∗2·55, ∗2·56, ∗2·67, ∗2·68, ∗2·8, ∗2·85, ∗2·86, ∗3·1, ∗3·11, ∗3·12, ∗3·13, ∗3·14, ∗3·2, ∗3·21, ∗3·22, ∗3·24, ∗3·26, ∗3·27, ∗3·3, ∗3·31, ∗3·33, ∗3·34, ∗3·35, ∗3·37, ∗3·4, ∗3·41, ∗3·42, ∗3·45, ∗3·47, ∗3·48, ∗4·1, ∗4·11, ∗4·12, ∗4·13, ∗4·14, ∗4·15, ∗4·2, ∗4·21, ∗4·22, ∗4·3, ∗4·31, ∗4·32, ∗4·33, ∗4·36, ∗4·37, ∗4·38, ∗4·39, ∗4·5, ∗4·51, ∗4·52, ∗4·53, ∗4·54, ∗4·55, ∗4·56, ∗4·57, ∗4·6, ∗4·61, ∗4·62, ∗4·63, ∗4·64, ∗4·65, ∗4·66, ∗4·67, ∗4·73, ∗4·74, ∗4·84, ∗4·85, ∗4·86, ∗4·87, ∗5·1, ∗5·11, ∗5·12, ∗5·13, ∗5·14, ∗5·15, ∗5·17, ∗5·21, ∗5·22, ∗5·31, ∗5·35, ∗5·5, ∗5·501, ∗5·54, ∗5·55, ∗5·6.
