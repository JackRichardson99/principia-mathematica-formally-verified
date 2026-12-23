# The ∗1 primitive propositions at quantified formulas (CL-074)

Status: experimental, AI-drafted, pending independent review by Codex. All of
it is in the extended calculus `XTrace`. No primitive rule is added: every
result is derived from the existing rules of `Trace` and the extended
∗9·03–∗9·06 of #136.

File: `Research/M2/GeneralizedPrimitives.lean` (namespace `M2.SectionB.GenP`),
stacked on #140. All 15 checked declarations are axiom-free.

## The schema theorem

`schema` is the main result.

- **Setting.** Take a propositional schema S, built from letters with ∼ and ∨.
  Call it *linear* if each letter occurs at most once positively and at most
  once negatively.
- **Statement.** If S is linear and holds at elementary letters, then S holds
  at every assignment of admissible formulas to its letters.
- **Proof.** By induction on the total number of quantifiers.
  1. Pick a letter whose formula has a quantifier, and extract its head at
     every occurrence of that letter (`lift_all`).
  2. Pull each occurrence's head to the root (`pull`), universal first.
  3. Derive the result from the instance at a fresh name by ∗9·1 and ∗9·13
     (`step_both`, `step_onlyU`, `step_onlyE`).
- **Why linear.** At most one positive and one negative copy of each letter
  means a single witness always suffices.
- **The Id lemma.** `id_general` of #138 is the special case `∼p ∨ p`.

`linB` is a Boolean check for linearity, proved sound by `linB_ok`. The
elementary case of each primitive is the primitive itself (`base13`–`base16`,
`base21`).

## Historical correspondence ledger

| Principia (1910) | Statement | Result here | Status |
|---|---|---|---|
| ∗1·1, ∗1·11 (pp. 98–100) | inference: from p and p ⊃ q, q | `XTrace.detach` | unrestricted already; no new work |
| ∗1·2 Taut (p. 100) | p ∨ p . ⊃ . p | `con_general` (#140) | relative to ∗9·11 at non-elementary existential bodies |
| ∗1·3 Add (p. 100) | q . ⊃ . p ∨ q | `pm13_general` | proved, all admissible formulas |
| ∗1·4 Perm (p. 100) | p ∨ q . ⊃ . q ∨ p | `pm14_general` | proved |
| ∗1·5 Assoc (p. 101, first edition) | p ∨ (q ∨ r) . ⊃ . q ∨ (p ∨ r) | `pm15_general` | proved; Bernays (1926) showed it redundant at the elementary level (#11) |
| ∗1·6 Sum (p. 101) | q ⊃ r . ⊃ : p ∨ q . ⊃ . p ∨ r | `pm16_general` | proved |
| ∗2·1 (p. 102) | p ⊃ p, derived in ∗2 | `pm21_general`, also `id_general` (#138) | proved; in M2 ∗2·1 is a primitive of `Trace` |
| ∗1·7–∗1·72 | ∼ and ∨ of elementary propositions are elementary | the readiness and side conditions (`Ready`, `Good`) | built into the calculus, not separate theorems |
| substitution | schemata at arbitrary formulas | the theorems are stated for arbitrary formulas | no separate rule in M2 |

Qualifications:

- Principia's own extension (∗9, 1910 pp. 134–142) proceeds by
  "successive extension" to propositions of increasing order, not by an
  induction on quantifiers. The schema theorem is a modern metatheorem that
  delivers the same statements at once. It is not a reading of the text
  (CL-077).
- In ∗9 the primitives at first-order propositions are proved as numbered
  propositions from ∗9·3 onward. ∗9·3 and ∗9·31 are contraction for the
  universal and the existential (#132, #140). This ledger does not
  claim a number-by-number match beyond those two.

## Why contraction is different

∗1·2 is not linear: p occurs twice negatively (`taut_not_linear`). Its
matched instance would need one witness for two existentials. That is the
obstacle recorded in CL-073: the existential case needs ∗9·11 at the body, and
at a non-elementary body ∗9·11 needs disjunction elimination with a quantified
consequent. That is ∗3·44, itself non-linear in r. So no linear schema closes
it, and the gap is exactly one statement: **∗9·11 at non-elementary bodies.**

## Not done

- A characterisation of which non-linear theorems follow without ∗1·2.
- Any claim about the original calculus: the pulls use ∗9·03–∗9·06 with
  quantified operands.
