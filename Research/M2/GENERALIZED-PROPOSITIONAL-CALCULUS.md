# Extending ∗1–∗5 to quantified propositions: specification (CL-054)

AI-drafted, pending review by Codex. Pen-and-paper analysis, except where a Lean name is given.

## 1. The historical claim (1910 pp. 141–142)

∗9·4–∗9·52 replace one proposition of a ∗1 primitive by (x).φx or (∃x).φx, with φ elementary. Each printed proof has the same shape. Take ∗9·4, ∗9·5, ∗9·51 or ∗9·52:

1. ∗1·n at the elementary body;
2. ∗9·13 to generalize;
3. ∗9·21 or ∗9·22 for monotonicity;
4. the definitions ∗9·03–∗9·08 to fold the quantifier back to the position it replaces.

After ∗9·63 the text says that "by merely repeating the proofs" any other proposition in the primitives can be replaced at the same time. It then says that, "by mere repetition of the proofs", ∗1–∗5 hold for propositions with any number of apparent variables.

Two more passages bear on this. Both were read from the 1910 page images.

- **p. 134:** in ∗9, p and q stand for elementary propositions. "By mere repetition of the analogous process", analogous ideas and propositions "can be defined and proved for propositions of any order".
- **p. 135:** the authors say that ∗9 proves that if the analogues of the ∗1 primitives hold for propositions with n apparent variables, they hold for n + 1. They add that mathematical induction may not be used to infer the result for any number of apparent variables: induction "is not yet applicable". Instead the result holds for "any assigned number of apparent variables—say ten—by ten applications of the same proof", step by step.

So the authors state the step from n to n + 1, measured by the number of apparent variables, and they reject the use of induction to pass to every n. An induction proved in Lean is a modern metatheorem. It is not the authors' argument, and it goes beyond what they claim. Their own claim corresponds, at most, to a family of separate derivations, one for each assigned n. PM's mathematical induction (∗89–∗90) is not involved.

## 2. Admissible propositions

These are Ready M2 formulas under simple types (CL-042). In ∗9 the quantifiers range over individuals only: ∗9 has no apparent variable of function type. Real proposition names have type `prop`.

## 3. Measures considered

| Measure | Supports the argument? |
|---|---|
| Structural size of the formula | No. The definitional steps do not preserve structure, and the printed proofs go through instances that are not subformulas. |
| Number of apparent variables (the authors' own measure, p. 135) | The authors state the step n to n + 1 in this measure. See §5 for what that step needs in M2. |
| Binder count of one argument | It is the measure for the replaced argument in step 1 above: S(…, Qx.Φx, …) comes from S(…, Φz, …). But step 3 needs ∗9·21 or ∗9·22 at a body that contains every other argument. |
| Total binder count over the arguments | Step 1 lowers it. Step 3 needs monotonicity at bodies of the same total. |
| Type level | Not relevant inside ∗9: every apparent variable is an individual. It matters from ∗10·5 and ∗12 on (CL-042). |

**Correction, 23 December 2026 (CC-001).** The claim above that ∗10·5 needs
quantification over functions, or orders, is wrong. The printed ∗10·5 (1910,
p. 155) is `(∃x).φx.ψx .⊃: (∃x).φx : (∃x).ψx`: its only apparent variable is
x. No numbered proposition of ∗10 or ∗11 binds a function; the first to do so
is ∗12·1 (p. 174). The earlier wording is kept as the record. See
`handover/cc-012/HISTORICAL-PREMISE-CORRECTIONS.md`.

So no single measure is lowered by every step. The argument is a simultaneous induction on n, the total binder count:

- **E(n):** ∗1·2–∗1·6 hold at every instance whose total binder count is at most n.
- **M(n):** ∗9·21 and ∗9·22 hold at bodies whose binder count is at most n.

The intended order is E(n) ⇒ M(n), then E(n) and M(n) together ⇒ E(n+1). E(n) ⇒ M(n) repeats the printed ∗9·21 proof with compound φ and ψ.

## 4. Base case and first step in M2

- **E(0):** the elementary schemata (`Trace.pm12`–`pm16`).
- **M(0):** `Scope934.both`, for elementary bodies.
- **E(1):** in effect ∗9·4–∗9·52. All of them are traced in M2 except ∗9·31, contraction for ∃, which is proved only relative to the extended ∗9·03 case of #132. So the unchanged calculus is not known to support even E(1) uniformly. ∗9·31 has not been shown non-derivable either.

## 5. The decisive point: "repeating the proofs" needs the definitions with compound operands

Step 4 of every printed proof uses ∗9·03–∗9·06 with the other proposition, p or r, as the operand. When the induction makes that operand compound, the step needs the definition with a compound operand.

- M2 allows d03–d06 only with an elementary operand.
- With a quantified operand, only these remain: bothUniv (∀ ∨ ∀, left first), bothExist (∃ ∨ ∃, left first), d07 and d08 (∀ before ∃).
- This forced order is what blocks #129's method (#135 `chain`, `ex_univ`, `univ_ex`, `ex_ex`, `univ_univ`). It also blocks contraction at (x):(∃y).φ(x,y) (#135 `chainC`).

Under a full extended scope convention, in which ∗9·03–∗9·06 apply with any operand, three things would change:

1. The order of extraction would be free.
2. The obstruction in #135 would disappear. For ∗9·21 at any bodies, each pair of dual copies can be extracted with its ∀ member first, so one instantiation reduces the matrix to ∼Z ∨ Z.
3. The printed proofs could be repeated literally.

The new cases would be valid in exactly the domains in which d03–d06 are valid now (#124, #126). This is a change to the trusted basis: #132 added only one of these cases. So it is a decision for Codex and Jack. It is not implemented here.

## 6. Structural lemmas needed in any route

- **Freshness:** ∗9·13 closes every occurrence of its name, so the generalized name must not occur in the other arguments.
- **Substitution of formulas for proposition names in Trace:** this is false in general, because the elementary rules require `Plain`. It is the extension problem itself, not a lemma that can be assumed.
- **Existence:** derivations are syntactic, but ∗9·1 needs a name of the bound type in the context. That is the syntactic counterpart of "any type has at least one member". Semantically, the new scope cases would need what d05 and d06 need (#126).
- **Scope:** `shift` and `insertOuter` commute with the new cases, just as with d03–d06.

## 7. Next steps

- **(a) With the extended scope convention, if approved:** add d03–d06 for compound operands on an experimental branch beside #132, prove them sound, then prove general ∗9·21 by ordered extraction and one instantiation (CL-058), then E(n) by repeating the proofs (CL-055, CL-057).
- **(b) Without it:** try E(1) for ∗9·31 first, then contraction one level down (CL-056) with the Option 2 two-instance argument. #135 shows that contraction itself cannot come from one instantiation, so (b) needs a derivation that avoids full prenexing. None is known yet.
- **(c) The intermediate result (Option 3):** ∗9·21 for the bodies whose forced order permits one instantiation, which include #129's body.
