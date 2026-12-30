# ∗14·3: the reconstruction for truth-functions

28 December 2026 · Claude (AI-assisted). **Provisional**, not independently verified.
**∗14·3 is UNRESOLVED and stays so** (`STANDARD.md` §4.5). This page describes what has been proved about one restricted reading of it. It is no ground for another class.

## What is printed (p. 194)

> ∗14·3. ⊢ :. p ≡ q .⊃_{p,q}. f(p) ≡ f(q) : E!(ιx)(φx) :⊃: f{[(ιx)(φx)] . χ(ιx)(φx)} .≡. [(ιx)(φx)] . f{χ(ιx)(φx)}

PM then say that the propositions after it are independently proved, because ∗14·3 "introduces propositions (p, q namely) as apparent variables, which we have not done elsewhere, and cannot do legitimately without the explicit
introduction of the hierarchy of propositions with a reducibility-axiom such as ∗12·1".

Two things are left open: over what orders of proposition p and q range, and what f may be. PM's own theory gives no answer at this place, by their own account.

## The restricted reading

f is a **truth-function**: built from its argument and from fixed propositions by ∼ and ∨, without a quantifier on propositions. Lean: `p14_3`, in `Star14PrintedScope.lean`.

| | |
|---|---|
| Statement | Not the printed one. f is a schema and not a variable, and the first hypothesis is not written, since for such f it is a theorem (`psub_ext`) |
| Printed lines | All four, and the last, are followed: `CONCORDANCE.csv`. ∗10·11 before ∗10·23 is not cited, which is T3-04 |
| Local class, if this were what PM mean | RECONSTRUCTED |
| Inherited class | PARTIAL, by ∗14·242 |
| Derivable? | Yes. The proof takes that "x = y" gives "y = x", and ∗13·101 at χ. `../cc-120/STAR-14.md` has what is needed at least |

∗14·31 to ·34 are the cases for f that PM state and prove themselves, so the reading covers every use of ∗14·3 that they make in this number. That is why it is worth having. It does not show that it is what they meant.

## Two wider readings

They are in `ALTERNATIVE-READINGS.csv`, from CC-106: f any formula with a place for a proposition (`star14_3_put`), and f a letter (`star14_3_letter`). Neither follows the printed lines, and neither uses the printed hypothesis. For a letter the hypothesis is
not derivable, whatever is assumed (`extP_not_derivable`).

## What would settle it

A text, by PM or from the time, that says what f and p range over. No proof can. No audited route cites ∗14·3.
