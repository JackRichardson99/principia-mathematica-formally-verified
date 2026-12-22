# ∗9·21 in the unchanged calculus (CL-065)

AI-drafted, pending review by Codex. Lean: `Research/M2/Restricted921.lean`. No rule is added on this branch.

## Bodies with one quantifier each, A and B elementary

The table uses #129's method: the forced prenex order followed by one instantiation.

| φx | ψx | Result | Lean |
|---|---|---|---|
| (y).A(x,y) | (∃y).B(x,y) | ∗9·21 derived | `pm921_univ_exist` (axiom-free) |
| (∃y).A(x,y) | (∃y).B(x,y) | blocked: y outside y₁ | #135 |
| (y).A(x,y) | (y).B(x,y) | blocked: y′ outside y₂ | `chainUU`, `MUI_opens`, `uu_instance_invalid`, `uu_instance_not_derivable` |
| (∃y).A(x,y) | (y).B(x,y) | blocked: y outside y₁ | `chainEU`, `MEI_opens`, `eu_instance_invalid`, `eu_instance_not_derivable` |

"Blocked" has the same meaning as in #135: every instance that the forced order allows has a countermodel, and it is not derivable given #131's provision. Whether ∗9·21 itself is derivable for those three pairs is open.

**The restricted theorem.** In this fragment, the method works exactly when the antecedent body is universal and the consequent body is existential. Then every dual pair comes out ∀ first, because d07 and d08 put ∀ before ∃. Elementary bodies (`Scope934.both`) and #129's body φx ∨ (y).φy are also covered.

## The routes asked for

1. **Local transformations within admissible contexts.** Every local step available is an `AtStep` case. At a disjunction of two quantified formulas they are forced (#135 `ex_univ`, `univ_ex`, `ex_ex`, `univ_univ`). So no local route changes the order.
2. **Restricted substitution lemmas.** A substitution theorem for `Trace` fails in general, because the elementary rules need `Plain`. Not pursued further.
3. **Intermediate derivations with controlled scope.** Detachment can combine derived implications. But the propositional glue, ∗2·05 or ∗1·6 at compound arguments, is itself the extension problem.
4. **Alternative decompositions.** Splitting ∗9·21 into ∗9·2 instances plus generalization needs ∗1·6 at compound arguments, so it meets the same problem.
5. **Simultaneous strengthening of induction hypotheses.** Not tried in Lean. The specification (#135) describes it.
6. **Direct use of the ∗9 inference rules.** ∗9·11 gives two-instance contraction for an elementary body. That is the only primitive that combines two instances, and it suggests ∗9·31-style arguments for contraction one level up. Not yet formalized.
7. **Restricted ∗9·21.** As above.

## Generalized contraction in the unchanged calculus

At p = (x):(∃y).φ(x,y) one instantiation is blocked (#135 `chainC`). Route 6 is the open lead.
