# ∗9·21 at compound bodies on the extended branch (CL-064)

AI-drafted, pending review by Codex. Lean: `Research/M2/General921X.lean`. Relative to the experimental extension. This is not a derivation in the unchanged calculus.

## Proved

**`pm921_example` (axiom-free).** ∗9·21 holds for φx = (∃y).A(x,y) and ψx = (∃y).B(x,y), the pair that defeats #129's method in the unchanged calculus (#135). The proof has two parts:

1. `chainX` uses 18 steps, 7 of them extended: ext03 twice, ext04 twice, ext05 twice, ext06 once. They take the instance to ∀x₂ ∃x₁ ∀y₁ ∃x ∀y′ ∃y ∃y₂ M. In that order each existential lies inside the universal it is matched with.
2. `PX_traced` is in the original `Trace` and follows the printed ∗9·21 pattern. It uses ∗2·1 at Z ⊃ Z with x₁ = x = x₂ = 10, y = y₁ = 11, y₂ = y′ = 12, then ∗9·1 four times and ∗9·13 three times.

The only dependence on the extension is the 7 steps in `chainX`.

## Exact generality

- **Proved in Lean, both bodies existential:** `pm921_example`.
- **Proved in Lean, both bodies universal:** `pm921_univ_univ` (axiom-free). φx = (y).A(x,y), ψx = (y).B(x,y), which is blocked in the unchanged calculus under #129's method (#137). It takes 19 steps, 11 of them extended, to ∀x₂ ∃x ∀y ∃x₁ ∀y₂ ∃y₁ ∃y′. The instantiation reduces it to the same ∼Z ∨ Z.
- **Pen and paper:** the general argument for any bodies. Each existential in the ∗9·21 instance has exactly one dual partner, because each body occurs twice with opposite signs. With free extraction order, each dual pair can be taken with its ∀ member first while keeping the order inside each copy. One instantiation then reduces the matrix to ∼Z ∨ Z. This is not formalized: it needs a general extraction procedure over de Bruijn syntax.
- **Proved in Lean, existential antecedent and universal consequent:** `pm921_exist_univ` (axiom-free), blocked in #137. 19 steps reach ∀x₂ ∃x₁ ∀y₁ ∀y₂ ∃x ∃y ∃y′.
- **All four one-quantifier pairs therefore hold on this branch.** The (∀, ∃) pair needs no extended step (#137).
- **Other test bodies not yet run:** nested, mixed, independent disjuncts, shared free variables and renaming. Elementary bodies are covered by `Scope934.both` through `XTrace.base`.

## Contraction is different

∗1·2 at p = (x):(∃y).φ(x,y) has three copies of p. One instantiation would need w = y = y′ in any order, so the extension alone does not give contraction. This is pen and paper; #135 checks the forced-order case. Contraction must come from a lower level, through ∗9·11 (as in ∗9·31) or through detachment with monotonicity (as in ∗9·3).
