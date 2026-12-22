# ∗9·31 and the extended scope of ∗9·03 (CL-052, experimental)

AI-drafted, pending Codex's audit. Not for merge.

## The printed step

The demonstration of ∗9·31 (1910 p. 140) runs in four lines. Line (3) is (x):(∃y).φx ∨ φy .⊃. (∃z).φz. Line (4) is obtained from it "[(3).(∗9·03·02)]". In the folded direction that is ∗9·03, (x).φx .∨. p := (x).φx ∨ p, with p := (∃z).φz, followed by ∗9·02. The separate operand p is not elementary.

## Historical convention, kept apart from the formal decision

- **Historical (text):** after ∗9·08 the authors say the true scope of an apparent variable is always the whole asserted proposition, and that (∃x).φx and (x).φx behave, for deduction, like propositions without apparent variables. They extend ∗9·07/·08 explicitly to non-elementary functions. They do not restrict the p of ∗9·03 in the Df line. (CL-067 correction: earlier, on 1910 p. 134, they say that in ∗9 the letters p and q stand for elementary propositions. So the use at ∗9·31 goes beyond that general stipulation. It is covered only by the remarks that first-order propositions behave, for deduction, like propositions without apparent variables (p. 136), and that the definitions can be repeated at higher orders (pp. 134, 136).)
- **Formal (implementation):** the repository restricts d03–d06 to an elementary separate operand. It adds `AtStep.bothUniv` and `AtStep.bothExist` for ∗9·3 (5) and ∗9·31 (4). This PR adds one more case on a separate branch.

## Can the existing rules do the step? (safeguard 1)

No route was found. These were tried:

- **∗9·07 on line (4)'s form:** (x).A ∨ (∃z).φz expands by d07 to (x):(∃z).(A ∨ φz). Line (3) instead expands, by d02 and then d07 inside, to (x)(y)(∃z). The orders differ (`Scope931.compare_orders`). No existing rule moves ∃z outside (y).
- **∗9·06 inside line (3):** this would need d06 with the non-elementary separate operand ∼(∃y).φx ∨ φy, which the same restriction excludes.
- **Deriving the folded form directly:** an existential can be introduced only by ∗9·1, which needs a fixed instance, or by ∗9·11, which keeps (∃z) inside an implication. Neither gives (x):(∃z):(y).

No proof that the step is underivable was attempted, so that question stays open.

## The case added (safeguard 3)

`AtStep.univExist : AtStep ((∀a.u) ∨ (∃b.w)) (∀a.(u ∨ shift (∃b.w)))`

This is the ∗9·03 shape with p an existential. The existential stays whole and is lifted under the new binder. Nothing else is allowed: no existential on the left, no swap of quantifiers, no prenex move of ∃b.

## Results

- `pm931_extended`: ∗9·31, proved relative to `AtStep.univExist`. It is not derived in the unchanged calculus. The conditional `Scope931.finish_if_outer03` stays as the baseline.
- `univExist_iff`: the case is an equivalence at every environment over every domain, the empty one included, by classical reasoning only (excluded middle on the existential). No nonemptiness is needed for this step. The nonemptiness ∗9·31's derivation needs comes from its other steps (`bothExist`, d06), covered by `TraceSoundness.atstep_iff` under realized existential types.
- `not_d07`, `d07_differs_empty`: the case differs from ∗9·07. Over the empty domain it holds where d07's expansion fails.
- `unlifted_semantic`: without the lift, an outer index is captured, and the wrong reading fails in a model where the case holds.
- `no_interchange`: no swap of ∀ and ∃ is licensed (∀y∃z y = z over Bool, but not ∃z∀y).
- **Typing and scope:** `step_ready` gains one case, with the same proof as `bothUniv`.

## Effect on existing declarations (safeguard 12)

- Two proofs gain a case: `SectionB.step_ready` and `TraceSoundness.atstep_iff`.
- All 117 axiom lines of `SectionB.lean` are identical before and after.
- No statement changes. No Lean axiom, `sorry`, `admit` or quantifier-interchange principle is added.
- The trusted basis grows by one definitional case of `AtStep`.
