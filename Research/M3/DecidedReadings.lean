import Research.M3.Star20AuditedC
/-
For the decisions of 28 December 2026 (`handover/fidelity-standard/STANDARD.md` §§4.5, 5.1).
Experimental, AI-drafted, provisional. Codex's reviews of December 2026 read part of this round's records and Lean text, without running Lean; nothing here is independently verified.

 * `def_10_01`: PM's definition ∗10·01, (∃x) . φx .=. ∼{(x) . ∼φx}, as an equivalence of our calculus, where (∃x) is
   primitive, for every formula φ and every predicative type. The proof uses ∗10·1, ∗10·24, ∗10·11·21, ∗10·11·23 and ∗1 to ∗5.
 * `p20_6_by_def`: ∗20·6 is a case of it, with (∗20·07) and (∗20·071) as identities.
 * `p20_53_wide`, `p20_54_wide`: the first step of ∗20·53, and the last of ∗20·54, with α as any class ẑ(ψz), as ∗20·17 gives them. The class
   then has the whole formula for its scope, and the printed lines have it in each part separately. These belong to the readings that were
   *not* adopted. The propositions themselves, for any class for which ∗12·1 is granted, are `p20_53` and `p20_54`.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

section Definition
variable (rich : Rich G) (cl : Closed Predicative G Ax) {a : RTy} (pc : Predicative a) {u : RF} (t : TY G (rpush a rnil) u)
include rich cl pc t
/-- **∗10·01** as an equivalence: (∃x) . φx .≡. ∼{(x) . ∼φx}. -/
theorem def_10_01 : Pr G Ax (.iff (.ex a u) (.neg (.all a (.neg u)))) := by
  have t' : TY G (rpush a rnil) (.neg u) := t
  have o1 : OK G (.ex a u) := ⟨pc, t⟩
  have o2 : OK G (.all a (.neg u)) := ⟨pc, t⟩
  have k1 : Pr G Ax (.imp (.ex a u) (.neg (.all a (.neg u)))) := exE rich pc o2 t fun g hg => by
    have k := QTrace.inst (Ax := Ax) hg t' pc
    have k : Pr G Ax (.imp _ (.neg (rat g u))) := k
    have o3 := qrat_ok hg t
    exact line [k]
  have k2 : Pr G Ax (.imp (.neg (.ex a u)) (.all a (.neg u))) := genC rich pc o1 t' fun g hg => by
    have k := QTrace.exI (Ax := Ax) hg t pc
    have o3 := qrat_ok hg t
    show Pr G Ax (.imp _ (.neg (rat g u)))
    exact line [k]
  exact line [k1, k2]
end Definition

section Classes
variable (rich : Rich G) {as : Args} (pa : PredicativeA as) {ψ f : RF} (hf : TY G (rpush (cl as) rnil) f)
variable (cc : Closed Predicative G Ax)
include rich pa hf cc
/-- ∗20·6, ∗21·6 as the case of ∗10·01 for a variable class or relation. -/
theorem p20_6_by_def : Pr G Ax (.iff (.ex (cl as) (cel (clv as (.base f)))) (.neg (.all (cl as) (.neg (cel (clv as (.base f))))))) :=
  def_10_01 rich cc (cl_pred pa) (cel_typed (t_clv (f := .base f) pa hf))
variable (hψ : TY G (pushN as rnil) ψ)
include hψ
/-- ∗20·53 with α any class ẑ(ψz), the first step as ∗20·17 gives it: (β) : β = ẑ(ψz) .⊃. fβ :⊃: (∃φ) : φ!x .≡ₓ. ψx : φ!ẑ = ẑ(ψz) .⊃. f(φ!ẑ). -/
theorem p20_53_wide (r : RedAt G Ax as ψ) :
    Pr G Ax (.imp (.all (cl as) (cel (clv as (.base (.imp (cel (eqC as (cv as) (lN as ψ))) f))))) (Cl0 as ψ (.imp (cel (eqC as (cv as) (lN as ψ))) f))) :=
  p20_17 (Ax := Ax) rich cc pa hψ r ⟨cel_typed (t_eqC pa (cv_typed as _) (q_lN hψ _)), hf⟩
/-- ∗20·54 with α any class ẑ(ψz), the last step, by ∗20·17 for the negative: (β) . ∼{β = ẑ(ψz) . fβ} .⊃: (∃φ) : φ!x .≡ₓ. ψx : ∼{φ!ẑ = ẑ(ψz) . f(φ!ẑ)}. -/
theorem p20_54_wide (r : RedAt G Ax as ψ) :
    Pr G Ax (.imp (.all (cl as) (cel (clv as (.base (.neg (.conj (cel (eqC as (cv as) (lN as ψ))) f)))))) (Cl0 as ψ (.neg (.conj (cel (eqC as (cv as) (lN as ψ))) f)))) :=
  p20_17 (Ax := Ax) rich cc pa hψ r ⟨cel_typed (t_eqC pa (cv_typed as _) (q_lN hψ _)), hf⟩
end Classes
end M3
#print axioms M3.def_10_01
#print axioms M3.p20_6_by_def
#print axioms M3.p20_53_wide
#print axioms M3.p20_54_wide
