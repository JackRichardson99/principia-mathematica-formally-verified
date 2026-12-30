import Research.M3.Star22Rest
/-
CC-142, audit of the routes of ∗22 · Citations that are discharged by a definition.
Experimental, AI-drafted, provisional. Codex's reviews of December 2026 read part of this round's records and Lean text, without running Lean; nothing here is independently verified.

Jack's decision on CC-126 (26 December 2026): "A definitionally vacuous citation may count as
discharged under T2 if Lean checks the definitional identity. Record it as definitionally discharged
rather than an actual invocation of the cited theorem." Each identity is proved by `rfl` here. They
are facts about the no-class reading, not about PM.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec

/-- ∗22·1, cited for ∗22·4, ·45 and ·59: the two sides are one formula. -/
theorem d22_1 (as : Args) (ψ χ : RF) : SubC as ψ χ = allN as (.imp (inC as ψ) (inC as χ)) := rfl
/-- ∗22·2, cited for ∗22·32 and ·33: "α ∩ β = x̂(x ∈ α . x ∈ β)" has one formula on both sides. -/
theorem d22_2 (as : Args) (ψ χ : RF) : Eq0 as (capM as ψ χ) (.conj (inC as ψ) (inC as χ)) = Eq0 as (capM as ψ χ) (capM as ψ χ) := rfl
/-- ∗22·3, cited for ∗22·34. -/
theorem d22_3 (as : Args) (ψ χ : RF) : Eq0 as (cupM as ψ χ) (.disj (inC as ψ) (inC as χ)) = Eq0 as (cupM as ψ χ) (cupM as ψ χ) := rfl
/-- ∗22·31, cited for ∗22·35. -/
theorem d22_31 (as : Args) (ψ : RF) : Eq0 as (negM as ψ) (.neg (inC as ψ)) = Eq0 as (negM as ψ) (negM as ψ) := rfl
/-- So ∗20·3 at x ∈ α . x ∈ β is ∗22·33 as it stands; and likewise ∗22·34, ·35. -/
theorem d22_33 (as : Args) (ψ χ : RF) : Coex as (inC as (.conj (inC as ψ) (inC as χ))) (.conj (inC as ψ) (inC as χ)) = Coex as (inC as (capM as ψ χ)) (.conj (inC as ψ) (inC as χ)) := rfl
theorem d22_34 (as : Args) (ψ χ : RF) : Coex as (inC as (.disj (inC as ψ) (inC as χ))) (.disj (inC as ψ) (inC as χ)) = Coex as (inC as (cupM as ψ χ)) (.disj (inC as ψ) (inC as χ)) := rfl
theorem d22_35 (as : Args) (ψ : RF) : Coex as (inC as (.neg (inC as ψ))) (.neg (inC as ψ)) = Coex as (inC as (negM as ψ)) (.neg (inC as ψ)) := rfl
end M3

#print axioms M3.d22_1
#print axioms M3.d22_2
#print axioms M3.d22_3
#print axioms M3.d22_31
#print axioms M3.d22_33
#print axioms M3.d22_34
#print axioms M3.d22_35
