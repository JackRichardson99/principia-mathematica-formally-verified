import Research.M3.Star20Printed
/-
CC-179 · ∗10·321 and ∗10·322 for two variables, which ∗21·13 and ∗21·14 use after the model of ∗20·13 and ∗20·14, and which ∗11 does not state.
Experimental, AI-drafted, provisional. Codex's reviews of December 2026 read part of this round's records and Lean text, without running Lean; nothing here is independently verified.

"All the propositions of ∗10 have analogues which hold for two or more variables. The more important of these are proved in what
follows" (p. 161). These two are not among them. PM print neither them nor a number for them, and the names here are ours:
`xy_10_321` is not a number of ∗11.

The quantifiers are written out, x first and y within it, as ∗11·01 has them; "x" is bound 1, of type a, and "y" is bound 0, of type b.
No proof uses comprehension, reducibility or ∗13·101: `analogues21_pure` has both in the calculus without any further axiom.
`Rich` supplies unused variables, as wherever ∗10·11 is used.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}
local notation "Pr" => QTrace Predicative
local notation "TY" => QTyped Predicative

section Lists
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {φ ψ χ : RF}
  (hφ : TY G (pushN as rnil) φ) (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (pushN as rnil) χ)
include rich cc pa hφ hψ hχ
/-- ∗10·321 for any list of arguments. -/
theorem n10_321 : Pr G Ax (.imp (.conj (Coex as φ ψ) (Coex as φ χ)) (Coex as ψ χ)) :=
  under2 rich cc pa (p := .iff φ ψ) (q := .iff φ χ) (r := .iff ψ χ) ⟨⟨hφ, hψ⟩, hψ, hφ⟩ ⟨⟨hφ, hχ⟩, hχ, hφ⟩ ⟨⟨hψ, hχ⟩, hχ, hψ⟩ fun v => by
    rw [pv_iff, pv_iff, pv_iff]; exact fun h k => h.symm.trans k
/-- ∗10·322 for any list of arguments. -/
theorem n10_322 : Pr G Ax (.imp (.conj (Coex as ψ φ) (Coex as χ φ)) (Coex as ψ χ)) :=
  under2 rich cc pa (p := .iff ψ φ) (q := .iff χ φ) (r := .iff ψ χ) ⟨⟨hψ, hφ⟩, hφ, hψ⟩ ⟨⟨hχ, hφ⟩, hφ, hχ⟩ ⟨⟨hψ, hχ⟩, hχ, hψ⟩ fun v => by
    rw [pv_iff, pv_iff, pv_iff]; exact fun h k => h.trans k.symm
end Lists

section One
variable (rich : Rich G) (cc : Closed Predicative G Ax) {a : RTy} (pa : Predicative a) {φ ψ χ : RF}
  (hφ : TY G (rpush a rnil) φ) (hψ : TY G (rpush a rnil) ψ) (hχ : TY G (rpush a rnil) χ)
include rich cc pa hφ hψ hχ
/-- ∗10·321 as printed: φx ≡ₓ ψx . φx ≡ₓ χx .⊃. ψx ≡ₓ χx. -/
theorem x_10_321 : Pr G Ax (.imp (.conj (.all a (.iff φ ψ)) (.all a (.iff φ χ))) (.all a (.iff ψ χ))) := n10_321 (as := A1 a) rich cc ⟨pa, trivial⟩ hφ hψ hχ
/-- ∗10·322 as printed: ψx ≡ₓ φx . χx ≡ₓ φx .⊃. ψx ≡ₓ χx. -/
theorem x_10_322 : Pr G Ax (.imp (.conj (.all a (.iff ψ φ)) (.all a (.iff χ φ))) (.all a (.iff ψ χ))) := n10_322 (as := A1 a) rich cc ⟨pa, trivial⟩ hφ hψ hχ
end One

section Two
variable (rich : Rich G) (cc : Closed Predicative G Ax) {a b : RTy} (pa : Predicative a) (pb : Predicative b) {φ ψ χ : RF}
  (hφ : TY G (rpush b (rpush a rnil)) φ) (hψ : TY G (rpush b (rpush a rnil)) ψ) (hχ : TY G (rpush b (rpush a rnil)) χ)
include rich cc pa pb hφ hψ hχ
/-- ∗10·321 for (x, y): φ(x, y) ≡ₓ,ᵧ ψ(x, y) . φ(x, y) ≡ₓ,ᵧ χ(x, y) .⊃. ψ(x, y) ≡ₓ,ᵧ χ(x, y). -/
theorem xy_10_321 : Pr G Ax (.imp (.conj (.all a (.all b (.iff φ ψ))) (.all a (.all b (.iff φ χ)))) (.all a (.all b (.iff ψ χ)))) :=
  n10_321 (as := A2 a b) rich cc ⟨pa, pb, trivial⟩ hφ hψ hχ
/-- ∗10·322 for (x, y): ψ(x, y) ≡ₓ,ᵧ φ(x, y) . χ(x, y) ≡ₓ,ᵧ φ(x, y) .⊃. ψ(x, y) ≡ₓ,ᵧ χ(x, y). -/
theorem xy_10_322 : Pr G Ax (.imp (.conj (.all a (.all b (.iff ψ φ))) (.all a (.all b (.iff χ φ)))) (.all a (.all b (.iff ψ χ)))) :=
  n10_322 (as := A2 a b) rich cc ⟨pa, pb, trivial⟩ hφ hψ hχ
end Two

/-- Both without any further axiom. -/
theorem analogues21_pure (rich : Rich G) {a b : RTy} (pa : Predicative a) (pb : Predicative b) {φ ψ χ : RF}
    (hφ : TY G (rpush b (rpush a rnil)) φ) (hψ : TY G (rpush b (rpush a rnil)) ψ) (hχ : TY G (rpush b (rpush a rnil)) χ) :
    Pr G (fun _ => False) (.imp (.conj (.all a (.all b (.iff φ ψ))) (.all a (.all b (.iff φ χ)))) (.all a (.all b (.iff ψ χ)))) ∧
    Pr G (fun _ => False) (.imp (.conj (.all a (.all b (.iff ψ φ))) (.all a (.all b (.iff χ φ)))) (.all a (.all b (.iff ψ χ)))) :=
  have cc : Closed Predicative G (fun _ => False) := ⟨fun _ h => h.elim, fun _ h => h.elim⟩
  ⟨xy_10_321 rich cc pa pb hφ hψ hχ, xy_10_322 rich cc pa pb hφ hψ hχ⟩
end M3
#print axioms M3.n10_321
#print axioms M3.n10_322
#print axioms M3.x_10_321
#print axioms M3.x_10_322
#print axioms M3.xy_10_321
#print axioms M3.xy_10_322
#print axioms M3.analogues21_pure
