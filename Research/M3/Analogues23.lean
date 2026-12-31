import Research.M3.Star23
/-
CC-179 · The propositions of ∗10 that the routes of ∗23·351 ·45 ·551 ·59 ·73 use for two variables, and that ∗11 does not state.
Experimental, AI-drafted, provisional. Codex's reviews of December 2026 read part of this round's records and Lean text, without running Lean; nothing here is independently verified.

"All the propositions of ∗10 have analogues which hold for two or more variables. The more important of these are proved in what
follows" (p. 161). Those of ∗10·251, ∗10·411 and ∗10·413 are not among them. PM print neither them nor a number for them, and
the names here are ours: `xy_10_251` is not a number of ∗11.

The quantifiers are written out, x first and y within it, as ∗11·01 has them; "x" is bound 1, of type a, and "y" is bound 0, of type b.
No proof uses comprehension, reducibility or ∗13·101: `analogues_pure` has the three in the calculus without any further axiom.
`Rich` supplies unused variables, as wherever ∗10·11 is used.

∗10·413 as printed ends in "φx ⊃ ψx .≡ₓ. χx ⊃ θx". `n10_413`, which the routes of ∗22·45 ·59 and ∗23·45 ·59 use, goes one step further,
to "φx ⊃ₓ ψx .≡. χx ⊃ₓ θx". That step is ∗10·271, and for two variables ∗11·33. `xy_10_413` is the proposition as printed, and
`use_10_413` makes the further step by itself.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}
local notation "Pr" => QTrace Predicative
local notation "TY" => QTyped Predicative

section One
variable (rich : Rich G) (cc : Closed Predicative G Ax) {a : RTy} (pa : Predicative a) {φ ψ χ θ : RF}
  (hφ : TY G (rpush a rnil) φ) (hψ : TY G (rpush a rnil) ψ) (hχ : TY G (rpush a rnil) χ) (hθ : TY G (rpush a rnil) θ)
include rich cc pa hφ
/-- ∗10·251 as printed: (x) . ∼φx .⊃. ∼{(x) . φx}. -/
theorem x_10_251 : Pr G Ax (.imp (.all a (.neg φ)) (.neg (.all a φ))) := n10_251 (as := A1 a) rich cc ⟨pa, trivial⟩ hφ
include hψ hχ hθ
/-- ∗10·411 as printed: φx ≡ₓ χx . ψx ≡ₓ θx .⊃: φx ∨ ψx .≡ₓ. χx ∨ θx. -/
theorem x_10_411 : Pr G Ax (.imp (.conj (.all a (.iff φ χ)) (.all a (.iff ψ θ))) (.all a (.iff (.disj φ ψ) (.disj χ θ)))) :=
  n10_411 (as := A1 a) rich cc ⟨pa, trivial⟩ hφ hχ hψ hθ
end One

/-- ∗10·413 as printed, for any list of arguments. -/
theorem n10_413_printed (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {φ ψ χ θ : RF}
    (hφ : TY G (pushN as rnil) φ) (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (pushN as rnil) χ) (hθ : TY G (pushN as rnil) θ) :
    Pr G Ax (.imp (.conj (Coex as φ χ) (Coex as ψ θ)) (Coex as (.imp φ ψ) (.imp χ θ))) :=
  under2 rich cc pa (p := .iff φ χ) (q := .iff ψ θ) (r := .iff (.imp φ ψ) (.imp χ θ)) ⟨⟨hφ, hχ⟩, hχ, hφ⟩ ⟨⟨hψ, hθ⟩, hθ, hψ⟩
    ⟨⟨⟨hφ, hψ⟩, hχ, hθ⟩, ⟨hχ, hθ⟩, hφ, hψ⟩ fun v => by
    rw [pv_iff, pv_iff, pv_iff, pv_imp, pv_imp]; exact fun h k => imp_congr h k
theorem x_10_413 (rich : Rich G) (cc : Closed Predicative G Ax) {a : RTy} (pa : Predicative a) {φ ψ χ θ : RF}
    (hφ : TY G (rpush a rnil) φ) (hψ : TY G (rpush a rnil) ψ) (hχ : TY G (rpush a rnil) χ) (hθ : TY G (rpush a rnil) θ) :
    Pr G Ax (.imp (.conj (.all a (.iff φ χ)) (.all a (.iff ψ θ))) (.all a (.iff (.imp φ ψ) (.imp χ θ)))) :=
  n10_413_printed (as := A1 a) rich cc ⟨pa, trivial⟩ hφ hψ hχ hθ

section Two
variable (rich : Rich G) (cc : Closed Predicative G Ax) {a b : RTy} (pa : Predicative a) (pb : Predicative b) {φ ψ χ θ : RF}
  (hφ : TY G (rpush b (rpush a rnil)) φ) (hψ : TY G (rpush b (rpush a rnil)) ψ)
  (hχ : TY G (rpush b (rpush a rnil)) χ) (hθ : TY G (rpush b (rpush a rnil)) θ)
include rich cc pa pb hφ
/-- ∗10·251 for (x, y): (x, y) . ∼φ(x, y) .⊃. ∼{(x, y) . φ(x, y)}. -/
theorem xy_10_251 : Pr G Ax (.imp (.all a (.all b (.neg φ))) (.neg (.all a (.all b φ)))) := n10_251 (as := A2 a b) rich cc (pa2 pa pb) hφ
include hψ hχ hθ
/-- ∗10·411 for (x, y): φ(x, y) ≡ₓ,ᵧ χ(x, y) . ψ(x, y) ≡ₓ,ᵧ θ(x, y) .⊃: φ(x, y) ∨ ψ(x, y) .≡ₓ,ᵧ. χ(x, y) ∨ θ(x, y). -/
theorem xy_10_411 : Pr G Ax (.imp (.conj (.all a (.all b (.iff φ χ))) (.all a (.all b (.iff ψ θ)))) (.all a (.all b (.iff (.disj φ ψ) (.disj χ θ))))) :=
  n10_411 (as := A2 a b) rich cc (pa2 pa pb) hφ hχ hψ hθ
/-- ∗10·413 for (x, y): the same with ⊃ for ∨. -/
theorem xy_10_413 : Pr G Ax (.imp (.conj (.all a (.all b (.iff φ χ))) (.all a (.all b (.iff ψ θ)))) (.all a (.all b (.iff (.imp φ ψ) (.imp χ θ))))) :=
  n10_413_printed (as := A2 a b) rich cc (pa2 pa pb) hφ hψ hχ hθ
/-- What the routes of ∗23·45 and ∗23·59 draw from it: ∗11·33 after `xy_10_413`, on asserted hypotheses. -/
theorem use_10_413 (d : Pr G Ax (.all a (.all b (.iff φ χ)))) (e : Pr G Ax (.all a (.all b (.iff ψ θ)))) :
    Pr G Ax (.iff (.all a (.all b (.imp φ ψ))) (.all a (.all b (.imp χ θ)))) := by
  have k := xy_10_413 (Ax := Ax) rich cc pa pb hφ hψ hχ hθ
  have o1 := pr_ok cc d; have o2 := pr_ok cc e; have o3 := (pr_ok cc k).2
  have m : Pr G Ax (.all a (.all b (.iff (.imp φ ψ) (.imp χ θ)))) := line [d, e, k]
  exact n10_271 (as := A2 a b) rich cc (pa2 pa pb) (p := .imp φ ψ) (q := .imp χ θ) ⟨hφ, hψ⟩ ⟨hχ, hθ⟩ m
end Two

/-- The calculus with no axiom beyond its own rules. -/
theorem closed_none : Closed Predicative G (fun _ => False) := ⟨fun _ h => h.elim, fun _ h => h.elim⟩
/-- The three analogues without any further axiom. -/
theorem analogues_pure (rich : Rich G) {a b : RTy} (pa : Predicative a) (pb : Predicative b) {φ ψ χ θ : RF}
    (hφ : TY G (rpush b (rpush a rnil)) φ) (hψ : TY G (rpush b (rpush a rnil)) ψ)
    (hχ : TY G (rpush b (rpush a rnil)) χ) (hθ : TY G (rpush b (rpush a rnil)) θ) :
    Pr G (fun _ => False) (.imp (.all a (.all b (.neg φ))) (.neg (.all a (.all b φ)))) ∧
    Pr G (fun _ => False) (.imp (.conj (.all a (.all b (.iff φ χ))) (.all a (.all b (.iff ψ θ)))) (.all a (.all b (.iff (.disj φ ψ) (.disj χ θ))))) ∧
    Pr G (fun _ => False) (.imp (.conj (.all a (.all b (.iff φ χ))) (.all a (.all b (.iff ψ θ)))) (.all a (.all b (.iff (.imp φ ψ) (.imp χ θ))))) :=
  ⟨xy_10_251 rich closed_none pa pb hφ, xy_10_411 rich closed_none pa pb hφ hψ hχ hθ, xy_10_413 rich closed_none pa pb hφ hψ hχ hθ⟩
end M3
#print axioms M3.x_10_251
#print axioms M3.x_10_411
#print axioms M3.n10_413_printed
#print axioms M3.x_10_413
#print axioms M3.xy_10_251
#print axioms M3.xy_10_411
#print axioms M3.xy_10_413
#print axioms M3.use_10_413
#print axioms M3.closed_none
#print axioms M3.analogues_pure
