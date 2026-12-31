import Research.M3.Star13Strength
/-
CC-051 · The minimal baseline A0: logic without comprehension or reducibility.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

A0 is `RTrace G None'`. PM has no axiom of comprehension; A assumes one
(restricted, at the order of the matrix). This file separates what each of the
two principles does alone.

* `a0_star13`          what of ∗13 A0 already proves, at every type.
* `reducibility_alone_*`  ∗12·1 *without* comprehension gives ∗13·101 and what
                       follows from it by ∗13·15 alone.
* `reducibility_not_symmetry`, `reducibility_not_comprehension`
                       but at every arity and type it gives neither ∗13·16 nor
                       comprehension. The two principles are independent.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a : RTy}

/-- Theorems of A0: ∗13·1, ·101 for a predicative function, ·15, ·17, ·18, ·19. -/
theorem a0_star13 (wa : WF a) (hp : Sup G (one a (order a + 1))) {x y z f : Nat} (hx : G x = some a) (hy : G y = some a) (hz : G z = some a)
    (hf : G f = some (one a (order a + 1))) :
    RTrace G None' (sub101 a (.atom (app (free f) (bound 0))) x y) ∧ RTrace G None' (ident' a x x) ∧
    RTrace G None' (.imp (.conj (ident' a x y) (ident' a y z)) (ident' a x z)) ∧
    RTrace G None' (.imp (.conj (ident' a x y) (.neg (ident' a x z))) (.neg (ident' a y z))) ∧
    RTrace G None' (.ex a (identT a (bound 0) (free x))) :=
  ⟨star13_101_predicative wa hx hy hf, star13_15 hp hx, star13_17 wa hp hx hy hz, star13_18 wa hp hx hy hz, star13_19 wa hp hx⟩

/-! ## 1. Reducibility without comprehension -/

theorem rep_red {z n : Nat} (hz : G z = some (one a n)) : Rep G (Red G) a (.atom (app (free z) (bound 0))) := .ax (.mk hz)
/-- ∗13·101, ·13, ·14, ·194, ·195 and ·196 from ∗12·1 alone. -/
theorem reducibility_alone (wa : WF a) (hp : Sup G (one a (order a + 1))) (sa : Sup G a) {x y z n : Nat} (hx : G x = some a) (hy : G y = some a) (hz : G z = some (one a n)) :
    RTrace G (Red G) (sub101 a (.atom (app (free z) (bound 0))) x y) ∧
    RTrace G (Red G) (.imp (.conj (.atom (app (free z) (free x))) (ident' a x y)) (.atom (app (free z) (free y)))) ∧
    RTrace G (Red G) (.imp (.conj (.atom (app (free z) (free x))) (.neg (.atom (app (free z) (free y))))) (.neg (ident' a x y))) ∧
    RTrace G (Red G) (.iff (.ex a (.conj (identT a (bound 0) (free x)) (.atom (app (free z) (bound 0))))) (.atom (app (free z) (free x)))) ∧
    RTrace G (Red G) (.iff (.neg (.atom (app (free z) (free x)))) (.all a (.imp (.atom (app (free z) (bound 0))) (.neg (identT a (bound 0) (free x)))))) :=
  ⟨substitution wa hp (tyName hz) (rep_red hz) hx hy, star13_13 wa hp (tyName hz) (rep_red hz) hx hy, star13_14 wa hp (tyName hz) (rep_red hz) hx hy,
    star13_195 wa hp sa (tyName hz) (rep_red hz) hx, star13_196 wa hp sa (tyName hz) (rep_red hz) hx⟩

/-- Domains that do not depend on the order satisfy reducibility at every arity. -/
theorem uniform_red {α : Type} {S : RPart α} (h : ∀ as n m v, S (.pred as n) v → S (.pred as m) v) : ∀ u, RedN G u → Holds S G u := by
  rintro _ ⟨hy⟩ σ m ρ
  obtain ⟨φ, s, e⟩ := m _ _ hy
  exact (redN_sat e ρ).mpr ⟨φ, h _ _ _ _ s, coF_refl _ _⟩

/-- At every order, functions of individuals hold of `true` if of `false`. -/
def UpAll : RPart Bool
  | .pred (.cons .ind .nil) _, f => (f : Bool → Prop) false → (f : Bool → Prop) true
  | _, _ => True
theorem upAll_default (a : RTy) : UpAll a (dom_default true (erase a)) := by
  match a with
  | .ind => trivial
  | .pred .nil _ => trivial
  | .pred (.cons .ind .nil) _ => exact fun h => h
  | .pred (.cons .ind (.cons _ _)) _ => trivial
  | .pred (.cons (.pred _ _) _) _ => trivial
theorem upAll_uniform : ∀ as n m v, UpAll (.pred as n) v → UpAll (.pred as m) v := by
  intro as n m v h
  match as, v, h with
  | .nil, _, _ => trivial
  | .cons .ind .nil, _, h => exact h
  | .cons .ind (.cons _ _), _, _ => trivial
  | .cons (.pred _ _) _, _, _ => trivial

theorem reducibility_not_symmetry {x y : Nat} (hx : G x = some .ind) (hy : G y = some .ind) (ne : x ≠ y) :
    ¬ RTrace G (RedN G) (.imp (ident' .ind x y) (ident' .ind y x)) := fun d => by
  have base : RMod UpAll G fun i => match G i with | some a => some ⟨erase a, dom_default true _⟩ | none => none :=
    fun i b e => ⟨dom_default true _, upAll_default b, by simp [e]⟩
  have m := rmod_update (S := UpAll) (y := y) (a := .ind) (v := true) trivial (rmod_update (S := UpAll) (y := x) (a := .ind) (v := false) trivial base hx) hy
  have h := r_sound (S := UpAll) (uniform_red upAll_uniform) d _ m (fun _ => none)
  have e1 : tupdate (tupdate (fun i => match G i with | some a => some ⟨erase a, dom_default true _⟩ | none => none) x (some ⟨.ind, false⟩)) y
      (some ⟨.ind, true⟩) x = some ⟨erase .ind, false⟩ := by simp [tupdate, ne, erase]
  have e2 : tupdate (tupdate (fun i => match G i with | some a => some ⟨erase a, dom_default true _⟩ | none => none) x (some ⟨.ind, false⟩)) y
      (some ⟨.ind, true⟩) y = some ⟨erase .ind, true⟩ := by simp [tupdate, erase]
  rcases h with h | h
  · exact h ((ident_sat (S := UpAll) (a := .ind) e1 e2 _).mpr fun f hf => hf)
  · have := (ident_sat (S := UpAll) (a := .ind) e2 e1 _).mp h (fun b => b = true) (fun _ => rfl) rfl
    cases this

/-- **Reducibility at every arity does not give comprehension.** -/
theorem reducibility_not_comprehension (hp : Sup G (one .ind 1)) {x y : Nat} (hx : G x = some .ind) (hy : G y = some .ind) (ne : x ≠ y) :
    ¬ ∀ u, ThA G u → RTrace G (RedN G) u := fun h =>
  reducibility_not_symmetry hx hy ne (cut_ax h (star13_16 (show WF .ind from trivial) hp hx hy))
end M3

#print axioms M3.a0_star13
#print axioms M3.rep_red
#print axioms M3.reducibility_alone
#print axioms M3.uniform_red
#print axioms M3.upAll_default
#print axioms M3.upAll_uniform
#print axioms M3.reducibility_not_symmetry
#print axioms M3.reducibility_not_comprehension
