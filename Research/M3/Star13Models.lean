import Research.M3.Star13
/-
CC-039, CC-040 · What ∗13 needs, shown by models.
Experimental, AI-drafted, pending review by Codex.

* `star13_101_needs_reducibility` : ∗13·101 for ψ of order 2 or more is not a
  theorem of theory A.
* `star13_101_not_reducibility`   : theory A with all of ∗13·101 added does not
  give ∗12·1. So ∗12·1 is sufficient for ∗13·101, and stronger than it.
* `star13_16_needs_comprehension` : without any comprehension ∗13·16 fails.
* `indiscernible_not_equal`       : x = y in the sense of ∗13·01 can hold of two
  different members of a model.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {α : Type} {G : RCtx} {S : RPart α}

theorem not_or_imp_iff {A B A' B' : Prop} (h : A ↔ A') (k : B ↔ B') : (¬ A ∨ B) ↔ (A' → B') := by
  rw [h, k]; exact ⟨fun o a => o.elim (absurd a) id, fun f => (Classical.em A').symm.imp_right f⟩

theorem name_sat {a : RTy} {n z x : Nat} {σ : Nat → TV α} {f : Dom α (erase a) → Prop} {u : Dom α (erase a)}
    (hf : σ z = some ⟨erase (one a n), f⟩) (hu : σ x = some ⟨erase a, u⟩) (ρ : Nat → TV α) :
    sat S σ (.atom (app (free z) (free x))) ρ ↔ f u := by
  show taccepts (tapp (σ z) (σ x)) ↔ _
  rw [hf, hu]; exact val_app f u

theorem ident_sat {a : RTy} {x y : Nat} {σ : Nat → TV α} {u v : Dom α (erase a)} (hu : σ x = some ⟨erase a, u⟩)
    (hv : σ y = some ⟨erase a, v⟩) (ρ : Nat → TV α) :
    sat S σ (ident' a x y) ρ ↔ ∀ f : Dom α (erase a) → Prop, S (one a (order a + 1)) f → f u → f v := by
  refine forall_congr' fun f => imp_congr .rfl ?_
  have e : ∀ {w : Nat} {t : Dom α (erase a)}, σ w = some ⟨erase a, t⟩ →
      (taccepts (tapp (some ⟨erase (one a (order a + 1)), f⟩) (σ w)) ↔ f t) := fun h => by rw [h]; exact val_app f _
  exact not_or_imp_iff (e hu) (e hv)

/-- Three distinct names can be given any allowed values. -/
theorem assign3 {𝒜 : (α → Prop) → Prop} {g : Args → Nat → Prop} (d : α) {x y z : Nat} {a b c : RTy} (hx : G x = some a) (hy : G y = some b)
    (hz : G z = some c) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) {u : Dom α (erase a)} {v : Dom α (erase b)} {w : Dom α (erase c)}
    (mu : Mon 𝒜 g a u) (mv : Mon 𝒜 g b v) (mw : Mon 𝒜 g c w) :
    ∃ σ : Nat → TV α, RMod (Mon 𝒜 g) G σ ∧ σ x = some ⟨erase a, u⟩ ∧ σ y = some ⟨erase b, v⟩ ∧ σ z = some ⟨erase c, w⟩ := by
  obtain ⟨σ, m, e⟩ := mon_assign (𝒜 := 𝒜) (g := g) d hx mu
  refine ⟨_, rmod_update mw (rmod_update mv m hy) hz, ?_, ?_, ?_⟩
  · simp [tupdate, xy, xz, e]
  · simp [tupdate, yz]
  · simp [tupdate]

/-! ## 1. ∗13·101 needs more than comprehension -/

/-- In the two-individual model `true` and `false` agree in all predicative functions. -/
theorem indiscernible_not_equal : (∀ f : Bool → Prop, K' (one .ind 1) f → f true → f false) ∧ true ≠ false :=
  ⟨fun _ hf h => k_const hf (Nat.le_refl 1) ▸ h, by decide⟩

theorem star13_101_needs_reducibility {x y z n : Nat} (hx : G x = some .ind) (hy : G y = some .ind)
    (hz : G z = some (one .ind n)) (hn : 2 ≤ n) (ne : x ≠ y) :
    ¬ RTrace G (ThA G) (.imp (ident' .ind x y) (.imp (.atom (app (free z) (free x))) (.atom (app (free z) (free y))))) := fun d => by
  have xz : x ≠ z := fun e => by subst e; rw [hx] at hz; cases hz
  have yz : y ≠ z := fun e => by subst e; rw [hy] at hz; cases hz
  obtain ⟨σ, m, e1, e2, e3⟩ := assign3 (𝒜 := noSets) (g := low) true hx hy hz ne xz yz (u := true) (v := false)
    (w := fun b : Bool => b = true) trivial trivial (fun k => absurd k (by show ¬ n ≤ 1; omega))
  have h := r_sound (S := K') (fun u h => mon_base u (thA_iff.mp h)) d σ m (fun _ => none)
  rcases h with h | h | h
  · exact h ((ident_sat (a := .ind) e1 e2 _).mpr fun f hf => indiscernible_not_equal.1 f hf)
  · exact h ((name_sat (a := .ind) (n := n) e3 e1 _).mpr rfl)
  · cases (name_sat (a := .ind) (n := n) e3 e2 _).mp h

/-! ### The other entries that cite ∗13·101 -/

section Needs
variable {x y z n : Nat} (hx : G x = some .ind) (hy : G y = some .ind) (hz : G z = some (one .ind n)) (hn : 2 ≤ n) (ne : x ≠ y)
include hx hy hz hn ne

/-- Whatever gives ∗13·101 by the propositional calculus is not a theorem of A. -/
theorem gives_101 {w : RF} (h : RTrace G (ThA G) (.imp w (.imp (ident' .ind x y) (.imp (.atom (app (free z) (free x))) (.atom (app (free z) (free y))))))) :
    ¬ RTrace G (ThA G) w := fun d => star13_101_needs_reducibility hx hy hz hn ne (.mp d h)

theorem star13_12_needs : ¬ RTrace G (ThA G) (.imp (ident' .ind x y) (.iff (.atom (app (free z) (free x))) (.atom (app (free z) (free y))))) := by
  have oI : Ok G (ident' .ind x y) := identT_ok (a := .ind) trivial (.var hx) (.var hy)
  have px : Ok G (.atom (app (free z) (free x))) := ⟨n, .ap (.var hz) (.var hx)⟩
  have py : Ok G (.atom (app (free z) (free y))) := ⟨n, .ap (.var hz) (.var hy)⟩
  exact gives_101 hx hy hz hn ne (tautL [ident' .ind x y, .atom (app (free z) (free x)), .atom (app (free z) (free y))]
    (.i (.i (.v 0) (.e (.v 1) (.v 2))) (.i (.v 0) (.i (.v 1) (.v 2)))) (by oks) px (by table))
theorem star13_13_needs : ¬ RTrace G (ThA G) (.imp (.conj (.atom (app (free z) (free x))) (ident' .ind x y)) (.atom (app (free z) (free y)))) := by
  have oI : Ok G (ident' .ind x y) := identT_ok (a := .ind) trivial (.var hx) (.var hy)
  have px : Ok G (.atom (app (free z) (free x))) := ⟨n, .ap (.var hz) (.var hx)⟩
  have py : Ok G (.atom (app (free z) (free y))) := ⟨n, .ap (.var hz) (.var hy)⟩
  exact gives_101 hx hy hz hn ne (tautL [ident' .ind x y, .atom (app (free z) (free x)), .atom (app (free z) (free y))]
    (.i (.i (.c (.v 1) (.v 0)) (.v 2)) (.i (.v 0) (.i (.v 1) (.v 2)))) (by oks) px (by table))
theorem star13_14_needs : ¬ RTrace G (ThA G)
    (.imp (.conj (.atom (app (free z) (free x))) (.neg (.atom (app (free z) (free y))))) (.neg (ident' .ind x y))) := by
  have oI : Ok G (ident' .ind x y) := identT_ok (a := .ind) trivial (.var hx) (.var hy)
  have px : Ok G (.atom (app (free z) (free x))) := ⟨n, .ap (.var hz) (.var hx)⟩
  have py : Ok G (.atom (app (free z) (free y))) := ⟨n, .ap (.var hz) (.var hy)⟩
  exact gives_101 hx hy hz hn ne (tautL [ident' .ind x y, .atom (app (free z) (free x)), .atom (app (free z) (free y))]
    (.i (.i (.c (.v 1) (.n (.v 2))) (.n (.v 0))) (.i (.v 0) (.i (.v 1) (.v 2)))) (by oks) px (by table))
theorem star13_193_needs : ¬ RTrace G (ThA G)
    (.iff (.conj (.atom (app (free z) (free x))) (ident' .ind x y)) (.conj (.atom (app (free z) (free y))) (ident' .ind x y))) := by
  have oI : Ok G (ident' .ind x y) := identT_ok (a := .ind) trivial (.var hx) (.var hy)
  have px : Ok G (.atom (app (free z) (free x))) := ⟨n, .ap (.var hz) (.var hx)⟩
  have py : Ok G (.atom (app (free z) (free y))) := ⟨n, .ap (.var hz) (.var hy)⟩
  exact gives_101 hx hy hz hn ne (tautL [ident' .ind x y, .atom (app (free z) (free x)), .atom (app (free z) (free y))]
    (.i (.e (.c (.v 1) (.v 0)) (.c (.v 2) (.v 0))) (.i (.v 0) (.i (.v 1) (.v 2)))) (by oks) px (by table))
theorem star13_194_needs : ¬ RTrace G (ThA G) (.iff (.conj (.atom (app (free z) (free x))) (ident' .ind x y))
    (.conj (.conj (.atom (app (free z) (free x))) (.atom (app (free z) (free y)))) (ident' .ind x y))) := by
  have oI : Ok G (ident' .ind x y) := identT_ok (a := .ind) trivial (.var hx) (.var hy)
  have px : Ok G (.atom (app (free z) (free x))) := ⟨n, .ap (.var hz) (.var hx)⟩
  have py : Ok G (.atom (app (free z) (free y))) := ⟨n, .ap (.var hz) (.var hy)⟩
  exact gives_101 hx hy hz hn ne (tautL [ident' .ind x y, .atom (app (free z) (free x)), .atom (app (free z) (free y))]
    (.i (.e (.c (.v 1) (.v 0)) (.c (.c (.v 1) (.v 2)) (.v 0))) (.i (.v 0) (.i (.v 1) (.v 2)))) (by oks) px (by table))
omit ne in
/-- ∗13·195 at y, read from left to right at the instance x. -/
theorem star13_195_needs (ne : x ≠ y) : ¬ RTrace G (ThA G)
    (.iff (.ex .ind (.conj (identT .ind (bound 0) (free y)) (.atom (app (free z) (bound 0))))) (.atom (app (free z) (free y)))) := by
  have oI : Ok G (ident' .ind x y) := identT_ok (a := .ind) trivial (.var hx) (.var hy)
  have px : Ok G (.atom (app (free z) (free x))) := ⟨n, .ap (.var hz) (.var hx)⟩
  have py : Ok G (.atom (app (free z) (free y))) := ⟨n, .ap (.var hz) (.var hy)⟩
  have tb : RTyped G (rpush .ind rnil) (.conj (identT .ind (bound 0) (free y)) (.atom (app (free z) (bound 0)))) :=
    ⟨identT_ok (a := .ind) trivial (.idx rfl) (.var hy), n, .ap (.var hz) (.idx rfl)⟩
  have oE : Ok G (.ex .ind (.conj (identT .ind (bound 0) (free y)) (.atom (app (free z) (bound 0))))) := ⟨trivial, tb⟩
  have i : RTrace G (ThA G) (.imp (.conj (ident' .ind x y) (.atom (app (free z) (free x))))
    (.ex .ind (.conj (identT .ind (bound 0) (free y)) (.atom (app (free z) (bound 0)))))) := .exI hx tb
  exact gives_101 hx hy hz hn ne (.mp i (tautL [ident' .ind x y, .atom (app (free z) (free x)), .atom (app (free z) (free y)),
    .ex .ind (.conj (identT .ind (bound 0) (free y)) (.atom (app (free z) (bound 0))))]
    (.i (.i (.c (.v 0) (.v 1)) (.v 3)) (.i (.e (.v 3) (.v 2)) (.i (.v 0) (.i (.v 1) (.v 2))))) (by oks) px (by table)))
/-- ∗13·191 at y needs it as well, given symmetry (∗13·16, which does not). -/
theorem star13_191_needs (sp : Sup G (one .ind 1)) : ¬ RTrace G (ThA G)
    (.iff (.all .ind (.imp (identT .ind (bound 0) (free x)) (.atom (app (free z) (bound 0))))) (.atom (app (free z) (free x)))) := by
  have oI : Ok G (ident' .ind x y) := identT_ok (a := .ind) trivial (.var hx) (.var hy)
  have oJ : Ok G (ident' .ind y x) := identT_ok (a := .ind) trivial (.var hy) (.var hx)
  have px : Ok G (.atom (app (free z) (free x))) := ⟨n, .ap (.var hz) (.var hx)⟩
  have py : Ok G (.atom (app (free z) (free y))) := ⟨n, .ap (.var hz) (.var hy)⟩
  have tb : RTyped G (rpush .ind rnil) (.imp (identT .ind (bound 0) (free x)) (.atom (app (free z) (bound 0)))) :=
    ⟨identT_ok (a := .ind) trivial (.idx rfl) (.var hx), n, .ap (.var hz) (.idx rfl)⟩
  have oL : Ok G (.all .ind (.imp (identT .ind (bound 0) (free x)) (.atom (app (free z) (bound 0))))) := ⟨trivial, tb⟩
  have i : RTrace G (ThA G) (.imp (.all .ind (.imp (identT .ind (bound 0) (free x)) (.atom (app (free z) (bound 0)))))
    (.imp (ident' .ind y x) (.atom (app (free z) (free y))))) := .inst hy tb
  exact gives_101 hx hy hz hn ne (.mp (star13_16 (a := .ind) trivial sp hx hy) (.mp i (tautL [ident' .ind x y, ident' .ind y x, .atom (app (free z) (free x)),
    .atom (app (free z) (free y)), .all .ind (.imp (identT .ind (bound 0) (free x)) (.atom (app (free z) (bound 0))))]
    (.i (.i (.v 4) (.i (.v 1) (.v 3))) (.i (.i (.v 0) (.v 1)) (.i (.e (.v 4) (.v 2)) (.i (.v 0) (.i (.v 2) (.v 3)))))) (by oks) px (by table))))
theorem star13_196_needs : ¬ RTrace G (ThA G) (.iff (.neg (.atom (app (free z) (free y))))
    (.all .ind (.imp (.atom (app (free z) (bound 0))) (.neg (identT .ind (bound 0) (free y)))))) := by
  have oI : Ok G (ident' .ind x y) := identT_ok (a := .ind) trivial (.var hx) (.var hy)
  have px : Ok G (.atom (app (free z) (free x))) := ⟨n, .ap (.var hz) (.var hx)⟩
  have py : Ok G (.atom (app (free z) (free y))) := ⟨n, .ap (.var hz) (.var hy)⟩
  have tb : RTyped G (rpush .ind rnil) (.imp (.atom (app (free z) (bound 0))) (.neg (identT .ind (bound 0) (free y)))) :=
    ⟨⟨n, .ap (.var hz) (.idx rfl)⟩, identT_ok (a := .ind) trivial (.idx rfl) (.var hy)⟩
  have oL : Ok G (.all .ind (.imp (.atom (app (free z) (bound 0))) (.neg (identT .ind (bound 0) (free y))))) := ⟨trivial, tb⟩
  have i : RTrace G (ThA G) (.imp (.all .ind (.imp (.atom (app (free z) (bound 0))) (.neg (identT .ind (bound 0) (free y)))))
    (.imp (.atom (app (free z) (free x))) (.neg (ident' .ind x y)))) := .inst hx tb
  exact gives_101 hx hy hz hn ne (.mp i (tautL [ident' .ind x y, .atom (app (free z) (free x)), .atom (app (free z) (free y)),
    .all .ind (.imp (.atom (app (free z) (bound 0))) (.neg (identT .ind (bound 0) (free y))))]
    (.i (.i (.v 3) (.i (.v 1) (.n (.v 0)))) (.i (.e (.n (.v 2)) (.v 3)) (.i (.v 0) (.i (.v 1) (.v 2))))) (by oks) px (by table)))
end Needs

/-- Yet every instance with ψ of order 1 is a theorem, for any two individuals. -/
theorem star13_101_order_one {x y z : Nat} (hx : G x = some .ind) (hy : G y = some .ind) (hz : G z = some (one .ind 1)) :
    RTrace G None' (.imp (ident' .ind x y) (.imp (.atom (app (free z) (free x))) (.atom (app (free z) (free y))))) :=
  star13_101_predicative (a := .ind) trivial hx hy hz

/-! ## 2. ∗13·101 does not give ∗12·1 -/

/-- All instances of ∗13·101 at function variables, every type and order. -/
inductive Subst13 (G : RCtx) : RF → Prop
  | mk {a n x y z} : WF a → G x = some a → G y = some a → G z = some (one a n) →
      Subst13 G (.imp (ident' a x y) (.imp (.atom (app (free z) (free x))) (.atom (app (free z) (free y)))))

theorem ram_subst : ∀ u, Subst13 G u → Holds Ram G u := by
  rintro _ ⟨wa, hx, hy, hz⟩ σ m ρ
  rename_i a n x y z
  obtain ⟨u, _, e1⟩ := m _ _ hx
  obtain ⟨v, _, e2⟩ := m _ _ hy
  obtain ⟨f, _, e3⟩ := m _ _ hz
  refine (not_or_imp_iff .rfl (not_or_imp_iff (name_sat (a := a) (n := n) e3 e1 ρ) (name_sat (a := a) (n := n) e3 e2 ρ))).mpr ?_
  intro h hu
  have h := (ident_sat e1 e2 ρ).mp h
  have e : u = v := by
    by_cases o : order a = 0
    · have i := order_zero wa o
      subst i
      exact ram_separates h
    · exact (h (fun w => w = u) (fun k => absurd k (by show ¬ order a + 1 ≤ 1; omega)) rfl).symm
  exact (congrArg f e).mp hu

/-- **∗13·101 does not give ∗12·1.** -/
theorem star13_101_not_reducibility {y n : Nat} (hy : G y = some (one .ind n)) (hn : 2 ≤ n) :
    ¬ RTrace G (Or' (ThA G) (Subst13 G)) (pm121 .ind y) := fun d => by
  obtain ⟨σ, m, e⟩ := mon_assign (𝒜 := points) (g := low) (0 : Nat) hy (v := fun x : Nat => x = 0) fun k => absurd k (by show ¬ n ≤ 1; omega)
  have h := r_sound (S := Ram) (fun u h => h.elim (fun h => mon_base u (thA_iff.mp h)) (ram_subst u)) d σ m (fun _ => none)
  obtain ⟨φ, _, e', f, hf, k⟩ := (red_sat m hy _).mp h
  rw [e] at e'
  have eφ := eq_of_heq (Sigma.mk.inj (Option.some.inj e')).2
  subst eφ
  obtain ⟨L, hL, i⟩ := hf (Nat.le_refl 1)
  obtain ⟨N, c⟩ := points_miss L hL
  let f' : Nat → Prop := f
  have at0 : f' 0 := (k (0 : Nat) trivial).mp rfl
  have s : f' 0 = f' (N+1) := i.1 (0 : Nat) (N+1 : Nat) (c N (Nat.le_refl N))
  rw [s] at at0
  exact absurd ((k (N+1 : Nat) trivial).mpr at0 : N + 1 = 0) (by omega)

/-! ## 3. ∗13·16 needs some comprehension -/

/-- Level-1 functions of individuals are those that hold of `true` if of `false`. -/
def Up : RPart Bool
  | .pred (.cons .ind .nil) n, f => n = 1 → (f : Bool → Prop) false → (f : Bool → Prop) true
  | _, _ => True

theorem up_default (a : RTy) : Up a (dom_default true (erase a)) := by
  unfold Up; split
  · exact fun _ h => h
  · trivial

theorem star13_16_needs_comprehension {x y : Nat} (hx : G x = some .ind) (hy : G y = some .ind) (ne : x ≠ y) :
    ¬ RTrace G None' (.imp (ident' .ind x y) (ident' .ind y x)) := fun d => by
  have base : RMod Up G fun i => match G i with | some a => some ⟨erase a, dom_default true _⟩ | none => none :=
    fun i b e => ⟨dom_default true _, up_default b, by simp [e]⟩
  have m := rmod_update (S := Up) (y := y) (a := .ind) (v := true) trivial (rmod_update (S := Up) (y := x) (a := .ind) (v := false) trivial base hx) hy
  have h := r_sound (S := Up) (fun u h => (h : False).elim) d _ m (fun _ => none)
  have e1 : tupdate (tupdate (fun i => match G i with | some a => some ⟨erase a, dom_default true _⟩ | none => none) x (some ⟨.ind, false⟩)) y
      (some ⟨.ind, true⟩) x = some ⟨erase .ind, false⟩ := by simp [tupdate, ne, erase]
  have e2 : tupdate (tupdate (fun i => match G i with | some a => some ⟨erase a, dom_default true _⟩ | none => none) x (some ⟨.ind, false⟩)) y
      (some ⟨.ind, true⟩) y = some ⟨erase .ind, true⟩ := by simp [tupdate, erase]
  rcases h with h | h
  · exact h ((ident_sat (S := Up) (a := .ind) e1 e2 _).mpr fun f hf => hf rfl)
  · have := (ident_sat (S := Up) (a := .ind) e2 e1 _).mp h (fun b => b = true) (fun _ _ => rfl) rfl
    cases this

end M3

#print axioms M3.not_or_imp_iff
#print axioms M3.name_sat
#print axioms M3.ident_sat
#print axioms M3.assign3
#print axioms M3.indiscernible_not_equal
#print axioms M3.star13_101_needs_reducibility
#print axioms M3.gives_101
#print axioms M3.star13_12_needs
#print axioms M3.star13_13_needs
#print axioms M3.star13_14_needs
#print axioms M3.star13_193_needs
#print axioms M3.star13_194_needs
#print axioms M3.star13_195_needs
#print axioms M3.star13_191_needs
#print axioms M3.star13_196_needs
#print axioms M3.star13_101_order_one
#print axioms M3.ram_subst
#print axioms M3.star13_101_not_reducibility
#print axioms M3.up_default
#print axioms M3.star13_16_needs_comprehension
