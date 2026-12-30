import Research.M3.Minimal
import Research.M3.FirstOrderM2
/-
CC-055 · Audit of the countermodels.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.
This is a second derivation by the same author, not independent verification.

The separations carry hypotheses on the context (`WFC`, `Rich`, names at given
types, distinct names). Here each is stated for the one context `GR`, with no
hypothesis left, and proved by a route other than the first where there is one:

  statement                     first route (CC-023 to 040)      second route
  A does not give ∗12·1         two indiscernible individuals    finite supports, infinite domain (`Symmetry`)
  B does not give ∗12·11        rectangles over Nat              generic relation (`HigherArity`)
  C = D                         diagonal of a binary function    idle argument (`Lowering`)

`models_inhabited`: each domain system gives every name a value, so no theorem of
soundness used here is vacuous.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

theorem gr_name {a : RTy} (w : WF a) (N : Nat) : ∃ y, N ≤ y ∧ GR y = some a := GR_ok.2 a w N
theorem wf_one : WF (one .ind 2) := ⟨⟨trivial, trivial⟩, by decide⟩
theorem wf_two : WF (two .ind .ind 2) := ⟨⟨trivial, trivial, trivial⟩, by decide⟩
theorem wf_three : WF (.pred (inds 3) 2) := ⟨⟨trivial, trivial, trivial, trivial⟩, by decide⟩

theorem oneConst_default (a : RTy) : OneConst a (dom_default true (erase a)) := by
  match a with
  | .ind => trivial
  | .pred .nil _ => trivial
  | .pred (.cons .ind .nil) 0 => trivial
  | .pred (.cons .ind .nil) 1 => exact Iff.rfl
  | .pred (.cons .ind .nil) (_+2) => trivial
  | .pred (.cons .ind (.cons _ _)) _ => trivial
  | .pred (.cons (.pred _ _) _) _ => trivial

/-- Any system of domains containing the default functions has a model over any
    context. -/
theorem inhabited {α : Type} {S : RPart α} (x : α) (G : RCtx) (h : ∀ a, S a (dom_default x (erase a))) : ∃ σ, RMod S G σ :=
  ⟨fun i => match G i with | some a => some ⟨erase a, dom_default x _⟩ | none => none, fun i a e => ⟨_, h a, by simp [e]⟩⟩
theorem models_inhabited (G : RCtx) (k : Nat) :
    (∃ σ, RMod (SymK k) G σ) ∧ (∃ σ, RMod (HypK k) G σ) ∧ (∃ σ, RMod (Lone k) G σ) ∧ (∃ σ, RMod OneConst G σ) ∧ ∃ σ, RMod UpAll G σ :=
  ⟨inhabited _ G (symK_default k), inhabited _ G (hyp_default k), inhabited _ G (lone_default k), inhabited _ G oneConst_default, inhabited _ G upAll_default⟩

theorem finite_supp (L : List Nat) (P : Prop → Prop) : Supp Pm.Ok (.arr .ind .prop) (fun x : Nat => P (x ∈ L)) := by
  refine ⟨L, fun i hi fx => funext fun x => ?_⟩
  show P (i.b x ∈ L) = P (x ∈ L)
  refine congrArg P (propext ⟨fun h => ?_, fun h => ?_⟩)
  · have e : x = i.b x := (hi.fb x).symm.trans (fx _ h)
    exact e ▸ h
  · have e : x = i.b x := (hi.bf x).symm.trans (congrArg i.b (fx _ h))
    exact e ▸ h

/-- The order-1 functions of the finite-support model include every finite set
    and every cofinite set, and exclude the even numbers: the restriction is
    neither empty nor idle. -/
theorem symK_domain : (∀ L : List Nat, SymK 1 (one .ind 1) (fun x : Nat => x ∈ L)) ∧ (∀ L : List Nat, SymK 1 (one .ind 1) (fun x : Nat => ¬ x ∈ L)) ∧
    ¬ SymK 1 (one .ind 1) (fun x : Nat => x % 2 = 0) := by
  refine ⟨fun L _ => finite_supp L id, fun L _ => finite_supp L Not, fun h => ?_⟩
  obtain ⟨A, s⟩ := h (Nat.le_refl 1)
  have big : ∀ A : List Nat, ∃ N, ∀ x ∈ A, x < N := fun A => by
    induction A with
    | nil => exact ⟨0, fun _ h => by cases h⟩
    | cons a A ih =>
      obtain ⟨N, h⟩ := ih
      refine ⟨N + a + 1, fun x m => ?_⟩
      cases m with
      | head => omega
      | tail _ m => have := h x m; omega
  obtain ⟨N, hN⟩ := big A
  have := congrFun (s (swap (2*N) (2*N+1)) (swap_ok _ _) fun x m => by
    have := hN x m
    show swapF _ _ x = x
    unfold swapF; split <;> (try split) <;> omega) (2*N)
  replace this : (swapF (2*N) (2*N+1) (2*N) % 2 = 0) = (2*N % 2 = 0) := this
  have e : swapF (2*N) (2*N+1) (2*N) = 2*N+1 := by simp [swapF]
  rw [e] at this
  have := this.symm.mp (by omega)
  omega

/-- **The separations, with nothing assumed.** -/
theorem closed_separations :
    (∃ y, ¬ RTrace GR (ThA GR) (pm121 .ind y) ∧ RTrace GR (ThB GR) (pm121 .ind y)) ∧
    (∃ y, ¬ RTrace GR (ThA GR) (pm121 (one .ind 1) y) ∧ RTrace GR (ThB GR) (pm121 (one .ind 1) y)) ∧
    (∃ y, ¬ RTrace GR (ThB GR) (pm1211 .ind .ind y) ∧ RTrace GR (ThC GR) (pm1211 .ind .ind y)) ∧
    (∃ y, ¬ RTrace GR (ThD GR) (redN (inds 3) y) ∧ Ok GR (redN (inds 3) y)) ∧
    (∃ y, ¬ RTrace GR (Or' (Comp2 GR) (Red2 GR)) (pm121 .ind y) ∧ RTrace GR (ThC GR) (pm121 .ind y)) ∧
    (∃ y, ¬ HTrace GR (Or' (HComp GR) (HRed GR 2)) (redN (inds 1) y) ∧ RTrace GR (Or' (CompN GR) (RedK GR 2)) (redN (inds 1) y)) ∧
    (∃ x y, ¬ RTrace GR None' (.imp (ident' .ind x y) (ident' .ind y x)) ∧ RTrace GR (ThA GR) (.imp (ident' .ind x y) (ident' .ind y x))) ∧
    ∃ x y z, ¬ RTrace GR (ThA GR) (sub101 .ind (.atom (app (free z) (bound 0))) x y) ∧ ¬ RTrace GR (Or' (ThA GR) (Subst13 GR)) (pm121 .ind z) := by
  obtain ⟨f, _, hf⟩ := gr_name wf_one 0
  obtain ⟨r, _, hr⟩ := gr_name wf_two 0
  obtain ⟨t, _, ht⟩ := gr_name wf_three 0
  obtain ⟨x, _, hx⟩ := gr_name (a := .ind) trivial 0
  obtain ⟨y, ly, hy⟩ := gr_name (a := .ind) trivial (x+1)
  have wh : WF (one (one .ind 1) 3) := ⟨⟨⟨⟨trivial, trivial⟩, by decide⟩, trivial⟩, by decide⟩
  obtain ⟨h, _, hh⟩ := gr_name wh 0
  have ne : x ≠ y := by omega
  have ok := GR_ok
  refine ⟨⟨f, fun d => A_not_unary_high hf trivial (by decide) d, .ax (.inr (.inl ⟨rfl, .mk hf⟩))⟩,
    ⟨h, fun d => A_not_unary_high hh (.inl trivial) (by decide) d, .ax (.inr (.inl ⟨rfl, .mk hh⟩))⟩,
    ⟨r, B_not_binary' ok.1 hr (Nat.le_refl 2), .ax (.inr (.inr ⟨rfl, .mk hr⟩))⟩,
    ⟨t, D_not_ternary ok.1 ht (Nat.le_refl 2), all_typed ok.1 _ (.inr (.mk ht))⟩,
    ⟨f, unary_needs_comp1 hf (Nat.le_refl 2), ?_⟩,
    ⟨f, (unrestricted_proves_more ok.1 ok.2 hf (Nat.le_refl 2)).2.2, (unrestricted_proves_more ok.1 ok.2 hf (Nat.le_refl 2)).2.1⟩,
    ⟨x, y, star13_16_needs_comprehension hx hy ne, star13_16 (show WF .ind from trivial) (ok.2 _ (pred_wf (show WF .ind from trivial))) hx hy⟩,
    x, y, f, star13_101_needs_reducibility hx hy hf (Nat.le_refl 2) ne, star13_101_not_reducibility hf (Nat.le_refl 2)⟩
  exact D_to_C ok.1 ok.2 (.ax (.inr (.inl ⟨rfl, .mk hf⟩)))
end M3

#print axioms M3.gr_name
#print axioms M3.wf_one
#print axioms M3.wf_two
#print axioms M3.wf_three
#print axioms M3.oneConst_default
#print axioms M3.inhabited
#print axioms M3.models_inhabited
#print axioms M3.finite_supp
#print axioms M3.symK_domain
#print axioms M3.closed_separations
