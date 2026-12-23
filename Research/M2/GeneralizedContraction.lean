import Research.M2.GeneralExtraction

/-
CL-073 · Generalized contraction (∗1·2 at quantified formulas) on the
experimental branch. Experimental, AI-drafted, pending review.

Nothing here uses ∗9·21, so there is no circularity with CL-071: the general
∗9·21 uses ∗2·1 (`pm21`), never contraction.
-/
namespace M2.SectionB.GenC
open T F Q Scope921 XScope GenX

variable {G : Ctx}

/-- ∗1·2 at `Z`: `Z ∨ Z . ⊃ . Z`. -/
abbrev Con (G : Ctx) (Z : F) := XTrace G (impliesF (disj Z Z) Z)

/-- ∗9·11 at the body `W`, for distinct individual names `a`, `b`. -/
def G911 (G : Ctx) (W : F) := ∀ a b, G a = some .ind → G b = some .ind → a ≠ b →
  ¬ Occurs a W → ¬ Occurs b W →
  XTrace G (impliesF (disj (instantiateF (free a) W) (instantiateF (free b) W)) (ex W))

/-- At an elementary body ∗9·11 is the primitive proposition. -/
theorem g911_plain {W : F} (hW : BodyAt G .ind W) (pl : Plain W) : G911 G W :=
  fun _ _ ha hb _ _ _ => .base (.pm911 ⟨ha, hb, pl, hW, rfl, rfl⟩)

/-! ## The extraction is lifted to all three copies -/

theorem ESteps.con {u w : F} (s : ESteps u w) :
    XSteps (impliesF (disj u u) u) (impliesF (disj w w) w) := by
  induction s with
  | refl => exact .refl _
  | step e _ ih =>
    exact .step (.left (.negative (.left e.toX))) (.step (.left (.negative (.right e.toX)))
      (.step (.right e.toX) ih))

theorem open_tracks {a b : Nat} (ne : a ≠ b) : Tracks (openA (free a)) b True where
  names _ := ⟨fun h => ⟨h, True.intro⟩, fun h => h.1⟩
  indices i h := by
    cases i with
    | zero => exact ne h
    | succ j => exact h

theorem close_fresh0 {z : Nat} {p : F} (fresh : ¬ Occurs z p) :
    applyF (closeA z) p = applyF weak p :=
  same_formula (same_close_weak z) fresh

/-! ## A universal head: contraction one level down, ∗9·1 twice, ∗9·13 -/

abbrev matCon (W : F) : F :=
  disj (.neg (disj (shift (insertOuter W)) (insertOuter (insertOuter W)))) (shift (shift W))

theorem chainCon (W : F) :
    XSteps (impliesF (disj (every W) (every W)) (every W)) (every (ex (ex (matCon W)))) := by
  have e : applyF (under (under weak)) (.neg (disj (shift W) (insertOuter W))) =
      .neg (disj (shift (insertOuter W)) (insertOuter (insertOuter W))) := by
    show F.neg (disj (applyF (under (under weak)) (applyF weak W))
      (applyF (under (under weak)) (applyF (under weak) W))) = _
    rw [shift_comm, insert_comm]
  have s : XSteps (impliesF (disj (every W) (every W)) (every W))
      (every (ex (ex (disj (applyF (under (under weak)) (.neg (disj (shift W) (insertOuter W))))
        (shift (shift W)))))) :=
    .step (.left (.negative .ext03)) <|
    .step (.left (.negative (.binder .ext04))) <|
    .step (.left (.base (.root .d01))) <|
    .step (.left (.binder (.base (.root .d01)))) <|
    .step (.base (.root .d08)) <|
    .step (.binder (.binder .ext05)) <|
    .refl _
  rw [e] at s
  exact s

theorem con_univ {W : F} {z : Nat} (hz : G z = some .ind) (fresh : ¬ Occurs z W)
    (uses : GenX.Uses 0 W) (hW : BodyAt G .ind W) (ih : Con G (instantiateF (free z) W)) :
    Con G (every W) := by
  let Wz := instantiateF (free z) W
  have rz : Ready G Wz := pm915_open hW (Has.var hz) True.intro
  -- ∗9·1 at the inner existential
  let c2 := disj (.neg (disj (shift Wz) W)) (shift Wz)
  have hc2 : BodyAt G .ind c2 :=
    ⟨⟨⟨apply_ty (weak_maps G emptyB _) rz.1, hW.1⟩, apply_ty (weak_maps G emptyB _) rz.1⟩,
      ⟨apply_scope (weak_fits 0) rz.2, hW.2⟩, apply_scope (weak_fits 0) rz.2⟩
  have l2 := Trace.pm91 hz hc2
  change Trace G .original (impliesF (disj (.neg (disj (instantiateF (free z) (shift Wz)) Wz))
    (instantiateF (free z) (shift Wz))) (ex c2)) at l2
  rw [open_shift] at l2
  have l3 := XTrace.detach ih (.base l2)
  -- ∗9·1 at the outer existential
  let c1 := ex (disj (.neg (disj (shift W) (insertOuter W))) (shift (shift Wz)))
  have hc1 : BodyAt G .ind c1 :=
    ⟨⟨⟨apply_ty (weak_maps G _ _) hW.1, apply_ty (maps_under (weak_maps G emptyB _) _) hW.1⟩,
        apply_ty (weak_maps G _ _) (apply_ty (weak_maps G emptyB _) rz.1)⟩,
      ⟨apply_scope (weak_fits 1) hW.2, apply_scope (fits_under (weak_fits 0)) hW.2⟩,
        apply_scope (weak_fits 1) (apply_scope (weak_fits 0) rz.2)⟩
  have l4 := Trace.pm91 hz hc1
  change Trace G .original (impliesF (ex (disj (.neg (disj (applyF (under (openA (free z))) (shift W))
      (applyF (under (openA (free z))) (insertOuter W))))
    (applyF (under (openA (free z))) (shift (shift Wz))))) (ex c1)) at l4
  rw [shift_comm, shift_comm, open_insert,
    show applyF (openA (free z)) (shift Wz) = Wz from open_shift _ _] at l4
  have l5 := XTrace.detach l3 (.base l4)
  -- ∗9·13
  have occ : Occurs z (ex c1) :=
    .inr ((kept (weak_tracks z) _).mpr ((kept (weak_tracks z) _).mpr (occurs_open uses z)))
  have l6 := XTrace.generalize hz occ l5
  have e : abstractF z (ex c1) = ex (ex (matCon W)) := by
    show F.bind exist .ind (F.bind exist .ind (disj
      (.neg (disj (applyF (under (under (closeA z))) (shift W))
        (applyF (under (under (closeA z))) (insertOuter W))))
      (applyF (under (under (closeA z))) (shift (shift Wz))))) = _
    rw [shift_comm, insert_comm, shift_comm, shift_comm, close_fresh_under fresh]
    show F.bind exist .ind (F.bind exist .ind (disj _ (shift (shift (abstractF z Wz))))) = _
    rw [close_open_fresh fresh]
  change XTrace G (every (abstractF z (ex c1))) at l6
  rw [e] at l6
  exact of_steps (chainCon W) l6

/-! ## An existential head: ∗9·11 at the body, ∗9·13 twice -/

abbrev matConE (W : F) : F :=
  disj (.neg (disj (shift W) (insertOuter W))) (shift (shift (ex W)))

theorem chainConE (W : F) :
    XSteps (impliesF (disj (ex W) (ex W)) (ex W)) (every (every (matConE W))) :=
  .step (.left (.negative .ext05)) <|
  .step (.left (.negative (.binder .ext06))) <|
  .step (.left (.base (.root .d02))) <|
  .step (.left (.binder (.base (.root .d02)))) <|
  .step .ext03 <|
  .step (.binder .ext03) <|
  .refl _

theorem con_exist {W : F} {a b : Nat} (ha : G a = some .ind) (hb : G b = some .ind) (ne : a ≠ b)
    (fa : ¬ Occurs a W) (fb : ¬ Occurs b W) (uses : GenX.Uses 0 W) (g : G911 G W) :
    Con G (ex W) := by
  let Wa := instantiateF (free a) W
  let Wb := instantiateF (free b) W
  have l1 := g a b ha hb ne fa fb
  -- b does not occur in `W[a]`
  have fbWa : ¬ Occurs b Wa := fun o => fb ((kept (open_tracks ne) W).mp o)
  have occb : Occurs b (impliesF (disj Wa Wb) (ex W)) := .inl (.inr (occurs_open uses b))
  have l2 := XTrace.generalize hb occb l1
  have e2 : abstractF b (impliesF (disj Wa Wb) (ex W)) =
      impliesF (disj (shift Wa) W) (shift (ex W)) := by
    show disj (.neg (disj (applyF (closeA b) Wa) (abstractF b Wb))) (applyF (closeA b) (ex W)) = _
    rw [close_fresh0 fbWa, close_open_fresh fb, close_fresh0 (p := ex W) fb]
  change XTrace G (every (abstractF b (impliesF (disj Wa Wb) (ex W)))) at l2
  rw [e2] at l2
  have occa : Occurs a (every (impliesF (disj (shift Wa) W) (shift (ex W)))) :=
    .inl (.inl ((kept (weak_tracks a) Wa).mpr (occurs_open uses a)))
  have l3 := XTrace.generalize ha occa l2
  have e3 : abstractF a (every (impliesF (disj (shift Wa) W) (shift (ex W)))) =
      every (matConE W) := by
    show F.bind univ .ind (disj (.neg (disj (applyF (under (closeA a)) (applyF weak Wa))
      (applyF (under (closeA a)) W))) (applyF (under (closeA a)) (applyF weak (ex W)))) = _
    rw [shift_comm, shift_comm, close_fresh_under fa, close_fresh0 (p := ex W) fa]
    show F.bind univ .ind (disj (.neg (disj (shift (abstractF a Wa)) _)) _) = _
    rw [close_open_fresh fa]
  change XTrace G (every (abstractF a (every (impliesF (disj (shift Wa) W) (shift (ex W)))))) at l3
  rw [e3] at l3
  exact of_steps (chainConE W) l3

/-! ## Generalized contraction, relative to ∗9·11 at the existential bodies -/

theorem two_fresh (sup : Supply G) (W : F) :
    ∃ a b, G a = some .ind ∧ G b = some .ind ∧ a ≠ b ∧ ¬ Occurs a W ∧ ¬ Occurs b W := by
  obtain ⟨a, ha, fa⟩ := sup W
  obtain ⟨b, hb, fb⟩ := sup (disj W (.atom (free a)))
  exact ⟨a, b, ha, hb, fun e => fb (Or.inr e), fa, fun o => fb (Or.inl o)⟩

/-- **Generalized contraction.** ∗1·2 at every admissible formula, given ∗9·11
    at the bodies of its existential quantifiers. The induction is on the number
    of quantifiers; it uses neither ∗9·21 nor contraction at a formula with as
    many quantifiers. -/
theorem con_general (sup : Supply G)
    (h911 : ∀ W, BodyAt G .ind W → Good (ex W) → G911 G W) :
    ∀ n (Z : F), qc Z ≤ n → Ready G Z → Good Z → Con G Z := by
  intro n
  induction n with
  | zero =>
    intro Z h0 hr hg
    exact .base (.pm12 (plain_of (Nat.le_zero.mp h0) hg.adm) hr)
  | succ n ih =>
    intro Z hn hr hg
    cases Nat.eq_zero_or_pos (qc Z) with
    | inl h0 => exact .base (.pm12 (plain_of h0 hg.adm) hr)
    | inr hpos =>
      obtain ⟨q, a, W, s⟩ := extract Z hpos
      obtain ⟨rB, gB, qB⟩ := esteps_all s hr hg
      refine of_steps (ESteps.con s) ?_
      have ha : a = .ind := gB.ind.1
      subst ha
      have hW : BodyAt G .ind W := ⟨rB.1, rB.2⟩
      cases q with
      | univ =>
        obtain ⟨z, hz, fresh⟩ := sup W
        have rz : Ready G (instantiateF (free z) W) := pm915_open hW (Has.var hz) True.intro
        have qz : qc (instantiateF (free z) W) ≤ n := by
          rw [qc_apply]
          have : qc W + 1 ≤ n + 1 := by
            have e : qc W + 1 = qc Z := qB
            rw [e]; exact hn
          exact Nat.le_of_succ_le_succ this
        exact con_univ hz fresh gB.nonvac.1 hW (ih _ qz rz (good_open gB z))
      | exist =>
        obtain ⟨x, y, hx, hy, ne, fx, fy⟩ := two_fresh sup W
        exact con_exist hx hy ne fx fy gB.nonvac.1 (h911 W hW gB)

/-! ## The four-quantifier case: `(x)(∃w)φ(x, w) ∨ (x)(∃w)φ(x, w) . ⊃ . (x)(∃w)φ(x, w)`

After ∗9·03 this is `Φx ∨ (y)Φy` with `Φx = (∃w)φ(x, w)`, the body the ∗9·3
route needs. Only the primitive ∗9·11 at the elementary φ is used. -/

section Test
open Obs

abbrev Φ1 : F := ex (A (bound 1) (bound 0))

theorem fresh_of_bnd {z : Nat} {p : F} (h : bnd p < z) : ¬ Occurs z p :=
  fun o => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (bnd_le o) h)

theorem con_four : Con ctxO (every Φ1) := by
  have inner : Con ctxO (ex (A (free 10) (bound 0))) :=
    con_exist (a := 20) (b := 21) rfl rfl (by decide) (fresh_of_bnd (by decide))
      (fresh_of_bnd (by decide)) (usesB_ok rfl)
      (g911_plain (by unfold BodyAt; rd) (by pl))
  exact con_univ (z := 10) rfl (fresh_of_bnd (by decide)) (usesB_ok rfl)
    (by unfold BodyAt; rd) inner

end Test

end M2.SectionB.GenC
#print axioms M2.SectionB.GenC.g911_plain
#print axioms M2.SectionB.GenC.ESteps.con
#print axioms M2.SectionB.GenC.chainCon
#print axioms M2.SectionB.GenC.con_univ
#print axioms M2.SectionB.GenC.chainConE
#print axioms M2.SectionB.GenC.con_exist
#print axioms M2.SectionB.GenC.two_fresh
#print axioms M2.SectionB.GenC.con_general
#print axioms M2.SectionB.GenC.con_four
