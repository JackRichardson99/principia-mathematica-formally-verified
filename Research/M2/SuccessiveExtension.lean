import Research.M2.Separation911

/-
CL-105 · Successive extension of ∗9·11, indexed by logical complexity.
Experimental, AI-drafted, pending review by Codex.

`GTraceL G n` is `GTrace` with generalized ∗9·11 allowed only at bodies of
quantifier count `qc ≤ n` (`qc` counts every formula binder). Level 0 is the
elementary restriction; the union over all levels is the uniform schema.
Quantifier count, quantifier depth and the simple type of the binders are
different measures, and are kept apart below. Ramified order is not modelled.
-/
namespace M2.SectionB.Levels
open T F Q Scope921 XScope GenX GenC GenP SupS G911X Obs
open M2.TwoBinder

variable {G : Ctx}

inductive GTraceL (G : Ctx) (n : Nat) : F → Prop where
  | base {u : F} : Trace G .original u → GTraceL G n u
  | context {u w : F} : XAtStep u w → GTraceL G n w → GTraceL G n u
  | detach {u w : F} : GTraceL G n u → GTraceL G n (impliesF u w) → GTraceL G n w
  | generalize {u : F} {y : Nat} {k : Ty} : G y = some k → Occurs y u → GTraceL G n u →
      GTraceL G n (generalizeF y k u)
  | g911 {W : F} {a b : Nat} : qc W ≤ n → BodyAt G .ind W → Good (ex W) →
      G a = some .ind → G b = some .ind → a ≠ b → ¬ Occurs a W → ¬ Occurs b W →
      GTraceL G n (impliesF (disj (instantiateF (free a) W) (instantiateF (free b) W)) (ex W))

variable {n : Nat}

/-! ## The levels and the uniform schema -/

theorem GTraceL.ofX {u : F} (d : XTrace G u) : GTraceL G n u := by
  induction d with
  | base d => exact .base d
  | context e _ ih => exact .context e ih
  | detach _ _ ih jh => exact .detach ih jh
  | generalize hy occ _ ih => exact .generalize hy occ ih

/-- Each finite level embeds in the uniform calculus. -/
theorem GTraceL.toG {u : F} (d : GTraceL G n u) : GTrace G u := by
  induction d with
  | base d => exact .base d
  | context e _ ih => exact .context e ih
  | detach _ _ ih jh => exact .detach ih jh
  | generalize hy occ _ ih => exact .generalize hy occ ih
  | g911 _ hW gE ha hb ne fa fb => exact .g911 hW gE ha hb ne fa fb

/-- The levels are cumulative. -/
theorem GTraceL.mono {m : Nat} (h : n ≤ m) {u : F} (d : GTraceL G n u) : GTraceL G m u := by
  induction d with
  | base d => exact .base d
  | context e _ ih => exact .context e ih
  | detach _ _ ih jh => exact .detach ih jh
  | generalize hy occ _ ih => exact .generalize hy occ ih
  | g911 hq hW gE ha hb ne fa fb => exact .g911 (Nat.le_trans hq h) hW gE ha hb ne fa fb

/-- **Every uniform derivation has a finite level**: the largest quantifier
    count of a body at which it uses generalized ∗9·11. -/
theorem GTrace.level {u : F} (d : GTrace G u) : ∃ n, GTraceL G n u := by
  induction d with
  | base d => exact ⟨0, .base d⟩
  | context e _ ih => obtain ⟨n, d⟩ := ih; exact ⟨n, .context e d⟩
  | detach _ _ ih jh =>
    obtain ⟨n, d⟩ := ih; obtain ⟨m, e⟩ := jh
    exact ⟨max n m, .detach (d.mono (Nat.le_max_left _ _)) (e.mono (Nat.le_max_right _ _))⟩
  | generalize hy occ _ ih => obtain ⟨n, d⟩ := ih; exact ⟨n, .generalize hy occ d⟩
  | @g911 W _ _ hW gE ha hb ne fa fb => exact ⟨qc W, .g911 (Nat.le_refl _) hW gE ha hb ne fa fb⟩

/-- The uniform calculus is exactly the union of the levels. -/
theorem uniform_iff_some_level {u : F} : GTrace G u ↔ ∃ n, GTraceL G n u :=
  ⟨GTrace.level, fun ⟨_, d⟩ => d.toG⟩

/-- **Level 0 is the elementary restriction**, and adds nothing over `XTrace`. -/
theorem level0_plain {u : F} (d : GTraceL G 0 u) : Cons911.GTraceP G u := by
  induction d with
  | base d => exact .x (.base d)
  | context e _ ih => exact .context e ih
  | detach _ _ ih jh => exact .detach ih jh
  | generalize hy occ _ ih => exact .generalize hy occ ih
  | g911 hq hW gE ha hb _ _ _ => exact .g911 hW (plain_of (Nat.le_zero.mp hq) gE.adm) ha hb

theorem level0_conservative {u : F} : GTraceL G 0 u ↔ XTrace G u :=
  ⟨fun d => Cons911.plain_conservative (level0_plain d), GTraceL.ofX⟩

theorem of_stepsL {u w : F} (s : XSteps u w) (d : GTraceL G n w) : GTraceL G n u := by
  induction s with
  | refl => exact d
  | step e _ ih => exact .context e (ih d)

/-! ## Successive extension: level n gives contraction at count n + 1 -/

abbrev ConL (G : Ctx) (n : Nat) (Z : F) := GTraceL G n (impliesF (disj Z Z) Z)

theorem con_univL {W : F} {z : Nat} (hz : G z = some .ind) (fresh : ¬ Occurs z W)
    (uses : GenX.Uses 0 W) (hW : BodyAt G .ind W) (ih : ConL G n (instantiateF (free z) W)) :
    ConL G n (every W) := by
  let Wz := instantiateF (free z) W
  have rz : Ready G Wz := pm915_open hW (Has.var hz) True.intro
  let c2 := disj (.neg (disj (shift Wz) W)) (shift Wz)
  have hc2 : BodyAt G .ind c2 :=
    ⟨⟨⟨apply_ty (weak_maps G emptyB _) rz.1, hW.1⟩, apply_ty (weak_maps G emptyB _) rz.1⟩,
      ⟨apply_scope (weak_fits 0) rz.2, hW.2⟩, apply_scope (weak_fits 0) rz.2⟩
  have l2 := Trace.pm91 hz hc2
  change Trace G .original (impliesF (disj (.neg (disj (instantiateF (free z) (shift Wz)) Wz))
    (instantiateF (free z) (shift Wz))) (ex c2)) at l2
  rw [open_shift] at l2
  have l3 := GTraceL.detach ih (.base l2)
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
  have l5 := GTraceL.detach l3 (.base l4)
  have occ : Occurs z (ex c1) :=
    .inr ((kept (weak_tracks z) _).mpr ((kept (weak_tracks z) _).mpr (occurs_open uses z)))
  have l6 := GTraceL.generalize hz occ l5
  have e : abstractF z (ex c1) = ex (ex (matCon W)) := by
    show F.bind exist .ind (F.bind exist .ind (disj
      (.neg (disj (applyF (under (under (closeA z))) (shift W))
        (applyF (under (under (closeA z))) (insertOuter W))))
      (applyF (under (under (closeA z))) (shift (shift Wz))))) = _
    rw [shift_comm, insert_comm, shift_comm, shift_comm, close_fresh_under fresh]
    show F.bind exist .ind (F.bind exist .ind (disj _ (shift (shift (abstractF z Wz))))) = _
    rw [close_open_fresh fresh]
  change GTraceL G n (every (abstractF z (ex c1))) at l6
  rw [e] at l6
  exact of_stepsL (chainCon W) l6


theorem con_existL {W : F} {a b : Nat} (hq : qc W ≤ n) (hW : BodyAt G .ind W) (gE : Good (ex W))
    (ha : G a = some .ind) (hb : G b = some .ind) (ne : a ≠ b)
    (fa : ¬ Occurs a W) (fb : ¬ Occurs b W) : ConL G n (ex W) := by
  let Wa := instantiateF (free a) W
  let Wb := instantiateF (free b) W
  have uses : GenX.Uses 0 W := gE.nonvac.1
  have l1 : GTraceL G n (impliesF (disj Wa Wb) (ex W)) := .g911 hq hW gE ha hb ne fa fb
  have fbWa : ¬ Occurs b Wa := fun o => fb ((kept (open_tracks ne) W).mp o)
  have occb : Occurs b (impliesF (disj Wa Wb) (ex W)) := .inl (.inr (occurs_open uses b))
  have l2 := GTraceL.generalize hb occb l1
  have e2 : abstractF b (impliesF (disj Wa Wb) (ex W)) =
      impliesF (disj (shift Wa) W) (shift (ex W)) := by
    show disj (.neg (disj (applyF (closeA b) Wa) (abstractF b Wb))) (applyF (closeA b) (ex W)) = _
    rw [close_fresh0 fbWa, close_open_fresh fb, close_fresh0 (p := ex W) fb]
  change GTraceL G n (every (abstractF b (impliesF (disj Wa Wb) (ex W)))) at l2
  rw [e2] at l2
  have occa : Occurs a (every (impliesF (disj (shift Wa) W) (shift (ex W)))) :=
    .inl (.inl ((kept (weak_tracks a) Wa).mpr (occurs_open uses a)))
  have l3 := GTraceL.generalize ha occa l2
  have e3 : abstractF a (every (impliesF (disj (shift Wa) W) (shift (ex W)))) =
      every (matConE W) := by
    show F.bind univ .ind (disj (.neg (disj (applyF (under (closeA a)) (applyF weak Wa))
      (applyF (under (closeA a)) W))) (applyF (under (closeA a)) (applyF weak (ex W)))) = _
    rw [shift_comm, shift_comm, close_fresh_under fa, close_fresh0 (p := ex W) fa]
    show F.bind univ .ind (disj (.neg (disj (shift (abstractF a Wa)) _)) _) = _
    rw [close_open_fresh fa]
  change GTraceL G n (every (abstractF a (every (impliesF (disj (shift Wa) W) (shift (ex W)))))) at l3
  rw [e3] at l3
  exact of_stepsL (chainConE W) l3


/-- **Successive extension.** Generalized ∗9·11 at bodies of count `≤ n`
    gives contraction (∗1·2) at every admissible formula of count `≤ n + 1`. -/
theorem con_levelL (sup : Supply G) :
    ∀ m (Z : F), qc Z ≤ m → m ≤ n + 1 → Ready G Z → Good Z → ConL G n Z := by
  intro m
  induction m with
  | zero =>
    intro Z h0 _ hr hg
    exact .base (.pm12 (plain_of (Nat.le_zero.mp h0) hg.adm) hr)
  | succ m ih =>
    intro Z hm hmn hr hg
    cases Nat.eq_zero_or_pos (qc Z) with
    | inl h0 => exact .base (.pm12 (plain_of h0 hg.adm) hr)
    | inr hpos =>
      obtain ⟨q, a, W, s⟩ := extract Z hpos
      obtain ⟨rB, gB, qB⟩ := esteps_all s hr hg
      refine of_stepsL (ESteps.con s) ?_
      have ha : a = .ind := gB.ind.1
      subst ha
      have hW : BodyAt G .ind W := ⟨rB.1, rB.2⟩
      have hWm : qc W + 1 ≤ m + 1 := by
        have e : qc W + 1 = qc Z := qB
        rw [e]; exact hm
      cases q with
      | univ =>
        obtain ⟨z, hz, fresh⟩ := sup W
        have rz : Ready G (instantiateF (free z) W) := pm915_open hW (Has.var hz) True.intro
        have qz : qc (instantiateF (free z) W) ≤ m := by
          rw [qc_apply]; exact Nat.le_of_succ_le_succ hWm
        exact con_univL hz fresh gB.nonvac.1 hW
          (ih _ qz (Nat.le_trans (Nat.le_succ m) hmn) rz (good_open gB z))
      | exist =>
        obtain ⟨x, y, hx, hy, ne, fx, fy⟩ := two_fresh sup W
        have hq : qc W ≤ n := by omega
        exact con_existL hq hW gB hx hy ne fx fy

/-! ## The candidate of CL-103 sits at level 1 -/

theorem CR_level1 : GTraceL ctxO 1 Sep.CR := by
  have hW : BodyAt ctxO .ind Sep.Wr := by unfold BodyAt; rd
  exact con_existL (n := 1) (by decide) hW (goodB_ok rfl) (rfl : ctxO 20 = some .ind)
    (rfl : ctxO 21 = some .ind) (by decide) (fresh_of_bnd (by decide)) (fresh_of_bnd (by decide))

/-- Whether `CR` is at level 0 is exactly whether `XTrace` derives it, the
    open question of CL-103. -/
theorem CR_level0_iff : GTraceL ctxO 0 Sep.CR ↔ XTrace ctxO Sep.CR := level0_conservative

/-! ## Three measures that do not coincide -/

/-- Quantifier depth: the longest chain of nested formula binders. -/
def qdepth : F → Nat
  | .atom _ => 0
  | .neg p => qdepth p
  | .disj p r => max (qdepth p) (qdepth r)
  | .bind _ _ p => qdepth p + 1

/-- Simple-type level of a type, and the highest level among a formula's binders. -/
def tyLev : Ty → Nat
  | .ind => 0
  | .prop => 0
  | .arr a b => max (tyLev a + 1) (tyLev b)

def bindLev : F → Nat
  | .atom _ => 0
  | .neg p => bindLev p
  | .disj p r => max (bindLev p) (bindLev r)
  | .bind _ a p => max (tyLev a) (bindLev p)

theorem qdepth_le_qc (p : F) : qdepth p ≤ qc p := by
  induction p with
  | atom => exact Nat.le_refl _
  | neg _ ih => exact ih
  | disj _ _ ih jh => show max _ _ ≤ _ + _; omega
  | bind _ _ _ ih => show _ + 1 ≤ _ + 1; omega

/-- Count and depth differ: two quantifiers side by side. -/
theorem count_ne_depth : qc (disj Sep.ER Sep.ER) = 4 ∧ qdepth (disj Sep.ER Sep.ER) = 2 := ⟨rfl, rfl⟩

/-- Depth and simple type are independent: depth 2 at type level 0, and
    depth 1 at type level 1. -/
theorem depth_vs_type :
    (qdepth Sep.ER = 2 ∧ bindLev Sep.ER = 0) ∧
    (qdepth (.bind univ (.arr .ind .ind) (Af 3 4)) = 1 ∧
      bindLev (.bind univ (.arr .ind .ind) (Af 3 4)) = 1) := ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- The elementary restriction is narrower than count 0: a body with a
    term-level quantifier has count 0 but is not elementary. -/
theorem count0_not_plain :
    qc (.atom (.all .ind (app (app (free 1) (bound 1)) (bound 0)))) = 0 ∧
      ¬ Plain (.atom (.all .ind (app (app (free 1) (bound 1)) (bound 0)))) := ⟨rfl, fun h => h⟩

end M2.SectionB.Levels

#print axioms M2.SectionB.Levels.GTraceL.ofX
#print axioms M2.SectionB.Levels.GTraceL.toG
#print axioms M2.SectionB.Levels.GTraceL.mono
#print axioms M2.SectionB.Levels.GTrace.level
#print axioms M2.SectionB.Levels.uniform_iff_some_level
#print axioms M2.SectionB.Levels.level0_plain
#print axioms M2.SectionB.Levels.level0_conservative
#print axioms M2.SectionB.Levels.con_univL
#print axioms M2.SectionB.Levels.con_existL
#print axioms M2.SectionB.Levels.con_levelL
#print axioms M2.SectionB.Levels.CR_level1
#print axioms M2.SectionB.Levels.CR_level0_iff
#print axioms M2.SectionB.Levels.qdepth_le_qc
#print axioms M2.SectionB.Levels.count_ne_depth
#print axioms M2.SectionB.Levels.depth_vs_type
#print axioms M2.SectionB.Levels.count0_not_plain
