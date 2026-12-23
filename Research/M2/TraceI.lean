import Research.M2.PredSubst
import Research.M2.ContextMeta

/-
CL-162, CL-163, CL-166, CL-167 · The individual-witness calculus `TraceI`,
the record of `TraceW`, lifting, freshening and substitution. Experimental
status: AI-drafted, pending review by Codex.

`TraceI` is `Trace` with every witness and generalization step (∗9·1, ∗9·11,
∗10·1, generalization) restricted to the individual type. It adds no rule; it
is a sub-calculus (`TraceI.toTrace`), and it is exactly `TraceW` with the
record "the name is an individual" (`traceI_iff`).

* Record audit: `TraceW.mono`; `Trace.lift_finite` (every `Trace` derivation
  lifts to a `TraceW` derivation with finite lists of recorded names, all
  declared in the context); `record_not_determined` (the record is a property
  of the derivation, not of the conclusion).
* `TraceI.rename`: injective type-preserving renaming.
* `TraceI.subst`: an admissible elementary substitution that fixes every
  individual name and puts no individual name of the context into an image
  carries a `TraceI` derivation to a `TraceI` derivation.
* Freshening: with an unbounded supply of individuals, every `TraceI`
  derivation has one with the same conclusion whose generalized names are all
  beyond a given bound (`TraceI.freshen`). `Trace.freshen` is the same for
  `Trace`, with a supply of every declared type.
* `TraceI.subst_fresh`: with that supply, the capture condition is discharged:
  every admissible elementary substitution that fixes individual names and
  has images with boundedly many names carries a `TraceI` derivation to a
  `Trace` derivation.
-/
namespace M2.SectionB.IndRecord
open T F Q Rename9 RenameGen PredSubst

/-- `Trace` with witness and generalization steps at the individual type only. -/
inductive TraceI (G : Ctx) : Method → F → Prop where
  | pm911 {i j : Nat} {u l r : F} : Fits911 G i j .ind u l r →
      TraceI G .original (impliesF (disj l r) (.bind exist .ind u))
  | pm16 {u v w : F} : Plain u → Plain v → Plain w → Ready G u → Ready G v → Ready G w →
      TraceI G .original (impliesF (impliesF v w) (impliesF (disj u v) (disj u w)))
  | pm15 {u v w : F} : Plain u → Plain v → Plain w → Ready G u → Ready G v → Ready G w →
      TraceI G .original (impliesF (disj u (disj v w)) (disj v (disj u w)))
  | pm14 {u v : F} : Plain u → Plain v → Ready G u → Ready G v →
      TraceI G .original (impliesF (disj u v) (disj v u))
  | pm13 {u v : F} : Plain u → Plain v → Ready G u → Ready G v →
      TraceI G .original (impliesF v (disj u v))
  | pm12 {u : F} : Plain u → Ready G u → TraceI G .original (impliesF (disj u u) u)
  | pm21 {u : F} : Plain u → Ready G u → TraceI G .original (disj (.neg u) u)
  | pm91 {u : F} {y : Nat} : G y = some .ind → BodyAt G .ind u →
      TraceI G .original (impliesF (instantiateF (free y) u) (.bind exist .ind u))
  | detach {u w : F} : TraceI G .original u → TraceI G .original (impliesF u w) →
      TraceI G .original w
  | fold {u w : F} : Expands u w → TraceI G .original w → TraceI G .original u
  | foldLeft {u w z : F} : Expands u w → TraceI G .original (disj w z) →
      TraceI G .original (disj u z)
  | context {u w : F} : AtStep u w → TraceI G .original w → TraceI G .original u
  | unfoldDef {u w : F} : AtStep u w → Ready G u → TraceI G .original u →
      TraceI G .original w
  | generalize {u : F} {y : Nat} : G y = some .ind → Occurs y u →
      TraceI G .original u → TraceI G .original (generalizeF y .ind u)
  | pm101 {u : F} {y : Nat} : G y = some .ind → BodyAt G .ind u →
      TraceI G .alternative (impliesF (.bind univ .ind u) (instantiateF (free y) u))

/-- The record: the name is an individual of G. -/
abbrev RI (G : Ctx) : Nat → F → Prop := fun y _ => G y = some .ind
abbrev WI (G : Ctx) : Nat → Prop := fun y => G y = some .ind

theorem TraceI.toTrace {G : Ctx} {m : Method} {u : F} (d : TraceI G m u) : Trace G m u := by
  induction d with
  | pm911 f => exact .pm911 f
  | pm16 a b c d e f => exact .pm16 a b c d e f
  | pm15 a b c d e f => exact .pm15 a b c d e f
  | pm14 a b c d => exact .pm14 a b c d
  | pm13 a b c d => exact .pm13 a b c d
  | pm12 a b => exact .pm12 a b
  | pm21 a b => exact .pm21 a b
  | pm91 a b => exact .pm91 a b
  | detach _ _ ih jh => exact .detach ih jh
  | fold e _ ih => exact .fold e ih
  | foldLeft e _ ih => exact .foldLeft e ih
  | context e _ ih => exact .context e ih
  | unfoldDef e r _ ih => exact .unfoldDef e r ih
  | generalize hy ho _ ih => exact .generalize hy ho ih
  | pm101 a b => exact .pm101 a b

theorem TraceI.toTraceW {G : Ctx} {m : Method} {u : F} (d : TraceI G m u) :
    TraceW (RI G) (WI G) G m u := by
  induction d with
  | pm911 f => exact .pm911 f.leftTy f.rightTy f
  | pm16 a b c d e f => exact .pm16 a b c d e f
  | pm15 a b c d e f => exact .pm15 a b c d e f
  | pm14 a b c d => exact .pm14 a b c d
  | pm13 a b c d => exact .pm13 a b c d
  | pm12 a b => exact .pm12 a b
  | pm21 a b => exact .pm21 a b
  | pm91 a b => exact .pm91 a a b
  | detach _ _ ih jh => exact .detach ih jh
  | fold e _ ih => exact .fold e ih
  | foldLeft e _ ih => exact .foldLeft e ih
  | context e _ ih => exact .context e ih
  | unfoldDef e r _ ih => exact .unfoldDef e r ih
  | generalize hy ho _ ih => exact .generalize hy ho hy ih
  | pm101 a b => exact .pm101 a a b

/-- A `TraceW` derivation whose recorded names are all individuals is a
    `TraceI` derivation. -/
theorem TraceW.toTraceI {R : Nat → F → Prop} {W : Nat → Prop} {G : Ctx}
    (hR : ∀ y u, R y u → G y = some .ind) (hW : ∀ y, W y → G y = some .ind)
    {m : Method} {u : F} (d : TraceW R W G m u) : TraceI G m u := by
  induction d with
  | pm911 wi _ f =>
    have e : _ = _ := (hW _ wi).symm.trans f.leftTy; cases e; exact .pm911 f
  | pm16 a b c d e f => exact .pm16 a b c d e f
  | pm15 a b c d e f => exact .pm15 a b c d e f
  | pm14 a b c d => exact .pm14 a b c d
  | pm13 a b c d => exact .pm13 a b c d
  | pm12 a b => exact .pm12 a b
  | pm21 a b => exact .pm21 a b
  | pm91 w a b =>
    have e : _ = _ := (hW _ w).symm.trans a; cases e; exact .pm91 a b
  | detach _ _ ih jh => exact .detach ih jh
  | fold e _ ih => exact .fold e ih
  | foldLeft e _ ih => exact .foldLeft e ih
  | context e _ ih => exact .context e ih
  | unfoldDef e r _ ih => exact .unfoldDef e r ih
  | generalize hy ho hr _ ih =>
    have e : _ = _ := (hR _ _ hr).symm.trans hy; cases e; exact .generalize hy ho ih
  | pm101 w a b =>
    have e : _ = _ := (hW _ w).symm.trans a; cases e; exact .pm101 a b

theorem traceI_iff {G : Ctx} {m : Method} {u : F} :
    TraceI G m u ↔ TraceW (RI G) (WI G) G m u :=
  ⟨TraceI.toTraceW, TraceW.toTraceI (fun _ _ h => h) (fun _ h => h)⟩

/-! ## The record of `TraceW` -/

theorem wmono {R R' : Nat → F → Prop} {W W' : Nat → Prop}
    (hR : ∀ y u, R y u → R' y u) (hW : ∀ y, W y → W' y) {G : Ctx} {m : Method} {u : F}
    (d : TraceW R W G m u) : TraceW R' W' G m u := by
  induction d with
  | pm911 wi wj f => exact .pm911 (hW _ wi) (hW _ wj) f
  | pm16 a b c d e f => exact .pm16 a b c d e f
  | pm15 a b c d e f => exact .pm15 a b c d e f
  | pm14 a b c d => exact .pm14 a b c d
  | pm13 a b c d => exact .pm13 a b c d
  | pm12 a b => exact .pm12 a b
  | pm21 a b => exact .pm21 a b
  | pm91 w a b => exact .pm91 (hW _ w) a b
  | detach _ _ ih jh => exact .detach ih jh
  | fold e _ ih => exact .fold e ih
  | foldLeft e _ ih => exact .foldLeft e ih
  | context e _ ih => exact .context e ih
  | unfoldDef e r _ ih => exact .unfoldDef e r ih
  | generalize hy ho hr _ ih => exact .generalize hy ho (hR _ _ hr) ih
  | pm101 w a b => exact .pm101 (hW _ w) a b

/-- **Lifting with a finite record.** Every `Trace` derivation is a `TraceW`
    derivation whose recorded generalizations and witnesses are finite lists of
    names declared in G. -/
theorem Trace.lift_finite {G : Ctx} {m : Method} {u : F} (d : Trace G m u) :
    ∃ (Rs : List (Nat × F)) (Ws : List Nat),
      (∀ p ∈ Rs, G p.1 ≠ none) ∧ (∀ y ∈ Ws, G y ≠ none) ∧
      TraceW (fun y u => (y, u) ∈ Rs) (fun y => y ∈ Ws) G m u := by
  induction d with
  | @pm911 i j k u l r f =>
    refine ⟨[], [i, j], by simp, ?_, .pm911 (by simp) (by simp) f⟩
    intro y hy; simp at hy; rcases hy with rfl | rfl
    · rw [f.leftTy]; simp
    · rw [f.rightTy]; simp
  | pm16 a b c d e f => exact ⟨[], [], by simp, by simp, .pm16 a b c d e f⟩
  | pm15 a b c d e f => exact ⟨[], [], by simp, by simp, .pm15 a b c d e f⟩
  | pm14 a b c d => exact ⟨[], [], by simp, by simp, .pm14 a b c d⟩
  | pm13 a b c d => exact ⟨[], [], by simp, by simp, .pm13 a b c d⟩
  | pm12 a b => exact ⟨[], [], by simp, by simp, .pm12 a b⟩
  | pm21 a b => exact ⟨[], [], by simp, by simp, .pm21 a b⟩
  | @pm91 u y k a b =>
    exact ⟨[], [y], by simp, by simp [a], .pm91 (by simp) a b⟩
  | detach _ _ ih jh =>
    obtain ⟨R1, W1, r1, w1, d1⟩ := ih
    obtain ⟨R2, W2, r2, w2, d2⟩ := jh
    refine ⟨R1 ++ R2, W1 ++ W2, ?_, ?_, .detach (wmono ?_ ?_ d1) (wmono ?_ ?_ d2)⟩
    · intro p hp; rcases List.mem_append.mp hp with h | h; exact r1 p h; exact r2 p h
    · intro y hy; rcases List.mem_append.mp hy with h | h; exact w1 y h; exact w2 y h
    all_goals intro _; simp_all
  | fold e _ ih => obtain ⟨R1, W1, r1, w1, d1⟩ := ih; exact ⟨R1, W1, r1, w1, .fold e d1⟩
  | foldLeft e _ ih => obtain ⟨R1, W1, r1, w1, d1⟩ := ih; exact ⟨R1, W1, r1, w1, .foldLeft e d1⟩
  | context e _ ih => obtain ⟨R1, W1, r1, w1, d1⟩ := ih; exact ⟨R1, W1, r1, w1, .context e d1⟩
  | unfoldDef e r _ ih =>
    obtain ⟨R1, W1, r1, w1, d1⟩ := ih; exact ⟨R1, W1, r1, w1, .unfoldDef e r d1⟩
  | @generalize u y k hy ho _ ih =>
    obtain ⟨R1, W1, r1, w1, d1⟩ := ih
    refine ⟨(y, u) :: R1, W1, ?_, w1, .generalize hy ho (by simp) (wmono ?_ (fun _ h => h) d1)⟩
    · intro p hp; simp at hp; rcases hp with rfl | h; simp [hy]; exact r1 p h
    · intro a b h; exact List.mem_cons_of_mem _ h
  | @pm101 u y k a b =>
    exact ⟨[], [y], by simp, by simp [a], .pm101 (by simp) a b⟩

/-! ## The record is not determined by the conclusion -/

abbrev ctx2 : Ctx | 0 => some .ind | 3 => some .ind | 2 => some (.arr .ind .prop) | _ => none
abbrev lemBody : F := disj (.neg (.atom (app (free 2) (bound 0)))) (.atom (app (free 2) (bound 0)))

theorem lem_with (w : Nat) (hw : ctx2 w = some .ind) :
    TraceW (fun _ _ => False) (fun y => y = w) ctx2 .original (.bind exist .ind lemBody) := by
  have body : BodyAt ctx2 .ind lemBody :=
    ⟨⟨.ap (.var rfl) (.idx rfl), .ap (.var rfl) (.idx rfl)⟩, by simp [Scope, Scoped]⟩
  have inst : TraceW (fun _ _ => False) (fun y => y = w) ctx2 .original
      (instantiateF (free w) lemBody) := by
    change TraceW (fun _ _ => False) (fun y => y = w) ctx2 .original
      (disj (.neg (.atom (app (free 2) (free w)))) (.atom (app (free 2) (free w))))
    exact .pm21 ⟨trivial, trivial⟩ ⟨.ap (.var rfl) (.var hw), ⟨trivial, trivial⟩⟩
  exact .detach inst (.pm91 rfl hw body)

/-- One conclusion, two derivations with disjoint witness records. -/
theorem record_not_determined :
    TraceW (fun _ _ => False) (fun y => y = 0) ctx2 .original (.bind exist .ind lemBody) ∧
    TraceW (fun _ _ => False) (fun y => y = 3) ctx2 .original (.bind exist .ind lemBody) ∧
    (0 : Nat) ≠ 3 :=
  ⟨lem_with 0 rfl, lem_with 3 rfl, by decide⟩

/-! ## Renaming -/

theorem TraceI.rename {G G' : Ctx} {π : Nat → Nat} (inj : ∀ a b, π a = π b → a = b)
    (hG : ∀ y k, G y = some k → G' (π y) = some k) {m : Method} {u : F}
    (d : TraceI G m u) : TraceI G' m (applyF (rn π) u) := by
  induction d with
  | pm911 f =>
    show TraceI G' _ (F.disj (F.neg _) (F.bind _ _ (applyF (under (rn π)) _)))
    rw [applyF_under_rn]; exact .pm911 (fits911_rn hG f)
  | pm16 a b c d e f =>
    exact .pm16 (plain_rn π a) (plain_rn π b) (plain_rn π c) (ready_rn hG d) (ready_rn hG e) (ready_rn hG f)
  | pm15 a b c d e f =>
    exact .pm15 (plain_rn π a) (plain_rn π b) (plain_rn π c) (ready_rn hG d) (ready_rn hG e) (ready_rn hG f)
  | pm14 a b c d => exact .pm14 (plain_rn π a) (plain_rn π b) (ready_rn hG c) (ready_rn hG d)
  | pm13 a b c d => exact .pm13 (plain_rn π a) (plain_rn π b) (ready_rn hG c) (ready_rn hG d)
  | pm12 a b => exact .pm12 (plain_rn π a) (ready_rn hG b)
  | pm21 a b => exact .pm21 (plain_rn π a) (ready_rn hG b)
  | pm91 hy hb =>
    have := TraceI.pm91 (G := G') (hG _ _ hy) (bodyAt_rn hG hb)
    show TraceI G' _ (F.disj (F.neg (applyF (rn π) _)) (F.bind _ _ (applyF (under (rn π)) _)))
    rw [applyF_under_rn, rn_instantiate]; exact this
  | detach _ _ ih jh => exact .detach ih jh
  | fold e _ ih => exact .fold (expands_rn π e) ih
  | foldLeft e _ ih => exact .foldLeft (expands_rn π e) ih
  | context e _ ih => exact .context (atStep_rn π e) ih
  | unfoldDef e r _ ih => exact .unfoldDef (atStep_rn π e) (ready_rn hG r) ih
  | generalize hy ho _ ih =>
    have := TraceI.generalize (hG _ _ hy) (occurs_rn π ho) ih
    show TraceI G' _ (F.bind _ _ (applyF (under (rn π)) (abstractF _ _)))
    rw [applyF_under_rn, rn_abstract π inj]; exact this
  | pm101 hy hb =>
    have := TraceI.pm101 (G := G') (hG _ _ hy) (bodyAt_rn hG hb)
    show TraceI G' _ (F.disj (F.neg (F.bind _ _ (applyF (under (rn π)) _))) (applyF (rn π) _))
    rw [applyF_under_rn, rn_instantiate]; exact this

/-! ## Substitution -/

/-- **Substitution in `TraceI`.** An admissible elementary substitution that
    fixes every individual name of G, and puts no individual name of G into the
    image of any other name, carries a `TraceI` derivation to a `TraceI`
    derivation. No record and no supply is needed. -/
theorem TraceI.subst {G G' : Ctx} {σ : Nat → T} (Ad : Admissible G G' σ)
    (hi : ∀ y, G y = some .ind → σ y = free y)
    (hc : ∀ y, G y = some .ind → ∀ z, z ≠ y → ¬ FV y (σ z))
    {m : Method} {u : F} (d : TraceI G m u) : TraceI G' m (applyF (sb σ) u) := by
  have A := Ad.elem
  induction d with
  | pm911 f =>
    show TraceI G' _ (F.disj (F.neg _) (F.bind _ _ (applyF (under (sb σ)) _)))
    rw [applyF_under_sb A]; exact .pm911 (fits911_sb Ad (hi _ f.leftTy) (hi _ f.rightTy) f)
  | pm16 a b c d e f =>
    exact .pm16 (plain_sb A a) (plain_sb A b) (plain_sb A c) (ready_sb Ad d) (ready_sb Ad e) (ready_sb Ad f)
  | pm15 a b c d e f =>
    exact .pm15 (plain_sb A a) (plain_sb A b) (plain_sb A c) (ready_sb Ad d) (ready_sb Ad e) (ready_sb Ad f)
  | pm14 a b c d => exact .pm14 (plain_sb A a) (plain_sb A b) (ready_sb Ad c) (ready_sb Ad d)
  | pm13 a b c d => exact .pm13 (plain_sb A a) (plain_sb A b) (ready_sb Ad c) (ready_sb Ad d)
  | pm12 a b => exact .pm12 (plain_sb A a) (ready_sb Ad b)
  | pm21 a b => exact .pm21 (plain_sb A a) (ready_sb Ad b)
  | @pm91 u y hy hb =>
    have := TraceI.pm91 (G := G') (kept_typed Ad hy (hi y hy)) (bodyAt_sb Ad hb)
    show TraceI G' _ (F.disj (F.neg (applyF (sb σ) _)) (F.bind _ _ (applyF (under (sb σ)) _)))
    rw [applyF_under_sb A, sb_instantiate A]; show TraceI G' _ (impliesF (instantiateF (σ y) _) _)
    rw [hi y hy]; exact this
  | detach _ _ ih jh => exact .detach ih jh
  | fold e _ ih => exact .fold (expands_sb A e) ih
  | foldLeft e _ ih => exact .foldLeft (expands_sb A e) ih
  | context e _ ih => exact .context (atStep_sb A e) ih
  | unfoldDef e r _ ih => exact .unfoldDef (atStep_sb A e) (ready_sb Ad r) ih
  | @generalize u y hy ho _ ih =>
    have hσ := hi y hy
    have := TraceI.generalize (kept_typed Ad hy hσ) (occurs_sb A hσ ho) ih
    show TraceI G' _ (F.bind _ _ (applyF (under (sb σ)) (abstractF _ _)))
    rw [applyF_under_sb A, sb_abstract A y u hσ (fun z _ hz => hc y hy z hz)]; exact this
  | @pm101 u y hy hb =>
    have := TraceI.pm101 (G := G') (kept_typed Ad hy (hi y hy)) (bodyAt_sb Ad hb)
    show TraceI G' _ (F.disj (F.neg (F.bind _ _ (applyF (under (sb σ)) _))) (applyF (sb σ) _))
    rw [applyF_under_sb A, sb_instantiate A]; show TraceI G' _ (impliesF _ (instantiateF (σ y) _))
    rw [hi y hy]; exact this

/-- The side condition of `TraceI.subst` holds when no image of a moved name
    contains an individual name of G. -/
theorem capture_free_of_images {G : Ctx} {σ : Nat → T}
    (himg : ∀ z y, σ z ≠ free z → FV y (σ z) → G y ≠ some .ind) :
    ∀ y, G y = some .ind → ∀ z, z ≠ y → ¬ FV y (σ z) := by
  intro y hy z hz hf
  by_cases e : σ z = free z
  · rw [e] at hf; exact hz hf
  · exact himg z y e hf hy

/-! ## Freshening -/

/-- **Freshening (TraceI).** With an unbounded supply of individuals, every
    `TraceI` derivation, renamed by any type-preserving π, has a recorded
    derivation whose generalized names are all at least N. -/
theorem TraceI.freshen_rn {G : Ctx} (sup : Supply G .ind) (N : Nat) {m : Method} {u : F}
    (d : TraceI G m u) : ∀ (π : Nat → Nat), (∀ y k, G y = some k → G (π y) = some k) →
      TraceW (fun y _ => G y = some .ind ∧ N ≤ y) (WI G) G m (applyF (rn π) u) := by
  induction d with
  | pm911 f =>
    intro π hG
    show TraceW _ _ G _ (F.disj (F.neg _) (F.bind _ _ (applyF (under (rn π)) _)))
    rw [applyF_under_rn]
    have f' := fits911_rn hG f
    exact .pm911 f'.leftTy f'.rightTy f'
  | pm16 a b c d e f =>
    intro π hG
    exact .pm16 (plain_rn π a) (plain_rn π b) (plain_rn π c) (ready_rn hG d) (ready_rn hG e) (ready_rn hG f)
  | pm15 a b c d e f =>
    intro π hG
    exact .pm15 (plain_rn π a) (plain_rn π b) (plain_rn π c) (ready_rn hG d) (ready_rn hG e) (ready_rn hG f)
  | pm14 a b c d => intro π hG; exact .pm14 (plain_rn π a) (plain_rn π b) (ready_rn hG c) (ready_rn hG d)
  | pm13 a b c d => intro π hG; exact .pm13 (plain_rn π a) (plain_rn π b) (ready_rn hG c) (ready_rn hG d)
  | pm12 a b => intro π hG; exact .pm12 (plain_rn π a) (ready_rn hG b)
  | pm21 a b => intro π hG; exact .pm21 (plain_rn π a) (ready_rn hG b)
  | pm91 hy hb =>
    intro π hG
    have := TraceW.pm91 (R := fun y _ => G y = some .ind ∧ N ≤ y) (W := WI G) (hG _ _ hy) (hG _ _ hy) (bodyAt_rn hG hb)
    show TraceW _ _ G _ (F.disj (F.neg (applyF (rn π) _)) (F.bind _ _ (applyF (under (rn π)) _)))
    rw [applyF_under_rn, rn_instantiate]; exact this
  | detach _ _ ih jh => intro π hG; exact .detach (ih π hG) (jh π hG)
  | fold e _ ih => intro π hG; exact .fold (expands_rn π e) (ih π hG)
  | foldLeft e _ ih => intro π hG; exact .foldLeft (expands_rn π e) (ih π hG)
  | context e _ ih => intro π hG; exact .context (atStep_rn π e) (ih π hG)
  | unfoldDef e r _ ih => intro π hG; exact .unfoldDef (atStep_rn π e) (ready_rn hG r) (ih π hG)
  | @generalize u y hy ho _ ih =>
    intro π hG
    obtain ⟨y', hy'n, hy'G⟩ := sup (N + fMax (applyF (rn π) u))
    let π' : Nat → Nat := fun z => if z = y then y' else π z
    have hG' : ∀ z k', G z = some k' → G (π' z) = some k' := by
      intro z k' hz
      by_cases e : z = y
      · subst e; rw [hy] at hz; cases hz; simp [π', hy'G]
      · simp only [π', e, ite_false]; exact hG z k' hz
    have prem := ih π' hG'
    have occ : Occurs y' (applyF (rn π') u) := by
      have := occurs_rn π' ho; simpa [π'] using this
    have safe : GenSafe π' y u := by
      intro z hz e
      by_cases hne : z = y
      · exact hne
      · have e1 : π' z = π z := by simp [π', hne]
        have e2 : π' y = y' := by simp [π']
        have lt := occurs_lt (occurs_rn π hz)
        rw [e1, e2] at e
        omega
    have step := TraceW.generalize hy'G occ ⟨hy'G, by omega⟩ prem
    have eq1 : abstractF y' (applyF (rn π') u) = applyF (rn π') (abstractF y u) := by
      rw [rn_abstract_gen π' y u safe]; simp [π']
    have eq2 : applyF (rn π') (abstractF y u) = applyF (rn π) (abstractF y u) := by
      apply rn_congr
      intro z hz
      have := ((close_names z y u).mp hz).2
      simp [π', this]
    show TraceW _ _ G _ (F.bind _ _ (applyF (under (rn π)) (abstractF _ _)))
    rw [applyF_under_rn, ← eq2, ← eq1]; exact step
  | pm101 hy hb =>
    intro π hG
    have := TraceW.pm101 (R := fun y _ => G y = some .ind ∧ N ≤ y) (W := WI G) (hG _ _ hy) (hG _ _ hy) (bodyAt_rn hG hb)
    show TraceW _ _ G _ (F.disj (F.neg (F.bind _ _ (applyF (under (rn π)) _))) (applyF (rn π) _))
    rw [applyF_under_rn, rn_instantiate]; exact this

theorem TraceI.freshen {G : Ctx} (sup : Supply G .ind) (N : Nat) {m : Method} {u : F}
    (d : TraceI G m u) :
    TraceW (fun y _ => G y = some .ind ∧ N ≤ y) (WI G) G m u := by
  have := d.freshen_rn sup N id (fun _ _ h => h)
  rwa [ContextMeta.rn_id] at this

/-- **Substitution with freshening.** With an unbounded supply of individuals
    in G, every admissible elementary substitution that fixes the individual
    names and whose moved names have images mentioning only names below some
    bound carries a
    `TraceI` derivation to a `Trace` derivation. The capture condition is
    discharged. -/
theorem TraceI.subst_fresh {G G' : Ctx} {σ : Nat → T} (sup : Supply G .ind)
    (Ad : Admissible G G' σ) (hi : ∀ y, G y = some .ind → σ y = free y)
    (hb : ∃ N, ∀ z y, σ z ≠ free z → FV y (σ z) → y < N)
    {m : Method} {u : F} (d : TraceI G m u) : Trace G' m (applyF (sb σ) u) := by
  obtain ⟨N, hN⟩ := hb
  refine TraceW.subst Ad (fun y h => hi y h) (fun y _ h => ⟨hi y h.1, fun z _ hz hf => ?_⟩)
    (d.freshen sup N)
  by_cases e : σ z = free z
  · rw [e] at hf; exact hz hf
  · exact absurd (hN z y e hf) (by omega)

/-! ## Freshening for any recorded derivation -/

/-- **Freshening (TraceW).** With an unbounded supply of every declared type,
    every recorded derivation, renamed by any type-preserving π, has a
    recorded derivation whose generalized names are all at least N and whose
    witnesses are the images of the old witnesses or names at least N. -/
theorem wfreshen_rn {R : Nat → F → Prop} {W : Nat → Prop} {G : Ctx}
    (sup : ∀ y k, G y = some k → Supply G k) (N : Nat)
    {m : Method} {u : F} (d : TraceW R W G m u) : ∀ (π : Nat → Nat), (∀ y k, G y = some k → G (π y) = some k) →
      TraceW (fun y _ => N ≤ y) (fun y => (∃ z, W z ∧ π z = y) ∨ N ≤ y) G m (applyF (rn π) u) := by
  induction d with
  | pm911 wi wj f =>
    intro π hG
    show TraceW _ _ G _ (F.disj (F.neg _) (F.bind _ _ (applyF (under (rn π)) _)))
    rw [applyF_under_rn]
    exact .pm911 (.inl ⟨_, wi, rfl⟩) (.inl ⟨_, wj, rfl⟩) (fits911_rn hG f)
  | pm16 a b c d e f =>
    intro π hG
    exact .pm16 (plain_rn π a) (plain_rn π b) (plain_rn π c) (ready_rn hG d) (ready_rn hG e) (ready_rn hG f)
  | pm15 a b c d e f =>
    intro π hG
    exact .pm15 (plain_rn π a) (plain_rn π b) (plain_rn π c) (ready_rn hG d) (ready_rn hG e) (ready_rn hG f)
  | pm14 a b c d => intro π hG; exact .pm14 (plain_rn π a) (plain_rn π b) (ready_rn hG c) (ready_rn hG d)
  | pm13 a b c d => intro π hG; exact .pm13 (plain_rn π a) (plain_rn π b) (ready_rn hG c) (ready_rn hG d)
  | pm12 a b => intro π hG; exact .pm12 (plain_rn π a) (ready_rn hG b)
  | pm21 a b => intro π hG; exact .pm21 (plain_rn π a) (ready_rn hG b)
  | pm91 w hy hb =>
    intro π hG
    have := TraceW.pm91 (R := fun y _ => N ≤ y) (W := fun y => (∃ z, W z ∧ π z = y) ∨ N ≤ y)
      (.inl ⟨_, w, rfl⟩) (hG _ _ hy) (bodyAt_rn hG hb)
    show TraceW _ _ G _ (F.disj (F.neg (applyF (rn π) _)) (F.bind _ _ (applyF (under (rn π)) _)))
    rw [applyF_under_rn, rn_instantiate]; exact this
  | detach _ _ ih jh => intro π hG; exact .detach (ih π hG) (jh π hG)
  | fold e _ ih => intro π hG; exact .fold (expands_rn π e) (ih π hG)
  | foldLeft e _ ih => intro π hG; exact .foldLeft (expands_rn π e) (ih π hG)
  | context e _ ih => intro π hG; exact .context (atStep_rn π e) (ih π hG)
  | unfoldDef e r _ ih => intro π hG; exact .unfoldDef (atStep_rn π e) (ready_rn hG r) (ih π hG)
  | @generalize u y k hy ho _ _ ih =>
    intro π hG
    obtain ⟨y', hy'n, hy'G⟩ := sup y k hy (N + fMax (applyF (rn π) u))
    let π' : Nat → Nat := fun z => if z = y then y' else π z
    have hG' : ∀ z k', G z = some k' → G (π' z) = some k' := by
      intro z k' hz
      by_cases e : z = y
      · subst e; rw [hy] at hz; cases hz; simp [π', hy'G]
      · simp only [π', e, ite_false]; exact hG z k' hz
    have prem := wmono (R' := fun y _ => N ≤ y) (W' := fun y => (∃ z, W z ∧ π z = y) ∨ N ≤ y)
      (fun _ _ h => h) (fun w hw => by
        rcases hw with ⟨z, hz, e⟩ | h
        · by_cases hzy : z = y
          · right; subst hzy; simp only [π', ite_true] at e; omega
          · left; exact ⟨z, hz, by simpa [π', hzy] using e⟩
        · exact .inr h) (ih π' hG')
    have occ : Occurs y' (applyF (rn π') u) := by
      have := occurs_rn π' ho; simpa [π'] using this
    have safe : GenSafe π' y u := by
      intro z hz e
      by_cases hne : z = y
      · exact hne
      · have e1 : π' z = π z := by simp [π', hne]
        have e2 : π' y = y' := by simp [π']
        have lt := occurs_lt (occurs_rn π hz)
        rw [e1, e2] at e
        omega
    have step := TraceW.generalize hy'G occ (show N ≤ y' by omega) prem
    have eq1 : abstractF y' (applyF (rn π') u) = applyF (rn π') (abstractF y u) := by
      rw [rn_abstract_gen π' y u safe]; simp [π']
    have eq2 : applyF (rn π') (abstractF y u) = applyF (rn π) (abstractF y u) := by
      apply rn_congr
      intro z hz
      have := ((close_names z y u).mp hz).2
      simp [π', this]
    show TraceW _ _ G _ (F.bind _ _ (applyF (under (rn π)) (abstractF _ _)))
    rw [applyF_under_rn, ← eq2, ← eq1]; exact step
  | pm101 w hy hb =>
    intro π hG
    have := TraceW.pm101 (R := fun y _ => N ≤ y) (W := fun y => (∃ z, W z ∧ π z = y) ∨ N ≤ y)
      (.inl ⟨_, w, rfl⟩) (hG _ _ hy) (bodyAt_rn hG hb)
    show TraceW _ _ G _ (F.disj (F.neg (F.bind _ _ (applyF (under (rn π)) _))) (applyF (rn π) _))
    rw [applyF_under_rn, rn_instantiate]; exact this

theorem wfreshen {R : Nat → F → Prop} {W : Nat → Prop} {G : Ctx}
    (sup : ∀ y k, G y = some k → Supply G k) (N : Nat)
    {m : Method} {u : F} (d : TraceW R W G m u) :
    TraceW (fun y _ => N ≤ y) (fun y => W y ∨ N ≤ y) G m u := by
  have := wfreshen_rn sup N d id (fun _ _ h => h)
  rw [ContextMeta.rn_id] at this
  exact wmono (fun _ _ h => h) (fun y h => by
    rcases h with ⟨z, hz, e⟩ | h
    · left; exact e ▸ hz
    · exact .inr h) this

/-- **Witness-only substitution.** With a supply of every declared type, a
    recorded derivation is carried by every admissible substitution that fixes
    its recorded witnesses and every name at or beyond a bound N that also
    bounds the names in the images of the moved names. The generalization side conditions of
    `TraceW.subst` are discharged; only the witness condition remains. -/
theorem wsubst_fresh {R : Nat → F → Prop} {W : Nat → Prop} {G G' : Ctx} {σ : Nat → T}
    (sup : ∀ y k, G y = some k → Supply G k) (Ad : Admissible G G' σ)
    (hw : ∀ y, W y → σ y = free y) (N : Nat) (hfix : ∀ y, N ≤ y → σ y = free y)
    (hN : ∀ z y, σ z ≠ free z → FV y (σ z) → y < N)
    {m : Method} {u : F} (d : TraceW R W G m u) : Trace G' m (applyF (sb σ) u) := by
  refine TraceW.subst (R := fun y _ => N ≤ y) (W := fun y => W y ∨ N ≤ y) Ad
    (fun y h => h.elim (hw y) (hfix y)) (fun y _ h => ⟨hfix y h, fun z _ hz hf => ?_⟩) (wfreshen sup N d)
  by_cases e : σ z = free z
  · rw [e] at hf; exact hz hf
  · exact absurd (hN z y e hf) (by omega)

end M2.SectionB.IndRecord

#print axioms M2.SectionB.IndRecord.TraceI.toTrace
#print axioms M2.SectionB.IndRecord.TraceI.toTraceW
#print axioms M2.SectionB.IndRecord.TraceW.toTraceI
#print axioms M2.SectionB.IndRecord.traceI_iff
#print axioms M2.SectionB.IndRecord.wmono
#print axioms M2.SectionB.IndRecord.Trace.lift_finite
#print axioms M2.SectionB.IndRecord.lem_with
#print axioms M2.SectionB.IndRecord.record_not_determined
#print axioms M2.SectionB.IndRecord.TraceI.rename
#print axioms M2.SectionB.IndRecord.TraceI.subst
#print axioms M2.SectionB.IndRecord.capture_free_of_images
#print axioms M2.SectionB.IndRecord.TraceI.freshen_rn
#print axioms M2.SectionB.IndRecord.TraceI.freshen
#print axioms M2.SectionB.IndRecord.TraceI.subst_fresh
#print axioms M2.SectionB.IndRecord.wfreshen_rn
#print axioms M2.SectionB.IndRecord.wfreshen
#print axioms M2.SectionB.IndRecord.wsubst_fresh
