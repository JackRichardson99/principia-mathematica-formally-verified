import Research.M2.Generalized911

/-
CL-091 · Soundness of generalized ∗9·11 under the supported interpretation.
Experimental, AI-drafted, pending review by Codex.

`GTraceS` is `XTraceS` (#144) with the `g911` constructor. Its soundness
theorem `gsoundS` has two hypotheses, an inhabitant of the domain and a model
of the context, and both are met below by real models. It does not use the
global step hypothesis `StepsHold` or `XStepsHold`. Full `GTrace` contains
`Trace` and so is unsound, like `Trace` (`trace_unsound`, #144).
-/
namespace M2.SectionB.G911S
open T F Q Scope921 XScope GenX GenC GenP SupS G911X Obs
open M2.TwoBinder M2.Soundness M2.ExpandsSemantics M2.ExistentialImport M2.TraceSoundness

inductive GTraceS (G : Ctx) : F → Prop where
  | base {u : F} : XTraceS G u → GTraceS G u
  | context {u w : F} : XAtStep u w → exS u = true → GTraceS G w → GTraceS G u
  | detach {u w : F} : GTraceS G u → GTraceS G (impliesF u w) → GTraceS G w
  | generalize {u : F} {y : Nat} {k : Ty} : G y = some k → Occurs y u → GTraceS G u →
      GTraceS G (generalizeF y k u)
  | g911 {W : F} {a b : Nat} : BodyAt G .ind W → Good (ex W) →
      G a = some .ind → G b = some .ind → a ≠ b → ¬ Occurs a W → ¬ Occurs b W →
      GTraceS G (impliesF (disj (instantiateF (free a) W) (instantiateF (free b) W)) (ex W))

theorem GTraceS.toG {G : Ctx} {u : F} (d : GTraceS G u) : GTrace G u := by
  induction d with
  | base d => exact .ofX d.toX
  | context e _ _ ih => exact .context e ih
  | detach _ _ ih jh => exact .detach ih jh
  | generalize hy occ _ ih => exact .generalize hy occ ih
  | g911 hW gE ha hb ne fa fb => exact .g911 hW gE ha hb ne fa fb

/-- The generalized primitive is valid in every model: each disjunct implies
    the existential by ∗9·1, whose soundness is part of `soundS`. -/
theorem g911_valid {G : Ctx} {α : Type} (x : α) {W : F} {a b : Nat} (hW : BodyAt G .ind W)
    (ha : G a = some .ind) (hb : G b = some .ind) (σ : Nat → Val α) (m : Models G σ)
    (ρ : Nat → Val α) :
    evalF σ (impliesF (disj (instantiateF (free a) W) (instantiateF (free b) W)) (ex W)) ρ := by
  have e1 := soundS x (TraceS.pm91 ha hW) σ m ρ
  have e2 := soundS x (TraceS.pm91 hb hW) σ m ρ
  exact (Classical.em (evalF σ (ex W) ρ)).elim Or.inr fun h => Or.inl fun hab =>
    hab.elim (fun h1 => h (e1.resolve_left fun n => n h1))
      (fun h2 => h (e2.resolve_left fun n => n h2))

theorem gsoundS {G : Ctx} {u : F} {α : Type} (x : α) (d : GTraceS G u) :
    ∀ σ : Nat → Val α, Models G σ → ∀ ρ, evalF σ u ρ := by
  induction d with
  | base d => exact xsoundS x d
  | context e hs _ ih => exact fun σ m ρ => (xatstep_iff e (exw_of_exS x hs) σ ρ).mpr (ih σ m ρ)
  | detach _ _ ih jh => exact fun σ m ρ => (jh σ m ρ).resolve_left (fun n => n (ih σ m ρ))
  | generalize hy _ _ ih =>
    exact fun σ m ρ => (generalize_iff σ ρ _ _ _).mpr fun v hv => ih _ (update_models m hy hv) ρ
  | g911 hW _ ha hb _ _ _ => exact g911_valid x hW ha hb

/-! ## Representative instances and models -/

/-- A nested existential body: `φx = (∃w).A(x, w)`. -/
abbrev Wn : F := ex (A (bound 1) (bound 0))
/-- A mixed body: `φx = (y)(∃w).A(x, w) ∨ A(y, x)`. -/
abbrev Wm : F := every (ex (disj (A (bound 2) (bound 0)) (A (bound 1) (bound 2))))

abbrev instN : F := impliesF (disj (instantiateF (free 20) Wn) (instantiateF (free 21) Wn)) (ex Wn)
abbrev instM : F := impliesF (disj (instantiateF (free 20) Wm) (instantiateF (free 21) Wm)) (ex Wm)

theorem instN_derived : GTraceS ctxO instN :=
  .g911 (by unfold BodyAt; rd) (goodB_ok rfl) rfl rfl (by decide)
    (fresh_of_bnd (by decide)) (fresh_of_bnd (by decide))

theorem instM_derived : GTraceS ctxO instM :=
  .g911 (by unfold BodyAt; rd) (goodB_ok rfl) rfl rfl (by decide)
    (fresh_of_bnd (by decide)) (fresh_of_bnd (by decide))

/-- Non-vacuity: `gsoundS` applied in a one-individual model and in a
    two-individual model, to the nested and to the mixed instance. -/
theorem gsoundS_nonvacuous :
    (∃ σ : Nat → Val Unit, Models ctxO σ ∧ ∀ ρ, evalF σ instN ρ) ∧
    (∃ σ : Nat → Val Bool, Models ctxO σ ∧ ∀ ρ, evalF σ instN ρ) ∧
    (∃ σ : Nat → Val Unit, Models ctxO σ ∧ ∀ ρ, evalF σ instM ρ) ∧
    (∃ σ : Nat → Val Bool, Models ctxO σ ∧ ∀ ρ, evalF σ instM ρ) ∧
    (∃ σ : Nat → Val Nat, Models ctxO σ ∧ ∀ ρ, evalF σ instM ρ) :=
  ⟨⟨σ1, σ1_models, gsoundS () instN_derived σ1 σ1_models⟩,
   ⟨σ2, σ2_models, gsoundS true instN_derived σ2 σ2_models⟩,
   ⟨σ1, σ1_models, gsoundS () instM_derived σ1 σ1_models⟩,
   ⟨σ2, σ2_models, gsoundS true instM_derived σ2 σ2_models⟩,
   ⟨_, σO_models (fun _ _ => True) (fun _ _ => True),
     gsoundS (0 : Nat) instM_derived _ (σO_models (fun _ _ => True) (fun _ _ => True))⟩⟩

/-- Empty-domain control: no model of `ctxO` has an empty domain, so the
    inhabitant hypothesis of `gsoundS` costs nothing for this context. -/
theorem ctxO_no_empty_model (σ : Nat → Val Empty) : ¬ Models ctxO σ := fun m =>
  no_individual ⟨σ 0, m 0 _ rfl⟩

/-- The unsound derivation of #144 is still excluded: `GTraceS` adds only
    `g911`, whose instances are valid, and the unsupported context step stays
    outside. -/
theorem unsound_still_excluded : Trace ctxO .original badF ∧
    exS (impliesF (instantiateF (free 3) bU) (ex bU)) = false :=
  ⟨Cert.control_unsound_derivation.1, Cert.control_unsound_derivation.2.1⟩

end M2.SectionB.G911S

#print axioms M2.SectionB.G911S.GTraceS.toG
#print axioms M2.SectionB.G911S.g911_valid
#print axioms M2.SectionB.G911S.gsoundS
#print axioms M2.SectionB.G911S.instN_derived
#print axioms M2.SectionB.G911S.instM_derived
#print axioms M2.SectionB.G911S.gsoundS_nonvacuous
#print axioms M2.SectionB.G911S.ctxO_no_empty_model
#print axioms M2.SectionB.G911S.unsound_still_excluded
