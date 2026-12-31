import Research.M2.SectionATransport

/-
CL-078 · Where the semantic results need inhabited types, and a correction:
the global step hypotheses used by earlier conditional results cannot hold.
Experimental, AI-drafted, pending review.
-/
namespace M2.SectionB.ISound
open T F Q Scope921 XScope GenX GenC Obs
open M2.TwoBinder M2.Soundness M2.ExpandsSemantics M2.ExistentialImport M2.TraceSoundness

/-! ## 1. The global step hypotheses are false at the test context

An existential over `ind → ind` is never witnessed (`no_function`), so ∗9·05
at that type is not an equivalence when the other disjunct is true. -/

theorem stepsHold_ctxO_false : ¬ StepsHold ctxO Nat := by
  intro hs
  have pl : Plain (Af 3 4) := by pl
  have e := hs (AtStep.root (Expands.d05 (a := .arr .ind .ind) (p := Af 3 4) pl))
    (σO (fun _ _ => True) (fun _ _ => True)) (σO_models _ _) (fun _ => .obj 0)
  have lhs : evalF (σO (fun _ _ => True) (fun _ _ => True))
      (disj (.bind exist (.arr .ind .ind) (Af 3 4)) (Af 3 4)) (fun _ => .obj 0) :=
    .inr ((evalA (by decide) (by decide) _).mpr True.intro)
  obtain ⟨v, hv, _⟩ := e.mp lhs
  exact no_function Nat ⟨v, hv⟩

theorem xstepsHold_ctxO_false : ¬ XStepsHold ctxO Nat := fun hs =>
  stepsHold_ctxO_false (fun e σ m ρ => hs (.base e) σ m ρ)

/-- So the conditional non-derivability results of #135 and #137, and the
    semantic corollary `pm921_general_valid` of #138, are vacuous at `ctxO`:
    their step hypothesis is refutable. Shown here for #135's first result. -/
theorem instance_not_derivable_vacuous : ¬ StepsHold ctxO Nat := stepsHold_ctxO_false

/-! ## 2. Localized: a step is an equivalence when its existentials are over individuals -/

/-- Existential binders are over individuals. -/
def ExInd : F → Prop
  | .atom _ => True
  | .neg p => ExInd p
  | .disj p r => ExInd p ∧ ExInd r
  | .bind univ _ p => ExInd p
  | .bind exist a p => a = .ind ∧ ExInd p

theorem exw_of_exInd {α : Type} (w : Witnessed (α := α) .ind) {u : F} (h : ExInd u) :
    ExW (α := α) u := by
  induction u with
  | atom => exact True.intro
  | neg _ ih => exact ih h
  | disj _ _ ih jh => exact ⟨ih h.1, jh h.2⟩
  | bind q a _ ih =>
    cases q with
    | univ => exact ih h
    | exist => exact ⟨h.1 ▸ w, ih h.2⟩

/-- Every extended step whose existentials range over individuals is an
    equivalence over any domain with an individual. -/
theorem xatstep_ind {α : Type} (w : Witnessed (α := α) .ind) {u v : F} (e : XAtStep u v)
    (h : ExInd u) : ∀ σ ρ : Nat → Val α, evalF σ u ρ ↔ evalF σ v ρ :=
  xatstep_iff e (exw_of_exInd w h)

theorem nat_ind : Witnessed (α := Nat) .ind := ⟨.obj 0, .obj 0⟩

/-! ## 3. Which steps need inhabitation at all

Universal extraction needs none (`ext03_iff`, `ext04_iff` take no witness).
Existential extraction does (`ext05_empty`, #136). -/

theorem ext03_empty_ok (σ ρ : Nat → Val Empty) (p r : F) :
    evalF σ (disj (.bind univ .ind p) r) ρ ↔ evalF σ (.bind univ .ind (disj p (shift r))) ρ :=
  ext03_iff σ ρ .ind p r

/-! ## 4. The statements themselves are valid in every model, empty ones included

These are semantic facts about the statements, proved directly. They do not
go through the derivations, and they are not claims about the derivations. -/

theorem pm921_valid {α : Type} (σ ρ : Nat → Val α) (u v : F) :
    evalF σ (GenX.mono921 u v) ρ := by
  show ¬ (∀ x, Realizes .ind x → (¬ evalF σ u (consV x ρ) ∨ evalF σ v (consV x ρ))) ∨
    (¬ (∀ x, Realizes .ind x → evalF σ u (consV x ρ)) ∨ ∀ x, Realizes .ind x → evalF σ v (consV x ρ))
  by_cases h1 : ∀ x, Realizes .ind x → (¬ evalF σ u (consV x ρ) ∨ evalF σ v (consV x ρ))
  · by_cases h2 : ∀ x, Realizes .ind x → evalF σ u (consV x ρ)
    · exact .inr (.inr fun x hx => (h1 x hx).resolve_left (fun n => n (h2 x hx)))
    · exact .inr (.inl h2)
  · exact .inl h1

theorem con_valid {α : Type} (σ ρ : Nat → Val α) (Z : F) :
    evalF σ (impliesF (disj Z Z) Z) ρ := by
  show ¬ (evalF σ Z ρ ∨ evalF σ Z ρ) ∨ evalF σ Z ρ
  by_cases h : evalF σ Z ρ
  · exact .inr h
  · exact .inl fun k => k.elim h h

/-- In particular ∗9·21 holds over the empty domain, although its derivation
    (#138) passes through ∗9·05, which fails there. The derivation is not the
    reason the statement is true. -/
theorem pm921_valid_empty (σ ρ : Nat → Val Empty) (u v : F) : evalF σ (GenX.mono921 u v) ρ :=
  pm921_valid σ ρ u v

/-! ## 5. Removing the restriction to individuals, given names of every type

`IndOnly` is used in #138 only to know the type of the fresh name. With a
supply of fresh names of every type, ∗2·1 holds without it. This is evidence
that the condition belongs to the proof technique; the stronger supply is a
real hypothesis, not a weakening. -/

section Typed
variable {G : Ctx}

def SupplyAll (G : Ctx) := ∀ (k : Ty) (p : F), ∃ z, G z = some k ∧ ¬ Occurs z p

structure GoodT (u : F) : Prop where
  adm : Adm u
  nonvac : NonVac u

theorem estep_goodT {u w : F} (e : EStep u w) (h : GoodT u) : GoodT w := by
  induction e with
  | d01 => exact ⟨h.adm, h.nonvac⟩
  | d02 => exact ⟨h.adm, h.nonvac⟩
  | e03 => exact ⟨⟨h.adm.1, adm_apply h.adm.2 plainAct_weak⟩,
      ⟨.inl h.nonvac.1.1, h.nonvac.1.2, nonvac_apply h.nonvac.2 _⟩⟩
  | e04 => exact ⟨⟨adm_apply h.adm.1 plainAct_weak, h.adm.2⟩,
      ⟨.inr h.nonvac.2.1, nonvac_apply h.nonvac.1 _, h.nonvac.2.2⟩⟩
  | e05 => exact ⟨⟨h.adm.1, adm_apply h.adm.2 plainAct_weak⟩,
      ⟨.inl h.nonvac.1.1, h.nonvac.1.2, nonvac_apply h.nonvac.2 _⟩⟩
  | e06 => exact ⟨⟨adm_apply h.adm.1 plainAct_weak, h.adm.2⟩,
      ⟨.inr h.nonvac.2.1, nonvac_apply h.nonvac.1 _, h.nonvac.2.2⟩⟩
  | negative _ ih =>
    have k := ih ⟨h.adm, h.nonvac⟩
    exact ⟨k.adm, k.nonvac⟩
  | left _ ih =>
    have k := ih ⟨h.adm.1, h.nonvac.1⟩
    exact ⟨⟨k.adm, h.adm.2⟩, ⟨k.nonvac, h.nonvac.2⟩⟩
  | right _ ih =>
    have k := ih ⟨h.adm.2, h.nonvac.2⟩
    exact ⟨⟨h.adm.1, k.adm⟩, ⟨h.nonvac.1, k.nonvac⟩⟩

theorem esteps_allT {u w : F} (s : ESteps u w) (hr : Ready G u) (hg : GoodT u) :
    Ready G w ∧ GoodT w ∧ qc w = qc u := by
  induction s with
  | refl => exact ⟨hr, hg, rfl⟩
  | step e _ ih =>
    obtain ⟨t, sc⟩ := estep_ready e hr.1 hr.2
    obtain ⟨r', g', q'⟩ := ih ⟨t, sc⟩ (estep_goodT e hg)
    exact ⟨r', g', q'.trans (estep_qc e)⟩

theorem goodT_open {q : Q} {a : Ty} {W : F} (h : GoodT (.bind q a W)) (z : Nat) :
    GoodT (instantiateF (free z) W) :=
  ⟨adm_apply (s := openA (free z)) (show Adm W from h.adm) (plainAct_open z), nonvac_apply h.nonvac.2 _⟩

/-- ∗2·1 at a universal formula from ∗2·1 at a fresh instance of its body. -/
theorem id_univT {W : F} {z : Nat} (hz : G z = some a) (fresh : ¬ Occurs z W)
    (uses : GenX.Uses 0 W) (hW : BodyAt G a W)
    (ih : XTrace G (impliesF (instantiateF (free z) W) (instantiateF (free z) W))) :
    XTrace G (impliesF (.bind univ a W) (.bind univ a W)) := by
  let Wz := instantiateF (free z) W
  have rz : Ready G Wz := pm915_open hW (Has.var hz) True.intro
  have l2 := Trace.pm91 hz (body_shift hW rz)
  change Trace G .original (impliesF (disj (.neg Wz) (instantiateF (free z) (shift Wz)))
    (.bind exist a (disj (.neg W) (shift Wz)))) at l2
  rw [open_shift] at l2
  have l3 := XTrace.detach ih (.base l2)
  have occ : Occurs z (.bind exist a (disj (.neg W) (shift Wz))) :=
    .inr ((kept (weak_tracks z) Wz).mpr (occurs_open uses z))
  have l4 := XTrace.generalize hz occ l3
  have e : abstractF z (.bind exist a (disj (.neg W) (shift Wz))) =
      .bind exist a (disj (insertOuter (.neg W)) (shift W)) := by
    show F.bind exist a (disj (.neg (applyF (under (closeA z)) W))
      (applyF (under (closeA z)) (applyF weak Wz))) = _
    rw [close_fresh_under fresh, close_shift_under]
    show F.bind exist a (disj _ (shift (abstractF z Wz))) = _
    rw [close_open_fresh fresh]
    rfl
  change XTrace G (.bind univ a (abstractF z (.bind exist a (disj (.neg W) (shift Wz))))) at l4
  rw [e] at l4
  exact .context (.left (.base (.root .d01))) (.context (.base (.root .d08)) l4)

/-- ∗2·1 at an existential formula from ∗2·1 at a fresh instance of its body. -/
theorem id_existT {W : F} {z : Nat} (hz : G z = some a) (fresh : ¬ Occurs z W)
    (uses : GenX.Uses 0 W) (hW : BodyAt G a W)
    (ih : XTrace G (impliesF (instantiateF (free z) W) (instantiateF (free z) W))) :
    XTrace G (impliesF (.bind exist a W) (.bind exist a W)) := by
  let Wz := instantiateF (free z) W
  have rz : Ready G Wz := pm915_open hW (Has.var hz) True.intro
  have l2 := Trace.pm91 hz (body_shift' hW rz)
  change Trace G .original (impliesF (disj (instantiateF (free z) (shift (.neg Wz))) Wz)
    (.bind exist a (disj (shift (.neg Wz)) W))) at l2
  rw [open_shift] at l2
  have l3 := XTrace.detach ih (.base l2)
  have occ : Occurs z (.bind exist a (disj (shift (.neg Wz)) W)) :=
    .inl ((kept (weak_tracks z) (.neg Wz)).mpr (occurs_open uses z))
  have l4 := XTrace.generalize hz occ l3
  have e : abstractF z (.bind exist a (disj (shift (.neg Wz)) W)) =
      .bind exist a (disj (shift (.neg W)) (insertOuter W)) := by
    show F.bind exist a (disj (applyF (under (closeA z)) (applyF weak (.neg Wz)))
      (applyF (under (closeA z)) W)) = _
    rw [close_fresh_under fresh, close_shift_under]
    show F.bind exist a (disj (shift (.neg (abstractF z Wz))) _) = _
    rw [close_open_fresh fresh]
  change XTrace G (.bind univ a (abstractF z (.bind exist a (disj (shift (.neg Wz)) W)))) at l4
  rw [e] at l4
  exact .context (.left (.base (.root .d02))) (.context (.base (.root .d07)) l4)

/-- **∗2·1 at every admissible formula.** -/
theorem id_generalT (sup : SupplyAll G) : ∀ n (Z : F), qc Z ≤ n → Ready G Z → GoodT Z →
    XTrace G (impliesF Z Z) := by
  intro n
  induction n with
  | zero =>
    intro Z h0 hr hg
    exact .base (.pm21 (plain_of (Nat.le_zero.mp h0) hg.adm) hr)
  | succ n ih =>
    intro Z hn hr hg
    cases Nat.eq_zero_or_pos (qc Z) with
    | inl h0 => exact .base (.pm21 (plain_of h0 hg.adm) hr)
    | inr hpos =>
      obtain ⟨q, a, W, s⟩ := extract Z hpos
      obtain ⟨rB, gB, qB⟩ := esteps_allT s hr hg
      refine of_steps s.id ?_
      obtain ⟨z, hz, fresh⟩ := sup a W
      have hW : BodyAt G a W := ⟨rB.1, rB.2⟩
      have rz : Ready G (instantiateF (free z) W) := pm915_open hW (Has.var hz) True.intro
      have qz : qc (instantiateF (free z) W) ≤ n := by
        rw [qc_apply]
        have : qc W + 1 ≤ n + 1 := by
          have e : qc W + 1 = qc Z := qB
          rw [e]; exact hn
        exact Nat.le_of_succ_le_succ this
      have ihz := ih _ qz rz (goodT_open gB z)
      cases q with
      | univ => exact id_univT hz fresh gB.nonvac.1 hW ihz
      | exist => exact id_existT hz fresh gB.nonvac.1 hW ihz


end Typed

/-! ## 6. Without any name, no quantifier can be derived

Evidence that some name supply is required by the calculus itself: in the
empty context every derivable formula is quantifier-free, so ∗9·21 is not
derivable, though it is valid (`pm921_valid`). -/

def NoBind : F → Prop
  | .atom _ => True
  | .neg p => NoBind p
  | .disj p r => NoBind p ∧ NoBind r
  | .bind _ _ _ => False

theorem plain_noBind {p : F} (h : Plain p) : NoBind p := by
  induction p with
  | atom => exact True.intro
  | neg _ ih => exact ih h
  | disj _ _ ih jh => exact ⟨ih h.1, jh h.2⟩
  | bind => exact h.elim

theorem expands_target {u w : F} (e : Expands u w) : ¬ NoBind w := by
  cases e <;> exact id

theorem expands_source {u w : F} (e : Expands u w) : ¬ NoBind u := by
  cases e with
  | d01 => exact id
  | d02 => exact id
  | d03 => exact fun h => h.1
  | d04 => exact fun h => h.2
  | d05 => exact fun h => h.1
  | d06 => exact fun h => h.2
  | d07 => exact fun h => h.1
  | d08 => exact fun h => h.1

theorem atstep_target {u w : F} (e : AtStep u w) : ¬ NoBind w := by
  induction e with
  | root d => exact expands_target d
  | bothUniv => exact id
  | bothExist => exact id
  | negative _ ih => exact ih
  | left _ ih => exact fun h => ih h.1
  | right _ ih => exact fun h => ih h.2
  | binder => exact id

theorem atstep_source {u w : F} (e : AtStep u w) : ¬ NoBind u := by
  induction e with
  | root d => exact expands_source d
  | bothUniv => exact fun h => h.1
  | bothExist => exact fun h => h.1
  | negative _ ih => exact ih
  | left _ ih => exact fun h => ih h.1
  | right _ ih => exact fun h => ih h.2
  | binder => exact id

theorem xatstep_target {u w : F} (e : XAtStep u w) : ¬ NoBind w := by
  induction e with
  | base e => exact atstep_target e
  | ext03 => exact id
  | ext04 => exact id
  | ext05 => exact id
  | ext06 => exact id
  | negative _ ih => exact ih
  | left _ ih => exact fun h => ih h.1
  | right _ ih => exact fun h => ih h.2
  | binder => exact id

abbrev emptyCtx : Ctx := fun _ => none

theorem empty_none {y : Nat} {k : Ty} (h : emptyCtx y = some k) : False := by
  have h' : (none : Option Ty) = some k := h
  cases h'

theorem trace_empty {m : Method} {u : F} (d : Trace emptyCtx m u) : NoBind u := by
  induction d with
  | pm911 fit => exact (empty_none fit.leftTy).elim
  | pm16 a b c => exact ⟨⟨plain_noBind b, plain_noBind c⟩, ⟨⟨plain_noBind a, plain_noBind b⟩,
      ⟨plain_noBind a, plain_noBind c⟩⟩⟩
  | pm15 a b c => exact ⟨⟨plain_noBind a, plain_noBind b, plain_noBind c⟩,
      plain_noBind b, plain_noBind a, plain_noBind c⟩
  | pm14 a b => exact ⟨⟨plain_noBind a, plain_noBind b⟩, plain_noBind b, plain_noBind a⟩
  | pm13 a b => exact ⟨plain_noBind b, plain_noBind a, plain_noBind b⟩
  | pm12 a => exact ⟨⟨plain_noBind a, plain_noBind a⟩, plain_noBind a⟩
  | pm21 a => exact ⟨plain_noBind a, plain_noBind a⟩
  | pm91 hy => exact (empty_none hy).elim
  | detach _ _ _ jh => exact jh.2
  | fold e _ ih => exact absurd ih (expands_target e)
  | foldLeft e _ ih => exact absurd ih.1 (expands_target e)
  | context e _ ih => exact absurd ih (atstep_target e)
  | unfoldDef e _ _ ih => exact absurd ih (atstep_source e)
  | generalize hy => exact (empty_none hy).elim
  | pm101 hy => exact (empty_none hy).elim

theorem xtrace_empty {u : F} (d : XTrace emptyCtx u) : NoBind u := by
  induction d with
  | base d => exact trace_empty d
  | context e _ ih => exact absurd ih (xatstep_target e)
  | detach _ _ _ jh => exact jh.2
  | generalize hy => exact (empty_none hy).elim

/-- ∗9·21 is valid but not derivable when there are no names. -/
theorem pm921_needs_names (u v : F) : ¬ XTrace emptyCtx (GenX.mono921 u v) :=
  fun d => (xtrace_empty d).2.2

end M2.SectionB.ISound

#print axioms M2.SectionB.ISound.stepsHold_ctxO_false
#print axioms M2.SectionB.ISound.xstepsHold_ctxO_false
#print axioms M2.SectionB.ISound.exw_of_exInd
#print axioms M2.SectionB.ISound.xatstep_ind
#print axioms M2.SectionB.ISound.ext03_empty_ok
#print axioms M2.SectionB.ISound.pm921_valid
#print axioms M2.SectionB.ISound.con_valid
#print axioms M2.SectionB.ISound.pm921_valid_empty
#print axioms M2.SectionB.ISound.id_generalT
#print axioms M2.SectionB.ISound.trace_empty
#print axioms M2.SectionB.ISound.xtrace_empty
#print axioms M2.SectionB.ISound.pm921_needs_names
