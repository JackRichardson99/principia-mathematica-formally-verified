import Research.M2.RenameGen

/-
CL-148, CL-149 · Context structure for `Trace`, and where the fresh-name
supply of `Trace.rename_any` comes from. Experimental status: AI-drafted,
pending review by Codex.

Proved here, for the unchanged calculus `Trace`:

* `weaken`: a trace stays a trace in any larger context (extension).
* `permute`: and along any bijection, or injection, of names (from #162).
* `agree`: two contexts that agree on every name declared in the first give
  the same traces (a corollary of `weaken`).
* `strengthen_of_supply`: a trace in a larger context of a formula whose names
  are declared in the smaller one is a trace in the smaller one, *when the
  smaller context has an unbounded supply of names of every type the larger
  one declares*. Unused declarations can then be removed.
* `rename_via_extension`: the supply that `rename_any` asks of the target can
  be moved to a temporary extension, provided traces can be strengthened back
  from that extension. So the fresh-name question is exactly a strengthening
  question.
* The candidate counterexample (`Candidate`): with one individual name, the
  identified instance of a two-name derivation is not obtainable by the only
  route that the proof of `rename_any` would use. Its non-derivability is
  *not* proved, and nothing here claims that the supply is necessary.
-/
namespace M2.SectionB.ContextMeta
open T F Q Rename9 RenameGen

theorem rn_id_act (t : T) : act (rn id) t = t := by
  induction t with
  | free => rfl
  | bound => rfl
  | app f a ih jh => exact congrArg₂ app ih jh
  | all k t ih =>
    show all k (act (under (rn id)) t) = all k t
    rw [act_under_rn, ih]

theorem rn_id (u : F) : applyF (rn id) u = u := by
  induction u with
  | atom t => exact congrArg F.atom (rn_id_act t)
  | neg _ ih => exact congrArg F.neg ih
  | disj _ _ ih jh => show F.disj _ _ = F.disj _ _; rw [ih, jh]
  | bind q k _ ih =>
    show F.bind q k (applyF (under (rn id)) _) = _
    rw [applyF_under_rn, ih]

/-- G' extends G: every name declared in G is declared in G' with the same type. -/
def Extends (G G' : Ctx) : Prop := ∀ y k, G y = some k → G' y = some k

/-! ## Weakening, permutation, agreement -/

theorem weaken {G G' : Ctx} (h : Extends G G') {m : Method} {u : F}
    (d : Trace G m u) : Trace G' m u := by
  have := Trace.rename (π := id) (fun _ _ e => e) h d
  rwa [rn_id] at this

theorem permute {G G' : Ctx} {π : Nat → Nat} (inj : ∀ a b, π a = π b → a = b)
    (h : ∀ y k, G y = some k → G' (π y) = some k) {m : Method} {u : F}
    (d : Trace G m u) : Trace G' m (applyF (rn π) u) := Trace.rename inj h d

theorem agree {G G' : Ctx} (h : ∀ y, G y ≠ none → G' y = G y) {m : Method} {u : F}
    (d : Trace G m u) : Trace G' m u :=
  weaken (fun y k e => by rw [h y (by rw [e]; exact Option.some_ne_none k), e]) d

/-! ## Strengthening, given a supply in the smaller context -/

/-- **Strengthening.** If G ⊆ G'', the names of u are declared in G, every type
    declared in G'' has an unbounded supply in G, then a trace of u in G'' is a
    trace of u in G. -/
theorem strengthen_of_supply {G G'' : Ctx} (ext : Extends G G'')
    (supply : ∀ y k, G'' y = some k → Supply G k)
    {m : Method} {u : F} (occ : ∀ y, Occurs y u → G y ≠ none)
    (d : Trace G'' m u) : Trace G m u := by
  classical
  let rep : Ty → Nat := fun k => if h : Supply G k then Classical.choose (h 0) else 0
  have rep_spec : ∀ k, Supply G k → G (rep k) = some k := by
    intro k h
    simp only [rep, h, dite_true]
    exact (Classical.choose_spec (h 0)).2
  let π : Nat → Nat := fun y =>
    if G y = none then (match G'' y with | some k => rep k | none => y) else y
  have hG : ∀ y k, G'' y = some k → G (π y) = some k := by
    intro y k e
    by_cases hy : G y = none
    · have : π y = rep k := by simp only [π, hy, e, ite_true]
      rw [this]; exact rep_spec k (supply y k e)
    · obtain ⟨k', e'⟩ := Option.ne_none_iff_exists'.mp hy
      have := ext y k' e'
      rw [e] at this; cases this
      have : π y = y := by simp only [π, hy, ite_false]
      rw [this]; exact e'
  have t := Trace.rename_any (fun y k e => supply y k e) d π hG
  have eq : applyF (rn π) u = u := by
    rw [← rn_id u]; rw [rn_comp]
    apply rn_congr
    intro y hy
    have := occ y hy
    simp [π, this]
  rwa [eq] at t

/-- Removing declarations that a trace's formula does not use, when the
    remaining context still has a supply of each type. -/
theorem remove_unused {G G'' : Ctx} (ext : Extends G G'')
    (supply : ∀ y k, G'' y = some k → Supply G k)
    {m : Method} {u : F} (occ : ∀ y, Occurs y u → G y ≠ none) :
    Trace G'' m u ↔ Trace G m u :=
  ⟨strengthen_of_supply ext supply occ, weaken ext⟩

/-! ## The fresh-name supply is a strengthening question -/

/-- **Reduction.** To rename along π into G', a supply in a temporary extension
    G'' is enough, provided traces in G'' of formulas over G'-names can be
    strengthened back to G'. -/
theorem rename_via_extension {G G' G'' : Ctx} {π : Nat → Nat}
    (ext : Extends G' G'') (supply : ∀ y k, G y = some k → Supply G'' k)
    (strengthen : ∀ (m : Method) (v : F), (∀ y, Occurs y v → G' y ≠ none) →
      Trace G'' m v → Trace G' m v)
    (hG : ∀ y k, G y = some k → G' (π y) = some k) {m : Method} {u : F}
    (occ : ∀ y, Occurs y (applyF (rn π) u) → G' y ≠ none)
    (d : Trace G m u) : Trace G' m (applyF (rn π) u) :=
  strengthen m _ occ (Trace.rename_any supply d π (fun y k e => ext _ _ (hG y k e)))

/-- `rename_any` is the case where G' itself has the supply (take G'' = G'). -/
theorem rename_any_again {G G' : Ctx} {π : Nat → Nat}
    (supply : ∀ y k, G y = some k → Supply G' k)
    (hG : ∀ y k, G y = some k → G' (π y) = some k) {m : Method} {u : F}
    (occ : ∀ y, Occurs y (applyF (rn π) u) → G' y ≠ none)
    (d : Trace G m u) : Trace G' m (applyF (rn π) u) :=
  rename_via_extension (G'' := G') (fun _ _ e => e) supply (fun _ _ _ t => t) hG occ d

/-! ## Freshness localized to the recorded generalization steps -/

/-- **Localized supply.** For a recorded derivation, a supply is needed only for
    the types of the names that are actually generalized (recorded in R). -/
theorem TraceR.rename_local {R : Nat → F → Prop} {G G' : Ctx}
    (supply : ∀ y u, R y u → ∀ k, G y = some k → Supply G' k) {m : Method} {u : F}
    (d : TraceR R G m u) : ∀ (π : Nat → Nat), (∀ y k, G y = some k → G' (π y) = some k) →
      Trace G' m (applyF (rn π) u) := by
  induction d with
  | pm911 f =>
    intro π hG
    show Trace G' _ (F.disj (F.neg _) (F.bind _ _ (applyF (under (rn π)) _)))
    rw [applyF_under_rn]; exact .pm911 (fits911_rn hG f)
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
    have := Trace.pm91 (G := G') (hG _ _ hy) (bodyAt_rn hG hb)
    show Trace G' _ (F.disj (F.neg (applyF (rn π) _)) (F.bind _ _ (applyF (under (rn π)) _)))
    rw [applyF_under_rn, rn_instantiate]; exact this
  | detach _ _ ih jh => intro π hG; exact .detach (ih π hG) (jh π hG)
  | fold e _ ih => intro π hG; exact .fold (expands_rn π e) (ih π hG)
  | foldLeft e _ ih => intro π hG; exact .foldLeft (expands_rn π e) (ih π hG)
  | context e _ ih => intro π hG; exact .context (atStep_rn π e) (ih π hG)
  | unfoldDef e r _ ih => intro π hG; exact .unfoldDef (atStep_rn π e) (ready_rn hG r) (ih π hG)
  | @generalize u y k hy ho hr _ ih =>
    intro π hG
    obtain ⟨y', hy'n, hy'G⟩ := supply y u hr k hy (fMax (applyF (rn π) u))
    let π' : Nat → Nat := fun z => if z = y then y' else π z
    have hG' : ∀ z k', G z = some k' → G' (π' z) = some k' := by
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
    have step := Trace.generalize hy'G occ prem
    have eq1 : abstractF y' (applyF (rn π') u) = applyF (rn π') (abstractF y u) := by
      rw [rn_abstract_gen π' y u safe]; simp [π']
    have eq2 : applyF (rn π') (abstractF y u) = applyF (rn π) (abstractF y u) := by
      apply rn_congr
      intro z hz
      have := ((close_names z y u).mp hz).2
      simp [π', this]
    show Trace G' _ (F.bind _ _ (applyF (under (rn π)) (abstractF _ _)))
    rw [applyF_under_rn, ← eq2, ← eq1]; exact step
  | pm101 hy hb =>
    intro π hG
    have := Trace.pm101 (G := G') (hG _ _ hy) (bodyAt_rn hG hb)
    show Trace G' _ (F.disj (F.neg (F.bind _ _ (applyF (under (rn π)) _))) (applyF (rn π) _))
    rw [applyF_under_rn, rn_instantiate]; exact this

/-- A derivation that generalizes nothing renames along any type-preserving map,
    with no supply at all. -/
theorem rename_without_generalization {G G' : Ctx} {m : Method} {u : F}
    (d : TraceR (fun _ _ => False) G m u) (π : Nat → Nat)
    (hG : ∀ y k, G y = some k → G' (π y) = some k) : Trace G' m (applyF (rn π) u) :=
  TraceR.rename_local (fun _ _ h => h.elim) d π hG

/-! ## A candidate counterexample (not settled) -/

namespace Candidate

/-- Individual names 0 and 1, and a binary relation name 3. -/
def two : Ctx
  | 0 => some .ind | 1 => some .ind | 3 => some (.arr .ind (.arr .ind .prop)) | _ => none

/-- Only the individual name 0, and the relation name 3. -/
def one : Ctx
  | 0 => some .ind | 3 => some (.arr .ind (.arr .ind .prop)) | _ => none

abbrev R (a b : T) : F := .atom (app (app (free 3) a) b)
abbrev lem (a b : T) : F := disj (.neg (R a b)) (R a b)

/-- In `two`: (y). ∼R(0, y) ∨ R(0, y), by ∗2·1 and generalization over 1. -/
theorem source : Trace two .original (generalizeF 1 .ind (lem (free 0) (free 1))) := by
  have r : Ready two (R (free 0) (free 1)) :=
    ⟨Has.ap (Has.ap (Has.var rfl) (Has.var rfl)) (Has.var rfl), ⟨⟨trivial, trivial⟩, trivial⟩⟩
  exact Trace.generalize rfl (Or.inr (Or.inr rfl)) (Trace.pm21 ⟨⟨trivial, trivial⟩, trivial⟩ r)

/-- Identifying 0 and 1 is type-preserving into `one`. -/
def collapse : Nat → Nat | 1 => 0 | n => n

theorem collapse_typed : ∀ y k, two y = some k → one (collapse y) = some k := by
  intro y k e
  match y, e with
  | 0, e => exact e
  | 1, e => exact e
  | 3, e => exact e

/-- The renamed formula is (y). ∼R(0, y) ∨ R(0, y) again: 0 stays, and 1 was
    bound. -/
theorem target_formula :
    applyF (rn collapse) (generalizeF 1 .ind (lem (free 0) (free 1))) =
      .bind univ .ind (lem (free 0) (bound 0)) := rfl

/-- `one` has no individual name other than 0, so no generalization step in
    `one` can produce the target from a premise in which 0 also occurs: the
    generalized name must be 0 itself, and abstracting 0 removes every 0. -/
theorem only_individual : ∀ y, one y = some .ind → y = 0 := by
  intro y e
  match y, e with
  | 0, _ => rfl
  | 3, e => cases e
  | 1, e | 2, e => cases e
  | n+4, e => cases e

theorem generalize_zero_differs :
    generalizeF 0 .ind (lem (free 0) (free 0)) ≠ .bind univ .ind (lem (free 0) (bound 0)) := by
  intro h; cases h

/-- And `one` has no supply, so `rename_any` does not apply. -/
theorem one_no_supply : ¬ Supply one .ind := by
  intro s
  obtain ⟨y, hy, e⟩ := s 1
  have := only_individual y e
  omega

end Candidate

end M2.SectionB.ContextMeta

#print axioms M2.SectionB.ContextMeta.rn_id
#print axioms M2.SectionB.ContextMeta.weaken
#print axioms M2.SectionB.ContextMeta.permute
#print axioms M2.SectionB.ContextMeta.agree
#print axioms M2.SectionB.ContextMeta.strengthen_of_supply
#print axioms M2.SectionB.ContextMeta.remove_unused
#print axioms M2.SectionB.ContextMeta.rename_via_extension
#print axioms M2.SectionB.ContextMeta.rename_any_again
#print axioms M2.SectionB.ContextMeta.TraceR.rename_local
#print axioms M2.SectionB.ContextMeta.rename_without_generalization
#print axioms M2.SectionB.ContextMeta.Candidate.source
#print axioms M2.SectionB.ContextMeta.Candidate.collapse_typed
#print axioms M2.SectionB.ContextMeta.Candidate.target_formula
#print axioms M2.SectionB.ContextMeta.Candidate.only_individual
#print axioms M2.SectionB.ContextMeta.Candidate.generalize_zero_differs
#print axioms M2.SectionB.ContextMeta.Candidate.one_no_supply
