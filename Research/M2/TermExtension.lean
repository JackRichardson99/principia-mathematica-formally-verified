import Research.M2.TermSpec

/-
CC-014, CC-015 · Which terms the calculi can instantiate, and what the added
primitive changes. Experimental, AI-drafted, pending review by Codex.

`TermSpec` refutes two formulas in one context. This file settles the atomic
case in *every* context:

  P a predicate name, t a closed term of type ind without term quantifiers:
  P(t) ⊃ (∃x).P(x) is derivable in `GTrace` iff t is a name.

The same holds for (x).P(x) ⊃ P(t). In contexts with no function into the
individuals every such t is a name, and there `TTrace` and `GTrace` derive the
same formulas, whatever the formulas are.
-/
namespace M2.SectionB.TermExt
open T F Q Scope921 XScope GenX GenC GenP SupS G911X RouteA Obs S911 Star10 S10 Typed Quant TermSpec
open M2.TwoBinder

variable {G : Ctx}

/-- The type at the end of the arrows. -/
def target : Ty → Ty
  | .arr _ b => target b
  | .ind => .ind
  | .prop => .prop

/-- The functions of the separating model: into the individuals, constantly
    `false`; into the propositions, constantly true. -/
def fdef : (k : Ty) → Dom Bool k
  | .ind => (false : Bool)
  | .prop => True
  | .arr _ b => fun _ => fdef b

/-- Names of individuals denote `true`, which is all the quantifiers see. The
    predicate P denotes `Q`. -/
def σG (G : Ctx) (P : Nat) (Q : Bool → Prop) : Nat → TV Bool := fun n =>
  if n = P then some ⟨.arr .ind .prop, (Q : Dom Bool (.arr .ind .prop))⟩ else
  match G n with
  | none => none
  | some .ind => some ⟨.ind, (true : Dom Bool .ind)⟩
  | some k => some ⟨k, fdef k⟩

theorem σG_models {P : Nat} (hP : G P = some (.arr .ind .prop)) (Q : Bool → Prop) :
    RModels RT G (σG G P Q) := by
  intro i a h
  by_cases e : i = P
  · subst e; rw [hP] at h; cases h; exact ⟨Q, trivial, by simp [σG]⟩
  · cases a with
    | ind => exact ⟨true, rfl, by simp [σG, e, h]⟩
    | prop => exact ⟨True, trivial, by simp [σG, e, h, fdef]⟩
    | arr a b => exact ⟨fdef (.arr a b), trivial, by simp [σG, e, h]⟩

/-- A compound closed term whose target is `ind` denotes the constant. -/
theorem compound_value {P : Nat} (hP : G P = some (.arr .ind .prop)) (Q : Bool → Prop) {B : Ctx} {t : T} {k : Ty}
    (h : Has G B t k) (hB : B = emptyB) (pl : PlainTerm t) (hk : target k = .ind) (nm : ∀ y, t = free y → k ≠ .ind)
    (ρ : Nat → TV Bool) : tev (σG G P Q) t ρ = some ⟨k, fdef k⟩ := by
  induction h with
  | @var B y a e =>
    have ne : y ≠ P := by
      intro c; subst c; rw [hP] at e; cases e; cases hk
    show σG G P Q y = _
    cases a with
    | ind => exact absurd rfl (nm y rfl)
    | prop => cases hk
    | arr a b => simp [σG, ne, e]
  | @idx B i a e => subst hB; cases e
  | @ap B f u a b hf hu ih jh =>
    subst hB
    have v := ih rfl pl.1 hk (fun _ _ c => by cases c)
    obtain ⟨w, hw⟩ := tev_typed (α := Bool) hu (plain_indQ pl.2) (σ := σG G P Q)
      (fun i a h => by obtain ⟨w, _, hw⟩ := σG_models hP Q i a h; exact ⟨w, hw⟩)
      (ρ := ρ) (fun i a h => by cases h)
    show tapp (tev _ f ρ) (tev _ u ρ) = _
    rw [v, hw]; simp [tapp, fdef]
  | _ => exact absurd pl (by simp [PlainTerm])

/-- P(x), as a matrix. -/
abbrev PB (P : Nat) : F := .atom (app (free P) (bound 0))

theorem PB_body {P : Nat} (hP : G P = some (.arr .ind .prop)) : Body G (PB P) :=
  ⟨⟨.ap (.var hP) (.idx rfl), ⟨trivial, Nat.zero_lt_one⟩⟩, ⟨⟨trivial, trivial⟩, trivial, trivial⟩⟩

theorem value_false {P : Nat} (hP : G P = some (.arr .ind .prop)) (Q : Bool → Prop) {t : T} (ht : Tm G t)
    (nm : ∀ y, t ≠ free y) (ρ : Nat → TV Bool) :
    rF RT (σG G P Q) (instantiateF t (PB P)) ρ ↔ Q false := by
  show taccepts (tapp (σG G P Q P) (tev _ t ρ)) ↔ _
  rw [compound_value hP Q ht.typed rfl ht.plain rfl (fun y e => absurd e (nm y)) ρ]
  simp only [σG, ite_eq_left]
  exact Iff.rfl

/-- **∗9·1 at every compound term is underivable**, in every context. -/
theorem exI_compound_not_derivable {P : Nat} (hP : G P = some (.arr .ind .prop)) {t : T} (ht : Tm G t)
    (nm : ∀ y, t ≠ free y) : ¬ GTrace G (instantiateF t (PB P) ⇒ ex (PB P)) := fun d => by
  have h := r_gtrace RT_nonempty d _ (σG_models hP (fun b => b = false)) (fun _ => none)
  rcases h with h | ⟨v, hv, h⟩
  · exact h ((value_false hP _ ht nm _).mpr rfl)
  · have a : v = true := hv
    have b : v = false := by
      have : taccepts (tapp (σG G P (fun b => b = false) P) (some ⟨.ind, v⟩)) := h
      simp only [σG, ite_eq_left] at this
      exact this
    rw [a] at b; cases b

/-- **∗10·1 at every compound term is underivable**, in every context. -/
theorem spec_compound_not_derivable {P : Nat} (hP : G P = some (.arr .ind .prop)) {t : T} (ht : Tm G t)
    (nm : ∀ y, t ≠ free y) : ¬ GTrace G (every (PB P) ⇒ instantiateF t (PB P)) := fun d => by
  have h := r_gtrace RT_nonempty d _ (σG_models hP (fun b => b = true)) (fun _ => none)
  rcases h with h | h
  · refine h fun v hv => ?_
    show taccepts (tapp (σG G P (fun b => b = true) P) (some ⟨.ind, v⟩))
    simp only [σG, ite_eq_left]
    exact hv
  · have b : false = true := (value_false hP _ ht nm _).mp h
    cases b

/-- **Exact extent of the atomic case**: derivable iff the term is a name. -/
theorem exI_atomic_iff {P : Nat} (hP : G P = some (.arr .ind .prop)) {t : T} (ht : Tm G t) :
    GTrace G (instantiateF t (PB P) ⇒ ex (PB P)) ↔ ∃ y, t = free y := by
  constructor
  · intro d
    exact Classical.byContradiction fun n => exI_compound_not_derivable hP ht (fun y e => n ⟨y, e⟩) d
  · rintro ⟨y, rfl⟩
    cases ht.typed with
    | var h => exact .ofX (.base (.pm91 h (PB_body hP).body))

/-! ## The matrix matters: some term instances are derivable -/

/-- At the matrix φx ⊃ φx, or any matrix all of whose instances are theorems of
    `GTrace`, ∗9·1 at a compound term is derivable. So "no term instance is
    derivable" would be false. -/
theorem trivial_matrix_derivable (sup : Supply G) {u : F} {t : T} (ht : Tm G t) (hu : Body G u)
    (ou : GenX.Uses 0 u) : GTrace G (instantiateF t (u ⇒ u) ⇒ ex (u ⇒ u)) := by
  obtain ⟨z, hz, _⟩ := sup u
  have a := hu.at' hz
  have ft := fine_open ht hu
  have fE : Fine G (ex (u ⇒ u)) := Fine.bind exist (by fine) (by uses)
  have e : GTrace G (ex (u ⇒ u)) := kitG.mp (kitG.id' sup a) (kitG.exI (u := u ⇒ u) hz (by fine))
  exact kitG.mp e (kitG.pc sup (p := .neg (instantiateF t (u ⇒ u))) (q := ex (u ⇒ u)) (r := ex (u ⇒ u))
    (s := ex (u ⇒ u)) (Fine.neg (ft.neg.disj ft)) fE fE fE (.add v0 v1))

/-! ## `TTrace` against `GTrace` (CC-015) -/

/-- The embedding. -/
theorem embed {u : F} (d : GTrace G u) : TTrace G u := .ofG d

/-- **Strict extension**: as soon as there are a predicate name and a compound
    term. -/
theorem strict {P : Nat} (hP : G P = some (.arr .ind .prop)) {t : T} (ht : Tm G t) (nm : ∀ y, t ≠ free y) :
    TTrace G (instantiateF t (PB P) ⇒ ex (PB P)) ∧ ¬ GTrace G (instantiateF t (PB P) ⇒ ex (PB P)) :=
  ⟨.exT ht (PB_body hP).body, exI_compound_not_derivable hP ht nm⟩

/-- No name of the context is a function into the individuals. -/
def NoFun (G : Ctx) : Prop := ∀ i a b, G i = some (.arr a b) → target b ≠ .ind

theorem term_is_name (nf : NoFun G) {B : Ctx} {t : T} {k : Ty} (h : Has G B t k) (hB : B = emptyB)
    (pl : PlainTerm t) (hk : target k = .ind) : ∃ y, t = free y ∧ G y = some k := by
  induction h with
  | @var B y a e => exact ⟨y, rfl, e⟩
  | idx e => subst hB; cases e
  | @ap B f u a b hf hu ih _ =>
    obtain ⟨y, _, e⟩ := ih hB pl.1 hk
    exact absurd hk (nf y a b e)
  | _ => exact absurd pl (by simp [PlainTerm])

/-- **Elimination of the primitive.** Without functions into the individuals,
    `TTrace` derives nothing new: every derivation is turned into one of
    `GTrace`, rule by rule. No condition on the formula. -/
theorem eliminate (nf : NoFun G) {u : F} (d : TTrace G u) : GTrace G u := by
  induction d with
  | ofG d => exact d
  | @exT u t ht hu =>
    obtain ⟨y, rfl, e⟩ := term_is_name nf ht.typed rfl ht.plain rfl
    exact .ofX (.base (.pm91 e hu))
  | context e _ ih => exact .context e ih
  | detach _ _ ih jh => exact .detach ih jh
  | generalize hy o _ ih => exact .generalize hy o ih

theorem conservative (nf : NoFun G) (u : F) : TTrace G u ↔ GTrace G u := ⟨eliminate nf, embed⟩

/-- The context of the ∗9 to ∗11 controls has no such function. -/
theorem ctxO_noFun : NoFun ctxO := by
  intro i a b h
  by_cases h1 : i = 1
  · subst h1; cases h; exact fun c => by cases c
  · by_cases h2 : i = 2
    · subst h2; cases h; exact fun c => by cases c
    · simp [ctxO, h1, h2] at h
theorem ctxT_hasFun : ¬ NoFun ctxT := fun h => h 2 .ind .ind rfl rfl

/-- **Soundness with an explicit model**: `TTrace` is true in the full typed
    model over the two individuals, which interprets f as negation, so the
    primitive is tested at a function that is not the identity. -/
def σF : Nat → TV Bool := fun n =>
  if n = 1 then some ⟨.arr .ind .prop, (fun b => b = false : Dom Bool (.arr .ind .prop))⟩
  else if n = 2 then some ⟨.arr .ind .ind, (fun b : Bool => !b : Dom Bool (.arr .ind .ind))⟩
  else some ⟨.ind, (true : Dom Bool .ind)⟩
theorem σF_models : TModels ctxT σF := by
  intro i a h
  by_cases h1 : i = 1
  · subst h1; cases h; exact ⟨fun b => b = false, rfl⟩
  · by_cases h2 : i = 2
    · subst h2; cases h; exact ⟨fun b : Bool => !b, rfl⟩
    · have : a = .ind := by simp [ctxT, h1, h2] at h; exact h.symm
      subst this; exact ⟨true, by simp [σF, h1, h2]⟩
theorem tt_true_in_model {u : F} (d : TTrace ctxT u) : tF σF u (fun _ => none) :=
  tt_sound true d σF σF_models _
/-- In that model P(f a) is true and P(a) false, so the two are kept apart. -/
theorem model_separates : tF σF (instantiateF fa TermSpec.PX) (fun _ => none) ∧ ¬ tF σF (at' 3 TermSpec.PX) (fun _ => none) :=
  ⟨show (!true) = false from rfl, fun h => by cases (show true = false from h)⟩

/-- `TTrace` does not collapse: P(f a) ⊃ P(a) is not derivable in it. -/
theorem tt_not_collapsed : ¬ TTrace ctxT (instantiateF fa TermSpec.PX ⇒ at' 3 TermSpec.PX) := fun d =>
  (tt_true_in_model d).elim (fun h => h model_separates.1) model_separates.2

end M2.SectionB.TermExt

#print axioms M2.SectionB.TermExt.σG_models
#print axioms M2.SectionB.TermExt.compound_value
#print axioms M2.SectionB.TermExt.PB_body
#print axioms M2.SectionB.TermExt.value_false
#print axioms M2.SectionB.TermExt.exI_compound_not_derivable
#print axioms M2.SectionB.TermExt.spec_compound_not_derivable
#print axioms M2.SectionB.TermExt.exI_atomic_iff
#print axioms M2.SectionB.TermExt.trivial_matrix_derivable
#print axioms M2.SectionB.TermExt.embed
#print axioms M2.SectionB.TermExt.strict
#print axioms M2.SectionB.TermExt.term_is_name
#print axioms M2.SectionB.TermExt.eliminate
#print axioms M2.SectionB.TermExt.conservative
#print axioms M2.SectionB.TermExt.ctxO_noFun
#print axioms M2.SectionB.TermExt.ctxT_hasFun
#print axioms M2.SectionB.TermExt.σF_models
#print axioms M2.SectionB.TermExt.tt_true_in_model
#print axioms M2.SectionB.TermExt.model_separates
#print axioms M2.SectionB.TermExt.tt_not_collapsed
