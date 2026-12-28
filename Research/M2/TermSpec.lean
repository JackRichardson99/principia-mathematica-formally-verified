import Research.M2.QuantReplace
import Research.M2.TypedGaps

/-
CC-005 · ∗10·1 and ∗9·1 at compound individual terms. Experimental,
AI-drafted, pending review by Codex.

Printed ∗10·1 is (x).φx ⊃ φy, with y a real variable; Volume I has no notation
at ∗10 for a compound term of the type of individuals. So the verified
statement at names (`S10.pm101`) is the printed one, and it is kept. The
question here is about M2, whose terms include f(a) with f : ind → ind.

Result 1 (negative). φt ⊃ (∃x).φx and (x).φx ⊃ φt at t = f(a) are *not
derivable* in `Trace`, `XTrace` or `GTrace`. Proof: read every quantifier over a
chosen nonempty part R of each type, with every name in R. All three
calculi stay sound; but f may carry R outside itself. The two formulas are
true in the full typed semantics, so they are valid and not derivable.

Result 2 (positive, in a separate calculus). One added schema, ∗9·1 at closed
terms, gives everything: ∗10·1 at terms, and substitution of a term for an
individual name in any theorem. It is a new primitive, kept apart in `TTrace`
for a decision by Codex and Jack, and it is sound in the full semantics.
-/
namespace M2.SectionB.TermSpec
open T F Q Scope921 XScope GenX GenC GenP SupS G911X RouteA Obs S911 Star10 S10 Typed Quant
open M2.TwoBinder
open Principia.NoTaut.Package

variable {α : Type}

/-! ## 1. Quantifiers read over a part of each type -/

abbrev Part (α : Type) := (k : Ty) → Dom α k → Prop

def rF (R : Part α) (σ : Nat → TV α) : F → (Nat → TV α) → Prop
  | .atom t, ρ => taccepts (tev σ t ρ)
  | .neg p, ρ => ¬ rF R σ p ρ
  | .disj p r, ρ => rF R σ p ρ ∨ rF R σ r ρ
  | .bind .univ a p, ρ => ∀ v : Dom α a, R a v → rF R σ p (tcons (some ⟨a, v⟩) ρ)
  | .bind .exist a p, ρ => ∃ v : Dom α a, R a v ∧ rF R σ p (tcons (some ⟨a, v⟩) ρ)

/-- Every name of the context has a value in the part of its type. -/
def RModels (R : Part α) (G : Ctx) (σ : Nat → TV α) : Prop :=
  ∀ i a, G i = some a → ∃ v : Dom α a, R a v ∧ σ i = some ⟨a, v⟩

variable {R : Part α}

theorem r_apply (u : F) : ∀ {s : Action} {σ' ρ' σ ρ : Nat → TV α},
    TRep s σ' ρ' σ ρ → (rF R σ' (applyF s u) ρ' ↔ rF R σ u ρ) := by
  induction u with
  | atom t =>
    intro s σ' ρ' σ ρ h
    show taccepts (tev σ' (act s t) ρ') ↔ taccepts (tev σ t ρ)
    rw [act_eq t h]
  | neg p ih => intro s σ' ρ' σ ρ h; exact not_congr (ih h)
  | disj p r ih jh => intro s σ' ρ' σ ρ h; exact or_congr (ih h) (jh h)
  | bind q a p ih =>
    intro s σ' ρ' σ ρ h
    cases q with
    | univ => exact forall_congr' fun v => imp_congr .rfl (ih (h.under _))
    | exist => exact exists_congr fun v => and_congr .rfl (ih (h.under _))

theorem r_open (σ ρ : Nat → TV α) (y : Nat) (u : F) :
    rF R σ (instantiateF (.free y) u) ρ ↔ rF R σ u (tcons (σ y) ρ) :=
  r_apply u ⟨fun _ => rfl, fun i => by cases i <;> rfl⟩
theorem r_shift (σ ρ : Nat → TV α) (v : TV α) (u : F) :
    rF R σ (shift u) (tcons v ρ) ↔ rF R σ u ρ := r_apply u ⟨fun _ => rfl, fun _ => rfl⟩
theorem r_insert (σ ρ : Nat → TV α) (v w : TV α) (u : F) :
    rF R σ (insertOuter u) (tcons w (tcons v ρ)) ↔ rF R σ u (tcons w ρ) :=
  r_apply u (TRep.under ⟨fun _ => rfl, fun _ => rfl⟩ w)
theorem r_gen (σ ρ : Nat → TV α) (x : Nat) (k : Ty) (u : F) :
    rF R σ (generalizeF x k u) ρ ↔ ∀ v : Dom α k, R k v → rF R (tupdate σ x (some ⟨k, v⟩)) u ρ :=
  forall_congr' fun _ => imp_congr .rfl (r_apply u (close_rep σ ρ x _))

theorem r_update {G : Ctx} {σ : Nat → TV α} {y : Nat} {k : Ty} {v : Dom α k} (hv : R k v)
    (m : RModels R G σ) (hy : G y = some k) : RModels R G (tupdate σ y (some ⟨k, v⟩)) := by
  intro i a e
  by_cases hi : i = y
  · subst hi; rw [hy] at e; cases e; exact ⟨v, hv, by simp [tupdate]⟩
  · obtain ⟨w, rw', hw⟩ := m i a e; exact ⟨w, rw', by simp [tupdate, hi, hw]⟩

/-! The four scope facts, once for all operands; each part must be nonempty. -/

theorem q3 {A : Type} {S P : A → Prop} {q : Prop} :
    ((∀ v, S v → P v) ∨ q) ↔ ∀ v, S v → P v ∨ q :=
  ⟨fun h v s => h.imp_left (fun l => l v s),
    fun h => (Classical.em q).elim .inr fun n => .inl fun v s => (h v s).resolve_right n⟩
theorem q4 {A : Type} {S P : A → Prop} {q : Prop} :
    (q ∨ (∀ v, S v → P v)) ↔ ∀ v, S v → q ∨ P v :=
  ⟨fun h v s => h.imp_right (fun l => l v s),
    fun h => (Classical.em q).elim .inl fun n => .inr fun v s => (h v s).resolve_left n⟩
theorem q5 {A : Type} {S P : A → Prop} {q : Prop} (ne : ∃ v, S v) :
    ((∃ v, S v ∧ P v) ∨ q) ↔ ∃ v, S v ∧ (P v ∨ q) := by
  constructor
  · rintro (⟨v, s, p⟩ | h)
    · exact ⟨v, s, .inl p⟩
    · obtain ⟨v, s⟩ := ne; exact ⟨v, s, .inr h⟩
  · rintro ⟨v, s, p | h⟩
    · exact .inl ⟨v, s, p⟩
    · exact .inr h
theorem q6 {A : Type} {S P : A → Prop} {q : Prop} (ne : ∃ v, S v) :
    (q ∨ (∃ v, S v ∧ P v)) ↔ ∃ v, S v ∧ (q ∨ P v) := by
  constructor
  · rintro (h | ⟨v, s, p⟩)
    · obtain ⟨v, s⟩ := ne; exact ⟨v, s, .inl h⟩
    · exact ⟨v, s, .inr p⟩
  · rintro ⟨v, s, h | p⟩
    · exact .inl h
    · exact .inr ⟨v, s, p⟩

abbrev Nonempty' (R : Part α) : Prop := ∀ k, ∃ v : Dom α k, R k v

theorem s03 (σ ρ : Nat → TV α) (a : Ty) (p r : F) :
    rF R σ (disj (.bind univ a p) r) ρ ↔ rF R σ (.bind univ a (disj p (shift r))) ρ :=
  q3.trans (forall_congr' fun _ => imp_congr .rfl (or_congr .rfl (r_shift σ ρ _ r).symm))
theorem s04 (σ ρ : Nat → TV α) (a : Ty) (p r : F) :
    rF R σ (disj r (.bind univ a p)) ρ ↔ rF R σ (.bind univ a (disj (shift r) p)) ρ :=
  q4.trans (forall_congr' fun _ => imp_congr .rfl (or_congr (r_shift σ ρ _ r).symm .rfl))
theorem s05 (ne : Nonempty' R) (σ ρ : Nat → TV α) (a : Ty) (p r : F) :
    rF R σ (disj (.bind exist a p) r) ρ ↔ rF R σ (.bind exist a (disj p (shift r))) ρ :=
  (q5 (ne a)).trans (exists_congr fun _ => and_congr .rfl (or_congr .rfl (r_shift σ ρ _ r).symm))
theorem s06 (ne : Nonempty' R) (σ ρ : Nat → TV α) (a : Ty) (p r : F) :
    rF R σ (disj r (.bind exist a p)) ρ ↔ rF R σ (.bind exist a (disj (shift r) p)) ρ :=
  (q6 (ne a)).trans (exists_congr fun _ => and_congr .rfl (or_congr (r_shift σ ρ _ r).symm .rfl))

theorem r_expands (ne : Nonempty' R) (σ ρ : Nat → TV α) {p r : F} (e : Expands p r) :
    rF R σ p ρ ↔ rF R σ r ρ := by
  cases e with
  | @d01 a p =>
    show ¬ (∀ v : Dom α a, R a v → _) ↔ ∃ v : Dom α a, R a v ∧ ¬ _
    exact ⟨fun h => Classical.byContradiction fun n => h fun v s =>
      Classical.byContradiction fun k => n ⟨v, s, k⟩, fun ⟨v, s, k⟩ h => k (h v s)⟩
  | @d02 a p =>
    show ¬ (∃ v : Dom α a, R a v ∧ _) ↔ ∀ v : Dom α a, R a v → ¬ _
    exact ⟨fun h v s k => h ⟨v, s, k⟩, fun h ⟨v, s, k⟩ => h v s k⟩
  | d03 => exact s03 σ ρ _ _ _
  | d04 => exact s04 σ ρ _ _ _
  | d05 => exact s05 ne σ ρ _ _ _
  | d06 => exact s06 ne σ ρ _ _ _
  | @d07 a b p r =>
    refine (s03 σ ρ a p (.bind exist b r)).trans (forall_congr' fun v => imp_congr .rfl ?_)
    exact s06 ne σ (tcons (some ⟨a, v⟩) ρ) b (insertOuter r) p
  | @d08 a b p r =>
    refine (s04 σ ρ a p (.bind exist b r)).trans (forall_congr' fun v => imp_congr .rfl ?_)
    exact s05 ne σ (tcons (some ⟨a, v⟩) ρ) b (insertOuter r) p

theorem r_step (ne : Nonempty' R) {u w : F} (e : XAtStep u w) :
    ∀ (σ ρ : Nat → TV α), rF R σ u ρ ↔ rF R σ w ρ := by
  have base : ∀ {u w : F}, AtStep u w → ∀ (σ ρ : Nat → TV α), rF R σ u ρ ↔ rF R σ w ρ := by
    intro u w e
    induction e with
    | root d => exact fun σ ρ => r_expands ne σ ρ d
    | @bothUniv a b u w => exact fun σ ρ => s03 σ ρ a u (.bind univ b w)
    | @bothExist a b u w => exact fun σ ρ => s05 ne σ ρ a u (.bind exist b w)
    | negative _ ih => exact fun σ ρ => not_congr (ih σ ρ)
    | left _ ih => exact fun σ ρ => or_congr (ih σ ρ) .rfl
    | right _ ih => exact fun σ ρ => or_congr .rfl (ih σ ρ)
    | @binder u w q k _ ih =>
      intro σ ρ
      cases q with
      | univ => exact forall_congr' fun _ => imp_congr .rfl (ih σ _)
      | exist => exact exists_congr fun _ => and_congr .rfl (ih σ _)
  induction e with
  | base e => exact base e
  | ext03 => exact fun σ ρ => s03 σ ρ _ _ _
  | ext04 => exact fun σ ρ => s04 σ ρ _ _ _
  | ext05 => exact fun σ ρ => s05 ne σ ρ _ _ _
  | ext06 => exact fun σ ρ => s06 ne σ ρ _ _ _
  | negative _ ih => exact fun σ ρ => not_congr (ih σ ρ)
  | left _ ih => exact fun σ ρ => or_congr (ih σ ρ) .rfl
  | right _ ih => exact fun σ ρ => or_congr .rfl (ih σ ρ)
  | @binder u w q k _ ih =>
    intro σ ρ
    cases q with
    | univ => exact forall_congr' fun _ => imp_congr .rfl (ih σ _)
    | exist => exact exists_congr fun _ => and_congr .rfl (ih σ _)

theorem r_witness {G : Ctx} {σ : Nat → TV α} (m : RModels R G σ) {y : Nat} {k : Ty}
    (hy : G y = some k) (u : F) (ρ : Nat → TV α) (h : rF R σ (instantiateF (.free y) u) ρ) :
    rF R σ (.bind exist k u) ρ := by
  obtain ⟨v, s, hv⟩ := m y k hy
  exact ⟨v, s, hv ▸ (r_open σ ρ y u).mp h⟩

/-- A propositional tautology in the metalanguage closes each propositional case. -/
theorem r_trace (ne : Nonempty' R) {G : Ctx} {m : Method} {u : F} (d : Trace G m u) :
    ∀ σ : Nat → TV α, RModels R G σ → ∀ ρ, rF R σ u ρ := by
  induction d with
  | pm911 fit =>
    intro σ m ρ
    refine (Classical.em _).symm.imp_right fun h => ?_
    rcases h with h | h
    · rw [fit.leftEq] at h; exact r_witness m fit.leftTy _ _ h
    · rw [fit.rightEq] at h; exact r_witness m fit.rightTy _ _ h
  | @pm16 a b c =>
    intro σ _ ρ
    show ¬ (¬ rF R σ b ρ ∨ rF R σ c ρ) ∨ (¬ (rF R σ a ρ ∨ rF R σ b ρ) ∨ (rF R σ a ρ ∨ rF R σ c ρ))
    by_cases x : rF R σ a ρ <;> by_cases y : rF R σ b ρ <;> by_cases z : rF R σ c ρ <;> simp [x, y, z]
  | @pm15 a b c =>
    intro σ _ ρ
    show ¬ (rF R σ a ρ ∨ (rF R σ b ρ ∨ rF R σ c ρ)) ∨ (rF R σ b ρ ∨ (rF R σ a ρ ∨ rF R σ c ρ))
    by_cases x : rF R σ a ρ <;> by_cases y : rF R σ b ρ <;> by_cases z : rF R σ c ρ <;> simp [x, y, z]
  | @pm14 a b =>
    intro σ _ ρ
    show ¬ (rF R σ a ρ ∨ rF R σ b ρ) ∨ (rF R σ b ρ ∨ rF R σ a ρ)
    by_cases x : rF R σ a ρ <;> by_cases y : rF R σ b ρ <;> simp [x, y]
  | @pm13 a b =>
    intro σ _ ρ
    show ¬ rF R σ b ρ ∨ (rF R σ a ρ ∨ rF R σ b ρ)
    by_cases x : rF R σ a ρ <;> by_cases y : rF R σ b ρ <;> simp [x, y]
  | @pm12 a =>
    intro σ _ ρ
    show ¬ (rF R σ a ρ ∨ rF R σ a ρ) ∨ rF R σ a ρ
    by_cases x : rF R σ a ρ <;> simp [x]
  | pm21 => exact fun σ _ ρ => (Classical.em _).symm
  | pm91 hy _ => exact fun σ m ρ => (Classical.em _).symm.imp_right (r_witness m hy _ ρ)
  | detach _ _ ih jh => exact fun σ m ρ => (jh σ m ρ).resolve_left (fun n => n (ih σ m ρ))
  | fold e _ ih => exact fun σ m ρ => (r_expands ne σ ρ e).mpr (ih σ m ρ)
  | foldLeft e _ ih => exact fun σ m ρ => (ih σ m ρ).imp_left (r_expands ne σ ρ e).mpr
  | context e _ ih => exact fun σ m ρ => (r_step ne (.base e) σ ρ).mpr (ih σ m ρ)
  | unfoldDef e _ _ ih => exact fun σ m ρ => (r_step ne (.base e) σ ρ).mp (ih σ m ρ)
  | generalize hy _ _ ih =>
    exact fun σ m ρ => (r_gen σ ρ _ _ _).mpr fun v hv => ih _ (r_update hv m hy) ρ
  | @pm101 b y k hy _ =>
    intro σ m ρ
    refine (Classical.em _).symm.imp_right fun h => (r_open σ ρ _ _).mpr ?_
    obtain ⟨v, s, hv⟩ := m y k hy
    rw [hv]; exact h v s

/-- **`GTrace` is sound when every quantifier is read over a nonempty part of
    its type that contains the values of the names.** -/
theorem r_gtrace (ne : Nonempty' R) {G : Ctx} {u : F} (d : GTrace G u) :
    ∀ σ : Nat → TV α, RModels R G σ → ∀ ρ, rF R σ u ρ := by
  induction d with
  | base d => exact r_trace ne d
  | context e _ ih => exact fun σ m ρ => (r_step ne e σ ρ).mpr (ih σ m ρ)
  | detach _ _ ih jh => exact fun σ m ρ => (jh σ m ρ).resolve_left (fun n => n (ih σ m ρ))
  | generalize hy _ _ ih =>
    exact fun σ m ρ => (r_gen σ ρ _ _ _).mpr fun v hv => ih _ (r_update hv m hy) ρ
  | g911 _ _ ha hb _ _ _ =>
    exact fun σ m ρ => (Classical.em _).symm.imp_right fun h =>
      h.elim (r_witness m ha _ ρ) (r_witness m hb _ ρ)

/-! ## 2. The two formulas at t = f(a) are not derivable -/

/-- P (1) : ind → prop, f (2) : ind → ind, every other name an individual. -/
def ctxT : Ctx := fun n =>
  if n = 1 then some (.arr .ind .prop) else if n = 2 then some (.arr .ind .ind) else some .ind

/-- Individuals true and false; the quantifiers see only true. -/
def RT : Part Bool
  | .ind, v => v = true
  | .prop, _ => True
  | .arr _ _, _ => True

theorem RT_nonempty : Nonempty' RT
  | .ind => ⟨true, rfl⟩
  | .prop => ⟨True, trivial⟩
  | .arr a b => ⟨dom_default true (.arr a b), trivial⟩

def σT (P : Bool → Prop) : Nat → TV Bool := fun n =>
  if n = 1 then some ⟨.arr .ind .prop, (P : Dom Bool (.arr .ind .prop))⟩
  else if n = 2 then some ⟨.arr .ind .ind, (fun _ => false : Dom Bool (.arr .ind .ind))⟩
  else some ⟨.ind, (true : Dom Bool .ind)⟩

theorem σT_models (P : Bool → Prop) : RModels RT ctxT (σT P) := by
  intro i a h
  by_cases h1 : i = 1
  · subst h1; cases h; exact ⟨P, trivial, rfl⟩
  · by_cases h2 : i = 2
    · subst h2; cases h; exact ⟨fun _ => false, trivial, rfl⟩
    · have : a = .ind := by simp [ctxT, h1, h2] at h; exact h.symm
      subst this; exact ⟨true, rfl, by simp [σT, h1, h2]⟩

abbrev PX : F := .atom (app (free 1) (bound 0))
abbrev fa : T := app (free 2) (free 3)
theorem fa_typed : Has ctxT emptyB fa .ind := .ap (.var rfl) (.var rfl)
theorem PX_body : BodyAt ctxT .ind PX := ⟨.ap (.var rfl) (.idx rfl), ⟨trivial, Nat.zero_lt_one⟩⟩

/-- **∗9·1 (∗10·24) at a compound term is not derivable**: P(f a) ⊃ (∃x).Px. -/
theorem exI_term_not_derivable : ¬ GTrace ctxT (instantiateF fa PX ⇒ ex PX) := fun d => by
  have h := r_gtrace RT_nonempty d _ (σT_models (fun b => b = false)) (fun _ => none)
  rcases h with h | ⟨v, hv, h⟩
  · exact h (show false = false from rfl)
  · have a : v = true := hv
    have b : v = false := h
    rw [a] at b; cases b

/-- **∗10·1 at a compound term is not derivable**: (x).Px ⊃ P(f a). -/
theorem spec_term_not_derivable : ¬ GTrace ctxT (every PX ⇒ instantiateF fa PX) := fun d => by
  have h := r_gtrace RT_nonempty d _ (σT_models (fun b => b = true)) (fun _ => none)
  rcases h with h | h
  · exact h (fun v hv => hv)
  · have b : false = true := h
    cases b

theorem spec_term_not_derivable_X : ¬ XTrace ctxT (every PX ⇒ instantiateF fa PX) :=
  fun d => spec_term_not_derivable (.ofX d)
theorem spec_term_not_derivable_trace (m : Method) : ¬ Trace ctxT m (every PX ⇒ instantiateF fa PX) :=
  fun d => by
    have h := r_trace RT_nonempty d _ (σT_models (fun b => b = true)) (fun _ => none)
    rcases h with h | h
    · exact h (fun v hv => hv)
    · have b : false = true := h
      cases b

/-- **Substitution of a compound term for a name is not admissible**: the name
    instance is derivable and the term instance is not. -/
theorem term_substitution_not_admissible :
    XTrace ctxT (at' 3 PX ⇒ ex PX) ∧ ¬ XTrace ctxT (instantiateF fa PX ⇒ ex PX) :=
  ⟨.base (.pm91 rfl PX_body), fun d => exI_term_not_derivable (.ofX d)⟩

/-! ## 3. Closed terms: opening, typing, values -/

theorem tm_open_iff (σ ρ : Nat → TV α) (t : T) (u : F) :
    tF σ (instantiateF t u) ρ ↔ tF σ u (tcons (tev σ t ρ) ρ) :=
  Typed.applyF_iff u ⟨fun _ => rfl, fun i => by cases i <;> rfl⟩

/-- A term that may be instantiated: closed, of type ind, without a quantifier. -/
structure Tm (G : Ctx) (t : T) : Prop where
  typed : Has G emptyB t .ind
  closed : Scoped 0 t
  plain : PlainTerm t

theorem tm_name {G : Ctx} {y : Nat} (hy : G y = some .ind) : Tm G (free y) :=
  ⟨.var hy, trivial, trivial⟩
theorem fa_tm : Tm ctxT fa := ⟨fa_typed, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

theorem plain_indQ {t : T} (h : PlainTerm t) : IndQ t := by
  induction t with
  | free => trivial
  | bound => trivial
  | app _ _ ih jh => exact ⟨ih h.1, jh h.2⟩
  | all => exact h.elim

/-- The two formulas are true in the full typed semantics. -/
theorem exI_term_valid {G : Ctx} {t : T} (ht : Tm G t) (u : F) (σ : Nat → TV α) (m : TModels G σ)
    (ρ : Nat → TV α) : tF σ (instantiateF t u ⇒ ex u) ρ := by
  refine (Classical.em (tF σ (instantiateF t u) ρ)).symm.imp_right fun h => ?_
  have c : tev σ t ρ = tev σ t (fun _ => none) := by
    have : ∀ s : T, Scoped 0 s → PlainTerm s → tev σ s ρ = tev σ s (fun _ => none) := fun s => by
      induction s with
      | free => intros; rfl
      | bound i => exact fun h => absurd h (Nat.not_lt_zero i)
      | app f a ih jh =>
        intro h k
        show tapp _ _ = tapp _ _
        rw [ih h.1 k.1, jh h.2 k.2]
      | all => exact fun _ h => h.elim
    exact this t ht.closed ht.plain
  obtain ⟨v, hv⟩ := tev_typed (α := α) ht.typed (plain_indQ ht.plain) m (ρ := fun _ => none)
    (fun i a h => by cases h)
  have := (tm_open_iff σ ρ t u).mp h
  rw [c, hv] at this
  exact ⟨v, this⟩

/-- **Valid and not derivable.** So semantic equivalence does not give
    derivable equivalence: P(f a) ⊃ (∃x).Px is true in every typed model of the
    context, as is any theorem, but the two are not derivably equivalent. -/
theorem valid_not_derivable :
    (∀ (α : Type) (σ : Nat → TV α), TModels ctxT σ → ∀ ρ, tF σ (instantiateF fa PX ⇒ ex PX) ρ) ∧
      ¬ GTrace ctxT (instantiateF fa PX ⇒ ex PX) :=
  ⟨fun _ σ m ρ => exI_term_valid fa_tm PX σ m ρ, exI_term_not_derivable⟩

/-! ## 4. The isolated primitive, in a separate calculus -/

/-- `GTrace` with one more schema, ∗9·1 at a closed term:
    **φt ⊃ (∃x).φx, for t closed, of type ind, without term quantifiers.** -/
inductive TTrace (G : Ctx) : F → Prop where
  | ofG {u : F} : GTrace G u → TTrace G u
  | exT {u : F} {t : T} : Tm G t → BodyAt G .ind u → TTrace G (instantiateF t u ⇒ ex u)
  | context {u w : F} : XAtStep u w → TTrace G w → TTrace G u
  | detach {u w : F} : TTrace G u → TTrace G (u ⇒ w) → TTrace G w
  | generalize {u : F} {y : Nat} : G y = some .ind → Occurs y u → TTrace G u →
      TTrace G (generalizeF y .ind u)

theorem kitT {G : Ctx} : Kit G (TTrace G) :=
  ⟨fun d => .ofG (.ofX d), .detach, .context, .generalize⟩

/-- `TTrace` is sound in the full typed semantics, over an inhabited domain. -/
theorem tt_sound {G : Ctx} {u : F} (x : α) (d : TTrace G u) :
    ∀ σ : Nat → TV α, TModels G σ → ∀ ρ, tF σ u ρ := by
  induction d with
  | ofG d => exact tgsound x d
  | exT ht _ => exact fun σ m ρ => exI_term_valid ht _ σ m ρ
  | context e _ ih => exact fun σ m ρ => (xatstep_iff x e σ ρ).mpr (ih σ m ρ)
  | detach _ _ ih jh => exact fun σ m ρ => (jh σ m ρ).resolve_left (fun n => n (ih σ m ρ))
  | generalize hy _ _ ih =>
    exact fun σ m ρ => (Typed.generalize_iff σ ρ _ _ _).mpr fun v => ih _ (update_models v m hy) ρ

theorem tt_consistent : ¬ TTrace ctxT (.neg (PX ⇒ PX)) := fun d => by
  obtain ⟨σ, m⟩ := tmodels_exist true ctxT
  exact tt_sound true d σ m (fun _ => none) (Classical.em _).symm

theorem fine_open {G : Ctx} {u : F} {t : T} (ht : Tm G t) (hu : Body G u) :
    Fine G (instantiateF t u) where
  ready := ⟨open_ty ht.typed hu.body.1, open_scope ht.closed hu.body.2⟩
  good := ⟨adm_apply hu.good.adm ⟨fun _ => trivial, fun i => by
      cases i with
      | zero => exact ht.plain
      | succ j => trivial⟩, nonvac_apply hu.good.nonvac _, ind_apply hu.good.ind _⟩

variable {G : Ctx} {u : F} {t : T}

/-- **∗10·1 at closed terms**: (x).φx ⊃ φt, from ∗9·1 at ∼φ. -/
theorem spec_term (sup : Supply G) (ht : Tm G t) (hu : Body G u) (ou : GenX.Uses 0 u) :
    TTrace G (every u ⇒ instantiateF t u) := by
  have a := fine_open ht hu
  have e : TTrace G (.neg (instantiateF t u) ⇒ ex (.neg u)) := .exT (u := .neg u) ht hu.neg.body
  have e' : TTrace G (.neg (instantiateF t u) ⇒ .neg (every u)) :=
    .context (.right (.base (.root .d01))) e
  exact .detach e' (kitT.pc sup (by fine) a a a (free_2_17 v0 v1))

theorem usesT_close {y : Nat} {w : T} : ∀ {k : Nat} {s : Action}, s.name y = bound k → FV y w →
    GenX.UsesT k (act s w) := by
  induction w with
  | free z => intro k s h o; have e : z = y := o; subst e; show UsesT k (s.name z); rw [h]; rfl
  | bound => intro k s _ o; exact o.elim
  | app _ _ ih jh => intro k s h o; exact o.imp (ih h) (jh h)
  | all _ _ ih => intro k s h o; exact ih (s := under s) (by show liftT (s.name y) = _; rw [h]; rfl) o
theorem uses_close {y : Nat} {w : F} : ∀ {k : Nat} {s : Action}, s.name y = bound k → Occurs y w →
    GenX.Uses k (applyF s w) := by
  induction w with
  | atom => exact fun h o => usesT_close h o
  | neg _ ih => exact fun h o => ih h o
  | disj _ _ ih jh => exact fun h o => o.imp (ih h) (jh h)
  | bind _ _ _ ih => intro k s h o; exact ih (s := under s) (by show liftT (s.name y) = _; rw [h]; rfl) o

/-- **Substitution of a closed term for an individual name**, in any theorem of
    `TTrace`. Capture is impossible because t has no loose bound variable. -/
theorem subst_term (sup : Supply G) {y : Nat} (hy : G y = some .ind) (ht : Tm G t) {w : F}
    (hw : Fine G w) (o : Occurs y w) (d : TTrace G w) :
    TTrace G (instantiateF t (abstractF y w)) := by
  have g := TTrace.generalize hy o d
  have f : Fine G (every (abstractF y w)) :=
    ⟨⟨close_ty hy hw.ready.1, close_scope y hw.ready.2⟩,
      ⟨adm_apply hw.good.adm ⟨fun z => by simp only [closeA]; split <;> trivial, fun _ => trivial⟩,
        ⟨uses_close (by simp [closeA]) o, nonvac_apply hw.good.nonvac _⟩, ⟨rfl, ind_apply hw.good.ind _⟩⟩⟩
  have ⟨b, ou⟩ := body_of f
  exact .detach g (spec_term sup ht b ou)

/-- Successive substitution composes: y is replaced by t, and then z by s, is
    the simultaneous replacement when z does not occur in t. -/
theorem subst_compose (t s : T) (y z : Nat) (w : T) (ne : y ≠ z) (hs : ¬ FV y s) :
    sub z s (sub y t w) = sub y (sub z s t) (sub z s w) :=
  M2.subst_composition y z t s w ne hs

end M2.SectionB.TermSpec

#print axioms M2.SectionB.TermSpec.r_apply
#print axioms M2.SectionB.TermSpec.r_open
#print axioms M2.SectionB.TermSpec.r_shift
#print axioms M2.SectionB.TermSpec.r_insert
#print axioms M2.SectionB.TermSpec.r_gen
#print axioms M2.SectionB.TermSpec.r_update
#print axioms M2.SectionB.TermSpec.q3
#print axioms M2.SectionB.TermSpec.q4
#print axioms M2.SectionB.TermSpec.q5
#print axioms M2.SectionB.TermSpec.q6
#print axioms M2.SectionB.TermSpec.s03
#print axioms M2.SectionB.TermSpec.s04
#print axioms M2.SectionB.TermSpec.s05
#print axioms M2.SectionB.TermSpec.s06
#print axioms M2.SectionB.TermSpec.r_expands
#print axioms M2.SectionB.TermSpec.r_step
#print axioms M2.SectionB.TermSpec.r_witness
#print axioms M2.SectionB.TermSpec.r_trace
#print axioms M2.SectionB.TermSpec.r_gtrace
#print axioms M2.SectionB.TermSpec.RT_nonempty
#print axioms M2.SectionB.TermSpec.σT_models
#print axioms M2.SectionB.TermSpec.fa_typed
#print axioms M2.SectionB.TermSpec.PX_body
#print axioms M2.SectionB.TermSpec.exI_term_not_derivable
#print axioms M2.SectionB.TermSpec.spec_term_not_derivable
#print axioms M2.SectionB.TermSpec.spec_term_not_derivable_X
#print axioms M2.SectionB.TermSpec.spec_term_not_derivable_trace
#print axioms M2.SectionB.TermSpec.term_substitution_not_admissible
#print axioms M2.SectionB.TermSpec.tm_open_iff
#print axioms M2.SectionB.TermSpec.tm_name
#print axioms M2.SectionB.TermSpec.fa_tm
#print axioms M2.SectionB.TermSpec.plain_indQ
#print axioms M2.SectionB.TermSpec.exI_term_valid
#print axioms M2.SectionB.TermSpec.valid_not_derivable
#print axioms M2.SectionB.TermSpec.kitT
#print axioms M2.SectionB.TermSpec.tt_sound
#print axioms M2.SectionB.TermSpec.tt_consistent
#print axioms M2.SectionB.TermSpec.fine_open
#print axioms M2.SectionB.TermSpec.spec_term
#print axioms M2.SectionB.TermSpec.usesT_close
#print axioms M2.SectionB.TermSpec.uses_close
#print axioms M2.SectionB.TermSpec.subst_term
#print axioms M2.SectionB.TermSpec.subst_compose
