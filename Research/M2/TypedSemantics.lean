import Research.M2.Conservativity911

/-
CL-102 · A complete typed interpretation (Route A) and soundness of the
unrestricted calculi. Experimental, AI-drafted, pending review by Codex.

This is a *new* interpretation, kept beside the existing one; the existing
`evalF`, its counterexample `trace_unsound` and the restricted sound calculi
are unchanged. The differences from `evalF` are exactly these:
* a formula binder of type `k` ranges over all of `Dom α k` (individuals,
  propositions, and genuine functions), not over the values `Realizes k`
  allows, so every type has values once there is one individual;
* a free name of type `k` is valued by an element of `Dom α k`, tagged with
  `k`, and application applies the function to an argument of the right type;
* term-level quantifiers are read exactly as before: over individuals only,
  and invalid at any other type.
Nothing here is claimed about Whitehead and Russell's intended semantics.
-/
namespace M2.SectionB.Typed
open T F Q Scope921 XScope GenX SupS G911X RouteA
open M2.TwoBinder

deriving instance DecidableEq for M2.Ty

variable {α : Type}

/-! ## Values, terms and formulas -/

abbrev TV (α : Type) := Option ((k : Ty) × Dom α k)

def tapp : TV α → TV α → TV α
  | some ⟨.arr a b, f⟩, some ⟨c, x⟩ =>
    if h : c = a then some ⟨b, (f : Dom α a → Dom α b) (h ▸ x)⟩ else none
  | _, _ => none

def taccepts : TV α → Prop
  | some ⟨.prop, p⟩ => (p : Prop)
  | _ => False

def tcons (v : TV α) (ρ : Nat → TV α) : Nat → TV α
  | 0 => v
  | n+1 => ρ n

def tev (σ : Nat → TV α) : T → (Nat → TV α) → TV α
  | .free x, _ => σ x
  | .bound i, ρ => ρ i
  | .app f a, ρ => tapp (tev σ f ρ) (tev σ a ρ)
  | .all .ind body, ρ => some ⟨.prop, ∀ x : α, taccepts (tev σ body (tcons (some ⟨.ind, x⟩) ρ))⟩
  | .all _ _, _ => none

def tF (σ : Nat → TV α) : F → (Nat → TV α) → Prop
  | .atom t, ρ => taccepts (tev σ t ρ)
  | .neg p, ρ => ¬ tF σ p ρ
  | .disj p r, ρ => tF σ p ρ ∨ tF σ r ρ
  | .bind .univ a p, ρ => ∀ v : Dom α a, tF σ p (tcons (some ⟨a, v⟩) ρ)
  | .bind .exist a p, ρ => ∃ v : Dom α a, tF σ p (tcons (some ⟨a, v⟩) ρ)

def TModels (G : Ctx) (σ : Nat → TV α) : Prop :=
  ∀ i a, G i = some a → ∃ v : Dom α a, σ i = some ⟨a, v⟩

def tupdate (σ : Nat → TV α) (x : Nat) (v : TV α) : Nat → TV α :=
  fun i => if i = x then v else σ i

/-! ## Renaming and actions -/

theorem tev_ren (σ : Nat → TV α) (t : T) : ∀ (ρ δ : Nat → TV α) (r : Nat → Nat),
    (∀ i, δ (r i) = ρ i) → tev σ (ren r t) δ = tev σ t ρ := by
  induction t with
  | free => intros; rfl
  | bound i => intro ρ δ r h; exact h i
  | app f a ih jh =>
    intro ρ δ r h
    show tapp (tev σ (ren r f) δ) (tev σ (ren r a) δ) = tapp (tev σ f ρ) (tev σ a ρ)
    rw [ih ρ δ r h, jh ρ δ r h]
  | all a body ih =>
    intro ρ δ r h
    cases a with
    | ind =>
      have e : ∀ x : α, tev σ (ren (up r) body) (tcons (some ⟨.ind, x⟩) δ) =
          tev σ body (tcons (some ⟨.ind, x⟩) ρ) := fun x =>
        ih _ _ _ (fun i => by cases i with | zero => rfl | succ j => exact h j)
      simp only [ren, tev, e]
    | prop => rfl
    | arr _ _ => rfl

structure TRep (s : Action) (σ' ρ' σ ρ : Nat → TV α) : Prop where
  names : ∀ y, tev σ' (s.name y) ρ' = σ y
  indices : ∀ i, tev σ' (s.idx i) ρ' = ρ i

theorem TRep.under {s : Action} {σ' ρ' σ ρ : Nat → TV α} (h : TRep s σ' ρ' σ ρ) (z : TV α) :
    TRep (SectionB.under s) σ' (tcons z ρ') σ (tcons z ρ) where
  names y := (tev_ren σ' (s.name y) ρ' (tcons z ρ') Nat.succ (fun _ => rfl)).trans (h.names y)
  indices
    | 0 => rfl
    | i+1 => (tev_ren σ' (s.idx i) ρ' (tcons z ρ') Nat.succ (fun _ => rfl)).trans (h.indices i)

theorem act_eq (t : T) : ∀ {s : Action} {σ' ρ' σ ρ : Nat → TV α},
    TRep s σ' ρ' σ ρ → tev σ' (act s t) ρ' = tev σ t ρ := by
  induction t with
  | free y => intro s σ' ρ' σ ρ h; exact h.names y
  | bound i => intro s σ' ρ' σ ρ h; exact h.indices i
  | app f a ih jh =>
    intro s σ' ρ' σ ρ h
    show tapp (tev σ' (act s f) ρ') (tev σ' (act s a) ρ') = tapp (tev σ f ρ) (tev σ a ρ)
    rw [ih h, jh h]
  | all a body ih =>
    intro s σ' ρ' σ ρ h
    cases a with
    | ind =>
      have e : ∀ x : α, tev σ' (act (SectionB.under s) body) (tcons (some ⟨.ind, x⟩) ρ') =
          tev σ body (tcons (some ⟨.ind, x⟩) ρ) := fun x => ih (h.under _)
      simp only [act, tev, e]
    | prop => rfl
    | arr _ _ => rfl

theorem applyF_iff (u : F) : ∀ {s : Action} {σ' ρ' σ ρ : Nat → TV α},
    TRep s σ' ρ' σ ρ → (tF σ' (applyF s u) ρ' ↔ tF σ u ρ) := by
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
    | univ => exact forall_congr' fun v => ih (h.under _)
    | exist => exact exists_congr fun v => ih (h.under _)

theorem instantiate_iff (σ ρ : Nat → TV α) (y : Nat) (u : F) :
    tF σ (instantiateF (.free y) u) ρ ↔ tF σ u (tcons (σ y) ρ) :=
  applyF_iff u ⟨fun _ => rfl, fun i => by cases i <;> rfl⟩

theorem close_rep (σ ρ : Nat → TV α) (x : Nat) (v : TV α) :
    TRep (closeA x) σ (tcons v ρ) (tupdate σ x v) ρ where
  names y := by
    by_cases hy : y = x
    · subst hy; simp [closeA, tupdate, tev, tcons]
    · simp [closeA, tupdate, tev, hy]
  indices _ := rfl

theorem generalize_iff (σ ρ : Nat → TV α) (x : Nat) (k : Ty) (u : F) :
    tF σ (generalizeF x k u) ρ ↔ ∀ v : Dom α k, tF (tupdate σ x (some ⟨k, v⟩)) u ρ :=
  forall_congr' fun _ => applyF_iff u (close_rep σ ρ x _)

theorem shift_iff (σ ρ : Nat → TV α) (v : TV α) (u : F) :
    tF σ (shift u) (tcons v ρ) ↔ tF σ u ρ :=
  applyF_iff u ⟨fun _ => rfl, fun _ => rfl⟩

theorem insert_iff (σ ρ : Nat → TV α) (v w : TV α) (u : F) :
    tF σ (insertOuter u) (tcons w (tcons v ρ)) ↔ tF σ u (tcons w ρ) :=
  applyF_iff u (TRep.under ⟨fun _ => rfl, fun _ => rfl⟩ w)

theorem update_models {G : Ctx} {σ : Nat → TV α} {y : Nat} {k : Ty} (v : Dom α k)
    (m : TModels G σ) (hy : G y = some k) : TModels G (tupdate σ y (some ⟨k, v⟩)) := by
  intro i a e
  by_cases hi : i = y
  · subst hi; rw [hy] at e; cases e; exact ⟨v, by simp [tupdate]⟩
  · obtain ⟨w, hw⟩ := m i a e; exact ⟨w, by simp [tupdate, hi, hw]⟩

/-! ## Every definitional step is an equivalence once there is one individual -/


theorem expands_iff (x : α) (σ ρ : Nat → TV α) {p r : F} (e : Expands p r) : tF σ p ρ ↔ tF σ r ρ := by
  cases e with
  | @d01 a p => exact Classical.not_forall
  | @d02 a p => exact not_exists
  | @d03 a p r _ =>
    show (∀ v : Dom α a, _) ∨ _ ↔ ∀ v : Dom α a, _ ∨ tF σ (shift r) _
    simp only [shift_iff]
    exact ⟨fun h v => h.elim (fun l => .inl (l v)) .inr,
      fun h => (Classical.em (tF σ r ρ)).elim .inr fun n => .inl fun v => (h v).resolve_right n⟩
  | @d04 a p r _ =>
    show _ ∨ (∀ v : Dom α a, _) ↔ ∀ v : Dom α a, tF σ (shift r) _ ∨ _
    simp only [shift_iff]
    exact ⟨fun h v => h.elim .inl (fun l => .inr (l v)),
      fun h => (Classical.em (tF σ r ρ)).elim .inl fun n => .inr fun v => (h v).resolve_left n⟩
  | @d05 a p r _ =>
    show (∃ v : Dom α a, _) ∨ _ ↔ ∃ v : Dom α a, _ ∨ tF σ (shift r) _
    simp only [shift_iff]
    exact ⟨fun h => h.elim (fun ⟨v, l⟩ => ⟨v, .inl l⟩) (fun q => ⟨dom_default x a, .inr q⟩),
      fun ⟨v, h⟩ => h.elim (fun l => .inl ⟨v, l⟩) .inr⟩
  | @d06 a p r _ =>
    show _ ∨ (∃ v : Dom α a, _) ↔ ∃ v : Dom α a, tF σ (shift r) _ ∨ _
    simp only [shift_iff]
    exact ⟨fun h => h.elim (fun q => ⟨dom_default x a, .inl q⟩) (fun ⟨v, l⟩ => ⟨v, .inr l⟩),
      fun ⟨v, h⟩ => h.elim .inl (fun l => .inr ⟨v, l⟩)⟩
  | @d07 a b p r =>
    show (∀ v : Dom α a, _) ∨ (∃ w : Dom α b, _) ↔
      ∀ v : Dom α a, ∃ w : Dom α b, tF σ (shift p) _ ∨ tF σ (insertOuter r) _
    simp only [shift_iff, insert_iff]
    constructor
    · intro h v
      exact h.elim (fun l => ⟨dom_default x b, .inl (l v)⟩) (fun ⟨w, q⟩ => ⟨w, .inr q⟩)
    · intro h
      refine (Classical.em (∀ v : Dom α a, tF σ p (tcons (some ⟨a, v⟩) ρ))).elim .inl fun n => ?_
      obtain ⟨v, nv⟩ := Classical.not_forall.mp n
      obtain ⟨w, hw⟩ := h v
      exact .inr ⟨w, hw.resolve_left nv⟩
  | @d08 a b p r =>
    show (∃ w : Dom α b, _) ∨ (∀ v : Dom α a, _) ↔
      ∀ v : Dom α a, ∃ w : Dom α b, tF σ (insertOuter r) _ ∨ tF σ (shift p) _
    simp only [shift_iff, insert_iff]
    constructor
    · intro h v
      exact h.elim (fun ⟨w, q⟩ => ⟨w, .inl q⟩) (fun l => ⟨dom_default x b, .inr (l v)⟩)
    · intro h
      refine (Classical.em (∀ v : Dom α a, tF σ p (tcons (some ⟨a, v⟩) ρ))).elim .inr fun n => ?_
      obtain ⟨v, nv⟩ := Classical.not_forall.mp n
      obtain ⟨w, hw⟩ := h v
      exact .inl ⟨w, hw.resolve_right nv⟩

theorem ext03_iff (_x : α) (σ ρ : Nat → TV α) (a : Ty) (p r : F) :
    tF σ (disj (.bind univ a p) r) ρ ↔ tF σ (.bind univ a (disj p (shift r))) ρ := by
  show (∀ v : Dom α a, _) ∨ _ ↔ ∀ v : Dom α a, _ ∨ tF σ (shift r) _
  simp only [shift_iff]
  exact ⟨fun h v => h.elim (fun l => .inl (l v)) .inr,
    fun h => (Classical.em (tF σ r ρ)).elim .inr fun n => .inl fun v => (h v).resolve_right n⟩

theorem ext04_iff (_x : α) (σ ρ : Nat → TV α) (a : Ty) (p r : F) :
    tF σ (disj r (.bind univ a p)) ρ ↔ tF σ (.bind univ a (disj (shift r) p)) ρ := by
  show _ ∨ (∀ v : Dom α a, _) ↔ ∀ v : Dom α a, tF σ (shift r) _ ∨ _
  simp only [shift_iff]
  exact ⟨fun h v => h.elim .inl (fun l => .inr (l v)),
    fun h => (Classical.em (tF σ r ρ)).elim .inl fun n => .inr fun v => (h v).resolve_left n⟩

theorem ext05_iff (x : α) (σ ρ : Nat → TV α) (a : Ty) (p r : F) :
    tF σ (disj (.bind exist a p) r) ρ ↔ tF σ (.bind exist a (disj p (shift r))) ρ := by
  show (∃ v : Dom α a, _) ∨ _ ↔ ∃ v : Dom α a, _ ∨ tF σ (shift r) _
  simp only [shift_iff]
  exact ⟨fun h => h.elim (fun ⟨v, l⟩ => ⟨v, .inl l⟩) (fun q => ⟨dom_default x a, .inr q⟩),
    fun ⟨v, h⟩ => h.elim (fun l => .inl ⟨v, l⟩) .inr⟩

theorem ext06_iff (x : α) (σ ρ : Nat → TV α) (a : Ty) (p r : F) :
    tF σ (disj r (.bind exist a p)) ρ ↔ tF σ (.bind exist a (disj (shift r) p)) ρ := by
  show _ ∨ (∃ v : Dom α a, _) ↔ ∃ v : Dom α a, tF σ (shift r) _ ∨ _
  simp only [shift_iff]
  exact ⟨fun h => h.elim (fun q => ⟨dom_default x a, .inl q⟩) (fun ⟨v, l⟩ => ⟨v, .inr l⟩),
    fun ⟨v, h⟩ => h.elim .inl (fun l => .inr ⟨v, l⟩)⟩


theorem atstep_iff (x : α) {u w : F} (e : AtStep u w) :
    ∀ (σ ρ : Nat → TV α), tF σ u ρ ↔ tF σ w ρ := by
  induction e with
  | root d => exact fun σ ρ => expands_iff x σ ρ d
  | @bothUniv a b u w => exact fun σ ρ => ext03_iff x σ ρ a u (.bind univ b w)
  | @bothExist a b u w => exact fun σ ρ => ext05_iff x σ ρ a u (.bind exist b w)
  | negative _ ih => exact fun σ ρ => not_congr (ih σ ρ)
  | left _ ih => exact fun σ ρ => or_congr (ih σ ρ) .rfl
  | right _ ih => exact fun σ ρ => or_congr .rfl (ih σ ρ)
  | @binder u w q k _ ih =>
    intro σ ρ
    cases q with
    | univ => exact forall_congr' fun _ => ih σ _
    | exist => exact exists_congr fun _ => ih σ _

theorem xatstep_iff (x : α) {u w : F} (e : XAtStep u w) :
    ∀ (σ ρ : Nat → TV α), tF σ u ρ ↔ tF σ w ρ := by
  induction e with
  | base e => exact atstep_iff x e
  | @ext03 a p r => exact fun σ ρ => ext03_iff x σ ρ a p r
  | @ext04 a p r => exact fun σ ρ => ext04_iff x σ ρ a p r
  | @ext05 a p r => exact fun σ ρ => ext05_iff x σ ρ a p r
  | @ext06 a p r => exact fun σ ρ => ext06_iff x σ ρ a p r
  | negative _ ih => exact fun σ ρ => not_congr (ih σ ρ)
  | left _ ih => exact fun σ ρ => or_congr (ih σ ρ) .rfl
  | right _ ih => exact fun σ ρ => or_congr .rfl (ih σ ρ)
  | @binder u w q k _ ih =>
    intro σ ρ
    cases q with
    | univ => exact forall_congr' fun _ => ih σ _
    | exist => exact exists_congr fun _ => ih σ _

/-! ## Soundness of the unrestricted calculi -/

theorem witness_of {G : Ctx} {σ : Nat → TV α} (m : TModels G σ) {y : Nat} {k : Ty} (hy : G y = some k)
    (u : F) (ρ : Nat → TV α) (h : tF σ u (tcons (σ y) ρ)) : ∃ v : Dom α k, tF σ u (tcons (some ⟨k, v⟩) ρ) := by
  obtain ⟨v, hv⟩ := m y k hy
  exact ⟨v, hv ▸ h⟩

/-- **The original calculus is sound in the typed interpretation**, over
    every inhabited domain, with no restriction on its steps. -/
theorem tsound {G : Ctx} {m : Method} {u : F} (x : α) (d : Trace G m u) :
    ∀ σ : Nat → TV α, TModels G σ → ∀ ρ, tF σ u ρ := by
  induction d with
  | @pm911 i j k b l r fit =>
    intro σ m ρ
    by_cases h : tF σ (disj l r) ρ
    · refine .inr ?_
      rcases h with hl | hr
      · rw [fit.leftEq] at hl
        exact witness_of m fit.leftTy _ _ ((instantiate_iff σ ρ _ _).mp hl)
      · rw [fit.rightEq] at hr
        exact witness_of m fit.rightTy _ _ ((instantiate_iff σ ρ _ _).mp hr)
    · exact .inl h
  | @pm16 a b c =>
    intro σ _ ρ
    show ¬ (¬ tF σ b ρ ∨ tF σ c ρ) ∨ (¬ (tF σ a ρ ∨ tF σ b ρ) ∨ (tF σ a ρ ∨ tF σ c ρ))
    by_cases x : tF σ a ρ <;> by_cases y : tF σ b ρ <;> by_cases z : tF σ c ρ <;> simp [x, y, z]
  | @pm15 a b c =>
    intro σ _ ρ
    show ¬ (tF σ a ρ ∨ (tF σ b ρ ∨ tF σ c ρ)) ∨ (tF σ b ρ ∨ (tF σ a ρ ∨ tF σ c ρ))
    by_cases x : tF σ a ρ <;> by_cases y : tF σ b ρ <;> by_cases z : tF σ c ρ <;> simp [x, y, z]
  | @pm14 a b =>
    intro σ _ ρ
    show ¬ (tF σ a ρ ∨ tF σ b ρ) ∨ (tF σ b ρ ∨ tF σ a ρ)
    by_cases x : tF σ a ρ <;> by_cases y : tF σ b ρ <;> simp [x, y]
  | @pm13 a b =>
    intro σ _ ρ
    show ¬ tF σ b ρ ∨ (tF σ a ρ ∨ tF σ b ρ)
    by_cases x : tF σ a ρ <;> by_cases y : tF σ b ρ <;> simp [x, y]
  | @pm12 a =>
    intro σ _ ρ
    show ¬ (tF σ a ρ ∨ tF σ a ρ) ∨ tF σ a ρ
    by_cases x : tF σ a ρ <;> simp [x]
  | @pm21 a =>
    intro σ _ ρ
    show ¬ tF σ a ρ ∨ tF σ a ρ
    exact (Classical.em _).symm
  | @pm91 b y k hy _ =>
    intro σ m ρ
    by_cases h : tF σ (instantiateF (.free y) b) ρ
    · exact .inr (witness_of m hy _ _ ((instantiate_iff σ ρ _ _).mp h))
    · exact .inl h
  | detach _ _ ih jh => exact fun σ m ρ => (jh σ m ρ).resolve_left (fun n => n (ih σ m ρ))
  | fold e _ ih => exact fun σ m ρ => (expands_iff x σ ρ e).mpr (ih σ m ρ)
  | foldLeft e _ ih => exact fun σ m ρ => (ih σ m ρ).imp_left (expands_iff x σ ρ e).mpr
  | context e _ ih => exact fun σ m ρ => (atstep_iff x e σ ρ).mpr (ih σ m ρ)
  | unfoldDef e _ _ ih => exact fun σ m ρ => (atstep_iff x e σ ρ).mp (ih σ m ρ)
  | generalize hy _ _ ih =>
    exact fun σ m ρ => (generalize_iff σ ρ _ _ _).mpr fun v => ih _ (update_models v m hy) ρ
  | @pm101 b y k hy _ =>
    intro σ m ρ
    by_cases h : tF σ (.bind univ k b) ρ
    · refine .inr ((instantiate_iff σ ρ _ _).mpr ?_)
      obtain ⟨v, hv⟩ := m y k hy
      rw [hv]; exact h v
    · exact .inl h

theorem txsound {G : Ctx} {u : F} (x : α) (d : XTrace G u) :
    ∀ σ : Nat → TV α, TModels G σ → ∀ ρ, tF σ u ρ := by
  induction d with
  | base d => exact tsound x d
  | context e _ ih => exact fun σ m ρ => (xatstep_iff x e σ ρ).mpr (ih σ m ρ)
  | detach _ _ ih jh => exact fun σ m ρ => (jh σ m ρ).resolve_left (fun n => n (ih σ m ρ))
  | generalize hy _ _ ih =>
    exact fun σ m ρ => (generalize_iff σ ρ _ _ _).mpr fun v => ih _ (update_models v m hy) ρ

theorem tgsound {G : Ctx} {u : F} (x : α) (d : GTrace G u) :
    ∀ σ : Nat → TV α, TModels G σ → ∀ ρ, tF σ u ρ := by
  induction d with
  | base d => exact tsound x d
  | context e _ ih => exact fun σ m ρ => (xatstep_iff x e σ ρ).mpr (ih σ m ρ)
  | detach _ _ ih jh => exact fun σ m ρ => (jh σ m ρ).resolve_left (fun n => n (ih σ m ρ))
  | generalize hy _ _ ih =>
    exact fun σ m ρ => (generalize_iff σ ρ _ _ _).mpr fun v => ih _ (update_models v m hy) ρ
  | @g911 W a b hW _ ha hb _ _ _ =>
    intro σ m ρ
    by_cases h : tF σ (disj (instantiateF (.free a) W) (instantiateF (.free b) W)) ρ
    · refine .inr ?_
      rcases h with hl | hr
      · exact witness_of m ha _ _ ((instantiate_iff σ ρ _ _).mp hl)
      · exact witness_of m hb _ _ ((instantiate_iff σ ρ _ _).mp hr)
    · exact .inl h

end M2.SectionB.Typed

#print axioms M2.SectionB.Typed.tev_ren
#print axioms M2.SectionB.Typed.act_eq
#print axioms M2.SectionB.Typed.applyF_iff
#print axioms M2.SectionB.Typed.instantiate_iff
#print axioms M2.SectionB.Typed.generalize_iff
#print axioms M2.SectionB.Typed.expands_iff
#print axioms M2.SectionB.Typed.atstep_iff
#print axioms M2.SectionB.Typed.xatstep_iff
#print axioms M2.SectionB.Typed.tsound
#print axioms M2.SectionB.Typed.txsound
#print axioms M2.SectionB.Typed.tgsound
