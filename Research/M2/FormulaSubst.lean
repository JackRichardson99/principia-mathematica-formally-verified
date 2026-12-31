import Research.M2.TraceIStar9Subst
import Research.M2.QuantKit

/-
CC-009 · Substitution of quantifier-free formulas for predicate and
proposition names, in the unchanged calculus `Trace`. Experimental, AI-drafted,
pending review by Codex. `Trace` is not changed and no rule is added.

`TraceI.subst` (CL-163) puts terms for names. A compound matrix such as
∼φx ∨ ψx is a formula, not a term, so it was out of reach. Here a predicate
name f : ind → prop is replaced by a *matrix* U with one bound variable:
the atom f(t) becomes U opened at t. A proposition name is replaced by a
quantifier-free formula. All replacements are simultaneous.

The propositional primitives of `Trace` take only quantifier-free operands,
so the matrices must be quantifier-free (`Plain`). A matrix with a quantifier
is outside this theorem, by `SubstLevels.plain_obstruction`.
-/
namespace M2.SectionB.FSubst
open T F Q PredSubst Quant
open IndRecord

/-- What replaces each name: `pred f` a matrix, `prp p` a formula. -/
structure Sub where
  pred : Nat → Option F
  prp : Nat → Option F

/-- The atom f(t) becomes the matrix of f opened at t. -/
def sA (Θ : Sub) : T → F
  | .free p => match Θ.prp p with | some U => U | none => .atom (.free p)
  | .app (.free f) a => match Θ.pred f with
    | some U => instantiateF a U | none => .atom (.app (.free f) a)
  | t => .atom t

def sF (Θ : Sub) : F → F
  | .atom t => sA Θ t
  | .neg p => .neg (sF Θ p)
  | .disj p r => .disj (sF Θ p) (sF Θ r)
  | .bind q a p => .bind q a (sF Θ p)

/-- Admissible replacements in G. -/
structure Ok (G : Ctx) (Θ : Sub) : Prop where
  pred : ∀ f U, Θ.pred f = some U →
    G f = some (.arr .ind .prop) ∧ Plain U ∧ BodyAt G .ind U ∧ GenX.Uses 0 U
  prp : ∀ p U, Θ.prp p = some U → G p = some .prop ∧ Plain U ∧ Ready G U
  /-- Finitely many names occur in the replacements. -/
  bound : ∃ N, ∀ f U z, (Θ.pred f = some U ∨ Θ.prp f = some U) → Occurs z U → z < N

variable {G : Ctx} {Θ : Sub}

/-! ## Actions that commute with the replacement -/

def Simple (Θ : Sub) (t : T) : Prop :=
  (∃ i, t = bound i) ∨ ∃ z, t = free z ∧ Θ.pred z = none ∧ Θ.prp z = none

structure Stable (Θ : Sub) (s : Action) : Prop where
  fixed : ∀ y, (Θ.pred y ≠ none ∨ Θ.prp y ≠ none) → s.name y = free y
  names : ∀ y, Θ.pred y = none → Θ.prp y = none → Simple Θ (s.name y)
  idx : ∀ i, Simple Θ (s.idx i)
  image : ∀ f U z, (Θ.pred f = some U ∨ Θ.prp f = some U) → Occurs z U → s.name z = free z

theorem simple_lift {t : T} (h : Simple Θ t) : Simple Θ (liftT t) := by
  rcases h with ⟨i, rfl⟩ | ⟨z, rfl, a, b⟩
  · exact .inl ⟨i+1, rfl⟩
  · exact .inr ⟨z, rfl, a, b⟩

theorem Stable.under {s : Action} (h : Stable Θ s) : Stable Θ (SectionB.under s) where
  fixed y k := by show liftT (s.name y) = _; rw [h.fixed y k]; rfl
  names y a b := simple_lift (h.names y a b)
  idx i := by cases i with
    | zero => exact .inl ⟨0, rfl⟩
    | succ j => exact simple_lift (h.idx j)
  image f U z a b := by show liftT (s.name z) = _; rw [h.image f U z a b]; rfl

theorem act_plain0 {s : Action} {t : T} (hp : PlainTerm t) (hs : Scoped 0 t)
    (hn : ∀ z, FV z t → s.name z = free z) : act s t = t := by
  induction t with
  | free z => exact hn z rfl
  | bound i => exact absurd hs (Nat.not_lt_zero i)
  | app f a ih jh =>
    exact congrArg₂ app (ih hp.1 hs.1 fun z h => hn z (.inl h)) (jh hp.2 hs.2 fun z h => hn z (.inr h))
  | all => exact hp.elim

theorem apply_plain0 {s : Action} {U : F} (hp : Plain U) (hs : Scope 0 U)
    (hn : ∀ z, Occurs z U → s.name z = free z) : applyF s U = U := by
  induction U with
  | atom t => exact congrArg F.atom (act_plain0 hp hs hn)
  | neg _ ih => exact congrArg F.neg (ih hp hs hn)
  | disj _ _ ih jh => rw [applyF, ih hp.1 hs.1 fun z h => hn z (.inl h),
      jh hp.2 hs.2 fun z h => hn z (.inr h)]
  | bind => exact hp.elim

theorem act_inst {s : Action} (a : T) {t : T} (hp : PlainTerm t) (hs : Scoped 1 t)
    (hn : ∀ z, FV z t → s.name z = free z) :
    act s (act (openA a) t) = act (openA (act s a)) t := by
  induction t with
  | free z => exact hn z rfl
  | bound i => cases i with
    | zero => rfl
    | succ j => exact absurd (Nat.lt_of_succ_lt_succ hs) (Nat.not_lt_zero j)
  | app f b ih jh =>
    exact congrArg₂ app (ih hp.1 hs.1 fun z h => hn z (.inl h)) (jh hp.2 hs.2 fun z h => hn z (.inr h))
  | all => exact hp.elim

theorem apply_inst {s : Action} (a : T) {U : F} (hp : Plain U) (hs : Scope 1 U)
    (hn : ∀ z, Occurs z U → s.name z = free z) :
    applyF s (instantiateF a U) = instantiateF (act s a) U := by
  induction U with
  | atom t => exact congrArg F.atom (act_inst a hp hs hn)
  | neg _ ih => exact congrArg F.neg (ih hp hs hn)
  | disj _ _ ih jh =>
    show F.disj _ _ = F.disj _ _
    rw [ih hp.1 hs.1 fun z h => hn z (.inl h), jh hp.2 hs.2 fun z h => hn z (.inr h)]
  | bind => exact hp.elim

theorem sA_simple {t : T} (h : Simple Θ t) : sA Θ t = .atom t := by
  rcases h with ⟨i, rfl⟩ | ⟨z, rfl, _, b⟩
  · rfl
  · simp [sA, b]

theorem sA_app_simple {t a : T} (h : Simple Θ t) : sA Θ (app t a) = .atom (app t a) := by
  rcases h with ⟨i, rfl⟩ | ⟨z, rfl, b, _⟩
  · rfl
  · simp [sA, b]

/-- **The replacement commutes with every stable action**: opening at a name
    or a bound variable, closing at a name outside the matrices, weakening. -/
theorem sF_apply (K : Ok G Θ) (u : F) : ∀ {s : Action}, Stable Θ s →
    sF Θ (applyF s u) = applyF s (sF Θ u) := by
  induction u with
  | atom t =>
    intro s h
    show sA Θ (act s t) = applyF s (sA Θ t)
    cases t with
    | bound i => exact sA_simple (h.idx i)
    | all a b => rfl
    | free y =>
      cases e : Θ.prp y with
      | some U =>
        have := K.prp y U e
        show sA Θ (s.name y) = _
        rw [h.fixed y (.inr (by simp [e]))]
        simp only [sA, e]
        exact (apply_plain0 this.2.1 this.2.2.2 fun z o => h.image y U z (.inr e) o).symm
      | none =>
        have r : applyF s (sA Θ (free y)) = .atom (s.name y) := by simp only [sA, e]; rfl
        rw [r]
        show sA Θ (s.name y) = _
        cases e' : Θ.pred y with
        | some U => rw [h.fixed y (.inl (by simp [e']))]; simp [sA, e]
        | none => exact sA_simple (h.names y e' e)
    | app f a =>
      cases f with
      | bound i => exact sA_app_simple (h.idx i)
      | app _ _ => rfl
      | all _ _ => rfl
      | free g =>
        show sA Θ (app (s.name g) (act s a)) = _
        cases e : Θ.pred g with
        | some U =>
          have := K.pred g U e
          rw [h.fixed g (.inl (by simp [e]))]
          simp only [sA, e]
          exact (apply_inst a this.2.1 this.2.2.1.2 fun z o => h.image g U z (.inl e) o).symm
        | none =>
          have r : applyF s (sA Θ (app (free g) a)) = .atom (app (s.name g) (act s a)) := by
            simp only [sA, e]; rfl
          rw [r]
          cases e' : Θ.prp g with
          | some U => rw [h.fixed g (.inr (by simp [e']))]; simp [sA, e]
          | none => exact sA_app_simple (h.names g e e')
  | neg _ ih => intro s h; exact congrArg F.neg (ih h)
  | disj _ _ ih jh => intro s h; show F.disj _ _ = F.disj _ _; rw [ih h, jh h]
  | bind q a _ ih => intro s h; exact congrArg (F.bind q a) (ih h.under)

theorem stable_weak : Stable Θ weak where
  fixed _ _ := rfl
  names y a b := .inr ⟨y, rfl, a, b⟩
  idx i := .inl ⟨i+1, rfl⟩
  image _ _ _ _ _ := rfl

/-- An individual name is never replaced. -/
theorem ind_none (K : Ok G Θ) {y : Nat} (hy : G y = some .ind) : Θ.pred y = none ∧ Θ.prp y = none := by
  constructor
  · cases e : Θ.pred y with
    | none => rfl
    | some U => have := (K.pred y U e).1; rw [hy] at this; cases this
  · cases e : Θ.prp y with
    | none => rfl
    | some U => have := (K.prp y U e).1; rw [hy] at this; cases this

theorem stable_open (K : Ok G Θ) {y : Nat} (hy : G y = some .ind) : Stable Θ (openA (free y)) where
  fixed _ _ := rfl
  names z a b := .inr ⟨z, rfl, a, b⟩
  idx i := by cases i with
    | zero => exact .inr ⟨y, rfl, ind_none K hy⟩
    | succ j => exact .inl ⟨j, rfl⟩
  image _ _ _ _ _ := rfl

theorem stable_close (K : Ok G Θ) {y : Nat} (hy : G y = some .ind)
    (fresh : ∀ f U, (Θ.pred f = some U ∨ Θ.prp f = some U) → ¬ Occurs y U) :
    Stable Θ (closeA y) where
  fixed z h := by
    have := ind_none K hy
    have ne : z ≠ y := fun e => by subst e; exact h.elim (· this.1) (· this.2)
    simp [closeA, ne]
  names z a b := by
    by_cases e : z = y
    · exact .inl ⟨0, by simp [closeA, e]⟩
    · exact .inr ⟨z, by simp [closeA, e], a, b⟩
  idx i := .inl ⟨i+1, rfl⟩
  image f U z h o := by
    have ne : z ≠ y := fun e => by subst e; exact fresh f U h o
    simp [closeA, ne]

theorem sF_shift (K : Ok G Θ) (u : F) : sF Θ (shift u) = shift (sF Θ u) := sF_apply K u stable_weak
theorem sF_insert (K : Ok G Θ) (u : F) : sF Θ (insertOuter u) = insertOuter (sF Θ u) :=
  sF_apply K u stable_weak.under
theorem sF_open (K : Ok G Θ) {y : Nat} (hy : G y = some .ind) (u : F) :
    sF Θ (instantiateF (free y) u) = instantiateF (free y) (sF Θ u) := sF_apply K u (stable_open K hy)

/-! ## Side conditions are kept -/

theorem plain_open {a : T} (ha : PlainTerm a) {U : F} (h : Plain U) : Plain (instantiateF a U) := by
  have tm : ∀ t : T, PlainTerm t → PlainTerm (act (openA a) t) := fun t => by
    induction t with
    | free => exact fun _ => trivial
    | bound i => intro _; cases i with | zero => exact ha | succ j => trivial
    | app _ _ ih jh => exact fun h => ⟨ih h.1, jh h.2⟩
    | all => exact fun h => h.elim
  induction U with
  | atom t => exact tm t h
  | neg _ ih => exact ih h
  | disj _ _ ih jh => exact ⟨ih h.1, jh h.2⟩
  | bind => exact h.elim

theorem sF_plain (K : Ok G Θ) {u : F} (h : Plain u) : Plain (sF Θ u) := by
  induction u with
  | atom t =>
    show Plain (sA Θ t)
    unfold sA
    split
    · split
      · next e => exact (K.prp _ _ e).2.1
      · exact h
    · split
      · next e => exact plain_open h.2 (K.pred _ _ e).2.1
      · exact h
    · exact h
  | neg _ ih => exact ih h
  | disj _ _ ih jh => exact ⟨ih h.1, jh h.2⟩
  | bind => exact h.elim

theorem maps_body {B : Ctx} {a : T} (ha : Has G B a .ind) :
    Maps (openA a) G (push .ind emptyB) B where
  names _ _ h := .var h
  indices i k h := by cases i with
    | zero => cases h; exact ha
    | succ j => cases h

theorem maps_id {B : Ctx} : Maps ⟨free, bound⟩ G emptyB B where
  names _ _ h := .var h
  indices _ _ h := by cases h

theorem sF_typed (K : Ok G Θ) {u : F} : ∀ {B : Ctx}, Typed G B u → Typed G B (sF Θ u) := by
  induction u with
  | atom t =>
    intro B h
    show Typed G B (sA Θ t)
    unfold sA
    split
    · split
      · next p U e =>
        have := (K.prp _ _ e).2
        have k := apply_ty (maps_id (B := B)) this.2.1
        rwa [apply_plain0 this.1 this.2.2 fun _ _ => rfl] at k
      · exact h
    · split
      · next f a U e =>
        obtain ⟨hf, _, hb, _⟩ := K.pred _ _ e
        cases h with
        | ap p q => cases p with
          | var p => rw [hf] at p; cases p; exact apply_ty (maps_body q) hb.1
      · exact h
    · exact h
  | neg _ ih => intro B h; exact ih h
  | disj _ _ ih jh => intro B h; exact ⟨ih h.1, jh h.2⟩
  | bind _ _ _ ih => intro B h; exact ih h

theorem sF_scope (K : Ok G Θ) {u : F} : ∀ {n : Nat}, Scope n u → Scope n (sF Θ u) := by
  induction u with
  | atom t =>
    intro n h
    show Scope n (sA Θ t)
    unfold sA
    split
    · split
      · next p U e =>
        have := (K.prp _ _ e).2
        have k := apply_scope (s := ⟨free, bound⟩) (n := 0) (m := n)
          ⟨fun _ => trivial, fun i h => absurd h (Nat.not_lt_zero i)⟩ this.2.2
        rwa [apply_plain0 this.1 this.2.2 fun _ _ => rfl] at k
      · exact h
    · split
      · next f a U e =>
        refine apply_scope (n := 1) ⟨fun _ => trivial, fun i hi => ?_⟩ (K.pred _ _ e).2.2.1.2
        cases i with
        | zero => exact h.2
        | succ j => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero j)
      · exact h
    · exact h
  | neg _ ih => intro n h; exact ih h
  | disj _ _ ih jh => intro n h; exact ⟨ih h.1, jh h.2⟩
  | bind _ _ _ ih => intro n h; exact ih h

theorem sF_ready (K : Ok G Θ) {u : F} (h : Ready G u) : Ready G (sF Θ u) :=
  ⟨sF_typed K h.1, sF_scope K h.2⟩
theorem sF_body (K : Ok G Θ) {k : Ty} {u : F} (h : BodyAt G k u) : BodyAt G k (sF Θ u) :=
  ⟨sF_typed K h.1, sF_scope K h.2⟩

theorem fv_inst {y : Nat} {a t : T} (ha : FV y a) (h : GenX.UsesT 0 t) (hp : PlainTerm t) :
    FV y (act (openA a) t) := by
  induction t with
  | free => exact h.elim
  | bound i => have e : i = 0 := h; subst e; exact ha
  | app _ _ ih jh => exact h.elim (fun h => .inl (ih h hp.1)) (fun h => .inr (jh h hp.2))
  | all => exact hp.elim

theorem occurs_inst {y : Nat} {a : T} {U : F} (ha : FV y a) (h : GenX.Uses 0 U) (hp : Plain U) :
    Occurs y (instantiateF a U) := by
  induction U with
  | atom t => exact fv_inst ha h hp
  | neg _ ih => exact ih h hp
  | disj _ _ ih jh => exact h.elim (fun h => .inl (ih h hp.1)) (fun h => .inr (jh h hp.2))
  | bind => exact hp.elim

/-- An individual name stays free: its atoms are opened matrices, and each
    matrix contains its bound variable. -/
theorem sF_occurs (K : Ok G Θ) {y : Nat} (hy : G y = some .ind) {u : F} (h : Occurs y u) :
    Occurs y (sF Θ u) := by
  have hn := ind_none K hy
  induction u with
  | atom t =>
    show Occurs y (sA Θ t)
    unfold sA
    split
    · split
      · rename_i p _ U e
        have k : p = y := h
        subst k; rw [hn.2] at e; cases e
      · exact h
    · split
      · rename_i f a _ U e
        have k := K.pred _ _ e
        rcases h with h | h
        · have q : f = y := h
          subst q; rw [hn.1] at e; cases e
        · exact occurs_inst h k.2.2.2 k.2.1
      · exact h
    · exact h
  | neg _ ih => exact ih h
  | disj _ _ ih jh => exact h.elim (fun h => .inl (ih h)) (fun h => .inr (jh h))
  | bind _ _ _ ih => exact ih h

theorem sF_expands (K : Ok G Θ) {u w : F} (e : Expands u w) : Expands (sF Θ u) (sF Θ w) := by
  cases e with
  | d01 => exact .d01
  | d02 => exact .d02
  | d03 h => simp only [sF, sF_shift K]; exact .d03 (sF_plain K h)
  | d04 h => simp only [sF, sF_shift K]; exact .d04 (sF_plain K h)
  | d05 h => simp only [sF, sF_shift K]; exact .d05 (sF_plain K h)
  | d06 h => simp only [sF, sF_shift K]; exact .d06 (sF_plain K h)
  | d07 => simp only [sF, sF_shift K, sF_insert K]; exact .d07
  | d08 => simp only [sF, sF_shift K, sF_insert K]; exact .d08

theorem sF_step (K : Ok G Θ) {u w : F} (e : AtStep u w) : AtStep (sF Θ u) (sF Θ w) := by
  induction e with
  | root e => exact .root (sF_expands K e)
  | @bothUniv a b u w =>
    simp only [sF]; rw [sF_shift K (.bind univ b w)]; exact .bothUniv
  | @bothExist a b u w =>
    simp only [sF]; rw [sF_shift K (.bind exist b w)]; exact .bothExist
  | negative _ ih => exact .negative ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | binder _ ih => exact .binder ih

/-! ## The substitution theorem -/

theorem fits (K : Ok G Θ) {i j : Nat} {u l r : F} (f : Fits911 G i j .ind u l r) :
    Fits911 G i j .ind (sF Θ u) (sF Θ l) (sF Θ r) :=
  ⟨f.leftTy, f.rightTy, sF_plain K f.elementary, sF_body K f.body,
    by rw [f.leftEq, sF_open K f.leftTy], by rw [f.rightEq, sF_open K f.rightTy]⟩

theorem subst_aux (K : Ok G Θ) {N : Nat}
    (hN : ∀ f U z, (Θ.pred f = some U ∨ Θ.prp f = some U) → Occurs z U → z < N)
    {m : Method} {u : F} (d : TraceW (fun y _ => G y = some .ind ∧ N ≤ y) (WI G) G m u) :
    Trace G m (sF Θ u) := by
  induction d with
  | pm911 wi wj f =>
    have e : _ = _ := wi.symm.trans f.leftTy; cases e; exact .pm911 (fits K f)
  | pm16 a b c d e f =>
    exact .pm16 (sF_plain K a) (sF_plain K b) (sF_plain K c)
      (sF_ready K d) (sF_ready K e) (sF_ready K f)
  | pm15 a b c d e f =>
    exact .pm15 (sF_plain K a) (sF_plain K b) (sF_plain K c)
      (sF_ready K d) (sF_ready K e) (sF_ready K f)
  | pm14 a b c d => exact .pm14 (sF_plain K a) (sF_plain K b) (sF_ready K c) (sF_ready K d)
  | pm13 a b c d => exact .pm13 (sF_plain K a) (sF_plain K b) (sF_ready K c) (sF_ready K d)
  | pm12 a b => exact .pm12 (sF_plain K a) (sF_ready K b)
  | pm21 a b => exact .pm21 (sF_plain K a) (sF_ready K b)
  | @pm91 u y k w hy hb =>
    have e : _ = _ := w.symm.trans hy; cases e
    show Trace G _ (impliesF (sF Θ (instantiateF (free y) u)) (.bind exist .ind (sF Θ u)))
    rw [sF_open K hy]; exact .pm91 hy (sF_body K hb)
  | detach _ _ ih jh => exact .detach ih jh
  | fold e _ ih => exact .fold (sF_expands K e) ih
  | foldLeft e _ ih => exact .foldLeft (sF_expands K e) ih
  | context e _ ih => exact .context (sF_step K e) ih
  | unfoldDef e r _ ih => exact .unfoldDef (sF_step K e) (sF_ready K r) ih
  | @generalize u y k hy ho hr _ ih =>
    have e : _ = _ := hr.1.symm.trans hy; cases e
    have st : Stable Θ (closeA y) := stable_close K hy fun f U h o =>
      Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hN f U y h o) hr.2)
    show Trace G _ (.bind univ .ind (sF Θ (abstractF y u)))
    rw [show sF Θ (abstractF y u) = abstractF y (sF Θ u) from sF_apply K u st]
    exact .generalize hy (sF_occurs K hy ho) ih
  | @pm101 u y k w hy hb =>
    have e : _ = _ := w.symm.trans hy; cases e
    show Trace G _ (impliesF (.bind univ .ind (sF Θ u)) (sF Θ (instantiateF (free y) u)))
    rw [sF_open K hy]; exact .pm101 hy (sF_body K hb)

/-- **Substitution of matrices for predicate names in `Trace`.** Given
    unboundedly many individual names, every `TraceI` derivation carries over
    to any admissible quantifier-free replacement. Generalized names are first
    made fresh, so no capture condition is left to the user. -/
theorem formula_subst (sup : RenameGen.Supply G .ind) (K : Ok G Θ) {m : Method} {u : F}
    (d : TraceI G m u) : Trace G m (sF Θ u) := by
  obtain ⟨N, hN⟩ := K.bound
  exact subst_aux K hN (d.freshen sup N)

/-! ## Reading the results -/

theorem open_bound0 {U : F} (hp : Plain U) (hs : Scope 1 U) : instantiateF (bound 0) U = U := by
  have tm : ∀ t : T, PlainTerm t → Scoped 1 t → act (openA (bound 0)) t = t := fun t => by
    induction t with
    | free => exact fun _ _ => rfl
    | bound i => intro _ h; cases i with
      | zero => rfl
      | succ j => exact absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero j)
    | app _ _ ih jh => exact fun h k => congrArg₂ app (ih h.1 k.1) (jh h.2 k.2)
    | all => exact fun h => h.elim
  induction U with
  | atom t => exact congrArg F.atom (tm t hp hs)
  | neg _ ih => exact congrArg F.neg (ih hp hs)
  | disj p r ih jh =>
    show F.disj (instantiateF (bound 0) p) (instantiateF (bound 0) r) = _
    rw [ih hp.1 hs.1, jh hp.2 hs.2]
  | bind => exact hp.elim

end M2.SectionB.FSubst

#print axioms M2.SectionB.FSubst.simple_lift
#print axioms M2.SectionB.FSubst.Stable.under
#print axioms M2.SectionB.FSubst.act_plain0
#print axioms M2.SectionB.FSubst.apply_plain0
#print axioms M2.SectionB.FSubst.act_inst
#print axioms M2.SectionB.FSubst.apply_inst
#print axioms M2.SectionB.FSubst.sA_simple
#print axioms M2.SectionB.FSubst.sA_app_simple
#print axioms M2.SectionB.FSubst.sF_apply
#print axioms M2.SectionB.FSubst.stable_weak
#print axioms M2.SectionB.FSubst.ind_none
#print axioms M2.SectionB.FSubst.stable_open
#print axioms M2.SectionB.FSubst.stable_close
#print axioms M2.SectionB.FSubst.sF_shift
#print axioms M2.SectionB.FSubst.sF_insert
#print axioms M2.SectionB.FSubst.sF_open
#print axioms M2.SectionB.FSubst.plain_open
#print axioms M2.SectionB.FSubst.sF_plain
#print axioms M2.SectionB.FSubst.maps_body
#print axioms M2.SectionB.FSubst.maps_id
#print axioms M2.SectionB.FSubst.sF_typed
#print axioms M2.SectionB.FSubst.sF_scope
#print axioms M2.SectionB.FSubst.sF_ready
#print axioms M2.SectionB.FSubst.sF_body
#print axioms M2.SectionB.FSubst.fv_inst
#print axioms M2.SectionB.FSubst.occurs_inst
#print axioms M2.SectionB.FSubst.sF_occurs
#print axioms M2.SectionB.FSubst.sF_expands
#print axioms M2.SectionB.FSubst.sF_step
#print axioms M2.SectionB.FSubst.fits
#print axioms M2.SectionB.FSubst.subst_aux
#print axioms M2.SectionB.FSubst.formula_subst
#print axioms M2.SectionB.FSubst.open_bound0
