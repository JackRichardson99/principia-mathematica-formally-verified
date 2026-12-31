import Research.M2.General921X

/-
CL-070 · General quantifier extraction on the experimental branch, and the
general ∗9·21 (CL-071). Experimental: relative to `XAtStep.ext03`–`ext06`.
AI-drafted, pending review.

Note of 30 December 2026. `pm921_general` is a syntactic result, under `Supply`, `Ready`
and `Good`, and stands. `pm921_general_valid` is VACUOUS, because `XStepsHold` is
false wherever `G` has a model. Its conclusion is proved directly, without any
provision, as `ISound.pm921_valid`.
-/
namespace M2.SectionB.GenX
open T F Q Scope921 XScope

/-! ## 1. Composition of actions -/

structure Comp (s d c : Action) : Prop where
  names : ∀ y, act d (s.name y) = c.name y
  indices : ∀ i, act d (s.idx i) = c.idx i

theorem comp_under {s d c : Action} (h : Comp s d c) : Comp (under s) (under d) (under c) where
  names y := (weaken_act d (s.name y)).trans (congrArg liftT (h.names y))
  indices i := by
    cases i with
    | zero => rfl
    | succ j => exact (weaken_act d (s.idx j)).trans (congrArg liftT (h.indices j))

theorem comp_term {s d c : Action} (h : Comp s d c) (t : T) : act d (act s t) = act c t := by
  induction t generalizing s d c with
  | free y => exact h.names y
  | bound i => exact h.indices i
  | app f a ih jh => exact congrArg₂ app (ih h) (jh h)
  | all k u ih => exact congrArg (all k) (ih (comp_under h))

theorem comp_formula {s d c : Action} (h : Comp s d c) (p : F) :
    applyF d (applyF s p) = applyF c p := by
  induction p generalizing s d c with
  | atom w => exact congrArg F.atom (comp_term h w)
  | neg _ ih => exact congrArg F.neg (ih h)
  | disj l r ih jh => rw [applyF, applyF, applyF, ih h, jh h]
  | bind q k _ ih => exact congrArg (F.bind q k) (ih (comp_under h))

/-- Two actions that agree on indices and on every name but `z`. -/
structure SameBut (z : Nat) (s s' : Action) : Prop where
  names : ∀ y, y ≠ z → s.name y = s'.name y
  indices : ∀ i, s.idx i = s'.idx i

theorem same_under {z : Nat} {s s' : Action} (h : SameBut z s s') : SameBut z (under s) (under s') where
  names y ne := congrArg liftT (h.names y ne)
  indices i := by
    cases i with
    | zero => rfl
    | succ j => exact congrArg liftT (h.indices j)

theorem same_term {z : Nat} {s s' : Action} (h : SameBut z s s') {t : T} (fresh : ¬ FV z t) :
    act s t = act s' t := by
  induction t generalizing s s' with
  | free y => exact h.names y fresh
  | bound i => exact h.indices i
  | app f a ih jh => exact congrArg₂ app (ih h (fun o => fresh (.inl o))) (jh h (fun o => fresh (.inr o)))
  | all k u ih => exact congrArg (all k) (ih (same_under h) fresh)

theorem same_formula {z : Nat} {s s' : Action} (h : SameBut z s s') {p : F} (fresh : ¬ Occurs z p) :
    applyF s p = applyF s' p := by
  induction p generalizing s s' with
  | atom w => exact congrArg F.atom (same_term h fresh)
  | neg _ ih => exact congrArg F.neg (ih h fresh)
  | disj l r ih jh =>
    rw [applyF, applyF, ih h (fun o => fresh (.inl o)), jh h (fun o => fresh (.inr o))]
  | bind q k _ ih => exact congrArg (F.bind q k) (ih (same_under h) fresh)

/-- A renaming action acts as `ren`. -/
theorem ren_act (s : Action) (r : Nat → Nat) (hn : ∀ y, s.name y = free y)
    (hi : ∀ i, s.idx i = bound (r i)) (t : T) : act s t = ren r t := by
  induction t generalizing s r with
  | free y => exact hn y
  | bound i => exact hi i
  | app f a ih jh => exact congrArg₂ app (ih s r hn hi) (jh s r hn hi)
  | all k u ih =>
    exact congrArg (all k) (ih (under s) (up r) (fun y => congrArg liftT (hn y))
      (fun i => by cases i with
        | zero => rfl
        | succ j => exact congrArg liftT (hi j)))

theorem act_weak (t : T) : act weak t = liftT t := ren_act weak Nat.succ (fun _ => rfl) (fun _ => rfl) t

/-! ## 2. The identities the derivations need -/

/-- Opening index 1 cancels an inserted outer binder. -/
theorem open_insert (v : T) (r : F) : applyF (under (openA v)) (insertOuter r) = r :=
  inverse_formula (inverse_under ⟨fun _ => rfl, fun _ => rfl⟩) r

/-- Opening index 1 of a shifted formula is the shift of the opened formula. -/
theorem open_shift_under (v : T) (p : F) :
    applyF (under (openA v)) (applyF weak p) = applyF weak (applyF (openA v) p) :=
  (comp_formula (c := ⟨free, fun i => liftT ((openA v).idx i)⟩) ⟨fun _ => rfl, fun _ => rfl⟩ p).trans
    (comp_formula (c := ⟨free, fun i => liftT ((openA v).idx i)⟩)
      ⟨fun _ => rfl, fun _ => act_weak _⟩ p).symm

theorem same_close_weak (z : Nat) : SameBut z (closeA z) weak where
  names y ne := by
    change (if y = z then bound 0 else free y) = free y
    split
    · exact absurd ‹y = z› ne
    · rfl
  indices _ := rfl

/-- Closing a fresh name under one binder is inserting an outer binder. -/
theorem close_fresh_under {z : Nat} {p : F} (fresh : ¬ Occurs z p) :
    applyF (under (closeA z)) p = applyF (under weak) p :=
  same_formula (same_under (same_close_weak z)) fresh

/-- Closing under one binder commutes with a shift. -/
theorem close_shift_under (z : Nat) (q : F) :
    applyF (under (closeA z)) (applyF weak q) = applyF weak (applyF (closeA z) q) :=
  (comp_formula (c := ⟨fun y => liftT ((closeA z).name y), fun i => bound (i+2)⟩)
      ⟨fun _ => rfl, fun _ => rfl⟩ q).trans
    (comp_formula (c := ⟨fun y => liftT ((closeA z).name y), fun i => bound (i+2)⟩)
      ⟨fun _ => act_weak _, fun _ => rfl⟩ q).symm

/-! ## 3. Measures and side conditions -/

/-- Quantifier count, the termination measure. -/
def qc : F → Nat
  | .atom _ => 0
  | .neg p => qc p
  | .disj p r => qc p + qc r
  | .bind _ _ p => qc p + 1

theorem qc_apply (s : Action) (p : F) : qc (applyF s p) = qc p := by
  induction p generalizing s with
  | atom => rfl
  | neg _ ih => exact ih s
  | disj _ _ ih jh => show qc _ + qc _ = qc _ + qc _; rw [ih s, jh s]
  | bind _ _ _ ih => show qc _ + 1 = qc _ + 1; rw [ih (under s)]

/-- Index `k` occurs in a term or formula. -/
def UsesT : Nat → T → Prop
  | _, .free _ => False
  | k, .bound i => i = k
  | k, .app f a => UsesT k f ∨ UsesT k a
  | k, .all _ t => UsesT (k+1) t

def Uses : Nat → F → Prop
  | k, .atom t => UsesT k t
  | k, .neg p => Uses k p
  | k, .disj p r => Uses k p ∨ Uses k r
  | k, .bind _ _ p => Uses (k+1) p

/-- Every quantifier binds an occurrence (∗9·13 needs one). -/
def NonVac : F → Prop
  | .atom _ => True
  | .neg p => NonVac p
  | .disj p r => NonVac p ∧ NonVac r
  | .bind _ _ p => Uses 0 p ∧ NonVac p

/-- Every quantifier is over individuals, as in ∗9. -/
def IndOnly : F → Prop
  | .atom _ => True
  | .neg p => IndOnly p
  | .disj p r => IndOnly p ∧ IndOnly r
  | .bind _ a p => a = .ind ∧ IndOnly p

/-- Atoms contain no term-level quantifier. -/
def Adm : F → Prop
  | .atom t => PlainTerm t
  | .neg p => Adm p
  | .disj p r => Adm p ∧ Adm r
  | .bind _ _ p => Adm p

theorem uses_act {t : T} {s : Action} {j k : Nat} (h : UsesT j t) (e : s.idx j = bound k) :
    UsesT k (act s t) := by
  induction t generalizing s j k with
  | free => exact h.elim
  | bound i =>
    have : i = j := h
    subst this
    show UsesT k (s.idx i); rw [e]; rfl
  | app f a ih jh => exact h.elim (fun x => .inl (ih x e)) (fun x => .inr (jh x e))
  | all _ u ih =>
    exact ih (s := under s) (j := j+1) (k := k+1) h (by show liftT (s.idx j) = _; rw [e]; rfl)

theorem uses_apply {p : F} {s : Action} {j k : Nat} (h : Uses j p) (e : s.idx j = bound k) :
    Uses k (applyF s p) := by
  induction p generalizing s j k with
  | atom t => exact uses_act h e
  | neg _ ih => exact ih h e
  | disj _ _ ih jh => exact h.elim (fun x => .inl (ih x e)) (fun x => .inr (jh x e))
  | bind _ _ _ ih =>
    exact ih (s := under s) (j := j+1) (k := k+1) h (by show liftT (s.idx j) = _; rw [e]; rfl)

theorem nonvac_apply {p : F} (h : NonVac p) (s : Action) : NonVac (applyF s p) := by
  induction p generalizing s with
  | atom => exact True.intro
  | neg _ ih => exact ih h s
  | disj _ _ ih jh => exact ⟨ih h.1 s, jh h.2 s⟩
  | bind _ _ _ ih => exact ⟨uses_apply (s := under s) h.1 rfl, ih h.2 (under s)⟩

theorem ind_apply {p : F} (h : IndOnly p) (s : Action) : IndOnly (applyF s p) := by
  induction p generalizing s with
  | atom => exact True.intro
  | neg _ ih => exact ih h s
  | disj _ _ ih jh => exact ⟨ih h.1 s, jh h.2 s⟩
  | bind _ _ _ ih => exact ⟨h.1, ih h.2 (under s)⟩

theorem occurs_act {t : T} {s : Action} {j z : Nat} (h : UsesT j t) (e : s.idx j = free z) :
    FV z (act s t) := by
  induction t generalizing s j with
  | free => exact h.elim
  | bound i =>
    have : i = j := h
    subst this
    show FV z (s.idx i); rw [e]; rfl
  | app f a ih jh => exact h.elim (fun x => .inl (ih x e)) (fun x => .inr (jh x e))
  | all _ u ih =>
    exact ih (s := under s) (j := j+1) h (by show liftT (s.idx j) = _; rw [e]; rfl)

theorem occurs_apply {p : F} {s : Action} {j z : Nat} (h : Uses j p) (e : s.idx j = free z) :
    Occurs z (applyF s p) := by
  induction p generalizing s j with
  | atom t => exact occurs_act h e
  | neg _ ih => exact ih h e
  | disj _ _ ih jh => exact h.elim (fun x => .inl (ih x e)) (fun x => .inr (jh x e))
  | bind _ _ _ ih =>
    exact ih (s := under s) (j := j+1) h (by show liftT (s.idx j) = _; rw [e]; rfl)

/-- Actions whose images contain no term-level quantifier. -/
structure PlainAct (s : Action) : Prop where
  names : ∀ y, PlainTerm (s.name y)
  indices : ∀ i, PlainTerm (s.idx i)

theorem plain_ren {t : T} (h : PlainTerm t) (r : Nat → Nat) : PlainTerm (ren r t) := by
  induction t generalizing r with
  | free => exact True.intro
  | bound => exact True.intro
  | app f a ih jh => exact ⟨ih h.1 r, jh h.2 r⟩
  | all => exact h.elim

theorem plainAct_under {s : Action} (h : PlainAct s) : PlainAct (under s) where
  names y := plain_ren (h.names y) _
  indices i := by
    cases i with
    | zero => exact True.intro
    | succ j => exact plain_ren (h.indices j) _

theorem plain_act {t : T} {s : Action} (ht : PlainTerm t) (h : PlainAct s) : PlainTerm (act s t) := by
  induction t generalizing s with
  | free y => exact h.names y
  | bound i => exact h.indices i
  | app f a ih jh => exact ⟨ih ht.1 h, jh ht.2 h⟩
  | all => exact ht.elim

theorem adm_apply {p : F} (hp : Adm p) {s : Action} (h : PlainAct s) : Adm (applyF s p) := by
  induction p generalizing s with
  | atom t => exact plain_act hp h
  | neg _ ih => exact ih hp h
  | disj _ _ ih jh => exact ⟨ih hp.1 h, jh hp.2 h⟩
  | bind _ _ _ ih => exact ih hp (plainAct_under h)

theorem plainAct_weak : PlainAct weak := ⟨fun _ => True.intro, fun _ => True.intro⟩
theorem plainAct_open (z : Nat) : PlainAct (openA (free z)) :=
  ⟨fun _ => True.intro, fun i => by cases i <;> exact True.intro⟩

theorem add_zero_left {a b : Nat} (h : a + b = 0) : a = 0 := by
  cases a with
  | zero => rfl
  | succ n => exact absurd h (by rw [Nat.succ_add]; exact fun e => Nat.noConfusion e)

theorem add_zero_right {a b : Nat} (h : a + b = 0) : b = 0 := by
  have : a = 0 := add_zero_left h
  subst this
  rw [Nat.zero_add] at h
  exact h

theorem plain_of {p : F} (h0 : qc p = 0) (hp : Adm p) : Plain p := by
  induction p with
  | atom => exact hp
  | neg _ ih => exact ih h0 hp
  | disj l r ih jh =>
    exact ⟨ih (add_zero_left h0) hp.1, jh (add_zero_right h0) hp.2⟩
  | bind => exact Nat.noConfusion h0

/-! ## 4. The extraction steps

Only ∗9·01, ∗9·02 and the extended ∗9·03–∗9·06 are used, under negation and
on either side of a disjunction. Every step is an `XAtStep` (`EStep.toX`). -/

inductive EStep : F → F → Prop where
  | d01 {a : Ty} {p : F} : EStep (.neg (.bind univ a p)) (.bind exist a (.neg p))
  | d02 {a : Ty} {p : F} : EStep (.neg (.bind exist a p)) (.bind univ a (.neg p))
  | e03 {a : Ty} {p r : F} : EStep (disj (.bind univ a p) r) (.bind univ a (disj p (shift r)))
  | e04 {a : Ty} {p r : F} : EStep (disj r (.bind univ a p)) (.bind univ a (disj (shift r) p))
  | e05 {a : Ty} {p r : F} : EStep (disj (.bind exist a p) r) (.bind exist a (disj p (shift r)))
  | e06 {a : Ty} {p r : F} : EStep (disj r (.bind exist a p)) (.bind exist a (disj (shift r) p))
  | negative {u w : F} : EStep u w → EStep (.neg u) (.neg w)
  | left {u w z : F} : EStep u w → EStep (disj u z) (disj w z)
  | right {u w z : F} : EStep u w → EStep (disj z u) (disj z w)

theorem EStep.toX {u w : F} (e : EStep u w) : XAtStep u w := by
  induction e with
  | d01 => exact .base (.root .d01)
  | d02 => exact .base (.root .d02)
  | e03 => exact .ext03
  | e04 => exact .ext04
  | e05 => exact .ext05
  | e06 => exact .ext06
  | negative _ ih => exact .negative ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

inductive ESteps : F → F → Prop where
  | refl (u : F) : ESteps u u
  | step {u w z : F} : EStep u w → ESteps w z → ESteps u z

theorem ESteps.tail {u w z : F} (s : ESteps u w) (e : EStep w z) : ESteps u z := by
  induction s with
  | refl => exact .step e (.refl _)
  | step e' _ ih => exact .step e' (ih e)

theorem ESteps.neg {u w : F} (s : ESteps u w) : ESteps (.neg u) (.neg w) := by
  induction s with
  | refl => exact .refl _
  | step e _ ih => exact .step (.negative e) ih

theorem ESteps.left {u w : F} (z : F) (s : ESteps u w) : ESteps (disj u z) (disj w z) := by
  induction s with
  | refl => exact .refl _
  | step e _ ih => exact .step (.left e) ih

theorem ESteps.right {u w : F} (z : F) (s : ESteps u w) : ESteps (disj z u) (disj z w) := by
  induction s with
  | refl => exact .refl _
  | step e _ ih => exact .step (.right e) ih

theorem ESteps.toX {u w : F} (s : ESteps u w) : XSteps u w := by
  induction s with
  | refl => exact .refl _
  | step e _ ih => exact .step e.toX ih

/-- A step under ∼ … ∨ …, the shape of ∗2·1. -/
theorem ESteps.id {u w : F} (s : ESteps u w) : XSteps (impliesF u u) (impliesF w w) := by
  induction s with
  | refl => exact .refl _
  | step e _ ih => exact .step (.left (.negative e.toX)) (.step (.right e.toX) ih)

/-! Preservation by the extraction steps. -/

variable {G : Ctx}

theorem estep_ready {u w : F} (e : EStep u w) {B : Ctx} {n : Nat} (ht : Typed G B u) (hs : Scope n u) :
    Typed G B w ∧ Scope n w := by
  induction e generalizing B n with
  | d01 => exact ⟨ht, hs⟩
  | d02 => exact ⟨ht, hs⟩
  | e03 => exact ⟨⟨ht.1, apply_ty (weak_maps _ _ _) ht.2⟩, hs.1, apply_scope (weak_fits _) hs.2⟩
  | e04 => exact ⟨⟨apply_ty (weak_maps _ _ _) ht.1, ht.2⟩, apply_scope (weak_fits _) hs.1, hs.2⟩
  | e05 => exact ⟨⟨ht.1, apply_ty (weak_maps _ _ _) ht.2⟩, hs.1, apply_scope (weak_fits _) hs.2⟩
  | e06 => exact ⟨⟨apply_ty (weak_maps _ _ _) ht.1, ht.2⟩, apply_scope (weak_fits _) hs.1, hs.2⟩
  | negative _ ih => exact ih ht hs
  | left _ ih =>
    obtain ⟨t', s'⟩ := ih ht.1 hs.1
    exact ⟨⟨t', ht.2⟩, s', hs.2⟩
  | right _ ih =>
    obtain ⟨t', s'⟩ := ih ht.2 hs.2
    exact ⟨⟨ht.1, t'⟩, hs.1, s'⟩

theorem estep_qc {u w : F} (e : EStep u w) : qc w = qc u := by
  induction e with
  | d01 => rfl
  | d02 => rfl
  | e03 => show qc _ + qc (applyF weak _) + 1 = qc _ + 1 + qc _; rw [qc_apply, Nat.add_right_comm]
  | e04 => show qc (applyF weak _) + qc _ + 1 = qc _ + (qc _ + 1); rw [qc_apply, Nat.add_assoc]
  | e05 => show qc _ + qc (applyF weak _) + 1 = qc _ + 1 + qc _; rw [qc_apply, Nat.add_right_comm]
  | e06 => show qc (applyF weak _) + qc _ + 1 = qc _ + (qc _ + 1); rw [qc_apply, Nat.add_assoc]
  | negative _ ih => exact ih
  | left _ ih => show qc _ + qc _ = qc _ + qc _; rw [ih]
  | right _ ih => show qc _ + qc _ = qc _ + qc _; rw [ih]

/-- The side conditions together. -/
structure Good (u : F) : Prop where
  adm : Adm u
  nonvac : NonVac u
  ind : IndOnly u

theorem estep_good {u w : F} (e : EStep u w) (h : Good u) : Good w := by
  induction e with
  | d01 => exact ⟨h.adm, h.nonvac, h.ind⟩
  | d02 => exact ⟨h.adm, h.nonvac, h.ind⟩
  | e03 => exact ⟨⟨h.adm.1, adm_apply h.adm.2 plainAct_weak⟩,
      ⟨.inl h.nonvac.1.1, h.nonvac.1.2, nonvac_apply h.nonvac.2 _⟩, ⟨h.ind.1.1, h.ind.1.2, ind_apply h.ind.2 _⟩⟩
  | e04 => exact ⟨⟨adm_apply h.adm.1 plainAct_weak, h.adm.2⟩,
      ⟨.inr h.nonvac.2.1, nonvac_apply h.nonvac.1 _, h.nonvac.2.2⟩, ⟨h.ind.2.1, ind_apply h.ind.1 _, h.ind.2.2⟩⟩
  | e05 => exact ⟨⟨h.adm.1, adm_apply h.adm.2 plainAct_weak⟩,
      ⟨.inl h.nonvac.1.1, h.nonvac.1.2, nonvac_apply h.nonvac.2 _⟩, ⟨h.ind.1.1, h.ind.1.2, ind_apply h.ind.2 _⟩⟩
  | e06 => exact ⟨⟨adm_apply h.adm.1 plainAct_weak, h.adm.2⟩,
      ⟨.inr h.nonvac.2.1, nonvac_apply h.nonvac.1 _, h.nonvac.2.2⟩, ⟨h.ind.2.1, ind_apply h.ind.1 _, h.ind.2.2⟩⟩
  | negative _ ih =>
    have k := ih ⟨h.adm, h.nonvac, h.ind⟩
    exact ⟨k.adm, k.nonvac, k.ind⟩
  | left _ ih =>
    have k := ih ⟨h.adm.1, h.nonvac.1, h.ind.1⟩
    exact ⟨⟨k.adm, h.adm.2⟩, ⟨k.nonvac, h.nonvac.2⟩, ⟨k.ind, h.ind.2⟩⟩
  | right _ ih =>
    have k := ih ⟨h.adm.2, h.nonvac.2, h.ind.2⟩
    exact ⟨⟨h.adm.1, k.adm⟩, ⟨h.nonvac.1, k.nonvac⟩, ⟨h.ind.1, k.ind⟩⟩

theorem esteps_all {u w : F} (s : ESteps u w) (hr : Ready G u) (hg : Good u) :
    Ready G w ∧ Good w ∧ qc w = qc u := by
  induction s with
  | refl => exact ⟨hr, hg, rfl⟩
  | step e _ ih =>
    obtain ⟨t, sc⟩ := estep_ready e hr.1 hr.2
    obtain ⟨r', g', q'⟩ := ih ⟨t, sc⟩ (estep_good e hg)
    exact ⟨r', g', q'.trans (estep_qc e)⟩

/-! ## 5. Head extraction: termination is structural on the formula. -/

theorem extract (Z : F) (h : 0 < qc Z) : ∃ q a W, ESteps Z (.bind q a W) := by
  induction Z with
  | atom => exact absurd h (Nat.lt_irrefl 0)
  | neg p ih =>
    obtain ⟨q, a, W, s⟩ := ih h
    cases q with
    | univ => exact ⟨exist, a, .neg W, s.neg.tail .d01⟩
    | exist => exact ⟨univ, a, .neg W, s.neg.tail .d02⟩
  | disj p r ih jh =>
    cases Nat.eq_zero_or_pos (qc p) with
    | inl hp =>
      have hr : 0 < qc r := by
        have h' : 0 < qc p + qc r := h
        rw [hp, Nat.zero_add] at h'
        exact h'
      obtain ⟨q, a, W, s⟩ := jh hr
      cases q with
      | univ => exact ⟨univ, a, _, (s.right p).tail .e04⟩
      | exist => exact ⟨exist, a, _, (s.right p).tail .e06⟩
    | inr hp =>
      obtain ⟨q, a, W, s⟩ := ih hp
      cases q with
      | univ => exact ⟨univ, a, _, (s.left r).tail .e03⟩
      | exist => exact ⟨exist, a, _, (s.left r).tail .e05⟩
  | bind q a p => exact ⟨q, a, p, .refl _⟩

/-! ## 6. ∗2·1 at every admissible formula (the inductive core)

The proof is by induction on the quantifier count. The hypothesis is used
once, at the opened body `W[z]`, so ∗2·1 at a compound body never assumes
∗2·1 at a formula with as many quantifiers. -/

/-- A supply of fresh individual names. -/
def Supply (G : Ctx) := ∀ p : F, ∃ z, G z = some .ind ∧ ¬ Occurs z p

theorem good_open {W : F} (h : Good (.bind q a W)) (z : Nat) :
    Good (instantiateF (free z) W) :=
  ⟨adm_apply (s := openA (free z)) (show Adm W from h.adm) (plainAct_open z), nonvac_apply h.nonvac.2 _, ind_apply h.ind.2 _⟩

theorem occurs_open {W : F} (h : Uses 0 W) (z : Nat) : Occurs z (instantiateF (free z) W) :=
  occurs_apply h rfl

theorem body_shift {W V : F} (hW : BodyAt G a W) (hV : Ready G V) :
    BodyAt G a (disj (.neg W) (shift V)) :=
  ⟨⟨hW.1, apply_ty (weak_maps G emptyB a) hV.1⟩, hW.2, apply_scope (weak_fits 0) hV.2⟩

theorem body_shift' {W V : F} (hW : BodyAt G a W) (hV : Ready G V) :
    BodyAt G a (disj (shift (.neg V)) W) :=
  ⟨⟨apply_ty (weak_maps G emptyB a) hV.1, hW.1⟩, apply_scope (weak_fits 0) hV.2, hW.2⟩

/-- ∗2·1 at a universal formula from ∗2·1 at a fresh instance of its body. -/
theorem id_univ {W : F} {z : Nat} (hz : G z = some .ind) (fresh : ¬ Occurs z W)
    (uses : Uses 0 W) (hW : BodyAt G .ind W)
    (ih : XTrace G (impliesF (instantiateF (free z) W) (instantiateF (free z) W))) :
    XTrace G (impliesF (every W) (every W)) := by
  let Wz := instantiateF (free z) W
  have rz : Ready G Wz := pm915_open hW (Has.var hz) True.intro
  have l2 := Trace.pm91 hz (body_shift hW rz)
  change Trace G .original (impliesF (disj (.neg Wz) (instantiateF (free z) (shift Wz)))
    (ex (disj (.neg W) (shift Wz)))) at l2
  rw [open_shift] at l2
  have l3 := XTrace.detach ih (.base l2)
  have occ : Occurs z (ex (disj (.neg W) (shift Wz))) :=
    .inr ((kept (weak_tracks z) Wz).mpr (occurs_open uses z))
  have l4 := XTrace.generalize hz occ l3
  have e : abstractF z (ex (disj (.neg W) (shift Wz))) =
      ex (disj (insertOuter (.neg W)) (shift W)) := by
    show F.bind exist .ind (disj (.neg (applyF (under (closeA z)) W))
      (applyF (under (closeA z)) (applyF weak Wz))) = _
    rw [close_fresh_under fresh, close_shift_under]
    show F.bind exist .ind (disj _ (shift (abstractF z Wz))) = _
    rw [close_open_fresh fresh]
    rfl
  change XTrace G (every (abstractF z (ex (disj (.neg W) (shift Wz))))) at l4
  rw [e] at l4
  exact .context (.left (.base (.root .d01))) (.context (.base (.root .d08)) l4)

/-- ∗2·1 at an existential formula from ∗2·1 at a fresh instance of its body. -/
theorem id_exist {W : F} {z : Nat} (hz : G z = some .ind) (fresh : ¬ Occurs z W)
    (uses : Uses 0 W) (hW : BodyAt G .ind W)
    (ih : XTrace G (impliesF (instantiateF (free z) W) (instantiateF (free z) W))) :
    XTrace G (impliesF (ex W) (ex W)) := by
  let Wz := instantiateF (free z) W
  have rz : Ready G Wz := pm915_open hW (Has.var hz) True.intro
  have l2 := Trace.pm91 hz (body_shift' hW rz)
  change Trace G .original (impliesF (disj (instantiateF (free z) (shift (.neg Wz))) Wz)
    (ex (disj (shift (.neg Wz)) W))) at l2
  rw [open_shift] at l2
  have l3 := XTrace.detach ih (.base l2)
  have occ : Occurs z (ex (disj (shift (.neg Wz)) W)) :=
    .inl ((kept (weak_tracks z) (.neg Wz)).mpr (occurs_open uses z))
  have l4 := XTrace.generalize hz occ l3
  have e : abstractF z (ex (disj (shift (.neg Wz)) W)) =
      ex (disj (shift (.neg W)) (insertOuter W)) := by
    show F.bind exist .ind (disj (applyF (under (closeA z)) (applyF weak (.neg Wz)))
      (applyF (under (closeA z)) W)) = _
    rw [close_fresh_under fresh, close_shift_under]
    show F.bind exist .ind (disj (shift (.neg (abstractF z Wz))) _) = _
    rw [close_open_fresh fresh]
  change XTrace G (every (abstractF z (ex (disj (shift (.neg Wz)) W)))) at l4
  rw [e] at l4
  exact .context (.left (.base (.root .d02))) (.context (.base (.root .d07)) l4)

/-- **∗2·1 at every admissible formula.** -/
theorem id_general (sup : Supply G) : ∀ n (Z : F), qc Z ≤ n → Ready G Z → Good Z →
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
      obtain ⟨rB, gB, qB⟩ := esteps_all s hr hg
      refine of_steps s.id ?_
      have ha : a = .ind := gB.ind.1
      subst ha
      obtain ⟨z, hz, fresh⟩ := sup W
      have hW : BodyAt G .ind W := ⟨rB.1, rB.2⟩
      have rz : Ready G (instantiateF (free z) W) := pm915_open hW (Has.var hz) True.intro
      have qz : qc (instantiateF (free z) W) ≤ n := by
        rw [qc_apply]
        have : qc W + 1 ≤ n + 1 := by
          have e : qc W + 1 = qc Z := qB
          rw [e]; exact hn
        exact Nat.le_of_succ_le_succ this
      have ihz := ih _ qz rz (good_open gB z)
      cases q with
      | univ => exact id_univ hz fresh gB.nonvac.1 hW ihz
      | exist => exact id_exist hz fresh gB.nonvac.1 hW ihz

/-! ## 7. The general ∗9·21 (CL-071) -/

/-- Any action commutes with a shift once it crosses one binder. -/
theorem shift_comm (s : Action) (p : F) :
    applyF (under s) (applyF weak p) = applyF weak (applyF s p) :=
  (comp_formula (c := ⟨fun y => liftT (s.name y), fun i => liftT (s.idx i)⟩)
      ⟨fun _ => rfl, fun _ => rfl⟩ p).trans
    (comp_formula (c := ⟨fun y => liftT (s.name y), fun i => liftT (s.idx i)⟩)
      ⟨fun _ => act_weak _, fun _ => act_weak _⟩ p).symm

/-- The same one binder further in. -/
theorem insert_comm (s : Action) (p : F) :
    applyF (under (under s)) (applyF (under weak) p) = applyF (under weak) (applyF (under s) p) :=
  (comp_formula (comp_under (c := ⟨fun y => liftT (s.name y), fun i => liftT (s.idx i)⟩)
      ⟨fun _ => rfl, fun _ => rfl⟩) p).trans
    (comp_formula (comp_under (c := ⟨fun y => liftT (s.name y), fun i => liftT (s.idx i)⟩)
      ⟨fun _ => act_weak _, fun _ => act_weak _⟩) p).symm

/-- ∗9·21 with arbitrary bodies `u` and `v`. -/
abbrev mono921 (u v : F) := impliesF (every (impliesF u v)) (impliesF (every u) (every v))

/-- Its prenex matrix: `¬(φy ⊃ ψy) ∨ ¬φw ∨ ψx` under `∀x ∃y ∃w`. -/
abbrev mat921 (u v : F) :=
  disj (shift (insertOuter (.neg (impliesF u v))))
    (disj (insertOuter (insertOuter (.neg u))) (shift (shift v)))

/-- The extraction: seven extended steps, none an interchange of quantifiers. -/
theorem chain921 (u v : F) : XSteps (mono921 u v) (every (ex (ex (mat921 u v)))) :=
  .step (.right (.left (.base (.root .d01)))) <|
  .step (.left (.base (.root .d01))) <|
  .step (.right .ext04) <|
  .step .ext04 <|
  .step (.binder .ext05) <|
  .step (.binder (.binder (.right .ext05))) <|
  .step (.binder (.binder .ext06)) <|
  .refl _

/-- **General ∗9·21** on the experimental branch, for any admissible bodies. -/
theorem pm921_general (sup : Supply G) {u v : F} (hr : Ready G (mono921 u v))
    (hg : Good (mono921 u v)) : XTrace G (mono921 u v) := by
  have hu : BodyAt G .ind u := ⟨hr.1.2.1, hr.2.2.1⟩
  have hv : BodyAt G .ind v := ⟨hr.1.2.2, hr.2.2.2⟩
  have gu : Good (every u) := ⟨hg.adm.2.1, hg.nonvac.2.1, hg.ind.2.1⟩
  have gv : Good (every v) := ⟨hg.adm.2.2, hg.nonvac.2.2, hg.ind.2.2⟩
  obtain ⟨z, hz, fz⟩ := sup (mono921 u v)
  have fu : ¬ Occurs z u := fun o => fz (.inr (.inl o))
  have fv : ¬ Occurs z v := fun o => fz (.inr (.inr o))
  let uz := instantiateF (free z) u
  let vz := instantiateF (free z) v
  have ru : Ready G uz := pm915_open hu (Has.var hz) True.intro
  have rv : Ready G vz := pm915_open hv (Has.var hz) True.intro
  -- (1) ∗2·1 at the instance φz ⊃ ψz
  have l1 := id_general sup _ (impliesF uz vz) (Nat.le_refl _)
    ⟨⟨ru.1, rv.1⟩, ru.2, rv.2⟩ ⟨⟨(good_open gu z).adm, (good_open gv z).adm⟩,
      ⟨(good_open gu z).nonvac, (good_open gv z).nonvac⟩, ⟨(good_open gu z).ind, (good_open gv z).ind⟩⟩
  -- (2) ∗9·1 at the inner existential
  let Az := F.neg (impliesF uz vz)
  let b2 := disj (shift Az) (disj (.neg u) (shift vz))
  have rA : Ready G Az := ⟨⟨ru.1, rv.1⟩, ru.2, rv.2⟩
  have hb2 : BodyAt G .ind b2 :=
    ⟨⟨apply_ty (weak_maps G emptyB _) rA.1, hu.1, apply_ty (weak_maps G emptyB _) rv.1⟩,
      apply_scope (weak_fits 0) rA.2, hu.2, apply_scope (weak_fits 0) rv.2⟩
  have l2 := Trace.pm91 hz hb2
  change Trace G .original (impliesF (disj (instantiateF (free z) (shift Az))
    (disj (.neg uz) (instantiateF (free z) (shift vz)))) (ex b2)) at l2
  rw [open_shift, open_shift] at l2
  have l3 := XTrace.detach l1 (.base l2)
  -- (3) ∗9·1 at the outer existential
  let A := F.neg (impliesF u v)
  let b1 := ex (disj (shift A) (disj (insertOuter (.neg u)) (shift (shift vz))))
  have hb1 : BodyAt G .ind b1 :=
    ⟨⟨apply_ty (weak_maps G _ _) ⟨hu.1, hv.1⟩, apply_ty (maps_under (weak_maps G emptyB _) _) hu.1,
        apply_ty (weak_maps G _ _) (apply_ty (weak_maps G emptyB _) rv.1)⟩,
      apply_scope (weak_fits 1) ⟨hu.2, hv.2⟩, apply_scope (fits_under (weak_fits 0)) hu.2,
        apply_scope (weak_fits 1) (apply_scope (weak_fits 0) rv.2)⟩
  have l4 := Trace.pm91 hz hb1
  change Trace G .original (impliesF (ex (disj (applyF (under (openA (free z))) (shift A))
    (disj (applyF (under (openA (free z))) (insertOuter (.neg u)))
      (applyF (under (openA (free z))) (shift (shift vz)))))) (ex b1)) at l4
  rw [shift_comm, shift_comm, open_insert,
    show applyF (openA (free z)) (shift vz) = vz from open_shift _ _] at l4
  have l5 := XTrace.detach l3 (.base l4)
  -- (4) ∗9·13: generalize the instance name
  have occ : Occurs z (ex b1) :=
    .inr (.inr ((kept (weak_tracks z) _).mpr ((kept (weak_tracks z) _).mpr (occurs_open gv.nonvac.1 z))))
  have l6 := XTrace.generalize hz occ l5
  have e : abstractF z (ex b1) = ex (ex (mat921 u v)) := by
    show F.bind exist .ind (F.bind exist .ind (disj
      (applyF (under (under (closeA z))) (shift A))
      (disj (applyF (under (under (closeA z))) (insertOuter (.neg u)))
        (applyF (under (under (closeA z))) (shift (shift vz)))))) = _
    rw [shift_comm, shift_comm, shift_comm, insert_comm,
      close_fresh_under (p := A) (fun o => fz (.inl o)), close_fresh_under (p := .neg u) fu]
    show F.bind exist .ind (F.bind exist .ind (disj _ (disj _ (shift (shift (abstractF z vz)))))) = _
    rw [close_open_fresh fv]
  change XTrace G (every (abstractF z (ex b1))) at l6
  rw [e] at l6
  -- (5) fold back by the extended definitions
  exact of_steps (chain921 u v) l6

/-! ## 8. The side conditions are satisfiable and checkable -/

/-- A bound on the free names of a term or formula. -/
def bndT : T → Nat
  | .free y => y
  | .bound _ => 0
  | .app f a => bndT f + bndT a
  | .all _ t => bndT t

def bnd : F → Nat
  | .atom t => bndT t
  | .neg p => bnd p
  | .disj p r => bnd p + bnd r
  | .bind _ _ p => bnd p

theorem bndT_le {x : Nat} {t : T} (h : FV x t) : x ≤ bndT t := by
  induction t with
  | free y => exact (show y = x from h) ▸ Nat.le_refl y
  | bound => exact h.elim
  | app f a ih jh =>
    exact h.elim (fun o => Nat.le_trans (ih o) (Nat.le_add_right _ _))
      (fun o => Nat.le_trans (jh o) (Nat.le_add_left _ _))
  | all _ _ ih => exact ih h

theorem bnd_le {x : Nat} {p : F} (h : Occurs x p) : x ≤ bnd p := by
  induction p with
  | atom t => exact bndT_le h
  | neg _ ih => exact ih h
  | disj _ _ ih jh =>
    exact h.elim (fun o => Nat.le_trans (ih o) (Nat.le_add_right _ _))
      (fun o => Nat.le_trans (jh o) (Nat.le_add_left _ _))
  | bind _ _ _ ih => exact ih h

/-- The test context of #135 has a fresh individual name for every formula. -/
theorem supplyO : Supply Obs.ctxO := fun p => by
  refine ⟨bnd p + 3, ?_, fun o => Nat.not_succ_le_self _ (Nat.le_trans (Nat.succ_le_succ
    (Nat.le_trans (bnd_le o) (Nat.le_add_right _ 2))) (Nat.le_refl _))⟩
  show (if bnd p + 3 = 1 then _ else if bnd p + 3 = 2 then _ else _) = _
  split
  · exact Nat.noConfusion (Nat.succ.inj (‹bnd p + 3 = 1›))
  · split
    · exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj ‹bnd p + 3 = 2›))
    · rfl

/-! A Boolean checker for `Good`, so the tests below are closed by evaluation. -/

theorem of_or {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact .inl rfl
  | false => exact .inr h

theorem of_and {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | true => exact ⟨rfl, h⟩
  | false => exact Bool.noConfusion h

theorem beq_ok : ∀ {i k : Nat}, Nat.beq i k = true → i = k
  | 0, 0, _ => rfl
  | 0, _+1, h => Bool.noConfusion h
  | _+1, 0, h => Bool.noConfusion h
  | _+1, _+1, h => congrArg Nat.succ (beq_ok h)

def usesTB : Nat → T → Bool
  | _, .free _ => false
  | k, .bound i => Nat.beq i k
  | k, .app f a => usesTB k f || usesTB k a
  | k, .all _ t => usesTB (k+1) t

def usesB : Nat → F → Bool
  | k, .atom t => usesTB k t
  | k, .neg p => usesB k p
  | k, .disj p r => usesB k p || usesB k r
  | k, .bind _ _ p => usesB (k+1) p

def plainTB : T → Bool
  | .free _ => true
  | .bound _ => true
  | .app f a => plainTB f && plainTB a
  | .all _ _ => false

def isInd : Ty → Bool
  | .ind => true
  | .prop => false
  | .arr _ _ => false

def goodB : F → Bool
  | .atom t => plainTB t
  | .neg p => goodB p
  | .disj p r => goodB p && goodB r
  | .bind _ a p => isInd a && usesB 0 p && goodB p

theorem usesTB_ok {k : Nat} {t : T} (h : usesTB k t = true) : UsesT k t := by
  induction t generalizing k with
  | free => exact Bool.noConfusion h
  | bound i => exact beq_ok h
  | app f a ih jh => exact (of_or h).elim (fun x => .inl (ih x)) (fun x => .inr (jh x))
  | all _ _ ih => exact ih h

theorem usesB_ok {k : Nat} {p : F} (h : usesB k p = true) : Uses k p := by
  induction p generalizing k with
  | atom t => exact usesTB_ok h
  | neg _ ih => exact ih h
  | disj _ _ ih jh => exact (of_or h).elim (fun x => .inl (ih x)) (fun x => .inr (jh x))
  | bind _ _ _ ih => exact ih h

theorem plainTB_ok {t : T} (h : plainTB t = true) : PlainTerm t := by
  induction t with
  | free => exact True.intro
  | bound => exact True.intro
  | app f a ih jh => exact ⟨ih (of_and h).1, jh (of_and h).2⟩
  | all => exact Bool.noConfusion h

theorem isInd_ok {a : Ty} (h : isInd a = true) : a = .ind := by
  cases a
  · rfl
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h

theorem goodB_ok {p : F} (h : goodB p = true) : Good p := by
  induction p with
  | atom t => exact ⟨plainTB_ok h, True.intro, True.intro⟩
  | neg _ ih =>
    have k := ih h
    exact ⟨k.adm, k.nonvac, k.ind⟩
  | disj _ _ ih jh =>
    have l := ih (of_and h).1
    have r := jh (of_and h).2
    exact ⟨⟨l.adm, r.adm⟩, ⟨l.nonvac, r.nonvac⟩, ⟨l.ind, r.ind⟩⟩
  | bind _ _ _ ih =>
    have h1 := of_and h
    have h2 := of_and h1.1
    have k := ih h1.2
    exact ⟨k.adm, ⟨usesB_ok h2.2, k.nonvac⟩, ⟨isInd_ok h2.1, k.ind⟩⟩

/-! ## 9. CL-071 test bodies

Each line is the general theorem applied; only readiness and the side
conditions are checked per case. `A`, `B` are the two binary relations of #135
(names 1 and 2); names 10 and 11 are individuals. -/

section Tests
open Obs

abbrev a0 (i j : Nat) : F := A (bound i) (bound j)
abbrev b0 (i j : Nat) : F := B (bound i) (bound j)

/-- Elementary bodies sharing the free individual 10. -/
theorem t_elementary : XTrace ctxO (mono921 (A (bound 0) (free 10)) (B (bound 0) (free 10))) :=
  pm921_general supplyO (by rd) (goodB_ok rfl)

/-- One quantifier in φ. -/
theorem t_single : XTrace ctxO (mono921 (ex (a0 1 0)) (B (bound 0) (free 11))) :=
  pm921_general supplyO (by rd) (goodB_ok rfl)

/-- Nested universals. -/
theorem t_nested_univ :
    XTrace ctxO (mono921 (every (every (disj (a0 2 1) (b0 2 0)))) (every (b0 1 0))) :=
  pm921_general supplyO (by rd) (goodB_ok rfl)

/-- Nested existentials. -/
theorem t_nested_exist :
    XTrace ctxO (mono921 (ex (ex (disj (a0 2 1) (b0 2 0)))) (ex (ex (disj (b0 2 0) (a0 1 2))))) :=
  pm921_general supplyO (by rd) (goodB_ok rfl)

/-- Alternating quantifiers. -/
theorem t_alternating :
    XTrace ctxO (mono921 (every (ex (disj (a0 2 1) (b0 1 0)))) (ex (every (disj (b0 2 1) (a0 0 2))))) :=
  pm921_general supplyO (by rd) (goodB_ok rfl)

/-- Mixed connectives, with a quantifier on the right of a disjunction (lifting). -/
theorem t_mixed :
    XTrace ctxO (mono921 (disj (.neg (A (bound 0) (free 10))) (every (b0 1 0)))
      (.neg (disj (ex (a0 0 1)) (.neg (B (bound 0) (free 11)))))) :=
  pm921_general supplyO (by rd) (goodB_ok rfl)

/-- Repeated occurrences of the variable. -/
theorem t_repeated : XTrace ctxO (mono921 (disj (a0 0 0) (a0 0 0)) (b0 0 0)) :=
  pm921_general supplyO (by rd) (goodB_ok rfl)

/-- The #135 counterexample bodies: blocked in the unchanged calculus,
    derived here by the general theorem. -/
theorem t_obstruction : XTrace ctxO Obs.mono :=
  pm921_general (u := Obs.u) (v := Obs.v) supplyO (by rd) (goodB_ok rfl)

/-- The four-quantifier body needed for contraction: `Φx ∨ (y)Φy`, `Φx = (∃w)φ(x,w)`. -/
abbrev Φc : F := disj (ex (a0 1 0)) (every (ex (a0 1 0)))

theorem t_contraction_body : XTrace ctxO (mono921 Φc Φc) :=
  pm921_general supplyO (by rd) (goodB_ok rfl)

end Tests

open M2.TwoBinder M2.Soundness M2.ExpandsSemantics M2.ExistentialImport M2.TraceSoundness in
/-- **Vacuous**; use `ISound.pm921_valid`. Semantic validity follows from the derivation by
    extended soundness,
    given that the extended steps are equivalences (`XStepsHold`). The two are
    separate claims: derivation in `XTrace`, and truth in every model. -/
theorem pm921_general_valid (sup : Supply G) {u v : F} (hr : Ready G (mono921 u v))
    (hg : Good (mono921 u v)) (hs : XStepsHold G α) :
    ∀ σ : Nat → Val α, Models G σ → ∀ ρ, evalF σ (mono921 u v) ρ :=
  xsound (pm921_general sup hr hg) hs

end M2.SectionB.GenX

#print axioms M2.SectionB.GenX.comp_formula
#print axioms M2.SectionB.GenX.same_formula
#print axioms M2.SectionB.GenX.open_insert
#print axioms M2.SectionB.GenX.open_shift_under
#print axioms M2.SectionB.GenX.close_fresh_under
#print axioms M2.SectionB.GenX.close_shift_under
#print axioms M2.SectionB.GenX.qc_apply
#print axioms M2.SectionB.GenX.nonvac_apply
#print axioms M2.SectionB.GenX.occurs_apply
#print axioms M2.SectionB.GenX.adm_apply
#print axioms M2.SectionB.GenX.plain_of
#print axioms M2.SectionB.GenX.EStep.toX
#print axioms M2.SectionB.GenX.ESteps.id
#print axioms M2.SectionB.GenX.estep_ready
#print axioms M2.SectionB.GenX.estep_qc
#print axioms M2.SectionB.GenX.estep_good
#print axioms M2.SectionB.GenX.esteps_all
#print axioms M2.SectionB.GenX.extract
#print axioms M2.SectionB.GenX.id_univ
#print axioms M2.SectionB.GenX.id_exist
#print axioms M2.SectionB.GenX.id_general
#print axioms M2.SectionB.GenX.shift_comm
#print axioms M2.SectionB.GenX.insert_comm
#print axioms M2.SectionB.GenX.chain921
#print axioms M2.SectionB.GenX.pm921_general
#print axioms M2.SectionB.GenX.supplyO
#print axioms M2.SectionB.GenX.goodB_ok
#print axioms M2.SectionB.GenX.t_elementary
#print axioms M2.SectionB.GenX.t_single
#print axioms M2.SectionB.GenX.t_nested_univ
#print axioms M2.SectionB.GenX.t_nested_exist
#print axioms M2.SectionB.GenX.t_alternating
#print axioms M2.SectionB.GenX.t_mixed
#print axioms M2.SectionB.GenX.t_repeated
#print axioms M2.SectionB.GenX.t_obstruction
#print axioms M2.SectionB.GenX.t_contraction_body
#print axioms M2.SectionB.GenX.pm921_general_valid
#print axioms M2.SectionB.GenX.beq_ok
#print axioms M2.SectionB.GenX.of_or
#print axioms M2.SectionB.GenX.of_and
#print axioms M2.SectionB.GenX.usesTB_ok
#print axioms M2.SectionB.GenX.usesB_ok
#print axioms M2.SectionB.GenX.plainTB_ok
#print axioms M2.SectionB.GenX.isInd_ok
