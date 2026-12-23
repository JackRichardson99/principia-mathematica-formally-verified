import Research.M2.SectionB

/-
CL-118 · Renaming of free names in the ∗9 proof trace. Experimental status:
AI-drafted, pending review by Codex.

`Trace` is the unchanged ∗9 calculus of `SectionB.lean`. Its fixed-variable
results are proved for particular names (0, 1, 2, 3 …). This module proves
that a trace survives any injective renaming of free names that carries each
declared type into the target context (`Trace.rename`). It does not substitute
formulas for predicate names: that needs a formula-for-predicate substitution,
which this syntax has no term for, and is recorded as an open obligation.
-/
namespace M2.SectionB.Rename9
open T F

/-- The action that renames free name y to π y and fixes every index. -/
def rn (π : Nat → Nat) : Action := ⟨fun y => free (π y), bound⟩

theorem act_ext {s d : Action} (hn : ∀ y, s.name y = d.name y) (hi : ∀ i, s.idx i = d.idx i)
    (t : T) : act s t = act d t := by
  induction t generalizing s d with
  | free y => exact hn y
  | bound i => exact hi i
  | app f a ih jh => exact congrArg₂ app (ih hn hi) (jh hn hi)
  | all k t ih =>
    apply congrArg (all k); apply ih
    · intro y; exact congrArg liftT (hn y)
    · intro i; cases i with
      | zero => rfl
      | succ j => exact congrArg liftT (hi j)

theorem applyF_ext {s d : Action} (hn : ∀ y, s.name y = d.name y) (hi : ∀ i, s.idx i = d.idx i)
    (u : F) : applyF s u = applyF d u := by
  induction u generalizing s d with
  | atom t => exact congrArg F.atom (act_ext hn hi t)
  | neg _ ih => exact congrArg F.neg (ih hn hi)
  | disj _ _ ih jh => rw [applyF, applyF, ih hn hi, jh hn hi]
  | bind q k _ ih =>
    apply congrArg (F.bind q k); apply ih
    · intro y; exact congrArg liftT (hn y)
    · intro i; cases i with
      | zero => rfl
      | succ j => exact congrArg liftT (hi j)

/-- Crossing a binder does not change a pure renaming. -/
theorem under_rn_name (π : Nat → Nat) (y : Nat) : (under (rn π)).name y = (rn π).name y := rfl
theorem under_rn_idx (π : Nat → Nat) (i : Nat) : (under (rn π)).idx i = (rn π).idx i := by
  cases i <;> rfl

theorem act_under_rn (π : Nat → Nat) (t : T) : act (under (rn π)) t = act (rn π) t :=
  act_ext (under_rn_name π) (under_rn_idx π) t
theorem applyF_under_rn (π : Nat → Nat) (u : F) : applyF (under (rn π)) u = applyF (rn π) u :=
  applyF_ext (under_rn_name π) (under_rn_idx π) u

theorem rn_lift (π : Nat → Nat) (t : T) : act (rn π) (liftT t) = liftT (act (rn π) t) :=
  commute (rn π) (rn π) Nat.succ Nat.succ (fun _ => rfl) (fun _ => rfl) t

/-- A renaming commutes with any action s, given the corresponding action s'. -/
theorem rn_act (π : Nat → Nat) {s s' : Action}
    (hn : ∀ y, s'.name (π y) = act (rn π) (s.name y))
    (hi : ∀ i, s'.idx i = act (rn π) (s.idx i)) (t : T) :
    act (rn π) (act s t) = act s' (act (rn π) t) := by
  induction t generalizing s s' with
  | free y => exact (hn y).symm
  | bound i => exact (hi i).symm
  | app f a ih jh => exact congrArg₂ app (ih hn hi) (jh hn hi)
  | all k t ih =>
    show all k (act (under (rn π)) (act (under s) t)) = all k (act (under s') (act (under (rn π)) t))
    rw [act_under_rn, act_under_rn]
    apply congrArg (all k); apply ih
    · intro y; show liftT (s'.name (π y)) = act (rn π) (liftT (s.name y))
      rw [hn y, rn_lift]
    · intro i; cases i with
      | zero => rfl
      | succ j => show liftT (s'.idx j) = act (rn π) (liftT (s.idx j)); rw [hi j, rn_lift]

theorem rn_applyF (π : Nat → Nat) {s s' : Action}
    (hn : ∀ y, s'.name (π y) = act (rn π) (s.name y))
    (hi : ∀ i, s'.idx i = act (rn π) (s.idx i)) (u : F) :
    applyF (rn π) (applyF s u) = applyF s' (applyF (rn π) u) := by
  induction u generalizing s s' with
  | atom t => exact congrArg F.atom (rn_act π hn hi t)
  | neg _ ih => exact congrArg F.neg (ih hn hi)
  | disj _ _ ih jh => rw [applyF, applyF, applyF, applyF, ih hn hi, jh hn hi]
  | bind q k _ ih =>
    show F.bind q k (applyF (under (rn π)) (applyF (under s) _)) =
      F.bind q k (applyF (under s') (applyF (under (rn π)) _))
    rw [applyF_under_rn, applyF_under_rn]
    apply congrArg (F.bind q k); apply ih
    · intro y; show liftT (s'.name (π y)) = act (rn π) (liftT (s.name y))
      rw [hn y, rn_lift]
    · intro i; cases i with
      | zero => rfl
      | succ j => show liftT (s'.idx j) = act (rn π) (liftT (s.idx j)); rw [hi j, rn_lift]

theorem rn_shift (π : Nat → Nat) (u : F) : applyF (rn π) (shift u) = shift (applyF (rn π) u) :=
  rn_applyF π (fun _ => rfl) (fun _ => rfl) u

theorem rn_insertOuter (π : Nat → Nat) (u : F) :
    applyF (rn π) (insertOuter u) = insertOuter (applyF (rn π) u) :=
  rn_applyF π (fun _ => rfl) (fun i => by cases i <;> rfl) u

theorem rn_instantiate (π : Nat → Nat) (v : T) (u : F) :
    applyF (rn π) (instantiateF v u) = instantiateF (act (rn π) v) (applyF (rn π) u) :=
  rn_applyF π (fun _ => rfl) (fun i => by cases i <;> rfl) u

theorem rn_abstract (π : Nat → Nat) (inj : ∀ a b, π a = π b → a = b) (x : Nat) (u : F) :
    applyF (rn π) (abstractF x u) = abstractF (π x) (applyF (rn π) u) := by
  apply rn_applyF π _ (fun _ => rfl) u
  intro y
  show (if π y = π x then bound 0 else free (π y)) = act (rn π) (if y = x then bound 0 else free y)
  by_cases h : y = x
  · subst h; simp [act]; rfl
  · have h' : π y ≠ π x := fun e => h (inj _ _ e)
    simp [h, h', act, rn]

/-! Side conditions. -/

theorem plainTerm_rn (π : Nat → Nat) {t : T} (h : PlainTerm t) : PlainTerm (act (rn π) t) := by
  induction t with
  | free => trivial
  | bound => trivial
  | app f a ih jh => exact ⟨ih h.1, jh h.2⟩
  | all => exact h.elim

theorem plain_rn (π : Nat → Nat) {u : F} (h : Plain u) : Plain (applyF (rn π) u) := by
  induction u with
  | atom t => exact plainTerm_rn π h
  | neg _ ih => exact ih h
  | disj _ _ ih jh => exact ⟨ih h.1, jh h.2⟩
  | bind => exact h.elim

theorem fv_rn (π : Nat → Nat) {x : Nat} {t : T} (h : FV x t) : FV (π x) (act (rn π) t) := by
  induction t with
  | free y => show π y = π x; exact congrArg π h
  | bound => exact h.elim
  | app f a ih jh => exact h.elim (fun l => .inl (ih l)) (fun r => .inr (jh r))
  | all k t ih => show FV (π x) (act (under (rn π)) t); rw [act_under_rn]; exact ih h

theorem occurs_rn (π : Nat → Nat) {x : Nat} {u : F} (h : Occurs x u) :
    Occurs (π x) (applyF (rn π) u) := by
  induction u with
  | atom t => exact fv_rn π h
  | neg _ ih => exact ih h
  | disj _ _ ih jh => exact h.elim (fun l => .inl (ih l)) (fun r => .inr (jh r))
  | bind q k _ ih => show Occurs (π x) (applyF (under (rn π)) _); rw [applyF_under_rn]; exact ih h

variable {G G' : Ctx} {π : Nat → Nat}

theorem has_rn (hG : ∀ y k, G y = some k → G' (π y) = some k) {B : Ctx} {t : T} {a : Ty}
    (h : Has G B t a) : Has G' B (act (rn π) t) a := by
  induction h with
  | var e => exact .var (hG _ _ e)
  | idx e => exact .idx e
  | ap _ _ ih jh => exact .ap ih jh
  | quant _ ih => show Has G' _ (all _ (act (under (rn π)) _)) _; rw [act_under_rn]; exact .quant ih

theorem typed_rn (hG : ∀ y k, G y = some k → G' (π y) = some k) {B : Ctx} {u : F}
    (h : Typed G B u) : Typed G' B (applyF (rn π) u) := by
  induction u generalizing B with
  | atom t => exact has_rn hG h
  | neg _ ih => exact ih h
  | disj _ _ ih jh => exact ⟨ih h.1, jh h.2⟩
  | bind q k _ ih => show Typed G' _ (applyF (under (rn π)) _); rw [applyF_under_rn]; exact ih h

theorem fits_rn (π : Nat → Nat) (n : Nat) : Fits (rn π) n n where
  names _ := True.intro
  indices _ h := h

theorem scope_rn (π : Nat → Nat) {n : Nat} {u : F} (h : Scope n u) : Scope n (applyF (rn π) u) :=
  apply_scope (fits_rn π n) h

theorem ready_rn (hG : ∀ y k, G y = some k → G' (π y) = some k) {u : F} (h : Ready G u) :
    Ready G' (applyF (rn π) u) := ⟨typed_rn hG h.1, scope_rn π h.2⟩

theorem bodyAt_rn (hG : ∀ y k, G y = some k → G' (π y) = some k) {k : Ty} {u : F}
    (h : BodyAt G k u) : BodyAt G' k (applyF (rn π) u) := ⟨typed_rn hG h.1, scope_rn π h.2⟩

theorem expands_rn (π : Nat → Nat) {u w : F} (e : Expands u w) :
    Expands (applyF (rn π) u) (applyF (rn π) w) := by
  cases e with
  | d01 => show Expands (F.neg (F.bind _ _ (applyF (under (rn π)) _))) (F.bind _ _ (F.neg (applyF (under (rn π)) _)))
           exact .d01
  | d02 => exact .d02
  | d03 h =>
    show Expands (disj (F.bind _ _ (applyF (under (rn π)) _)) _) (F.bind _ _ (disj (applyF (under (rn π)) _) (applyF (under (rn π)) (shift _))))
    rw [applyF_under_rn, applyF_under_rn, rn_shift]; exact .d03 (plain_rn π h)
  | d04 h =>
    show Expands (disj _ (F.bind _ _ (applyF (under (rn π)) _))) (F.bind _ _ (disj (applyF (under (rn π)) (shift _)) (applyF (under (rn π)) _)))
    rw [applyF_under_rn, applyF_under_rn, rn_shift]; exact .d04 (plain_rn π h)
  | d05 h =>
    show Expands (disj (F.bind _ _ (applyF (under (rn π)) _)) _) (F.bind _ _ (disj (applyF (under (rn π)) _) (applyF (under (rn π)) (shift _))))
    rw [applyF_under_rn, applyF_under_rn, rn_shift]; exact .d05 (plain_rn π h)
  | d06 h =>
    show Expands (disj _ (F.bind _ _ (applyF (under (rn π)) _))) (F.bind _ _ (disj (applyF (under (rn π)) (shift _)) (applyF (under (rn π)) _)))
    rw [applyF_under_rn, applyF_under_rn, rn_shift]; exact .d06 (plain_rn π h)
  | d07 =>
    show Expands (disj (F.bind _ _ (applyF (under (rn π)) _)) (F.bind _ _ (applyF (under (rn π)) _)))
      (F.bind _ _ (applyF (under (rn π)) (F.bind _ _ (disj (shift _) (insertOuter _)))))
    rw [applyF_under_rn, applyF_under_rn, applyF_under_rn]
    show Expands _ (F.bind _ _ (F.bind _ _ (applyF (under (rn π)) (disj (shift _) (insertOuter _)))))
    rw [applyF_under_rn]
    show Expands _ (F.bind _ _ (F.bind _ _ (disj (applyF (rn π) (shift _)) (applyF (rn π) (insertOuter _)))))
    rw [rn_shift, rn_insertOuter]; exact .d07
  | d08 =>
    show Expands (disj (F.bind _ _ (applyF (under (rn π)) _)) (F.bind _ _ (applyF (under (rn π)) _)))
      (F.bind _ _ (applyF (under (rn π)) (F.bind _ _ (disj (insertOuter _) (shift _)))))
    rw [applyF_under_rn, applyF_under_rn, applyF_under_rn]
    show Expands _ (F.bind _ _ (F.bind _ _ (applyF (under (rn π)) (disj (insertOuter _) (shift _)))))
    rw [applyF_under_rn]
    show Expands _ (F.bind _ _ (F.bind _ _ (disj (applyF (rn π) (insertOuter _)) (applyF (rn π) (shift _)))))
    rw [rn_shift, rn_insertOuter]; exact .d08

theorem atStep_rn (π : Nat → Nat) {u w : F} (e : AtStep u w) :
    AtStep (applyF (rn π) u) (applyF (rn π) w) := by
  induction e with
  | root d => exact .root (expands_rn π d)
  | bothUniv =>
    show AtStep (disj (F.bind _ _ (applyF (under (rn π)) _)) (F.bind _ _ (applyF (under (rn π)) _)))
      (F.bind _ _ (applyF (under (rn π)) (disj _ (shift (F.bind _ _ _)))))
    rw [applyF_under_rn, applyF_under_rn, applyF_under_rn]
    show AtStep _ (F.bind _ _ (disj _ (applyF (rn π) (shift _))))
    rw [rn_shift]
    show AtStep _ (F.bind _ _ (disj _ (shift (F.bind _ _ (applyF (under (rn π)) _)))))
    rw [applyF_under_rn]; exact .bothUniv
  | bothExist =>
    show AtStep (disj (F.bind _ _ (applyF (under (rn π)) _)) (F.bind _ _ (applyF (under (rn π)) _)))
      (F.bind _ _ (applyF (under (rn π)) (disj _ (shift (F.bind _ _ _)))))
    rw [applyF_under_rn, applyF_under_rn, applyF_under_rn]
    show AtStep _ (F.bind _ _ (disj _ (applyF (rn π) (shift _))))
    rw [rn_shift]
    show AtStep _ (F.bind _ _ (disj _ (shift (F.bind _ _ (applyF (under (rn π)) _)))))
    rw [applyF_under_rn]; exact .bothExist
  | negative _ ih => exact .negative ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | binder _ ih =>
    show AtStep (F.bind _ _ (applyF (under (rn π)) _)) (F.bind _ _ (applyF (under (rn π)) _))
    rw [applyF_under_rn, applyF_under_rn]; exact .binder ih

theorem fits911_rn (hG : ∀ y k, G y = some k → G' (π y) = some k) {i j : Nat} {k : Ty} {u l r : F}
    (h : Fits911 G i j k u l r) :
    Fits911 G' (π i) (π j) k (applyF (rn π) u) (applyF (rn π) l) (applyF (rn π) r) where
  leftTy := hG _ _ h.leftTy
  rightTy := hG _ _ h.rightTy
  elementary := plain_rn π h.elementary
  body := bodyAt_rn hG h.body
  leftEq := by rw [h.leftEq, rn_instantiate]; rfl
  rightEq := by rw [h.rightEq, rn_instantiate]; rfl

/-- **Renaming.** A trace survives every injective renaming of free names that
    carries each declared type into the target context. -/
theorem Trace.rename (inj : ∀ a b, π a = π b → a = b)
    (hG : ∀ y k, G y = some k → G' (π y) = some k) {m : Method} {u : F}
    (d : Trace G m u) : Trace G' m (applyF (rn π) u) := by
  induction d with
  | pm911 f =>
    show Trace G' _ (F.disj (F.neg _) (F.bind _ _ (applyF (under (rn π)) _)))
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
    have := Trace.pm91 (G := G') (hG _ _ hy) (bodyAt_rn hG hb)
    show Trace G' _ (F.disj (F.neg (applyF (rn π) _)) (F.bind _ _ (applyF (under (rn π)) _)))
    rw [applyF_under_rn, rn_instantiate]; exact this
  | detach _ _ ih jh => exact .detach ih jh
  | fold e _ ih => exact .fold (expands_rn π e) ih
  | foldLeft e _ ih => exact .foldLeft (expands_rn π e) ih
  | context e _ ih => exact .context (atStep_rn π e) ih
  | unfoldDef e r _ ih => exact .unfoldDef (atStep_rn π e) (ready_rn hG r) ih
  | generalize hy ho _ ih =>
    have := Trace.generalize (hG _ _ hy) (occurs_rn π ho) ih
    show Trace G' _ (F.bind _ _ (applyF (under (rn π)) (abstractF _ _)))
    rw [applyF_under_rn, rn_abstract π inj]; exact this
  | pm101 hy hb =>
    have := Trace.pm101 (G := G') (hG _ _ hy) (bodyAt_rn hG hb)
    show Trace G' _ (F.disj (F.neg (F.bind _ _ (applyF (under (rn π)) _))) (applyF (rn π) _))
    rw [applyF_under_rn, rn_instantiate]; exact this

end M2.SectionB.Rename9

#print axioms M2.SectionB.Rename9.rn_abstract
#print axioms M2.SectionB.Rename9.atStep_rn
#print axioms M2.SectionB.Rename9.fits911_rn
#print axioms M2.SectionB.Rename9.Trace.rename
#print axioms M2.SectionB.Rename9.typed_rn
