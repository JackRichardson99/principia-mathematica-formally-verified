import Research.M2.GeneralizedContraction

/-
CL-074 · The primitive propositions of ∗1 at quantified formulas, on the
experimental branch. One theorem covers every propositional schema in which
each letter occurs at most once positively and at most once negatively.
Experimental, AI-drafted, pending review.
-/
namespace M2.SectionB.GenP
open T F Q Scope921 XScope GenX

/-- A propositional schema: letters, negation, disjunction. -/
inductive Skel where
  | var (i : Nat)
  | neg (s : Skel)
  | disj (s r : Skel)

/-- The instance at a valuation that may depend on the polarity of the
    occurrence. `pol` is the polarity of the current position. -/
def plug (ρ : Nat → Bool → F) : Bool → Skel → F
  | pol, .var i => ρ i pol
  | pol, .neg s => .neg (plug ρ (!pol) s)
  | pol, .disj s r => .disj (plug ρ pol s) (plug ρ pol r)

/-- Letter `i` occurs with polarity `b`. -/
def occ (i : Nat) (b : Bool) : Bool → Skel → Bool
  | pol, .var j => Nat.beq j i && (pol == b)
  | pol, .neg s => occ i b (!pol) s
  | pol, .disj s r => occ i b pol s || occ i b pol r

/-- No letter occurs twice with the same polarity. -/
def Lin : Bool → Skel → Prop
  | _, .var _ => True
  | pol, .neg s => Lin (!pol) s
  | pol, .disj s r => Lin pol s ∧ Lin pol r ∧ ∀ i b, occ i b pol s = true → occ i b pol r = false

variable {G : Ctx}

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n+1 => beq_self n

theorem plug_congr {ρ ρ' : Nat → Bool → F} :
    ∀ (pol : Bool) (S : Skel), (∀ i b, occ i b pol S = true → ρ i b = ρ' i b) →
      plug ρ pol S = plug ρ' pol S
  | pol, .var i, h => h i pol (by
      show (Nat.beq i i && (pol == pol)) = true
      rw [beq_self]; cases pol <;> rfl)
  | pol, .neg s, h => congrArg F.neg (plug_congr (!pol) s h)
  | pol, .disj s r, h => by
    show F.disj _ _ = F.disj _ _
    rw [plug_congr pol s (fun i b o => h i b (by show (_ || _) = true; rw [o]; rfl)),
      plug_congr pol r (fun i b o => h i b (by show (_ || _) = true; rw [o]; cases occ i b pol s <;> rfl))]

theorem apply_plug (s : Action) (ρ : Nat → Bool → F) :
    ∀ (pol : Bool) (S : Skel), applyF s (plug ρ pol S) = plug (fun i b => applyF s (ρ i b)) pol S
  | _, .var _ => rfl
  | pol, .neg S => congrArg F.neg (apply_plug s ρ (!pol) S)
  | pol, .disj S R => by
    show F.disj _ _ = F.disj _ _
    rw [apply_plug s ρ pol S, apply_plug s ρ pol R]

/-! ## Steps in context -/

theorem xs_trans {u w z : F} (s : XSteps u w) (t : XSteps w z) : XSteps u z := by
  induction s with
  | refl => exact t
  | step e _ ih => exact .step e (ih t)

theorem xs_tail {u w z : F} (s : XSteps u w) (e : XAtStep w z) : XSteps u z :=
  xs_trans s (.step e (.refl _))

theorem xs_neg {u w : F} (s : XSteps u w) : XSteps (.neg u) (.neg w) := by
  induction s with
  | refl => exact .refl _
  | step e _ ih => exact .step (.negative e) ih

theorem xs_left {u w : F} (z : F) (s : XSteps u w) : XSteps (disj u z) (disj w z) := by
  induction s with
  | refl => exact .refl _
  | step e _ ih => exact .step (.left e) ih

theorem xs_right {u w : F} (z : F) (s : XSteps u w) : XSteps (disj z u) (disj z w) := by
  induction s with
  | refl => exact .refl _
  | step e _ ih => exact .step (.right e) ih

theorem xs_binder {u w : F} (q : Q) (k : Ty) (s : XSteps u w) : XSteps (.bind q k u) (.bind q k w) := by
  induction s with
  | refl => exact .refl _
  | step e _ ih => exact .step (.binder e) ih

/-! ## Pulling the head of one occurrence to the root -/

def flipQ : Q → Q
  | univ => exist
  | exist => univ

/-- The kind a quantifier has at the root, seen from polarity `pol`. -/
def effK (pol b : Bool) (q : Q) : Q := cond (pol == b) q (flipQ q)

/-- Put `W` at the occurrence `(i, b)` and shift every other value. -/
def upd (ρ : Nat → Bool → F) (i : Nat) (b : Bool) (W : F) : Nat → Bool → F :=
  fun j c => cond (Nat.beq j i && (c == b)) W (shift (ρ j c))

theorem bool_and_true {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x <;> cases y <;> first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion h

theorem bool_or_false {x y : Bool} (h : (x || y) = false) : x = false ∧ y = false := by
  cases x <;> cases y <;> first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion h

theorem upd_other {ρ : Nat → Bool → F} {i : Nat} {b : Bool} {W : F} {j : Nat} {c : Bool}
    (h : (Nat.beq j i && (c == b)) = false) : upd ρ i b W j c = shift (ρ j c) := by
  show cond _ _ _ = _
  rw [h]; rfl

theorem upd_self (ρ : Nat → Bool → F) (i : Nat) (b : Bool) (W : F) : upd ρ i b W i b = W := by
  show cond _ _ _ = _
  rw [beq_self]; cases b <;> rfl

theorem occ_var {i j : Nat} {b pol : Bool} (h : occ i b pol (.var j) = true) : j = i ∧ pol = b := by
  have h' : (Nat.beq j i && (pol == b)) = true := h
  cases e1 : Nat.beq j i with
  | false => rw [e1] at h'; exact Bool.noConfusion h'
  | true =>
    rw [e1] at h'
    refine ⟨beq_ok e1, ?_⟩
    cases pol <;> cases b <;> first | rfl | exact Bool.noConfusion h'

/-- Off the occurrence, the update is the shift. -/
theorem shift_plug_upd {ρ : Nat → Bool → F} {i : Nat} {b : Bool} {W : F} {pol : Bool} {R : Skel}
    (h : occ i b pol R = false) :
    applyF weak (plug ρ pol R) = plug (upd ρ i b W) pol R := by
  rw [apply_plug]
  refine plug_congr pol R (fun j c o => ?_)
  refine (upd_other ?_).symm
  cases e : (Nat.beq j i && (c == b)) with
  | false => rfl
  | true =>
    exfalso
    have hj : j = i := beq_ok (bool_and_true e).1
    have hc : c = b := by
      have := (bool_and_true e).2
      cases c <;> cases b <;> first | rfl | exact Bool.noConfusion this
    subst hj; subst hc
    rw [o] at h; exact Bool.noConfusion h

theorem effK_neg (pol b : Bool) (q : Q) : flipQ (effK (!pol) b q) = effK pol b q := by
  cases pol <;> cases b <;> cases q <;> rfl

theorem pull_neg {k : Q} {a : Ty} {X : F} : XAtStep (.neg (.bind k a X)) (.bind (flipQ k) a (.neg X)) := by
  cases k
  · exact .base (.root .d01)
  · exact .base (.root .d02)

theorem pull_left {k : Q} {a : Ty} {X r : F} :
    XAtStep (disj (.bind k a X) r) (.bind k a (disj X (shift r))) := by
  cases k
  · exact .ext03
  · exact .ext05

theorem pull_right {k : Q} {a : Ty} {X r : F} :
    XAtStep (disj r (.bind k a X)) (.bind k a (disj (shift r) X)) := by
  cases k
  · exact .ext04
  · exact .ext06

/-- **Pulling one occurrence.** The head quantifier at the occurrence `(i, b)`
    comes to the root, flipped once per negation on the way; every other value
    is shifted. -/
theorem pull {ρ : Nat → Bool → F} {i : Nat} {b : Bool} {q : Q} {a : Ty} {W : F}
    (hρ : ρ i b = .bind q a W) :
    ∀ (pol : Bool) (S : Skel), occ i b pol S = true → Lin pol S →
      XSteps (plug ρ pol S) (.bind (effK pol b q) a (plug (upd ρ i b W) pol S))
  | pol, .var j, o, _ => by
    obtain ⟨hj, hp⟩ := occ_var o
    subst hj; subst hp
    show XSteps (ρ j pol) (.bind (cond (pol == pol) q (flipQ q)) a (upd ρ j pol W j pol))
    rw [upd_self, hρ]
    cases pol <;> exact .refl _
  | pol, .neg S, o, l => by
    have ih := pull hρ (!pol) S o l
    have t := xs_tail (xs_neg ih) pull_neg
    rw [effK_neg] at t
    exact t
  | pol, .disj S R, o, l => by
    cases hS : occ i b pol S with
    | true =>
      have hR := l.2.2 i b hS
      have ih := pull hρ pol S hS l.1
      have t := xs_tail (xs_left (plug ρ pol R) ih) pull_left
      have e : shift (plug ρ pol R) = plug (upd ρ i b W) pol R := shift_plug_upd hR
      rw [e] at t
      exact t
    | false =>
      have hR : occ i b pol R = true := by
        have o' : (occ i b pol S || occ i b pol R) = true := o
        rw [hS] at o'; exact o'
      have ih := pull hρ pol R hR l.2.1
      have t := xs_tail (xs_right (plug ρ pol S) ih) pull_right
      have e : shift (plug ρ pol S) = plug (upd ρ i b W) pol S := shift_plug_upd hS
      rw [e] at t
      exact t

/-! ## Lifting an extraction to every occurrence of one letter -/

/-- Replace the value of letter `i`, at both polarities. -/
def setL (ρ : Nat → Bool → F) (i : Nat) (w : F) : Nat → Bool → F :=
  fun j c => cond (Nat.beq j i) w (ρ j c)

theorem lift_all {ρ : Nat → Bool → F} {i : Nat} {u w : F} (st : XSteps u w) :
    ∀ (pol : Bool) (S : Skel), (∀ c, occ i c pol S = true → ρ i c = u) →
      XSteps (plug ρ pol S) (plug (setL ρ i w) pol S)
  | pol, .var j, h => by
    show XSteps (ρ j pol) (cond (Nat.beq j i) w (ρ j pol))
    cases e : Nat.beq j i with
    | false => exact .refl _
    | true =>
      have hj : j = i := beq_ok e
      subst hj
      have o : occ j pol pol (.var j) = true := by
        show (Nat.beq j j && (pol == pol)) = true
        rw [beq_self]; cases pol <;> rfl
      rw [h pol o]; exact st
  | pol, .neg S, h => xs_neg (lift_all st (!pol) S h)
  | pol, .disj S R, h =>
    xs_trans (xs_left _ (lift_all st pol S (fun c o => h c (by show (_ || _) = true; rw [o]; rfl))))
      (xs_right _ (lift_all st pol R (fun c o => h c (by
        show (_ || _) = true; rw [o]; cases occ i c pol S <;> rfl))))

/-! ## Measure, readiness and side conditions of an instance -/

theorem qc_pos {ρ : Nat → Bool → F} :
    ∀ (pol : Bool) (S : Skel), 0 < qc (plug ρ pol S) → ∃ i b, occ i b pol S = true ∧ 0 < qc (ρ i b)
  | pol, .var i, h => ⟨i, pol, by
      show (Nat.beq i i && (pol == pol)) = true
      rw [beq_self]; cases pol <;> rfl, h⟩
  | pol, .neg S, h => qc_pos (!pol) S h
  | pol, .disj S R, h => by
    have h' : 0 < qc (plug ρ pol S) + qc (plug ρ pol R) := h
    cases Nat.eq_zero_or_pos (qc (plug ρ pol S)) with
    | inl z =>
      rw [z, Nat.zero_add] at h'
      obtain ⟨i, b, o, p⟩ := qc_pos pol R h'
      exact ⟨i, b, by show (_ || _) = true; rw [o]; cases occ i b pol S <;> rfl, p⟩
    | inr p =>
      obtain ⟨i, b, o, p⟩ := qc_pos pol S p
      exact ⟨i, b, by show (_ || _) = true; rw [o]; rfl, p⟩

theorem qc_le {ρ ρ' : Nat → Bool → F} :
    ∀ (pol : Bool) (S : Skel), (∀ i b, occ i b pol S = true → qc (ρ' i b) ≤ qc (ρ i b)) →
      qc (plug ρ' pol S) ≤ qc (plug ρ pol S)
  | pol, .var i, h => h i pol (by
      show (Nat.beq i i && (pol == pol)) = true
      rw [beq_self]; cases pol <;> rfl)
  | pol, .neg S, h => qc_le (!pol) S h
  | pol, .disj S R, h => Nat.add_le_add
      (qc_le pol S (fun i b o => h i b (by show (_ || _) = true; rw [o]; rfl)))
      (qc_le pol R (fun i b o => h i b (by show (_ || _) = true; rw [o]; cases occ i b pol S <;> rfl)))

theorem qc_lt {ρ ρ' : Nat → Bool → F} {i₀ : Nat} {b₀ : Bool} :
    ∀ (pol : Bool) (S : Skel), occ i₀ b₀ pol S = true → qc (ρ' i₀ b₀) < qc (ρ i₀ b₀) →
      (∀ i b, occ i b pol S = true → qc (ρ' i b) ≤ qc (ρ i b)) →
      qc (plug ρ' pol S) < qc (plug ρ pol S)
  | pol, .var i, o, lt, _ => by
    obtain ⟨hi, hp⟩ := occ_var o
    subst hi; subst hp; exact lt
  | pol, .neg S, o, lt, h => qc_lt (!pol) S o lt h
  | pol, .disj S R, o, lt, h => by
    have hS := fun i b (o : occ i b pol S = true) => h i b (by show (_ || _) = true; rw [o]; rfl)
    have hR := fun i b (o : occ i b pol R = true) =>
      h i b (by show (_ || _) = true; rw [o]; cases occ i b pol S <;> rfl)
    cases e : occ i₀ b₀ pol S with
    | true => exact Nat.add_lt_add_of_lt_of_le (qc_lt pol S e lt hS) (qc_le pol R hR)
    | false =>
      have o' : (occ i₀ b₀ pol S || occ i₀ b₀ pol R) = true := o
      rw [e] at o'
      exact Nat.add_lt_add_of_le_of_lt (qc_le pol S hS) (qc_lt pol R o' lt hR)

theorem ready_plug {ρ : Nat → Bool → F} {B : Ctx} {n : Nat} :
    ∀ (pol : Bool) (S : Skel), (∀ i b, occ i b pol S = true → Typed G B (ρ i b) ∧ Scope n (ρ i b)) →
      Typed G B (plug ρ pol S) ∧ Scope n (plug ρ pol S)
  | pol, .var i, h => h i pol (by
      show (Nat.beq i i && (pol == pol)) = true
      rw [beq_self]; cases pol <;> rfl)
  | pol, .neg S, h => ready_plug (!pol) S h
  | pol, .disj S R, h => by
    have l := ready_plug pol S (fun i b o => h i b (by show (_ || _) = true; rw [o]; rfl))
    have r := ready_plug pol R (fun i b o => h i b (by
      show (_ || _) = true; rw [o]; cases occ i b pol S <;> rfl))
    exact ⟨⟨l.1, r.1⟩, l.2, r.2⟩

theorem good_plug {ρ : Nat → Bool → F} :
    ∀ (pol : Bool) (S : Skel), (∀ i b, occ i b pol S = true → Good (ρ i b)) → Good (plug ρ pol S)
  | pol, .var i, h => h i pol (by
      show (Nat.beq i i && (pol == pol)) = true
      rw [beq_self]; cases pol <;> rfl)
  | pol, .neg S, h => by
    have k := good_plug (!pol) S h
    exact ⟨k.adm, k.nonvac, k.ind⟩
  | pol, .disj S R, h => by
    have l := good_plug pol S (fun i b o => h i b (by show (_ || _) = true; rw [o]; rfl))
    have r := good_plug pol R (fun i b o => h i b (by
      show (_ || _) = true; rw [o]; cases occ i b pol S <;> rfl))
    exact ⟨⟨l.adm, r.adm⟩, ⟨l.nonvac, r.nonvac⟩, ⟨l.ind, r.ind⟩⟩

theorem occurs_plug {ρ : Nat → Bool → F} {z : Nat} :
    ∀ (pol : Bool) (S : Skel) (i : Nat) (b : Bool), occ i b pol S = true → Occurs z (ρ i b) →
      Occurs z (plug ρ pol S)
  | pol, .var j, i, b, o, h => by
    obtain ⟨hi, hp⟩ := occ_var o
    subst hi; subst hp; exact h
  | pol, .neg S, i, b, o, h => occurs_plug (!pol) S i b o h
  | pol, .disj S R, i, b, o, h => by
    cases e : occ i b pol S with
    | true => exact .inl (occurs_plug pol S i b e h)
    | false =>
      have o' : (occ i b pol S || occ i b pol R) = true := o
      rw [e] at o'
      exact .inr (occurs_plug pol R i b o' h)

theorem fresh_plug {ρ : Nat → Bool → F} {z : Nat} :
    ∀ (pol : Bool) (S : Skel), ¬ Occurs z (plug ρ pol S) →
      ∀ i b, occ i b pol S = true → ¬ Occurs z (ρ i b) :=
  fun pol S h i b o k => h (occurs_plug pol S i b o k)

/-! ## One step of the induction -/

open GenC

/-- The diagonal valuation: both polarities get the same formula. -/
abbrev dg (σ : Nat → F) : Nat → Bool → F := fun j _ => σ j

/-- Replace letter `i`. -/
abbrev setσ (σ : Nat → F) (i : Nat) (w : F) : Nat → F := fun j => cond (Nat.beq j i) w (σ j)

theorem cond_self (i : Nat) (x y : F) : cond (Nat.beq i i) x y = x := by
  rw [beq_self]; rfl

theorem upd_at_other {ρ : Nat → Bool → F} {i : Nat} {b c : Bool} {W : F} (h : (c == b) = false) :
    upd ρ i b W i c = shift (ρ i c) :=
  upd_other (by rw [beq_self]; exact h)

theorem upd_off {ρ : Nat → Bool → F} {i j : Nat} {b c : Bool} {W : F} (h : Nat.beq j i = false) :
    upd ρ i b W j c = shift (ρ j c) :=
  upd_other (by rw [h]; rfl)

theorem bne_not (b : Bool) : ((!b) == b) = false := by cases b <;> rfl
theorem bne_not' (b : Bool) : (b == !b) = false := by cases b <;> rfl

/-- A letter occurring at both polarities: two pulls, ∗9·1, ∗9·13. -/
theorem step_both {S : Skel} (lin : Lin true S) {σ : Nat → F} {i : Nat} {q : Q} {W : F}
    {z : Nat} (bU : Bool) (hU : effK true bU q = univ) (hE : effK true (!bU) q = exist)
    (oU : occ i bU true S = true) (oE : occ i (!bU) true S = true)
    (hz : G z = some .ind) (fW : ¬ Occurs z W)
    (fσ : ∀ j c, occ j c true S = true → Nat.beq j i = false → ¬ Occurs z (σ j))
    (rσ : ∀ j c, occ j c true S = true → Nat.beq j i = false → Ready G (σ j))
    (uses : GenX.Uses 0 W) (hW : BodyAt G .ind W)
    (ih : XTrace G (plug (dg (setσ σ i (instantiateF (free z) W))) true S)) :
    XTrace G (plug (dg (setσ σ i (.bind q .ind W))) true S) := by
  let Wz := instantiateF (free z) W
  have rz : Ready G Wz := pm915_open hW (Has.var hz) True.intro
  let ρ0 := dg (setσ σ i (.bind q .ind W))
  let ρ1 := upd ρ0 i bU W
  let ρ2 := upd ρ1 i (!bU) (insertOuter W)
  -- the extraction
  have c1 := pull (ρ := ρ0) (show ρ0 i bU = _ from cond_self i _ _) true S oU lin
  rw [hU] at c1
  have h1 : ρ1 i (!bU) = .bind q .ind (insertOuter W) := by
    show upd ρ0 i bU W i (!bU) = _
    rw [upd_at_other (bne_not bU)]
    show shift (cond (Nat.beq i i) _ _) = _
    rw [cond_self]; rfl
  have c2 := pull h1 true S oE lin
  rw [hE] at c2
  have chain := xs_trans c1 (xs_binder univ .ind c2)
  -- ∗9·1
  let ρb : Nat → Bool → F := fun j c =>
    cond (Nat.beq j i) (cond (c == !bU) W (shift Wz)) (shift (σ j))
  have hb : BodyAt G .ind (plug ρb true S) := ready_plug true S (fun j c o => by
    show Typed _ _ (cond _ _ _) ∧ Scope _ (cond _ _ _)
    cases e : Nat.beq j i with
    | false =>
      have r := rσ j c o e
      exact ⟨apply_ty (weak_maps G emptyB _) r.1, apply_scope (weak_fits 0) r.2⟩
    | true =>
      cases c == !bU with
      | true => exact ⟨hW.1, hW.2⟩
      | false => exact ⟨apply_ty (weak_maps G emptyB _) rz.1, apply_scope (weak_fits 0) rz.2⟩)
  have eo : instantiateF (free z) (plug ρb true S) = plug (dg (setσ σ i Wz)) true S := by
    show applyF (openA (free z)) (plug ρb true S) = _
    rw [apply_plug]
    refine plug_congr true S (fun j c _ => ?_)
    show applyF (openA (free z)) (cond _ _ _) = cond _ _ _
    cases e : Nat.beq j i with
    | false => exact open_shift _ _
    | true =>
      cases c == !bU with
      | true => rfl
      | false => exact open_shift _ _
  have l2 := Trace.pm91 hz hb
  rw [eo] at l2
  have l3 := XTrace.detach ih (.base l2)
  -- ∗9·13
  have occ0 : Occurs z (ex (plug ρb true S)) := by
    refine occurs_plug true S i bU oU ?_
    show Occurs z (cond (Nat.beq i i) (cond (bU == !bU) W (shift Wz)) _)
    rw [cond_self, bne_not' bU]
    exact (kept (weak_tracks z) Wz).mpr (occurs_open uses z)
  have l4 := XTrace.generalize hz occ0 l3
  have ea : abstractF z (ex (plug ρb true S)) = ex (plug ρ2 true S) := by
    show F.bind exist .ind (applyF (under (closeA z)) (plug ρb true S)) = _
    rw [apply_plug]
    refine congrArg (F.bind exist .ind) (plug_congr true S (fun j c o => ?_))
    show applyF (under (closeA z)) (cond _ _ _) = upd ρ1 i (!bU) (insertOuter W) j c
    cases e : Nat.beq j i with
    | false =>
      rw [upd_off e]
      show applyF (under (closeA z)) (applyF weak (σ j)) = shift (upd ρ0 i bU W j c)
      rw [upd_off e, close_shift_under, close_fresh0 (fσ j c o e)]
      show shift (shift (σ j)) = shift (shift (cond (Nat.beq j i) _ _))
      rw [e]; rfl
    | true =>
      have hj : j = i := beq_ok e
      subst hj
      cases c with
      | true =>
        cases bU with
        | true =>
          show applyF (under (closeA z)) (applyF weak Wz) = upd ρ1 j false (insertOuter W) j true
          rw [upd_at_other rfl, close_shift_under]
          show shift (abstractF z (instantiateF (free z) W)) = _
          rw [close_open_fresh fW]
          show shift W = shift (upd ρ0 j true W j true)
          rw [upd_self]
        | false =>
          show applyF (under (closeA z)) W = upd ρ1 j true (insertOuter W) j true
          rw [upd_self, close_fresh_under fW]
      | false =>
        cases bU with
        | true =>
          show applyF (under (closeA z)) W = upd ρ1 j false (insertOuter W) j false
          rw [upd_self, close_fresh_under fW]
        | false =>
          show applyF (under (closeA z)) (applyF weak Wz) = upd ρ1 j true (insertOuter W) j false
          rw [upd_at_other rfl, close_shift_under]
          show shift (abstractF z (instantiateF (free z) W)) = _
          rw [close_open_fresh fW]
          show shift W = shift (upd ρ0 j false W j false)
          rw [upd_self]
  change XTrace G (every (abstractF z (ex (plug ρb true S)))) at l4
  rw [ea] at l4
  exact of_steps chain l4

/-- A letter occurring only where its head is universal: one pull, ∗9·13. -/
theorem step_onlyU {S : Skel} (lin : Lin true S) {σ : Nat → F} {i : Nat} {q : Q} {W : F}
    {z : Nat} (bU : Bool) (hU : effK true bU q = univ)
    (oU : occ i bU true S = true) (nE : occ i (!bU) true S = false)
    (hz : G z = some .ind) (fW : ¬ Occurs z W)
    (fσ : ∀ j c, occ j c true S = true → Nat.beq j i = false → ¬ Occurs z (σ j))
    (uses : GenX.Uses 0 W)
    (ih : XTrace G (plug (dg (setσ σ i (instantiateF (free z) W))) true S)) :
    XTrace G (plug (dg (setσ σ i (.bind q .ind W))) true S) := by
  let ρ0 := dg (setσ σ i (.bind q .ind W))
  have c1 := pull (ρ := ρ0) (show ρ0 i bU = _ from cond_self i _ _) true S oU lin
  rw [hU] at c1
  have occ0 : Occurs z (plug (dg (setσ σ i (instantiateF (free z) W))) true S) := by
    refine occurs_plug true S i bU oU ?_
    show Occurs z (cond (Nat.beq i i) _ _)
    rw [cond_self]; exact occurs_open uses z
  have l2 := XTrace.generalize hz occ0 ih
  have ea : abstractF z (plug (dg (setσ σ i (instantiateF (free z) W))) true S) =
      plug (upd ρ0 i bU W) true S := by
    show applyF (closeA z) _ = _
    rw [apply_plug]
    refine plug_congr true S (fun j c o => ?_)
    show applyF (closeA z) (cond _ _ _) = _
    cases e : Nat.beq j i with
    | false =>
      rw [upd_off e]
      show applyF (closeA z) (σ j) = shift (cond (Nat.beq j i) _ _)
      rw [close_fresh0 (fσ j c o e), e]; rfl
    | true =>
      have hj : j = i := beq_ok e
      subst hj
      cases hc : (c == bU) with
      | false =>
        exfalso
        have : c = !bU := by cases c <;> cases bU <;> first | rfl | exact Bool.noConfusion hc
        subst this
        rw [o] at nE; exact Bool.noConfusion nE
      | true =>
        have : c = bU := by cases c <;> cases bU <;> first | rfl | exact Bool.noConfusion hc
        subst this
        rw [upd_self]
        exact close_open_fresh fW
  change XTrace G (every (abstractF z _)) at l2
  rw [ea] at l2
  exact of_steps c1 l2

/-- A letter occurring only where its head is existential: one pull, ∗9·1. -/
theorem step_onlyE {S : Skel} (lin : Lin true S) {σ : Nat → F} {i : Nat} {q : Q} {W : F}
    {z : Nat} (bE : Bool) (hE : effK true bE q = exist)
    (oE : occ i bE true S = true) (nU : occ i (!bE) true S = false)
    (hz : G z = some .ind)
    (rσ : ∀ j c, occ j c true S = true → Nat.beq j i = false → Ready G (σ j))
    (hW : BodyAt G .ind W)
    (ih : XTrace G (plug (dg (setσ σ i (instantiateF (free z) W))) true S)) :
    XTrace G (plug (dg (setσ σ i (.bind q .ind W))) true S) := by
  let ρ0 := dg (setσ σ i (.bind q .ind W))
  let ρ1 := upd ρ0 i bE W
  have c1 := pull (ρ := ρ0) (show ρ0 i bE = _ from cond_self i _ _) true S oE lin
  rw [hE] at c1
  have hb : BodyAt G .ind (plug ρ1 true S) := ready_plug true S (fun j c o => by
    cases e : Nat.beq j i with
    | false =>
      rw [show ρ1 j c = shift (ρ0 j c) from upd_off e]
      show Typed _ _ (shift (cond (Nat.beq j i) _ _)) ∧ Scope _ (shift (cond (Nat.beq j i) _ _))
      rw [e]
      have r := rσ j c o e
      exact ⟨apply_ty (weak_maps G emptyB _) r.1, apply_scope (weak_fits 0) r.2⟩
    | true =>
      have hj : j = i := beq_ok e
      subst hj
      cases hc : (c == bE) with
      | true =>
        have : c = bE := by cases c <;> cases bE <;> first | rfl | exact Bool.noConfusion hc
        subst this
        rw [show ρ1 j c = W from upd_self _ _ _ _]
        exact ⟨hW.1, hW.2⟩
      | false =>
        exfalso
        have : c = !bE := by cases c <;> cases bE <;> first | rfl | exact Bool.noConfusion hc
        subst this
        rw [o] at nU; exact Bool.noConfusion nU)
  have eo : instantiateF (free z) (plug ρ1 true S) =
      plug (dg (setσ σ i (instantiateF (free z) W))) true S := by
    show applyF (openA (free z)) (plug ρ1 true S) = _
    rw [apply_plug]
    refine plug_congr true S (fun j c o => ?_)
    cases e : Nat.beq j i with
    | false =>
      rw [show ρ1 j c = shift (ρ0 j c) from upd_off e]
      show applyF (openA (free z)) (applyF weak (cond (Nat.beq j i) _ _)) = cond (Nat.beq j i) _ _
      rw [e]; exact open_shift _ _
    | true =>
      have hj : j = i := beq_ok e
      subst hj
      cases hc : (c == bE) with
      | true =>
        have : c = bE := by cases c <;> cases bE <;> first | rfl | exact Bool.noConfusion hc
        subst this
        rw [show ρ1 j c = W from upd_self _ _ _ _]
        show _ = cond (Nat.beq j j) _ _
        rw [cond_self]
      | false =>
        exfalso
        have : c = !bE := by cases c <;> cases bE <;> first | rfl | exact Bool.noConfusion hc
        subst this
        rw [o] at nU; exact Bool.noConfusion nU
  have l2 := Trace.pm91 hz hb
  rw [eo] at l2
  exact of_steps c1 (.detach ih (.base l2))

/-! ## The theorem -/

theorem qc_occ_le {ρ : Nat → Bool → F} :
    ∀ (pol : Bool) (S : Skel) (i : Nat) (b : Bool), occ i b pol S = true →
      qc (ρ i b) ≤ qc (plug ρ pol S)
  | pol, .var j, i, b, o => by
    obtain ⟨hi, hp⟩ := occ_var o
    subst hi; subst hp; exact Nat.le_refl _
  | pol, .neg S, i, b, o => qc_occ_le (!pol) S i b o
  | pol, .disj S R, i, b, o => by
    cases e : occ i b pol S with
    | true => exact Nat.le_trans (qc_occ_le pol S i b e) (Nat.le_add_right _ _)
    | false =>
      have o' : (occ i b pol S || occ i b pol R) = true := o
      rw [e] at o'
      exact Nat.le_trans (qc_occ_le pol R i b o') (Nat.le_add_left _ _)

theorem other_pol {S : Skel} {i : Nat} {b c : Bool} (o : occ i b true S = true)
    (n : occ i c true S = false) : occ i (!c) true S = true := by
  cases b <;> cases c <;> first | exact o | (rw [o] at n; exact Bool.noConfusion n)

theorem not_not' (x : Bool) : (!(!x)) = x := by cases x <;> rfl

/-- The elementary case of a schema: its instances at elementary letters. -/
def Base (G : Ctx) (S : Skel) := ∀ σ : Nat → F,
  (∀ i b, occ i b true S = true → Plain (σ i) ∧ Ready G (σ i)) → XTrace G (plug (dg σ) true S)

theorem setσ_eq (σ : Nat → F) (i : Nat) : setσ σ i (σ i) = σ := by
  funext j
  show cond (Nat.beq j i) (σ i) (σ j) = σ j
  cases e : Nat.beq j i with
  | false => rfl
  | true => rw [beq_ok e]; rfl

/-- **Every linear schema holds at all admissible formulas.** If a propositional
    schema has each letter at most once positively and at most once negatively,
    and holds at elementary letters, then it holds at every admissible formula.
    Induction on the number of quantifiers; the step is the ∗9·2 pattern. -/
theorem schema (sup : Supply G) (S : Skel) (lin : Lin true S) (base : Base G S) :
    ∀ n (σ : Nat → F), qc (plug (dg σ) true S) ≤ n →
      (∀ i b, occ i b true S = true → Ready G (σ i) ∧ Good (σ i)) →
      XTrace G (plug (dg σ) true S) := by
  intro n
  induction n with
  | zero =>
    intro σ h0 hσ
    refine base σ (fun i b o => ⟨plain_of ?_ (hσ i b o).2.adm, (hσ i b o).1⟩)
    exact Nat.le_zero.mp (Nat.le_trans (qc_occ_le (ρ := dg σ) true S i b o) h0)
  | succ n ih =>
    intro σ hn hσ
    cases Nat.eq_zero_or_pos (qc (plug (dg σ) true S)) with
    | inl h0 =>
      refine base σ (fun i b o => ⟨plain_of ?_ (hσ i b o).2.adm, (hσ i b o).1⟩)
      exact Nat.le_zero.mp (h0 ▸ qc_occ_le (ρ := dg σ) true S i b o)
    | inr pos =>
      obtain ⟨i, b, o, p⟩ := qc_pos (ρ := dg σ) true S pos
      obtain ⟨q, a, W, st⟩ := extract (σ i) p
      obtain ⟨rB, gB, qB⟩ := esteps_all st (hσ i b o).1 (hσ i b o).2
      have lift := lift_all (ρ := dg σ) (i := i) st.toX true S (fun _ _ => rfl)
      refine of_steps lift ?_
      have ha : a = .ind := gB.ind.1
      subst ha
      change XTrace G (plug (dg (setσ σ i (.bind q .ind W))) true S)
      have hW : BodyAt G .ind W := ⟨rB.1, rB.2⟩
      obtain ⟨z, hz, fz⟩ := sup (plug (dg (setσ σ i (.bind q .ind W))) true S)
      have fW : ¬ Occurs z W := fun k => fz (occurs_plug true S i b o (by
        show Occurs z (cond (Nat.beq i i) _ _); rw [cond_self]; exact k))
      have fσ : ∀ j c, occ j c true S = true → Nat.beq j i = false → ¬ Occurs z (σ j) :=
        fun j c oj e k => fz (occurs_plug true S j c oj (by
          show Occurs z (cond (Nat.beq j i) _ _); rw [e]; exact k))
      have rσ : ∀ j c, occ j c true S = true → Nat.beq j i = false → Ready G (σ j) :=
        fun j c oj _ => (hσ j c oj).1
      -- the induction hypothesis at the fresh instance
      let τ := setσ σ i (instantiateF (free z) W)
      have rz : Ready G (instantiateF (free z) W) := pm915_open hW (Has.var hz) True.intro
      have hτ : ∀ j c, occ j c true S = true → Ready G (τ j) ∧ Good (τ j) := fun j c oj => by
        show Ready G (cond (Nat.beq j i) _ _) ∧ Good (cond (Nat.beq j i) _ _)
        cases e : Nat.beq j i with
        | false => exact hσ j c oj
        | true => exact ⟨rz, good_open gB z⟩
      have qτ : qc (plug (dg τ) true S) ≤ n := by
        have lt : qc (plug (dg τ) true S) < qc (plug (dg σ) true S) := by
          refine qc_lt (ρ := dg σ) (ρ' := dg τ) true S o ?_ (fun j c _ => ?_)
          · show qc (cond (Nat.beq i i) _ _) < qc (σ i)
            rw [cond_self, qc_apply]
            have e : qc W + 1 = qc (σ i) := qB
            rw [← e]; exact Nat.lt_succ_self _
          · show qc (cond (Nat.beq j i) _ _) ≤ qc (σ j)
            cases e : Nat.beq j i with
            | false => exact Nat.le_refl _
            | true =>
              have hj : j = i := beq_ok e
              subst hj
              show qc (applyF (openA (free z)) W) ≤ qc (σ j)
              rw [qc_apply]
              have e' : qc W + 1 = qc (σ j) := qB
              rw [← e']; exact Nat.le_succ _
        exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt hn)
      have ihτ := ih τ qτ hτ
      -- the polarity at which the head is universal
      let bU : Bool := match q with | univ => true | exist => false
      have hU : effK true bU q = univ := by cases q <;> rfl
      have hE : effK true (!bU) q = exist := by cases q <;> rfl
      cases oU : occ i bU true S with
      | true =>
        cases oE : occ i (!bU) true S with
        | true => exact step_both lin bU hU hE oU oE hz fW fσ rσ gB.nonvac.1 hW ihτ
        | false => exact step_onlyU lin bU hU oU oE hz fW fσ gB.nonvac.1 ihτ
      | false =>
        have oE : occ i (!bU) true S = true := other_pol o oU
        have nU : occ i (!(!bU)) true S = false := by rw [not_not' bU]; exact oU
        exact step_onlyE lin (!bU) hE oE nU hz rσ hW ihτ

/-! ## A Boolean check for linearity -/

def mv : Skel → Nat
  | .var i => i
  | .neg s => mv s
  | .disj s r => mv s + mv r

theorem occ_le {i : Nat} {b : Bool} {pol : Bool} {S : Skel} (o : occ i b pol S = true) :
    i ≤ mv S := by
  induction S generalizing pol with
  | var j => exact (occ_var o).1 ▸ Nat.le_refl _
  | neg _ ih => exact ih o
  | disj S R ih jh =>
    cases e : occ i b pol S with
    | true => exact Nat.le_trans (ih e) (Nat.le_add_right _ _)
    | false =>
      have o' : (occ i b pol S || occ i b pol R) = true := o
      rw [e] at o'
      exact Nat.le_trans (jh o') (Nat.le_add_left _ _)

def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | n+1 => f (n+1) && allBelow f n

theorem allBelow_ok {f : Nat → Bool} : ∀ {n : Nat}, allBelow f n = true → ∀ i, i ≤ n → f i = true
  | 0, h, i, hi => by
    cases i with
    | zero => exact h
    | succ k => exact absurd hi (Nat.not_succ_le_zero k)
  | n+1, h, i, hi => by
    have h2 := bool_and_true h
    cases Nat.lt_or_ge i (n+1) with
    | inl lt => exact allBelow_ok h2.2 i (Nat.le_of_lt_succ lt)
    | inr ge =>
      have : i = n + 1 := Nat.le_antisymm hi ge
      subst this; exact h2.1

def sep (pol : Bool) (S R : Skel) (i : Nat) : Bool :=
  !(occ i true pol S && occ i true pol R) && !(occ i false pol S && occ i false pol R)

def linB : Bool → Skel → Bool
  | _, .var _ => true
  | pol, .neg s => linB (!pol) s
  | pol, .disj s r => linB pol s && linB pol r && allBelow (sep pol s r) (mv s)

theorem linB_ok {pol : Bool} {S : Skel} (h : linB pol S = true) : Lin pol S := by
  induction S generalizing pol with
  | var _ => exact True.intro
  | neg _ ih => exact ih h
  | disj S R ih jh =>
    have h1 := bool_and_true h
    have h2 := bool_and_true h1.1
    refine ⟨ih h2.1, jh h2.2, fun i b o => ?_⟩
    have sp := allBelow_ok h1.2 i (occ_le o)
    have sp2 := bool_and_true sp
    cases b with
    | true =>
      cases e : occ i true pol R with
      | false => rfl
      | true =>
        have k := sp2.1
        rw [o, e] at k; exact Bool.noConfusion k
    | false =>
      cases e : occ i false pol R with
      | false => rfl
      | true =>
        have k := sp2.2
        rw [o, e] at k; exact Bool.noConfusion k

/-! ## The primitive propositions of ∗1 at all admissible formulas -/

/-- Values for up to three letters. -/
def v3 (u v w : F) : Nat → F
  | 0 => u
  | 1 => v
  | _ => w

theorem v3_ok {P : F → Prop} {u v w : F} (hu : P u) (hv : P v) (hw : P w) : ∀ i, P (v3 u v w i)
  | 0 => hu
  | 1 => hv
  | _+2 => hw

abbrev S21 : Skel := .disj (.neg (.var 0)) (.var 0)
abbrev S13 : Skel := .disj (.neg (.var 1)) (.disj (.var 0) (.var 1))
abbrev S14 : Skel := .disj (.neg (.disj (.var 0) (.var 1))) (.disj (.var 1) (.var 0))
abbrev S15 : Skel := .disj (.neg (.disj (.var 0) (.disj (.var 1) (.var 2))))
  (.disj (.var 1) (.disj (.var 0) (.var 2)))
abbrev S16 : Skel := .disj (.neg (.disj (.neg (.var 1)) (.var 2)))
  (.disj (.neg (.disj (.var 0) (.var 1))) (.disj (.var 0) (.var 2)))

/-- The elementary case comes from the primitive proposition itself. -/
theorem base21 : Base G S21 := fun _ h =>
  .base (.pm21 (h 0 true rfl).1 (h 0 true rfl).2)
theorem base13 : Base G S13 := fun _ h =>
  .base (.pm13 (h 0 true rfl).1 (h 1 true rfl).1 (h 0 true rfl).2 (h 1 true rfl).2)
theorem base14 : Base G S14 := fun _ h =>
  .base (.pm14 (h 0 false rfl).1 (h 1 false rfl).1 (h 0 false rfl).2 (h 1 false rfl).2)
theorem base15 : Base G S15 := fun _ h =>
  .base (.pm15 (h 0 false rfl).1 (h 1 false rfl).1 (h 2 false rfl).1
    (h 0 false rfl).2 (h 1 false rfl).2 (h 2 false rfl).2)
theorem base16 : Base G S16 := fun _ h =>
  .base (.pm16 (h 0 true rfl).1 (h 1 true rfl).1 (h 2 true rfl).1
    (h 0 true rfl).2 (h 1 true rfl).2 (h 2 true rfl).2)

theorem run {S : Skel} (sup : Supply G) (lin : linB true S = true) (base : Base G S)
    {u v w : F} (hu : Ready G u ∧ Good u) (hv : Ready G v ∧ Good v) (hw : Ready G w ∧ Good w) :
    XTrace G (plug (dg (v3 u v w)) true S) :=
  schema sup S (linB_ok lin) base _ _ (Nat.le_refl _)
    (fun i _ _ => v3_ok (P := fun x => Ready G x ∧ Good x) hu hv hw i)

/-- ∗2·1 (`p ⊃ p`), again, as an instance of the schema theorem. -/
theorem pm21_general (sup : Supply G) {u : F} (hu : Ready G u) (gu : Good u) :
    XTrace G (impliesF u u) := run (w := u) (v := u) sup rfl base21 ⟨hu, gu⟩ ⟨hu, gu⟩ ⟨hu, gu⟩

/-- ∗1·3 (Add): `q . ⊃ . p ∨ q`. -/
theorem pm13_general (sup : Supply G) {u v : F} (hu : Ready G u) (gu : Good u)
    (hv : Ready G v) (gv : Good v) : XTrace G (impliesF v (disj u v)) :=
  run (w := u) sup rfl base13 ⟨hu, gu⟩ ⟨hv, gv⟩ ⟨hu, gu⟩

/-- ∗1·4 (Perm): `p ∨ q . ⊃ . q ∨ p`. -/
theorem pm14_general (sup : Supply G) {u v : F} (hu : Ready G u) (gu : Good u)
    (hv : Ready G v) (gv : Good v) : XTrace G (impliesF (disj u v) (disj v u)) :=
  run (w := u) sup rfl base14 ⟨hu, gu⟩ ⟨hv, gv⟩ ⟨hu, gu⟩

/-- ∗1·5 (Assoc, first edition): `p ∨ (q ∨ r) . ⊃ . q ∨ (p ∨ r)`. -/
theorem pm15_general (sup : Supply G) {u v w : F} (hu : Ready G u) (gu : Good u)
    (hv : Ready G v) (gv : Good v) (hw : Ready G w) (gw : Good w) :
    XTrace G (impliesF (disj u (disj v w)) (disj v (disj u w))) :=
  run sup rfl base15 ⟨hu, gu⟩ ⟨hv, gv⟩ ⟨hw, gw⟩

/-- ∗1·6 (Sum): `q ⊃ r . ⊃ : p ∨ q . ⊃ . p ∨ r`. -/
theorem pm16_general (sup : Supply G) {u v w : F} (hu : Ready G u) (gu : Good u)
    (hv : Ready G v) (gv : Good v) (hw : Ready G w) (gw : Good w) :
    XTrace G (impliesF (impliesF v w) (impliesF (disj u v) (disj u w))) :=
  run sup rfl base16 ⟨hu, gu⟩ ⟨hv, gv⟩ ⟨hw, gw⟩

/-- ∗1·2 (Taut) is not linear: `p` occurs twice negatively. It is the one
    primitive the schema theorem does not reach (see CL-073). -/
theorem taut_not_linear : linB true (.disj (.neg (.disj (.var 0) (.var 0))) (.var 0)) = false := rfl

end M2.SectionB.GenP
#print axioms M2.SectionB.GenP.plug_congr
#print axioms M2.SectionB.GenP.apply_plug
#print axioms M2.SectionB.GenP.pull
#print axioms M2.SectionB.GenP.lift_all
#print axioms M2.SectionB.GenP.step_both
#print axioms M2.SectionB.GenP.step_onlyU
#print axioms M2.SectionB.GenP.step_onlyE
#print axioms M2.SectionB.GenP.schema
#print axioms M2.SectionB.GenP.linB_ok
#print axioms M2.SectionB.GenP.pm21_general
#print axioms M2.SectionB.GenP.pm13_general
#print axioms M2.SectionB.GenP.pm14_general
#print axioms M2.SectionB.GenP.pm15_general
#print axioms M2.SectionB.GenP.pm16_general
#print axioms M2.SectionB.GenP.taut_not_linear
