import Research.M2.Binding
/-
CL-016 · Renaming laws missing from Binding.lean.

Binding.lean proves `square` (two renamings agree when their composites agree) and
`ren_sub` (renaming commutes with substitution, which covers lifting). It states no
identity or plain composition law for renaming. These follow here, with the
pointwise extensionality they need. No historical credit. AI-drafted, pending review.
-/
namespace M2
open T

theorem up_ext {r s : Nat → Nat} (h : ∀ i, r i = s i) : ∀ i, up r i = up s i
  | 0 => rfl
  | i+1 => congrArg Nat.succ (h i)

/-- Renamings that agree pointwise act identically. -/
theorem ren_ext {r s : Nat → Nat} (h : ∀ i, r i = s i) (t : T) : ren r t = ren s t := by
  induction t generalizing r s with
  | free => rfl
  | bound i => exact congrArg bound (h i)
  | app f a ih jh => exact congrArg₂ app (ih h) (jh h)
  | all k t ih => exact congrArg (all k) (ih (up_ext h))

theorem up_id : ∀ i, up id i = id i
  | 0 => rfl
  | _+1 => rfl

/-- Renaming identity. -/
theorem ren_id (t : T) : ren id t = t := by
  induction t with
  | free => rfl
  | bound => rfl
  | app f a ih jh => exact congrArg₂ app ih jh
  | all k t ih => exact congrArg (all k) ((ren_ext up_id t).trans ih)

/-- Renaming composition. -/
theorem ren_comp (a b : Nat → Nat) (t : T) : ren a (ren b t) = ren (a ∘ b) t :=
  (square t a b (a ∘ b) id (fun _ => rfl)).trans (congrArg (ren (a ∘ b)) (ren_id t))

/-- Lifting commutes with any renaming moved under one binder. -/
theorem ren_lift (r : Nat → Nat) (t : T) : ren (up r) (liftT t) = liftT (ren r t) :=
  square t (up r) Nat.succ Nat.succ r (fun _ => rfl)

/-- Control: renaming is not the identity in general, so `ren_id` is not vacuous. -/
theorem ren_moves : ren Nat.succ (bound 0) ≠ bound 0 := by
  intro h
  cases h

end M2

#print axioms M2.ren_ext
#print axioms M2.ren_id
#print axioms M2.ren_comp
#print axioms M2.ren_lift
#print axioms M2.ren_moves
