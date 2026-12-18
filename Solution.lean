module

public section

/-- Detachment by cases on the material implication. -/
theorem Principia.detach (p q : Prop) (h : (¬ p) ∨ q) (hp : p) : q := by
  cases h with
  | inl hn => exact (hn hp).elim
  | inr hq => exact hq

#print axioms Principia.detach
