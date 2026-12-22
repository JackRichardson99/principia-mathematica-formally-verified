import Research.M2.SectionB

/-
CL-035 · Printed binding conventions of the Introduction and ∗9, as checked
examples in M2.

* `separate_x`: in "(x).φx .⊃. ψx" the two x's have no connection. The first
  is bound and the second is a real (free) variable. Generalizing afterwards
  does not give the formal implication "(x):φx.⊃.ψx".
* `varies_every_occurrence`: turning a real variable into an apparent one
  (∗9·13) varies every occurrence of it.
* `selective_value`: ∗9·1 may take a value of a function that varies only one
  occurrence. The ∗9·2 prose takes "∼φy ∨ φy" as the value, at y, of "∼φx ∨ φy".
* `definiens_keeps_reals`: a definitional step keeps exactly the real
  variables of its definiendum ("when the definiens contains real variables,
  the definiendum must also contain them").
"(x).φx" and "(y).φy" need no example: bound variables carry no names here, and
the named layer's renaming is in `Binding.lean` and #119.

AI-drafted, pending review.
-/
namespace M2.SectionB.BindingExamples
open T F Q Scope921

/-- φ is name 1, ψ is name 2, the real variable x is name 0. -/
abbrev φb (i : Nat) : F := .atom (app (free 1) (bound i))
abbrev φx : F := .atom (app (free 1) (free 0))
abbrev ψx : F := .atom (app (free 2) (free 0))
abbrev ψb (i : Nat) : F := .atom (app (free 2) (bound i))

/-- "(x).φx .⊃. ψx": generalizing the later real x gives a formula that is not
    the formal implication (x):φx.⊃.ψx. -/
theorem separate_x :
    generalizeF 0 .ind (impliesF (every (φb 0)) ψx) =
        every (impliesF (every (φb 0)) (ψb 0)) ∧
      every (impliesF (every (φb 0)) (ψb 0)) ≠ every (impliesF (φb 0) (ψb 0)) :=
  ⟨rfl, fun h => by cases h⟩

/-- ∗9·13 varies every occurrence of the real variable. -/
theorem varies_every_occurrence :
    generalizeF 0 .ind (impliesF φx φx) = every (impliesF (φb 0) (φb 0)) := rfl

/-- ∗9·2, p. 138: "∼φy ∨ φy" is the value at y of "∼φx ∨ φy", where x is the
    argument. Only one occurrence varies. -/
theorem selective_value (y : Nat) :
    instantiateF (free y) (disj (.neg (.atom (app (free 1) (bound 0)))) (.atom (app (free 1) (free y)))) =
      disj (.neg (.atom (app (free 1) (free y)))) (.atom (app (free 1) (free y))) := rfl

/-- A definitional step keeps the real variables of the definiendum, both ways. -/
theorem definiens_keeps_reals {p r : F} (e : Expands p r) (y : Nat) :
    Occurs y r ↔ Occurs y p := expand_names e y

end M2.SectionB.BindingExamples

#print axioms M2.SectionB.BindingExamples.separate_x
#print axioms M2.SectionB.BindingExamples.varies_every_occurrence
#print axioms M2.SectionB.BindingExamples.selective_value
#print axioms M2.SectionB.BindingExamples.definiens_keeps_reals
