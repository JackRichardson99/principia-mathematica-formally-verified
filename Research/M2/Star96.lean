import Research.M2.SectionB

/-
CL-169 · ∗9·6, ∗9·61, ∗9·62 and ∗9·63 (1910 p. 144) as typing statements in the
simple-type reconstruction. Experimental, AI-drafted, pending review by Codex.

These four entries are about which expressions are functions and propositions
of a type, not about what is asserted. PM states them for its orders. This
reconstruction has simple types and no orders, so only the simple-type content
can be stated: each named form is well formed (`Ready`, a proposition) or a
body of the stated type (`BodyAt`). That is weaker than PM, which says the
forms are of the same order; that part is not represented. Readings are the
standard ones and the page image was not re-read in this session.

* ∗9·6: (x).φx, ∼(x).φx, (∃x).φx and ∼(∃x).φx are all propositions.
* ∗9·61: φx̂ ∨ ψx̂ is a function when φx̂ and ψx̂ are, of the same type.
* ∗9·62: (y).φ(x̂, y) ∨ ψx̂ is a function of x̂ (either quantifier).
* ∗9·63: (y).φ(x̂, y) ∨ (z).ψ(x̂, z) is a function of x̂ (either quantifiers).
-/
namespace M2.SectionB.Star96
open T F Q

variable {G : Ctx}

theorem pm96 {a : Ty} {u : F} (h : BodyAt G a u) :
    Ready G (.bind univ a u) ∧ Ready G (.neg (.bind univ a u)) ∧
    Ready G (.bind exist a u) ∧ Ready G (.neg (.bind exist a u)) :=
  ⟨⟨h.1, h.2⟩, ⟨h.1, h.2⟩, ⟨h.1, h.2⟩, ⟨h.1, h.2⟩⟩

theorem pm961 {a : Ty} {u w : F} (hu : BodyAt G a u) (hw : BodyAt G a w) :
    BodyAt G a (disj u w) :=
  ⟨⟨hu.1, hw.1⟩, ⟨hu.2, hw.2⟩⟩

/-- φ(x̂, ŷ) has y at index 0 and x at index 1. -/
theorem pm962 (q : Q) {a b : Ty} {u w : F}
    (hu : Typed G (push b (push a emptyB)) u ∧ Scope 2 u) (hw : BodyAt G a w) :
    BodyAt G a (disj (.bind q b u) w) :=
  ⟨⟨hu.1, hw.1⟩, ⟨hu.2, hw.2⟩⟩

theorem pm963 (q r : Q) {a b c : Ty} {u w : F}
    (hu : Typed G (push b (push a emptyB)) u ∧ Scope 2 u)
    (hw : Typed G (push c (push a emptyB)) w ∧ Scope 2 w) :
    BodyAt G a (disj (.bind q b u) (.bind r c w)) :=
  ⟨⟨hu.1, hw.1⟩, ⟨hu.2, hw.2⟩⟩

/-- Every proposition (`Ready`) generalizes to a proposition: the forms of
    ∗9·6 stay within one type, `prop`, whatever the body. Orders are not
    represented, so this is the whole of what simple typing says. -/
theorem pm96_closed {a : Ty} {u : F} (h : BodyAt G a u) :
    Ready G (disj (.bind univ a u) (.neg (.bind exist a u))) :=
  ⟨⟨h.1, h.1⟩, ⟨h.2, h.2⟩⟩

end M2.SectionB.Star96

#print axioms M2.SectionB.Star96.pm96
#print axioms M2.SectionB.Star96.pm961
#print axioms M2.SectionB.Star96.pm962
#print axioms M2.SectionB.Star96.pm963
#print axioms M2.SectionB.Star96.pm96_closed
