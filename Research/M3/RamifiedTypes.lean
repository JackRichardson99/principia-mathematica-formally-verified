import Research.M2.Binding
/-
CL-021 · Preliminary specification of ramified types, kept apart from M2.

This follows Church's modern reconstruction of the ramified hierarchy
(A. Church, "Comparison of Russell's resolution of the semantical antinomies
with that of Tarski", Journal of Symbolic Logic 41, 1976), not a transcription
of PM's ∗12 or Introduction ch. II. Names are ours. A ramified type is the
type of individuals or a predicate type with a list of argument types and a
level. The level must exceed the order of every argument (the vicious-circle
condition); a predicative type has level one more than its highest argument.

Nothing here is postulated. The axiom of reducibility concerns propositional
functions and their extensions, not types alone, so it is not stated here;
`erase_predicativize` records only its type-level shadow: forgetting levels
cannot tell a type from its predicative counterpart.
-/
namespace M3
open M2

mutual
inductive RTy where
  | ind
  | pred (args : Args) (level : Nat)
inductive Args where
  | nil
  | cons (t : RTy) (rest : Args)
end

def order : RTy → Nat
  | .ind => 0
  | .pred _ n => n

def maxOrder : Args → Nat
  | .nil => 0
  | .cons t r => max (order t) (maxOrder r)

mutual
/-- Well formed: every argument well formed and of lower order than the level. -/
def WF : RTy → Prop
  | .ind => True
  | .pred as n => WFA as ∧ maxOrder as < n
def WFA : Args → Prop
  | .nil => True
  | .cons t r => WF t ∧ WFA r
end

mutual
/-- Predicative: the level is exactly one more than the highest argument order. -/
def Predicative : RTy → Prop
  | .ind => True
  | .pred as n => PredicativeA as ∧ n = maxOrder as + 1
def PredicativeA : Args → Prop
  | .nil => True
  | .cons t r => Predicative t ∧ PredicativeA r
end

mutual
def predicativize : RTy → RTy
  | .ind => .ind
  | .pred as _ => .pred (predicativizeA as) (maxOrder (predicativizeA as) + 1)
def predicativizeA : Args → Args
  | .nil => .nil
  | .cons t r => .cons (predicativize t) (predicativizeA r)
end

mutual
/-- Forget levels: a predicate type becomes a curried function into `prop`. -/
def erase : RTy → Ty
  | .ind => .ind
  | .pred as _ => eraseA as
def eraseA : Args → Ty
  | .nil => .prop
  | .cons t r => .arr (erase t) (eraseA r)
end

mutual
theorem predicative_wf : (t : RTy) → Predicative t → WF t
  | .ind, _ => True.intro
  | .pred as _, h => ⟨predicativeA_wf as h.1, h.2 ▸ Nat.lt_succ_self _⟩
theorem predicativeA_wf : (as : Args) → PredicativeA as → WFA as
  | .nil, _ => True.intro
  | .cons t r, h => ⟨predicative_wf t h.1, predicativeA_wf r h.2⟩
end

mutual
theorem predicativize_predicative : (t : RTy) → Predicative (predicativize t)
  | .ind => True.intro
  | .pred as _ => ⟨predicativizeA_predicative as, rfl⟩
theorem predicativizeA_predicative : (as : Args) → PredicativeA (predicativizeA as)
  | .nil => True.intro
  | .cons t r => ⟨predicativize_predicative t, predicativizeA_predicative r⟩
end

mutual
theorem erase_predicativize : (t : RTy) → erase (predicativize t) = erase t
  | .ind => rfl
  | .pred as _ => eraseA_predicativize as
theorem eraseA_predicativize : (as : Args) → eraseA (predicativizeA as) = eraseA as
  | .nil => rfl
  | .cons t r => by
    show Ty.arr (erase (predicativize t)) (eraseA (predicativizeA r)) = Ty.arr (erase t) (eraseA r)
    rw [erase_predicativize t, eraseA_predicativize r]
end

theorem le_max_first (a b : Nat) : a ≤ max a b := by
  show a ≤ (if a ≤ b then b else a)
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; exact Nat.le_refl a

/-- Vicious-circle condition: no well-formed predicate type takes an argument
    of its own level or higher. -/
theorem argument_below (t : RTy) (r : Args) (n : Nat) (h : WF (.pred (.cons t r) n)) :
    order t < n :=
  Nat.lt_of_le_of_lt (le_max_first _ _) h.2

theorem no_self_level (t : RTy) (r : Args) (n : Nat) (ho : order t = n) :
    ¬ WF (.pred (.cons t r) n) := fun h =>
  Nat.lt_irrefl n (ho ▸ argument_below t r n h)

/-- Control: two well-formed types of different level erase to one simple
    type, so the simple types of M2 cannot record order. -/
theorem erase_forgets_order :
    WF (.pred .nil 1) ∧ WF (.pred .nil 2) ∧ RTy.pred .nil 1 ≠ RTy.pred .nil 2 ∧
      erase (.pred .nil 1) = erase (.pred .nil 2) :=
  ⟨⟨True.intro, Nat.zero_lt_one⟩, ⟨True.intro, Nat.zero_lt_two⟩,
    fun h => absurd (RTy.pred.inj h).2 (by decide), rfl⟩

/-- Control: a non-predicative well-formed type exists (a level-2 function
    of individuals), so `WF` is strictly wider than `Predicative`. -/
theorem impredicative_level :
    WF (.pred (.cons .ind .nil) 2) ∧ ¬ Predicative (.pred (.cons .ind .nil) 2) :=
  ⟨⟨⟨True.intro, True.intro⟩, Nat.zero_lt_two⟩,
    fun h => Nat.noConfusion (Nat.succ.inj h.2)⟩

/-- Erasure never yields an arrow into individuals: ramified predicates
    always end in `prop`. -/
theorem eraseA_ne_arr_ind (as : Args) (a : Ty) : eraseA as ≠ Ty.arr a .ind := by
  cases as with
  | nil => exact fun h => Ty.noConfusion h
  | cons t r =>
    intro h
    have e := (Ty.arr.inj h).2
    cases r with
    | nil => exact Ty.noConfusion e
    | cons _ _ => exact Ty.noConfusion e

end M3

#print axioms M3.predicative_wf
#print axioms M3.predicativize_predicative
#print axioms M3.erase_predicativize
#print axioms M3.le_max_first
#print axioms M3.argument_below
#print axioms M3.no_self_level
#print axioms M3.erase_forgets_order
#print axioms M3.impredicative_level
#print axioms M3.eraseA_ne_arr_ind
