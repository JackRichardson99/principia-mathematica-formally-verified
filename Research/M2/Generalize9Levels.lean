import Research.M2.Generalize9

/-
CL-133 · How general the ∗9 entries of #162 are, level by level.
Experimental, AI-drafted, pending review by Codex.

Four levels of generality are kept apart (see STAR-9-GENERALITY-LEVELS.md):

1. fixed names: the entry is proved for the names 0, 1, 2, 3;
2. injective, type-preserving renaming: for any pairwise distinct names of the
   right types (#162, `Trace.rename`);
3. arbitrary admissible name substitution: for any names of the right types,
   distinct or not (a type-preserving map of names, possibly identifying two
   names of the same type);
4. full schema generality: any elementary proposition for a proposition name
   and any elementary function for a predicate name.

Level 3 adds nothing for an entry whose names all have different types, since
two names with different declared types are never equal. For those 11 entries
the corollaries below drop every distinctness hypothesis. For the 14 entries
with two names of the same type, level 3 needs a substitution that may identify
them, and `abstract_identification_differs` shows why `Trace.rename` cannot
supply it: abstraction does not commute with a renaming that identifies two
names. Level 4 is not reached by any entry.
-/
namespace M2.SectionB.Generalize9Levels
open T F Q Rename9 Scope921 Generalize9

/-- Names with different declared types are different names. -/
theorem ne_of_ty {G : Ctx} {a b : Nat} {k k' : Ty} (ha : G a = some k) (hb : G b = some k')
    (hk : k ≠ k') : a ≠ b := by
  intro h; subst h; rw [ha] at hb; exact hk (Option.some.inj hb)

variable {G : Ctx} {x p f : Nat}
open Scope932 Scope934 Scope936

/-! ## Level 3 for the 11 entries whose names have pairwise different types -/

/-- ∗9·23 for any individual name x and predicate name f, distinct or not as given by their types. -/
theorem pm923_typed (hx : G x = some .ind) (hf : G f = some (.arr .ind .prop)) :
    Trace G .original (applyF (rn (pick4 x f (fresh3 x f f + 1) (fresh3 x f f) (M4 x f (fresh3 x f f + 1) (fresh3 x f f))))
      (impliesF (every (phi 0 0)) (every (phi 0 0)))) :=
  pm923_general (ne_of_ty hx hf (by nofun)) hx hf

/-- ∗9·24 for any individual name x and predicate name f, distinct or not as given by their types. -/
theorem pm924_typed (hx : G x = some .ind) (hf : G f = some (.arr .ind .prop)) :
    Trace G .original (applyF (rn (pick4 x f (fresh3 x f f + 1) (fresh3 x f f) (M4 x f (fresh3 x f f + 1) (fresh3 x f f))))
      (impliesF (ex (phi 0 0)) (ex (phi 0 0)))) :=
  pm924_general (ne_of_ty hx hf (by nofun)) hx hf

/-- ∗9·25 for any individual x, proposition p and predicate f. -/
theorem pm925_typed (hx : G x = some .ind) (hp : G p = some .prop) (hf : G f = some (.arr .ind .prop)) :
    Trace G .original (applyF (rn (pick4 x p f (fresh3 x p f) (M4 x p f (fresh3 x p f))))
      (impliesF (every (Scope925.c 0)) (disj Scope925.fixedP (every (phi 1 0))))) :=
  pm925_general (ne_of_ty hx hp (by nofun)) (ne_of_ty hx hf (by nofun)) (ne_of_ty hp hf (by nofun)) hx hp hf

/-- ∗9·32 for any individual x, proposition p and predicate f. -/
theorem pm932_typed (hx : G x = some .ind) (hp : G p = some .prop) (hf : G f = some (.arr .ind .prop)) :
    Trace G .original (applyF (ρ3 x p f) Scope932.goal32) :=
  pm932_general (ne_of_ty hx hp (by nofun)) (ne_of_ty hx hf (by nofun)) (ne_of_ty hp hf (by nofun)) hx hp hf

/-- ∗9·33 for any individual x, proposition p and predicate f. -/
theorem pm933_typed (hx : G x = some .ind) (hp : G p = some .prop) (hf : G f = some (.arr .ind .prop)) :
    Trace G .original (applyF (ρ3 x p f) Scope932.goal33) :=
  pm933_general (ne_of_ty hx hp (by nofun)) (ne_of_ty hx hf (by nofun)) (ne_of_ty hp hf (by nofun)) hx hp hf

/-- ∗9·34 for any individual x, proposition p and predicate f. -/
theorem pm934_typed (hx : G x = some .ind) (hp : G p = some .prop) (hf : G f = some (.arr .ind .prop)) :
    Trace G .original (applyF (ρ3 x p f) (Scope934.goal univ)) :=
  pm934_general (ne_of_ty hx hp (by nofun)) (ne_of_ty hx hf (by nofun)) (ne_of_ty hp hf (by nofun)) hx hp hf

/-- ∗9·35 for any individual x, proposition p and predicate f. -/
theorem pm935_typed (hx : G x = some .ind) (hp : G p = some .prop) (hf : G f = some (.arr .ind .prop)) :
    Trace G .original (applyF (ρ3 x p f) (Scope934.goal exist)) :=
  pm935_general (ne_of_ty hx hp (by nofun)) (ne_of_ty hx hf (by nofun)) (ne_of_ty hp hf (by nofun)) hx hp hf

/-- ∗9·36 for any individual x, proposition p and predicate f. -/
theorem pm936_typed (hx : G x = some .ind) (hp : G p = some .prop) (hf : G f = some (.arr .ind .prop)) :
    Trace G .original (applyF (ρ3 x p f) (Scope936.forward univ)) :=
  pm936_general (ne_of_ty hx hp (by nofun)) (ne_of_ty hx hf (by nofun)) (ne_of_ty hp hf (by nofun)) hx hp hf

/-- ∗9·361 for any individual x, proposition p and predicate f. -/
theorem pm9361_typed (hx : G x = some .ind) (hp : G p = some .prop) (hf : G f = some (.arr .ind .prop)) :
    Trace G .original (applyF (ρ3 x p f) (Scope936.reverseF univ)) :=
  pm9361_general (ne_of_ty hx hp (by nofun)) (ne_of_ty hx hf (by nofun)) (ne_of_ty hp hf (by nofun)) hx hp hf

/-- ∗9·37 for any individual x, proposition p and predicate f. -/
theorem pm937_typed (hx : G x = some .ind) (hp : G p = some .prop) (hf : G f = some (.arr .ind .prop)) :
    Trace G .original (applyF (ρ3 x p f) (Scope936.forward exist)) :=
  pm937_general (ne_of_ty hx hp (by nofun)) (ne_of_ty hx hf (by nofun)) (ne_of_ty hp hf (by nofun)) hx hp hf

/-- ∗9·371 for any individual x, proposition p and predicate f. -/
theorem pm9371_typed (hx : G x = some .ind) (hp : G p = some .prop) (hf : G f = some (.arr .ind .prop)) :
    Trace G .original (applyF (ρ3 x p f) (Scope936.reverseF exist)) :=
  pm9371_general (ne_of_ty hx hp (by nofun)) (ne_of_ty hx hf (by nofun)) (ne_of_ty hp hf (by nofun)) hx hp hf

/-! ## Why level 3 is not free for the other 14 -/

/-- The map that identifies the names 1 and 3 and fixes every other name. -/
def ident13 : Nat → Nat
  | 3 => 1
  | n => n

/-- `p ∨ r` with p the name 1 and r the name 3. -/
abbrev pr13 : F := disj (.atom (free 1)) (.atom (free 3))

theorem abstract_then_identify :
    applyF (rn ident13) (abstractF 3 pr13) = disj (.atom (free 1)) (.atom (bound 0)) := rfl

theorem identify_then_abstract :
    abstractF (ident13 3) (applyF (rn ident13) pr13) = disj (.atom (bound 0)) (.atom (bound 0)) := rfl

/-- Abstracting 3 and then identifying 1 with 3 differs from identifying first
    and then abstracting: the first abstracts only r, the second both. A
    generalization step over a name that the substitution identifies with
    another would therefore not survive `rn ident13` unchanged. This is the
    one place where `Trace.rename` uses injectivity (`rn_abstract`). -/
theorem abstract_identification_differs :
    applyF (rn ident13) (abstractF 3 pr13) ≠ abstractF (ident13 3) (applyF (rn ident13) pr13) := by
  rw [abstract_then_identify, identify_then_abstract]
  intro h
  injection h with h1 _
  injection h1 with h2
  cases h2

end M2.SectionB.Generalize9Levels

#print axioms M2.SectionB.Generalize9Levels.ne_of_ty
#print axioms M2.SectionB.Generalize9Levels.pm923_typed
#print axioms M2.SectionB.Generalize9Levels.pm924_typed
#print axioms M2.SectionB.Generalize9Levels.pm925_typed
#print axioms M2.SectionB.Generalize9Levels.pm932_typed
#print axioms M2.SectionB.Generalize9Levels.pm933_typed
#print axioms M2.SectionB.Generalize9Levels.pm934_typed
#print axioms M2.SectionB.Generalize9Levels.pm935_typed
#print axioms M2.SectionB.Generalize9Levels.pm936_typed
#print axioms M2.SectionB.Generalize9Levels.pm9361_typed
#print axioms M2.SectionB.Generalize9Levels.pm937_typed
#print axioms M2.SectionB.Generalize9Levels.pm9371_typed
#print axioms M2.SectionB.Generalize9Levels.abstract_then_identify
#print axioms M2.SectionB.Generalize9Levels.identify_then_abstract
#print axioms M2.SectionB.Generalize9Levels.abstract_identification_differs
