import Research.M3.MedialModels
/-
CC-189 · Finitely many values: ∗1·2 passes through the quantifiers in the structures `PValues`.
Experimental, AI-drafted, pending review by Codex. No calculus is changed.

`contract_all` (CC-087) excluded the many-valued models of the scope laws whose quantifiers are defined for *every* function from
individuals to values. It left the models whose quantifiers are defined for some functions only. Here the quantifiers are defined for
the functions in a class `Fam`, of which only this is asked: with p it has ∼p and p ∨ r, for a fixed r.

`contract_ex`     : if ∗1·2 holds at every p(d), and p takes finitely many values, then ∗1·2 holds at (∃x).p(x).
`contract_finite` : so if there are finitely many truth values in all, and elementary ones obey ∗1·2, every value built from them by
                    the quantifiers does.

The proof. Let s be (∃x).p(x). From s ∨ ∼s, by the scope laws, "for some d, p(d) ∨ ∼s", and ∼s gives ∼p(t) for a t that may be chosen
after d. Do this once more than p has values: some value e comes twice. Take p(a) for t the first time and p(b) the second. That gives
p(a) ⊃ e and p(b) ⊃ e, and p(a) ∨ p(b) .⊃. e ∨ e, .⊃. e, .⊃. s.

The theorems are about the structures `PValues` and their values `Built` only. They bear on `XTrace` against `GTrace` as far as formulas can
be interpreted in such a structure so that the theorems of `XTrace` hold. That link is not formalized here. Other models with finitely many
values, where a law of `PValues` fails, are not covered. This does not show that `XTrace` = `GTrace`. The question stays open.
-/
namespace M3.InM2

/-- Truth values with quantifiers for the functions in `Fam`. The laws are those of `Values`, and ∗1·3. -/
structure PValues (D : Type) where
  A : Type
  or : A → A → A
  neg : A → A
  T : A → Prop
  ex : (D → A) → A
  Fam : (D → A) → Prop
  fam_neg : ∀ {p}, Fam p → Fam fun d => neg (p d)
  fam_or : ∀ {p} (r : A), Fam p → Fam fun d => or (p d) r
  comm : ∀ a b, or a b = or b a
  assoc : ∀ a b c, or a (or b c) = or (or a b) c
  neg_neg : ∀ a, neg (neg a) = a
  refl : ∀ a, T (or (neg a) a)
  add : ∀ a b, T (or (neg b) (or a b))
  mp : ∀ {a b}, T a → T (or (neg a) b) → T b
  sum : ∀ {a b} c, T (or (neg a) b) → T (or (neg (or c a)) (or c b))
  inst : ∀ (p : D → A) (d : D), Fam p → T (or (neg (p d)) (ex p))
  gen : ∀ (p : D → A), Fam p → (∀ d, T (p d)) → T (neg (ex fun d => neg (p d)))
  scope_ex : ∀ (p : D → A) (r : A), Fam p → or (ex p) r = ex fun d => or (p d) r
  scope_all : ∀ (p : D → A) (r : A), Fam p → or (neg (ex fun d => neg (p d))) r = neg (ex fun d => neg (or (p d) r))

namespace PValues
variable {D : Type} {V : PValues D} {a b c d h : V.A} {p : D → V.A}

def le (V : PValues D) (a b : V.A) : Prop := V.T (V.or (V.neg a) b)
def all (V : PValues D) (p : D → V.A) : V.A := V.neg (V.ex fun d => V.neg (p d))
/-- ∗1·2 at a. -/
def Contracts (V : PValues D) (a : V.A) : Prop := V.le (V.or a a) a

theorem le_trans (h : V.le a b) (k : V.le b c) : V.le a c := V.mp h (V.sum _ k)
theorem or_mono (h : V.le a b) (k : V.le c d) : V.le (V.or a c) (V.or b d) := by
  refine le_trans (V.sum a k) ?_
  rw [V.comm a d, V.comm b d]; exact V.sum d h
theorem neg_anti (h : V.le a b) : V.le (V.neg b) (V.neg a) := by
  show V.T (V.or (V.neg (V.neg b)) (V.neg a))
  rw [V.neg_neg, V.comm]; exact h
theorem ex_le (f : V.Fam p) (h : ∀ d, V.le (p d) c) : V.le (V.ex p) c := by
  have g := V.gen (fun d => V.or (V.neg (p d)) c) (V.fam_or c (V.fam_neg f)) h
  rw [← V.scope_all (fun d => V.neg (p d)) c (V.fam_neg f)] at g
  have e : (fun d => V.neg (V.neg (p d))) = p := funext fun d => V.neg_neg _
  rwa [e] at g
theorem all_le (f : V.Fam p) (d : D) : V.le (V.all p) (p d) := by
  have h := neg_anti (V.inst (fun d => V.neg (p d)) d (V.fam_neg f))
  rwa [V.neg_neg] at h
theorem le_all (f : V.Fam p) (h : ∀ d, V.le c (p d)) : V.le c (V.all p) := by
  have g := V.gen (fun d => V.or (p d) (V.neg c)) (V.fam_or _ f) fun d => by rw [V.comm]; exact h d
  rw [← V.scope_all p (V.neg c) f, V.comm] at g; exact g
/-- Syllogism inside: a ⊃ e .⊃: a ∨ b .⊃. e ∨ b. -/
theorem syl (a b e : V.A) : V.le (V.or e (V.neg a)) (V.or (V.neg (V.or a b)) (V.or e b)) := by
  have h : V.le a (V.or (V.neg (V.or e (V.neg a))) e) := by
    show V.T (V.or (V.neg a) (V.or (V.neg (V.or e (V.neg a))) e))
    have := V.refl (V.or e (V.neg a))
    rw [V.comm, ← V.assoc]; exact this
  have k : V.le (V.or b a) (V.or b (V.or (V.neg (V.or e (V.neg a))) e)) := V.sum b h
  unfold le at k ⊢
  rw [V.comm b a, V.comm b, ← V.assoc, V.assoc, V.comm (V.neg (V.or a b)), ← V.assoc] at k
  exact k

theorem swap (k : V.le a (V.or (V.neg b) c)) : V.le b (V.or (V.neg a) c) := by
  unfold le at k ⊢
  rw [V.assoc, V.comm (V.neg b), ← V.assoc]; exact k

/-- One round: to prove h it is enough to prove it from p(d) ∨ ∼s, for each d, where s is (∃x).p(x). -/
theorem round (f : V.Fam p) (k : ∀ d, V.le (V.or (p d) (V.neg (V.ex p))) h) : V.T h := by
  have r := V.refl (V.ex p)
  rw [V.comm, V.scope_ex p _ f] at r
  exact V.mp r (ex_le (V.fam_or _ f) k)

/-- The rounds together. `l` holds the values that have not come yet; for a value that has come, p(b) is enough. -/
theorem rounds (f : V.Fam p) (x y : D) : ∀ (n : Nat) (l : List V.A) (h : V.A), l.length ≤ n →
    (∀ d, V.le (V.or (p d) (V.neg (p x))) (V.or (V.neg (V.or (p d) (V.neg (p y)))) h)) →
    (∀ d, p d ∈ l ∨ V.le (V.or (p d) (V.neg (p y))) h) → V.T h := by
  classical
  have low : ∀ (d t : D), V.le (V.or (p d) (V.neg (V.ex p))) (V.or (p d) (V.neg (p t))) := fun d t => V.sum _ (neg_anti (V.inst p t f))
  intro n
  induction n with
  | zero =>
    intro l h hl _ s
    refine round f fun d => ?_
    rcases s d with m | m
    · rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)] at m; exact absurd m List.not_mem_nil
    · exact le_trans (low d y) m
  | succ n ih =>
    intro l h hl t s
    refine round f fun d => ?_
    rcases s d with m | m
    · refine le_trans (low d x) (ih (l.erase (p d)) (V.or (V.neg (V.or (p d) (V.neg (p x)))) h) ?_ (fun d' => ?_) fun d' => ?_)
      · rw [List.length_erase_of_mem m]; omega
      · refine le_trans (t d') ?_
        exact V.sum _ (V.add _ h)
      · by_cases e : p d' = p d
        · right
          have := t d
          unfold le at this ⊢
          rw [e, V.assoc, V.comm (V.neg (V.or (p d) (V.neg (p y)))), ← V.assoc]; exact this
        · rcases s d' with m' | m'
          · exact .inl ((List.mem_erase_of_ne e).mpr m')
          · exact .inr (le_trans m' (V.add _ h))
    · exact le_trans (low d y) m

/-- **∗1·2 passes to (∃x).p(x) if p takes finitely many values.** -/
theorem contract_ex (f : V.Fam p) (h : ∀ d, V.Contracts (p d)) (l : List V.A) (fin : ∀ d, p d ∈ l) : V.Contracts (V.ex p) := by
  show V.le (V.or (V.ex p) (V.ex p)) (V.ex p)
  rw [V.scope_ex p _ f]
  refine ex_le (V.fam_or _ f) fun y => ?_
  rw [V.comm, V.scope_ex p _ f]
  refine ex_le (V.fam_or _ f) fun x => ?_
  refine rounds f x y l.length l _ (Nat.le_refl _) (fun d => ?_) fun d => .inl (fin d)
  -- p(x) ⊃ e and p(y) ⊃ e give p(x) ∨ p(y) .⊃. e ∨ e
  have two : V.le (V.or (p d) (p y)) (V.or (V.neg (V.or (p d) (V.neg (p y)))) (V.ex p)) := by
    refine swap (le_trans (syl (p y) (p d) (p d)) ?_)
    rw [V.comm (p y)]
    exact V.sum _ (le_trans (h d) (V.inst p d f))
  refine le_trans (syl (p x) (p y) (p d)) (le_trans (V.sum _ two) ?_)
  rw [V.assoc, V.comm (V.neg (V.or (p x) (p y))), ← V.assoc, V.comm (p x)]
  exact V.refl _
theorem contract_all (f : V.Fam p) (h : ∀ d, V.Contracts (p d)) : V.Contracts (V.all p) :=
  le_all f fun d => le_trans (or_mono (all_le f d) (all_le f d)) (h d)

/-- What is built from values in P by the quantifiers, for functions in `Fam`. -/
inductive Built (V : PValues D) (P : V.A → Prop) : V.A → Prop
  | base {a : V.A} : P a → Built V P a
  | ex {p : D → V.A} : V.Fam p → (∀ d, Built V P (p d)) → Built V P (V.ex p)
  | all {p : D → V.A} : V.Fam p → (∀ d, Built V P (p d)) → Built V P (V.all p)
/-- **Finitely many values.** In a structure `PValues` whose values are finitely many, if ∗1·2 holds at the values in P, it holds at every value
    built from them by the quantifiers. -/
theorem contract_finite (l : List V.A) (fin : ∀ a, a ∈ l) {P : V.A → Prop} (h : ∀ a, P a → V.Contracts a) (b : Built V P a) : V.Contracts a := by
  induction b with
  | base k => exact h _ k
  | ex f _ ih => exact contract_ex f ih l fun _ => fin _
  | all f _ ih => exact contract_all f ih

/-- The hypotheses can be met: ordinary truth, over any domain with a member. -/
def classical (d₀ : D) : PValues D where
  A := Prop
  or := Or
  neg := Not
  T := id
  ex := fun p => ∃ d, p d
  Fam := fun _ => True
  fam_neg := fun _ => trivial
  fam_or := fun _ _ => trivial
  comm := fun _ _ => propext or_comm
  assoc := fun _ _ _ => propext or_assoc.symm
  neg_neg := fun _ => propext Classical.not_not
  refl := fun a => (Classical.em a).symm
  add := fun _ b => (Classical.em b).symm.imp id .inr
  mp := fun h k => k.elim (absurd h) id
  sum := fun {a b} c h => by
    show ¬(c ∨ a) ∨ (c ∨ b)
    by_cases k : c ∨ a
    · exact .inr (k.imp id fun k => h.elim (absurd k) id)
    · exact .inl k
  inst := fun p d _ => by
    by_cases k : p d
    · exact .inr ⟨d, k⟩
    · exact .inl k
  gen := fun _ _ h k => k.elim fun d k => k (h d)
  scope_ex := fun p r _ => propext ⟨fun h => h.elim (fun ⟨d, k⟩ => ⟨d, .inl k⟩) fun k => ⟨d₀, .inr k⟩, fun ⟨d, h⟩ => h.imp (fun k => ⟨d, k⟩) id⟩
  scope_all := fun p r _ => propext ⟨fun h k => k.elim fun d k => h.elim (fun h => h ⟨d, fun e => k (.inl e)⟩) fun e => k (.inr e), fun h => by
    by_cases k : r
    · exact .inr k
    · exact .inl fun ⟨d, e⟩ => h ⟨d, fun o => o.elim e k⟩⟩

end PValues
end M3.InM2

#print axioms M3.InM2.PValues.le_trans
#print axioms M3.InM2.PValues.or_mono
#print axioms M3.InM2.PValues.neg_anti
#print axioms M3.InM2.PValues.ex_le
#print axioms M3.InM2.PValues.all_le
#print axioms M3.InM2.PValues.le_all
#print axioms M3.InM2.PValues.syl
#print axioms M3.InM2.PValues.swap
#print axioms M3.InM2.PValues.round
#print axioms M3.InM2.PValues.rounds
#print axioms M3.InM2.PValues.contract_ex
#print axioms M3.InM2.PValues.contract_all
#print axioms M3.InM2.PValues.contract_finite
