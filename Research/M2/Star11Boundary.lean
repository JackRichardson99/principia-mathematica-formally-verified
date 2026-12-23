import Research.M2.Star10Full

/-
CC-002 · Two individual quantifiers: the entries of ∗11 that decide whether
the ∗10 machinery is enough. Experimental, AI-drafted, pending review by Codex.

By ∗11·01 and ∗11·03 (Df) two variables are two nested individual quantifiers.
The printed ∗11·2 uses the primitive proposition ∗11·07 (interchange of "any x"
and "any y"). Here ∗11·2 is derived in `XTrace` without it: real variables are
names, and names have no order. So ∗11·07 needs no new rule in M2.
-/
namespace M2.SectionB.S11B
open T F Q Scope921 XScope GenX GenC GenP SupS G911X Obs S911 Star10 Quant S10
open M2.TwoBinder

variable {G : Ctx} {u : F} {z w : Nat}

/-- Interchange of the two bound variables. -/
def swapA : Action := ⟨free, fun | 0 => bound 1 | 1 => bound 0 | i+2 => bound (i+2)⟩
/-- φ(z, w): z for the outer variable, w for the inner one. -/
def pairA (z w : Nat) : Action := ⟨free, fun | 0 => free w | 1 => free z | i+2 => bound i⟩
abbrev at2 (z w : Nat) (u : F) : F := applyF (pairA z w) u
abbrev swap (u : F) : F := applyF swapA u
/-- φ(z, ŷ). -/
abbrev inner (z : Nat) (u : F) : F := applyF (under (openA (free z))) u

theorem at_inner (z w : Nat) (u : F) : at' w (inner z u) = at2 z w u :=
  comp_formula (c := pairA z w) ⟨fun _ => rfl, fun i => by
    match i with
    | 0 => rfl
    | 1 => rfl
    | _+2 => rfl⟩ u
theorem at2_swap (z w : Nat) (u : F) : at2 z w (swap u) = at2 w z u :=
  comp_formula (c := pairA w z) ⟨fun _ => rfl, fun i => by
    match i with
    | 0 => rfl
    | 1 => rfl
    | _+2 => rfl⟩ u

variable (sup : Supply G)
include sup

/-- ∗11·1: (x, y).φ(x, y) ⊃ φ(z, w), by ∗10·1 twice, as printed. -/
theorem pm111 (h : Fine G (every (every u))) (hz : G z = some .ind) (hw : G w = some .ind) :
    XTrace G (every (every u) ⇒ at2 z w u) := by
  have ⟨b, o⟩ := body_of h
  have h1 : Fine G (every (inner z u)) := b.at' hz
  have ⟨b1, o1⟩ := body_of h1
  have r := kitX.syl sup h h1 (b1.at' hw) (pm101 sup hz b o) (pm101 sup hw b1 o1)
  rwa [at_inner] at r

/-- One half of ∗11·2, without ∗11·07. -/
theorem pm112_half {v : F} (h : Fine G (every (every u))) (k : Fine G (every (every v)))
    (e : ∀ z w, at2 z w v = at2 w z u) : XTrace G (every (every u) ⇒ every (every v)) := by
  have ⟨_, o⟩ := body_of k
  refine allI kitX sup o fun z hz => ?_
  have ⟨_, o1⟩ := body_of (show Fine G (every (inner z v)) from (body_of k).1.at' hz)
  refine allI kitX sup o1 fun w hw => ?_
  rw [at_inner, e]
  exact pm111 sup h hw hz

/-- **∗11·2**: (x, y).φ(x, y) ≡ (y, x).φ(x, y). -/
theorem pm112 (h : Fine G (every (every u))) (k : Fine G (every (every (swap u)))) :
    XTrace G (every (every u) ⇔ every (every (swap u))) :=
  kitX.iff sup h k (pm112_half sup h k fun z w => at2_swap z w u)
    (pm112_half sup k h fun z w => (at2_swap w z u).symm)

/-- **∗11·26**: (∃x)(y).φ(x, y) ⊃ (y)(∃x).φ(x, y). The converse is refuted in
    `QuantReplace.quantifier_exchange_fails`. -/
theorem pm1126 (h : Fine G (ex (every u))) (k : Fine G (every (ex (swap u)))) :
    XTrace G (ex (every u) ⇒ every (ex (swap u))) := by
  have ⟨b, o⟩ := body_of h
  have ⟨_, ok⟩ := body_of k
  refine exElim kitX sup o fun z hz => ?_
  refine allI kitX sup ok fun w hw => ?_
  have h1 : Fine G (every (inner z u)) := b.at' hz
  have ⟨b1, o1⟩ := body_of h1
  have h2 : Fine G (ex (inner w (swap u))) := (body_of k).1.at' hw
  have ⟨b2, _⟩ := body_of h2
  have s : XTrace G (every (inner z u) ⇒ at2 z w u) := by
    have := pm101 sup hw b1 o1; rwa [at_inner] at this
  have t : XTrace G (at2 z w u ⇒ ex (inner w (swap u))) := by
    have := pm1024 sup hz b2
    rw [at_inner, at2_swap] at this; exact .base this
  exact kitX.syl sup h1 (by have := b1.at' hw; rwa [at_inner] at this) h2 s t

end M2.SectionB.S11B

#print axioms M2.SectionB.S11B.at_inner
#print axioms M2.SectionB.S11B.at2_swap
#print axioms M2.SectionB.S11B.pm111
#print axioms M2.SectionB.S11B.pm112_half
#print axioms M2.SectionB.S11B.pm112
#print axioms M2.SectionB.S11B.pm1126
