import Research.M2.Star11Full
import Research.M2.QuantReplace

/-
CC-018 · Controls for several quantifiers. Experimental, AI-drafted, pending
review by Codex.

1. Mixed quantifiers: ∗11·26 holds always; the converse holds when the matrix
   is φx ∨ ψy (`mixed_or`), and fails in general.
2. Each unrestricted interchange or identification below is refuted by a model
   with two individuals. The model satisfies the soundness theorem's hypothesis
   (`σB_models`), and the hypothesis of each refuted implication is true in it.
-/
namespace M2.SectionB.MControls
open T F Q Scope921 XScope GenX GenC GenP SupS G911X RouteA Obs S911 Star10 Quant S10 S10E Multi S11 Typed
open M2.TwoBinder
open M2.SectionB.S11B (inner at2 swap swapA)

variable {G : Ctx} {a b : F}

/-- **A sufficient condition for exchanging (y)(∃x)**: the matrix is φx ∨ ψy.
    Here y is the outer variable of the hypothesis, so φx is `ins a`. -/
theorem mixed_or (sup : Supply G) (ha : Body G a) (hb : Body G b) (oa : GenX.Uses 0 a) (ob : GenX.Uses 0 b) :
    XTrace G (every (ex (ins a ∨' shift b)) ⇒ ex (every (shift a ∨' ins b))) := by
  have fA : Fine G (ex a) := by fine2
  have fB : Fine G (every b) := by fine2
  have h1 : XTrace G (every (ex (ins a ∨' shift b)) ⇒ every (shift (ex a) ∨' b)) :=
    monoAll kitX sup (by fine2) (by fine2) (by uses2) (by uses2) fun z hz => by
      inst2
      exact kitX.fwd sup (by fine2) (by fine2) (pm1036 sup (hb.at' hz) ha oa)
  have h2 : XTrace G (every (shift (ex a) ∨' b) ⇒ ex a ∨' every b) := pm1012 sup fA hb ob
  have h3 : XTrace G (ex a ∨' every b ⇒ ex (a ∨' shift (every b))) :=
    kitX.bwd sup (by fine2) (by fine2) (pm1036 sup fB ha oa)
  have h4 : XTrace G (ex (a ∨' shift (every b)) ⇒ ex (every (shift a ∨' ins b))) :=
    monoEx kitX sup (by fine2) (by fine2) (by uses2) (by uses2) fun z hz => by
      inst2
      exact kitX.bwd sup (by fine2) (by fine2) (pm102 sup (ha.at' hz) hb ob)
  exact kitX.syl sup (by fine2) (by fine2) (by fine2) h1
    (kitX.syl sup (by fine2) (by fine2) (by fine2) h2 (kitX.syl sup (by fine2) (by fine2) (by fine2) h3 h4))

/-! ## Refuted schemes. φ is A, name 1; ψ is B, name 2. -/

abbrev Axy : F := .atom (app (app (free 1) (bound 1)) (bound 0))
abbrev Bxy : F := .atom (app (app (free 2) (bound 1)) (bound 0))
abbrev Ayx : F := .atom (app (app (free 1) (bound 0)) (bound 1))
abbrev eqB (a b : Bool) : Prop := a = b

/-- Independent witnesses do not merge: the converse of ∗11·42. -/
theorem pm1142_converse_fails : ¬ GTrace ctxO (E2 Axy & E2 Bxy ⇒ E2 (Axy & Bxy)) :=
  refute (fun a b => a = b) (fun a b => a ≠ b) (fun _ => true)
    (fun h => absurd (show cI (cA (∃ x y : Bool, x = y) (∃ x y : Bool, x ≠ y)) (∃ x y : Bool, cA (x = y) (x ≠ y)) from h) (by decide))

/-- (x, y) does not distribute over ∨: the converse of ∗11·421. -/
theorem pm11421_converse_fails : ¬ GTrace ctxO (A2 (Axy ∨' Bxy) ⇒ A2 Axy ∨' A2 Bxy) :=
  refute (fun a b => a = b) (fun a b => a ≠ b) (fun _ => true)
    (fun h => absurd (show cI (∀ x y : Bool, x = y ∨ x ≠ y) ((∀ x y : Bool, x = y) ∨ (∀ x y : Bool, x ≠ y)) from h) (by decide))

/-- **Distinct variables may not be identified under ∃**: (∃x, y).φ(x, y) does
    not give (∃x).φ(x, x). `S11.exsRen` proves the converse. -/
theorem identify_witnesses_fails : ¬ GTrace ctxO (E2 Axy ⇒ ex phiA) :=
  refute (fun a b => a ≠ b) (fun _ _ => False) (fun _ => true)
    (fun h => absurd (show cI (∃ x y : Bool, x ≠ y) (∃ x : Bool, x ≠ x) from h) (by decide))

/-- **The diagonal does not give both variables**: (x).φ(x, x) does not give
    (x, y).φ(x, y). `S11.allsRen` proves the converse. -/
theorem diagonal_fails : ¬ GTrace ctxO (every phiA ⇒ A2 Axy) :=
  refute (fun a b => a = b) (fun _ _ => False) (fun _ => true)
    (fun h => absurd (show cI (∀ x : Bool, x = x) (∀ x y : Bool, x = y) from h) (by decide))

/-- The converse of ∗11·61: a witness that may depend on x is not uniform. -/
theorem pm1161_converse_fails :
    ¬ GTrace ctxO (every (psiB ⇒ ex Axy) ⇒ ex (every (psiB ⇒ Ayx))) :=
  refute (fun a b => a = b) (fun _ _ => True) (fun _ => true)
    (fun h => absurd (show cI (∀ x : Bool, cI True (∃ y : Bool, x = y)) (∃ y : Bool, ∀ x : Bool, cI True (x = y)) from h) (by decide))

/-- ∗11·71 needs its hypothesis (∃z).φz : (∃w).χw. Here φ is false
    everywhere, so the right side is vacuous, while χ is true and θ false. -/
theorem pm1171_needs_existence :
    ¬ GTrace ctxO (A2 (shift phiA & ins psiB ⇒ shift phiA & ins phiA) ⇒
      every (phiA ⇒ phiA) & every (psiB ⇒ phiA)) :=
  refute (fun _ _ => False) (fun _ _ => True) (fun _ => true)
    (fun h => absurd (show cI (∀ _ _ : Bool, cI (cA False True) (cA False False))
      (cA (∀ _ : Bool, cI False False) (∀ _ : Bool, cI True False)) from h) (by decide))

/-- The order of mixed quantifiers fails in both conjunctive and implicative
    matrices that relate x and y; this is `QuantReplace.quantifier_exchange_fails`
    restated for ∗11·26, whose converse PM calls false (p. 161). -/
theorem pm1126_converse_fails : ¬ GTrace ctxO (every (ex Ayx) ⇒ ex (every Axy)) :=
  refute (fun a b => a = b) (fun _ _ => False) (fun _ => true)
    (fun h => absurd (show cI (∀ y : Bool, ∃ x : Bool, x = y) (∃ x : Bool, ∀ y : Bool, x = y) from h) (by decide))

/-! ## Certificates: the general theorems at a concrete matrix -/

theorem Axy_ok : B2 ctxO Axy := by
  have h : Fine ctxO (A2 Axy) := ⟨by rd, goodB_ok rfl⟩
  exact ⟨⟨by have := h.ready.1; rw [← Bn_zero] at this
             exact (push_Bn 1) ▸ (push_Bn 0) ▸ this, h.ready.2, ⟨trivial_adm, trivial, trivial⟩⟩, .inr rfl, .inl (.inr rfl)⟩
where trivial_adm : Adm Axy := ⟨⟨trivial, trivial⟩, trivial⟩

/-- ∗1·2 at (x)(∃y).A(x, y) in `XTrace`. -/
theorem con_pi2_example : Con ctxO (every (ex Axy)) :=
  con_pi2 supplyO 1 1 Axy_ok.bn ⟨⟨trivial, trivial⟩, trivial⟩
/-- ∗1·2 at (∃x, y).A(x, y) in `XTrace`. -/
theorem con_exs_example : Con ctxO (E2 Axy) := con_ee supplyO Axy_ok.bn ⟨⟨trivial, trivial⟩, trivial⟩
/-- The two-variable replacement at a concrete matrix. -/
theorem cong2_example : XTrace ctxO (every (ex (.neg (.neg Axy))) ⇔ every (ex Axy)) :=
  cong2 kitX supplyO univ exist ⟨Axy_ok.p.neg.neg, Axy_ok.i, Axy_ok.o⟩ Axy_ok fun z y hz hy => by
    have f := Axy_ok.p.at hz hy
    exact kitX.iff_symm supplyO f (by fine) (kitX.pc supplyO f f f f (Principia.NoTaut.Package.free_4_13 v0))

end M2.SectionB.MControls

#print axioms M2.SectionB.MControls.mixed_or
#print axioms M2.SectionB.MControls.pm1142_converse_fails
#print axioms M2.SectionB.MControls.pm11421_converse_fails
#print axioms M2.SectionB.MControls.identify_witnesses_fails
#print axioms M2.SectionB.MControls.diagonal_fails
#print axioms M2.SectionB.MControls.pm1161_converse_fails
#print axioms M2.SectionB.MControls.pm1171_needs_existence
#print axioms M2.SectionB.MControls.pm1126_converse_fails
#print axioms M2.SectionB.MControls.Axy_ok
#print axioms M2.SectionB.MControls.con_pi2_example
#print axioms M2.SectionB.MControls.con_exs_example
#print axioms M2.SectionB.MControls.cong2_example
