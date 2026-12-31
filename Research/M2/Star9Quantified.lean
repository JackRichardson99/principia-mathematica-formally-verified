import Research.M2.Star10Elementary

/-
CC-009 · The propositions of ∗9 at arbitrary matrices: compound *and
quantified*. Experimental, AI-drafted, pending review by Codex.

In `Trace` the propositional primitives hold of quantifier-free formulas only,
so they do not apply directly to a matrix that itself contains quantifiers
(`plain_obstruction`). That does not make the propositions underivable there.
(Corrected 30 December 2026: this used to say "out of reach". `TraceQuantified.lean` proves
∗9·2 to ∗9·25 and ∗9·32 to ∗9·521 in `Trace` at quantified matrices, the letters p, q, r
of ∗9·25 and ∗9·32 on being elementary.) In `XTrace` the lifted Section A and the derived
quantifier rules of `QuantKit` give every proposition of ∗9 at every admissible
matrix, except contraction: ∗9·3 and ∗9·31 use ∗1·2 at the quantified formula.
These two are proved in `XTrace` when the matrix is quantifier-free, and in
`GTrace` for every matrix. No new rule is used.

The fixed propositions P and R may be quantified as well.
-/
namespace M2.SectionB.S9Q
open T F Q Scope921 XScope GenX GenC GenP SupS G911X Obs S911 Star10 Quant S10
open M2.TwoBinder
open Principia (imp)
open Principia.Formula
open Principia.NoTaut (DerivesC)
open Principia.NoTaut.Package

variable {G : Ctx} {P R u v : F} {y : Nat}

/-- (p ⊃ q) ⊃ (p ∨ r ⊃ q ∨ r), without ∗1·2. -/
theorem free_1_6r (p q r : Principia.Formula) :
    DerivesC (imp (imp p q) (imp (disj p r) (disj q r))) := free_2_38 r p q

/-- **∗9·1** holds of every matrix in the original calculus. -/
theorem pm91 (hy : G y = some .ind) (hu : Body G u) : Trace G .original (at' y u ⇒ ex u) :=
  .pm91 hy hu.body

variable (sup : Supply G)
include sup

/-- ∗9·2. -/
theorem pm92 (hy : G y = some .ind) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (every u ⇒ at' y u) := kitX.spec sup hy hu ou
/-- ∗9·21. -/
theorem pm921 (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) :
    XTrace G (every (u ⇒ v) ⇒ every u ⇒ every v) := pm1027 sup hu hv ou ov
/-- ∗9·22. -/
theorem pm922 (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) :
    XTrace G (every (u ⇒ v) ⇒ ex u ⇒ ex v) := pm1028 sup hu hv ou ov
/-- ∗9·23. -/
theorem pm923 (hu : Body G u) (ou : GenX.Uses 0 u) : XTrace G (every u ⇒ every u) :=
  kitX.id' sup (Fine.bind univ hu ou)
/-- ∗9·24. -/
theorem pm924 (hu : Body G u) (ou : GenX.Uses 0 u) : XTrace G (ex u ⇒ ex u) :=
  kitX.id' sup (Fine.bind exist hu ou)
/-- ∗9·25. -/
theorem pm925 (hP : Fine G P) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (every (shift P ∨' u) ⇒ P ∨' every u) := pm1012 sup hP hu ou
/-- ∗9·3, at a quantifier-free matrix in `XTrace`. -/
theorem pm93_plain (hu : Body G u) (ou : GenX.Uses 0 u) (l : Plain u) :
    XTrace G (every u ∨' every u ⇒ every u) := S10E.con_one sup (S10E.qb l) (Fine.bind univ hu ou)
/-- ∗9·31, at a quantifier-free matrix in `XTrace`. -/
theorem pm931_plain (hu : Body G u) (ou : GenX.Uses 0 u) (l : Plain u) :
    XTrace G (ex u ∨' ex u ⇒ ex u) := S10E.con_one sup (S10E.qb l) (Fine.bind exist hu ou)
/-- ∗9·3, at every admissible matrix. -/
theorem pm93 (hu : Body G u) (ou : GenX.Uses 0 u) : GTrace G (every u ∨' every u ⇒ every u) :=
  have h := Fine.bind univ hu ou
  con_allG sup h.ready h.good
/-- ∗9·31, at every admissible matrix. -/
theorem pm931 (hu : Body G u) (ou : GenX.Uses 0 u) : GTrace G (ex u ∨' ex u ⇒ ex u) :=
  have h := Fine.bind exist hu ou
  con_allG sup h.ready h.good
/-- ∗9·32. -/
theorem pm932 (hP : Fine G P) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (P ⇒ every u ∨' P) :=
  have hB : Fine G (every u) := Fine.bind univ hu ou
  kitX.pc sup hB hP hP hP (.add v0 v1)
/-- ∗9·33. -/
theorem pm933 (hP : Fine G P) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (P ⇒ ex u ∨' P) :=
  have hB : Fine G (ex u) := Fine.bind exist hu ou
  kitX.pc sup hB hP hP hP (.add v0 v1)
/-- ∗9·34. -/
theorem pm934 (hP : Fine G P) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (every u ⇒ P ∨' every u) :=
  have hB : Fine G (every u) := Fine.bind univ hu ou
  kitX.pc sup hP hB hB hB (.add v0 v1)
/-- ∗9·35. -/
theorem pm935 (hP : Fine G P) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (ex u ⇒ P ∨' ex u) :=
  have hB : Fine G (ex u) := Fine.bind exist hu ou
  kitX.pc sup hP hB hB hB (.add v0 v1)
/-- ∗9·36. -/
theorem pm936 (hP : Fine G P) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (P ∨' every u ⇒ every u ∨' P) :=
  have hB : Fine G (every u) := Fine.bind univ hu ou
  kitX.pc sup hP hB hB hB (.perm v0 v1)
/-- ∗9·37. -/
theorem pm937 (hP : Fine G P) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (P ∨' ex u ⇒ ex u ∨' P) :=
  have hB : Fine G (ex u) := Fine.bind exist hu ou
  kitX.pc sup hP hB hB hB (.perm v0 v1)
/-- ∗9·361. -/
theorem pm9361 (hP : Fine G P) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (every u ∨' P ⇒ P ∨' every u) :=
  have hB : Fine G (every u) := Fine.bind univ hu ou
  kitX.pc sup hB hP hP hP (.perm v0 v1)
/-- ∗9·371. -/
theorem pm9371 (hP : Fine G P) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (ex u ∨' P ⇒ P ∨' ex u) :=
  have hB : Fine G (ex u) := Fine.bind exist hu ou
  kitX.pc sup hB hP hP hP (.perm v0 v1)
/-- ∗9·4. -/
theorem pm94 (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (P ∨' (R ∨' every u) ⇒ R ∨' (P ∨' every u)) :=
  have hB : Fine G (every u) := Fine.bind univ hu ou
  kitX.pc sup hP hR hB hB (.assoc v0 v1 v2)
/-- ∗9·401. -/
theorem pm9401 (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (P ∨' (R ∨' ex u) ⇒ R ∨' (P ∨' ex u)) :=
  have hB : Fine G (ex u) := Fine.bind exist hu ou
  kitX.pc sup hP hR hB hB (.assoc v0 v1 v2)
/-- ∗9·41. -/
theorem pm941 (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (P ∨' (every u ∨' R) ⇒ every u ∨' (P ∨' R)) :=
  have hB : Fine G (every u) := Fine.bind univ hu ou
  kitX.pc sup hP hB hR hR (.assoc v0 v1 v2)
/-- ∗9·411. -/
theorem pm9411 (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (P ∨' (ex u ∨' R) ⇒ ex u ∨' (P ∨' R)) :=
  have hB : Fine G (ex u) := Fine.bind exist hu ou
  kitX.pc sup hP hB hR hR (.assoc v0 v1 v2)
/-- ∗9·42. -/
theorem pm942 (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (every u ∨' (P ∨' R) ⇒ P ∨' (every u ∨' R)) :=
  have hB : Fine G (every u) := Fine.bind univ hu ou
  kitX.pc sup hB hP hR hR (.assoc v0 v1 v2)
/-- ∗9·421. -/
theorem pm9421 (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (ex u ∨' (P ∨' R) ⇒ P ∨' (ex u ∨' R)) :=
  have hB : Fine G (ex u) := Fine.bind exist hu ou
  kitX.pc sup hB hP hR hR (.assoc v0 v1 v2)
/-- ∗9·5. -/
theorem pm95 (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G ((P ⇒ R) ⇒ P ∨' every u ⇒ R ∨' every u) :=
  have hB : Fine G (every u) := Fine.bind univ hu ou
  kitX.pc sup hP hR hB hB (free_1_6r v0 v1 v2)
/-- ∗9·501. -/
theorem pm9501 (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G ((P ⇒ R) ⇒ P ∨' ex u ⇒ R ∨' ex u) :=
  have hB : Fine G (ex u) := Fine.bind exist hu ou
  kitX.pc sup hP hR hB hB (free_1_6r v0 v1 v2)
/-- ∗9·51. -/
theorem pm951 (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G ((P ⇒ every u) ⇒ P ∨' R ⇒ every u ∨' R) :=
  have hB : Fine G (every u) := Fine.bind univ hu ou
  kitX.pc sup hP hB hR hR (free_1_6r v0 v1 v2)
/-- ∗9·511. -/
theorem pm9511 (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G ((P ⇒ ex u) ⇒ P ∨' R ⇒ ex u ∨' R) :=
  have hB : Fine G (ex u) := Fine.bind exist hu ou
  kitX.pc sup hP hB hR hR (free_1_6r v0 v1 v2)
/-- ∗9·52. -/
theorem pm952 (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G ((every u ⇒ P) ⇒ every u ∨' R ⇒ P ∨' R) :=
  have hB : Fine G (every u) := Fine.bind univ hu ou
  kitX.pc sup hB hP hR hR (free_1_6r v0 v1 v2)
/-- ∗9·521. -/
theorem pm9521 (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G ((ex u ⇒ P) ⇒ ex u ∨' R ⇒ P ∨' R) :=
  have hB : Fine G (ex u) := Fine.bind exist hu ou
  kitX.pc sup hB hP hR hR (free_1_6r v0 v1 v2)

omit sup in
/-- The statements are not vacuous: a quantified matrix, φ(x) = (∃z).A(x, z). -/
abbrev Uq : F := ex (A (bound 1) (bound 0))
omit sup in
theorem Uq_body : Body ctxO Uq := ⟨by unfold BodyAt; rd, by exact goodB_ok rfl⟩
omit sup in
theorem quantified_example :
    XTrace ctxO (every (Uq ⇒ Uq) ⇒ ex Uq ⇒ ex Uq) ∧ GTrace ctxO (ex Uq ∨' ex Uq ⇒ ex Uq) :=
  ⟨pm922 supplyO Uq_body Uq_body (usesB_ok rfl) (usesB_ok rfl), pm931 supplyO Uq_body (usesB_ok rfl)⟩

end M2.SectionB.S9Q

#print axioms M2.SectionB.S9Q.free_1_6r
#print axioms M2.SectionB.S9Q.pm91
#print axioms M2.SectionB.S9Q.pm92
#print axioms M2.SectionB.S9Q.pm921
#print axioms M2.SectionB.S9Q.pm922
#print axioms M2.SectionB.S9Q.pm923
#print axioms M2.SectionB.S9Q.pm924
#print axioms M2.SectionB.S9Q.pm925
#print axioms M2.SectionB.S9Q.pm93_plain
#print axioms M2.SectionB.S9Q.pm931_plain
#print axioms M2.SectionB.S9Q.pm93
#print axioms M2.SectionB.S9Q.pm931
#print axioms M2.SectionB.S9Q.pm932
#print axioms M2.SectionB.S9Q.pm933
#print axioms M2.SectionB.S9Q.pm934
#print axioms M2.SectionB.S9Q.pm935
#print axioms M2.SectionB.S9Q.pm936
#print axioms M2.SectionB.S9Q.pm937
#print axioms M2.SectionB.S9Q.pm9361
#print axioms M2.SectionB.S9Q.pm9371
#print axioms M2.SectionB.S9Q.pm94
#print axioms M2.SectionB.S9Q.pm9401
#print axioms M2.SectionB.S9Q.pm941
#print axioms M2.SectionB.S9Q.pm9411
#print axioms M2.SectionB.S9Q.pm942
#print axioms M2.SectionB.S9Q.pm9421
#print axioms M2.SectionB.S9Q.pm95
#print axioms M2.SectionB.S9Q.pm9501
#print axioms M2.SectionB.S9Q.pm951
#print axioms M2.SectionB.S9Q.pm9511
#print axioms M2.SectionB.S9Q.pm952
#print axioms M2.SectionB.S9Q.pm9521
#print axioms M2.SectionB.S9Q.Uq_body
#print axioms M2.SectionB.S9Q.quantified_example
