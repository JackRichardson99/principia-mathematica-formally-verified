import Research.M2.FormulaSubst

/-
CC-009 · ∗9·21 to ∗9·521 at compound elementary matrices, in the unchanged
calculus `Trace`. Experimental, AI-drafted, pending review by Codex.

U and V are any quantifier-free matrices with one individual variable, and P
and R any quantifier-free formulas, over any names of the context. Each
statement is obtained from the existing derivation at names by
`FSubst.formula_subst`; no derivation is repeated. ∗9·2 is already schematic
(`pm92_derived`). ∗9·31 has no `Trace` derivation and is not here.

The names 0 to 3 must have the declared types in G, because the derivations at
names use them; the matrices may mention them or not. U and V may be equal.
-/
namespace M2.SectionB.Compound9
open T F Q Scope921 Quant FSubst IndRecord
open RenameGen (Supply)
open PredSubst (sb)
open Obs (rel2)

/-- A quantifier-free matrix that contains its variable. -/
structure Mat (G : Ctx) (U : F) : Prop where
  plain : Plain U
  body : BodyAt G .ind U
  uses : GenX.Uses 0 U
/-- A quantifier-free formula. -/
structure Elt (G : Ctx) (P : F) : Prop where
  plain : Plain P
  ready : Ready G P

variable {G : Ctx} {U V P R : F}
theorem Mat.z (h : Mat G U) : instantiateF (bound 0) U = U := open_bound0 h.plain h.body.2

abbrev predT : Ty := .arr .ind .prop

/-- Replace the predicate names 1 and 2. -/
def θpp (U V : F) : Sub := ⟨fun n => if n = 1 then some U else if n = 2 then some V else none, fun _ => none⟩
/-- Replace the proposition names 1 and 3 and the predicate name 2. -/
def θq (P U R : F) : Sub :=
  ⟨fun n => if n = 2 then some U else none, fun n => if n = 1 then some P else if n = 3 then some R else none⟩
def θq3 (P U : F) : Sub :=
  ⟨fun n => if n = 2 then some U else none, fun n => if n = 1 then some P else none⟩
def θp (U : F) : Sub := ⟨fun n => if n = 1 then some U else none, fun _ => none⟩

theorem ok_pp (h1 : G 1 = some predT) (h2 : G 2 = some predT) (hU : Mat G U) (hV : Mat G V) :
    Ok G (θpp U V) where
  pred f W h := by
    simp only [θpp] at h
    split at h
    · next e => cases h; subst e; exact ⟨h1, hU.plain, hU.body, hU.uses⟩
    · split at h
      · next e => cases h; subst e; exact ⟨h2, hV.plain, hV.body, hV.uses⟩
      · cases h
  prp _ _ h := by cases h
  bound := ⟨max (RenameGen.fMax U) (RenameGen.fMax V), fun f W z h o => by
    have k := RenameGen.occurs_lt o
    rcases h with h | h
    · simp only [θpp] at h
      split at h
      · cases h; omega
      · split at h
        · cases h; omega
        · cases h
    · cases h⟩

theorem ok_p (h1 : G 1 = some predT) (hU : Mat G U) : Ok G (θp U) where
  pred f W h := by
    simp only [θp] at h
    split at h
    · next e => cases h; subst e; exact ⟨h1, hU.plain, hU.body, hU.uses⟩
    · cases h
  prp _ _ h := by cases h
  bound := ⟨RenameGen.fMax U, fun f W z h o => by
    have k := RenameGen.occurs_lt o
    rcases h with h | h
    · simp only [θp] at h
      split at h
      · cases h; omega
      · cases h
    · cases h⟩

theorem ok_q3 (h1 : G 1 = some .prop) (h2 : G 2 = some predT) (hP : Elt G P) (hU : Mat G U) :
    Ok G (θq3 P U) where
  pred f W h := by
    simp only [θq3] at h
    split at h
    · next e => cases h; subst e; exact ⟨h2, hU.plain, hU.body, hU.uses⟩
    · cases h
  prp f W h := by
    simp only [θq3] at h
    split at h
    · next e => cases h; subst e; exact ⟨h1, hP.plain, hP.ready⟩
    · cases h
  bound := ⟨max (RenameGen.fMax U) (RenameGen.fMax P), fun f W z h o => by
    have k := RenameGen.occurs_lt o
    rcases h with h | h
    · simp only [θq3] at h
      split at h
      · cases h; omega
      · cases h
    · simp only [θq3] at h
      split at h
      · cases h; omega
      · cases h⟩

theorem ok_q (h1 : G 1 = some .prop) (h2 : G 2 = some predT) (h3 : G 3 = some .prop)
    (hP : Elt G P) (hU : Mat G U) (hR : Elt G R) : Ok G (θq P U R) where
  pred f W h := by
    simp only [θq] at h
    split at h
    · next e => cases h; subst e; exact ⟨h2, hU.plain, hU.body, hU.uses⟩
    · cases h
  prp f W h := by
    simp only [θq] at h
    split at h
    · next e => cases h; subst e; exact ⟨h1, hP.plain, hP.ready⟩
    · split at h
      · next e => cases h; subst e; exact ⟨h3, hR.plain, hR.ready⟩
      · cases h
  bound := ⟨max (RenameGen.fMax U) (max (RenameGen.fMax P) (RenameGen.fMax R)), fun f W z h o => by
    have k := RenameGen.occurs_lt o
    rcases h with h | h
    · simp only [θq] at h
      split at h
      · cases h; omega
      · cases h
    · simp only [θq] at h
      split at h
      · cases h; omega
      · split at h
        · cases h; omega
        · cases h⟩

section
variable (sup : Supply G .ind) (h0 : G 0 = some .ind) (h1 : G 1 = some predT)
  (h2 : G 2 = some predT) (hU : Mat G U) (hV : Mat G V)
include sup h0 h1 h2 hU hV

/-- ∗9·21. -/
theorem pm921 : Trace G .original (every (U ⇒ V) ⇒ every U ⇒ every V) := by
  have t : Trace G .original (every ((instantiateF (bound 0) U) ⇒ (instantiateF (bound 0) V)) ⇒ every (instantiateF (bound 0) U) ⇒ every (instantiateF (bound 0) V)) :=
    formula_subst sup (ok_pp h1 h2 hU hV) (_root_.M2.SectionB.IndRecord.Scope921.traced (G := G) 0 1 (by assumption) (by assumption) (by assumption))
  rwa [hU.z, hV.z] at t
/-- ∗9·22. -/
theorem pm922 : Trace G .original (every (U ⇒ V) ⇒ ex U ⇒ ex V) := by
  have t : Trace G .original (every ((instantiateF (bound 0) U) ⇒ (instantiateF (bound 0) V)) ⇒ ex (instantiateF (bound 0) U) ⇒ ex (instantiateF (bound 0) V)) :=
    formula_subst sup (ok_pp h1 h2 hU hV) ((_root_.M2.SectionB.IndRecord.Scope922.traced_result (G := G) 0 1 (by assumption) (by assumption) (by assumption)).2)
  rwa [hU.z, hV.z] at t
end

section
variable (sup : Supply G .ind) (h0 : G 0 = some .ind) (h1 : G 1 = some predT) (hU : Mat G U)
include sup h0 h1 hU

/-- ∗9·23. -/
theorem pm923 : Trace G .original (every U ⇒ every U) := by
  have t : Trace G .original (every (instantiateF (bound 0) U) ⇒ every (instantiateF (bound 0) U)) :=
    formula_subst sup (ok_p h1 hU) (_root_.M2.SectionB.IndRecord.Identity.pm923 (G := G) 0 (by assumption) (by assumption))
  rwa [hU.z] at t
/-- ∗9·24. -/
theorem pm924 : Trace G .original (ex U ⇒ ex U) := by
  have t : Trace G .original (ex (instantiateF (bound 0) U) ⇒ ex (instantiateF (bound 0) U)) :=
    formula_subst sup (ok_p h1 hU) (_root_.M2.SectionB.IndRecord.Identity.pm924 (G := G) 0 (by assumption) (by assumption))
  rwa [hU.z] at t
end

section
variable (sup : Supply G .ind) (h0 : G 0 = some .ind) (h1 : G 1 = some predT)
  (hb : G 2 = some .ind) (hU : Mat G U)
include sup h0 h1 hb hU

/-- ∗9·3. -/
theorem pm93 : Trace G .original (every U ∨' every U ⇒ every U) := by
  have t : Trace G .original (every (instantiateF (bound 0) U) ∨' every (instantiateF (bound 0) U) ⇒ every (instantiateF (bound 0) U)) :=
    formula_subst sup (ok_p h1 hU) (_root_.M2.SectionB.IndRecord.Star93.pm93 (G := G) (by assumption) (by assumption) (by assumption))
  rwa [hU.z] at t
end

section
variable (sup : Supply G .ind) (h0 : G 0 = some .ind) (h1 : G 1 = some .prop)
  (h2 : G 2 = some predT) (hP : Elt G P) (hU : Mat G U)
include sup h0 h1 h2 hP hU

/-- ∗9·25. -/
theorem pm925 : Trace G .original (every (P ∨' U) ⇒ P ∨' every U) := by
  have t : Trace G .original (every (P ∨' (instantiateF (bound 0) U)) ⇒ P ∨' every (instantiateF (bound 0) U)) :=
    formula_subst sup (ok_q3 h1 h2 hP hU) (_root_.M2.SectionB.IndRecord.Scope925.pm925 (G := G) (by assumption) (by assumption) (by assumption))
  rwa [hU.z] at t
/-- ∗9·32. -/
theorem pm932 : Trace G .original (P ⇒ every U ∨' P) := by
  have t : Trace G .original (P ⇒ every (instantiateF (bound 0) U) ∨' P) :=
    formula_subst sup (ok_q3 h1 h2 hP hU) (_root_.M2.SectionB.IndRecord.Scope932.Printed.printed32 (G := G) (by assumption) (by assumption) (by assumption))
  rwa [hU.z] at t
/-- ∗9·33. -/
theorem pm933 : Trace G .original (P ⇒ ex U ∨' P) := by
  have t : Trace G .original (P ⇒ ex (instantiateF (bound 0) U) ∨' P) :=
    formula_subst sup (ok_q3 h1 h2 hP hU) (_root_.M2.SectionB.IndRecord.Scope932.existential (G := G) (by assumption) (by assumption) (by assumption))
  rwa [hU.z] at t
/-- ∗9·34. -/
theorem pm934 : Trace G .original (every U ⇒ P ∨' every U) := by
  have t : Trace G .original (every (instantiateF (bound 0) U) ⇒ P ∨' every (instantiateF (bound 0) U)) :=
    formula_subst sup (ok_q3 h1 h2 hP hU) ((_root_.M2.SectionB.IndRecord.Scope934.add_routes (G := G) (by assumption) (by assumption) (by assumption)).1)
  rwa [hU.z] at t
/-- ∗9·35. -/
theorem pm935 : Trace G .original (ex U ⇒ P ∨' ex U) := by
  have t : Trace G .original (ex (instantiateF (bound 0) U) ⇒ P ∨' ex (instantiateF (bound 0) U)) :=
    formula_subst sup (ok_q3 h1 h2 hP hU) ((_root_.M2.SectionB.IndRecord.Scope934.add_routes (G := G) (by assumption) (by assumption) (by assumption)).2)
  rwa [hU.z] at t
/-- ∗9·36. -/
theorem pm936 : Trace G .original (P ∨' every U ⇒ every U ∨' P) := by
  have t : Trace G .original (P ∨' every (instantiateF (bound 0) U) ⇒ every (instantiateF (bound 0) U) ∨' P) :=
    formula_subst sup (ok_q3 h1 h2 hP hU) ((_root_.M2.SectionB.IndRecord.Scope936.reversals (G := G) (by assumption) (by assumption) (by assumption)).1)
  rwa [hU.z] at t
/-- ∗9·361. -/
theorem pm9361 : Trace G .original (every U ∨' P ⇒ P ∨' every U) := by
  have t : Trace G .original (every (instantiateF (bound 0) U) ∨' P ⇒ P ∨' every (instantiateF (bound 0) U)) :=
    formula_subst sup (ok_q3 h1 h2 hP hU) ((_root_.M2.SectionB.IndRecord.Scope936.reversals (G := G) (by assumption) (by assumption) (by assumption)).2.1)
  rwa [hU.z] at t
/-- ∗9·37. -/
theorem pm937 : Trace G .original (P ∨' ex U ⇒ ex U ∨' P) := by
  have t : Trace G .original (P ∨' ex (instantiateF (bound 0) U) ⇒ ex (instantiateF (bound 0) U) ∨' P) :=
    formula_subst sup (ok_q3 h1 h2 hP hU) ((_root_.M2.SectionB.IndRecord.Scope936.reversals (G := G) (by assumption) (by assumption) (by assumption)).2.2.1)
  rwa [hU.z] at t
/-- ∗9·371. -/
theorem pm9371 : Trace G .original (ex U ∨' P ⇒ P ∨' ex U) := by
  have t : Trace G .original (ex (instantiateF (bound 0) U) ∨' P ⇒ P ∨' ex (instantiateF (bound 0) U)) :=
    formula_subst sup (ok_q3 h1 h2 hP hU) ((_root_.M2.SectionB.IndRecord.Scope936.reversals (G := G) (by assumption) (by assumption) (by assumption)).2.2.2)
  rwa [hU.z] at t
end

section
variable (sup : Supply G .ind) (h0 : G 0 = some .ind) (h1 : G 1 = some .prop)
  (h2 : G 2 = some predT) (h3 : G 3 = some .prop) (hP : Elt G P) (hU : Mat G U) (hR : Elt G R)
include sup h0 h1 h2 h3 hP hU hR

/-- ∗9·4. -/
theorem pm94 : Trace G .original (P ∨' (R ∨' every U) ⇒ R ∨' (P ∨' every U)) := by
  have t : Trace G .original (P ∨' (R ∨' every (instantiateF (bound 0) U)) ⇒ R ∨' (P ∨' every (instantiateF (bound 0) U))) :=
    formula_subst sup (ok_q h1 h2 h3 hP hU hR) ((_root_.M2.SectionB.IndRecord.Scope94.assoc_routes (G := G) (by assumption) (by assumption) (by assumption) (by assumption)).1)
  rwa [hU.z] at t
/-- ∗9·401. -/
theorem pm9401 : Trace G .original (P ∨' (R ∨' ex U) ⇒ R ∨' (P ∨' ex U)) := by
  have t : Trace G .original (P ∨' (R ∨' ex (instantiateF (bound 0) U)) ⇒ R ∨' (P ∨' ex (instantiateF (bound 0) U))) :=
    formula_subst sup (ok_q h1 h2 h3 hP hU hR) ((_root_.M2.SectionB.IndRecord.Scope94.assoc_routes (G := G) (by assumption) (by assumption) (by assumption) (by assumption)).2.1)
  rwa [hU.z] at t
/-- ∗9·41. -/
theorem pm941 : Trace G .original (P ∨' (every U ∨' R) ⇒ every U ∨' (P ∨' R)) := by
  have t : Trace G .original (P ∨' (every (instantiateF (bound 0) U) ∨' R) ⇒ every (instantiateF (bound 0) U) ∨' (P ∨' R)) :=
    formula_subst sup (ok_q h1 h2 h3 hP hU hR) ((_root_.M2.SectionB.IndRecord.Scope94.assoc_routes (G := G) (by assumption) (by assumption) (by assumption) (by assumption)).2.2.1)
  rwa [hU.z] at t
/-- ∗9·411. -/
theorem pm9411 : Trace G .original (P ∨' (ex U ∨' R) ⇒ ex U ∨' (P ∨' R)) := by
  have t : Trace G .original (P ∨' (ex (instantiateF (bound 0) U) ∨' R) ⇒ ex (instantiateF (bound 0) U) ∨' (P ∨' R)) :=
    formula_subst sup (ok_q h1 h2 h3 hP hU hR) ((_root_.M2.SectionB.IndRecord.Scope94.assoc_routes (G := G) (by assumption) (by assumption) (by assumption) (by assumption)).2.2.2.1)
  rwa [hU.z] at t
/-- ∗9·42. -/
theorem pm942 : Trace G .original (every U ∨' (P ∨' R) ⇒ P ∨' (every U ∨' R)) := by
  have t : Trace G .original (every (instantiateF (bound 0) U) ∨' (P ∨' R) ⇒ P ∨' (every (instantiateF (bound 0) U) ∨' R)) :=
    formula_subst sup (ok_q h1 h2 h3 hP hU hR) ((_root_.M2.SectionB.IndRecord.Scope94.assoc_routes (G := G) (by assumption) (by assumption) (by assumption) (by assumption)).2.2.2.2.1)
  rwa [hU.z] at t
/-- ∗9·421. -/
theorem pm9421 : Trace G .original (ex U ∨' (P ∨' R) ⇒ P ∨' (ex U ∨' R)) := by
  have t : Trace G .original (ex (instantiateF (bound 0) U) ∨' (P ∨' R) ⇒ P ∨' (ex (instantiateF (bound 0) U) ∨' R)) :=
    formula_subst sup (ok_q h1 h2 h3 hP hU hR) ((_root_.M2.SectionB.IndRecord.Scope94.assoc_routes (G := G) (by assumption) (by assumption) (by assumption) (by assumption)).2.2.2.2.2)
  rwa [hU.z] at t
/-- ∗9·5. -/
theorem pm95 : Trace G .original ((P ⇒ R) ⇒ P ∨' every U ⇒ R ∨' every U) := by
  have t : Trace G .original ((P ⇒ R) ⇒ P ∨' every (instantiateF (bound 0) U) ⇒ R ∨' every (instantiateF (bound 0) U)) :=
    formula_subst sup (ok_q h1 h2 h3 hP hU hR) ((_root_.M2.SectionB.IndRecord.Scope95.sum_routes (G := G) (by assumption) (by assumption) (by assumption) (by assumption)).1)
  rwa [hU.z] at t
/-- ∗9·501. -/
theorem pm9501 : Trace G .original ((P ⇒ R) ⇒ P ∨' ex U ⇒ R ∨' ex U) := by
  have t : Trace G .original ((P ⇒ R) ⇒ P ∨' ex (instantiateF (bound 0) U) ⇒ R ∨' ex (instantiateF (bound 0) U)) :=
    formula_subst sup (ok_q h1 h2 h3 hP hU hR) ((_root_.M2.SectionB.IndRecord.Scope95.sum_routes (G := G) (by assumption) (by assumption) (by assumption) (by assumption)).2)
  rwa [hU.z] at t
/-- ∗9·51. -/
theorem pm951 : Trace G .original ((P ⇒ every U) ⇒ P ∨' R ⇒ every U ∨' R) := by
  have t : Trace G .original ((P ⇒ every (instantiateF (bound 0) U)) ⇒ P ∨' R ⇒ every (instantiateF (bound 0) U) ∨' R) :=
    formula_subst sup (ok_q h1 h2 h3 hP hU hR) ((_root_.M2.SectionB.IndRecord.Star951.routes51 (G := G) (by assumption) (by assumption) (by assumption) (by assumption)).1)
  rwa [hU.z] at t
/-- ∗9·511. -/
theorem pm9511 : Trace G .original ((P ⇒ ex U) ⇒ P ∨' R ⇒ ex U ∨' R) := by
  have t : Trace G .original ((P ⇒ ex (instantiateF (bound 0) U)) ⇒ P ∨' R ⇒ ex (instantiateF (bound 0) U) ∨' R) :=
    formula_subst sup (ok_q h1 h2 h3 hP hU hR) ((_root_.M2.SectionB.IndRecord.Star951.routes51 (G := G) (by assumption) (by assumption) (by assumption) (by assumption)).2)
  rwa [hU.z] at t
/-- ∗9·52. -/
theorem pm952 : Trace G .original ((every U ⇒ P) ⇒ every U ∨' R ⇒ P ∨' R) := by
  have t : Trace G .original ((every (instantiateF (bound 0) U) ⇒ P) ⇒ every (instantiateF (bound 0) U) ∨' R ⇒ P ∨' R) :=
    formula_subst sup (ok_q h1 h2 h3 hP hU hR) ((_root_.M2.SectionB.IndRecord.Star951.routes52 (G := G) (by assumption) (by assumption) (by assumption) (by assumption)).1)
  rwa [hU.z] at t
/-- ∗9·521. -/
theorem pm9521 : Trace G .original ((ex U ⇒ P) ⇒ ex U ∨' R ⇒ P ∨' R) := by
  have t : Trace G .original ((ex (instantiateF (bound 0) U) ⇒ P) ⇒ ex (instantiateF (bound 0) U) ∨' R ⇒ P ∨' R) :=
    formula_subst sup (ok_q h1 h2 h3 hP hU hR) ((_root_.M2.SectionB.IndRecord.Star951.routes52 (G := G) (by assumption) (by assumption) (by assumption) (by assumption)).2)
  rwa [hU.z] at t
end

/-! ## An instance that no name can give -/

/-- φx is ∼A(x,3) ∨ B(3,x), a compound matrix over the relation names 11, 12. -/
def Gx : Ctx := fun n => if n = 1 then some predT else if n = 2 then some predT
  else if n = 11 then some rel2 else if n = 12 then some rel2 else some .ind
abbrev Ux : F := disj (.neg (.atom (app (app (free 11) (bound 0)) (free 3))))
  (.atom (app (app (free 12) (free 3)) (bound 0)))
theorem Ux_mat : Mat Gx Ux :=
  ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩,
    ⟨⟨.ap (.ap (.var rfl) (.idx rfl)) (.var rfl), .ap (.ap (.var rfl) (.var rfl)) (.idx rfl)⟩,
      by simp [Scope, Scoped]⟩, .inl (.inl (.inr rfl))⟩
theorem supX : Supply Gx .ind := fun n => ⟨n + 13, by omega, by
  have a : n + 13 ≠ 1 := by omega
  have b : n + 13 ≠ 2 := by omega
  have c : n + 13 ≠ 11 := by omega
  have d : n + 13 ≠ 12 := by omega
  simp [Gx, a, b, c, d]⟩
theorem pm923_compound_example : Trace Gx .original (every Ux ⇒ every Ux) :=
  pm923 supX rfl rfl Ux_mat

/-- The matrix is not an atom, so no term substitution (CL-163) reaches it. -/
theorem compound_is_not_a_term : ∀ (σ : Nat → T) (t : T), applyF (sb σ) (.atom t) ≠ Ux := by
  intro σ t h; cases h

end M2.SectionB.Compound9

#print axioms M2.SectionB.Compound9.Mat.z
#print axioms M2.SectionB.Compound9.ok_pp
#print axioms M2.SectionB.Compound9.ok_p
#print axioms M2.SectionB.Compound9.ok_q3
#print axioms M2.SectionB.Compound9.ok_q
#print axioms M2.SectionB.Compound9.pm921
#print axioms M2.SectionB.Compound9.pm922
#print axioms M2.SectionB.Compound9.pm923
#print axioms M2.SectionB.Compound9.pm924
#print axioms M2.SectionB.Compound9.pm93
#print axioms M2.SectionB.Compound9.pm925
#print axioms M2.SectionB.Compound9.pm932
#print axioms M2.SectionB.Compound9.pm933
#print axioms M2.SectionB.Compound9.pm934
#print axioms M2.SectionB.Compound9.pm935
#print axioms M2.SectionB.Compound9.pm936
#print axioms M2.SectionB.Compound9.pm9361
#print axioms M2.SectionB.Compound9.pm937
#print axioms M2.SectionB.Compound9.pm9371
#print axioms M2.SectionB.Compound9.pm94
#print axioms M2.SectionB.Compound9.pm9401
#print axioms M2.SectionB.Compound9.pm941
#print axioms M2.SectionB.Compound9.pm9411
#print axioms M2.SectionB.Compound9.pm942
#print axioms M2.SectionB.Compound9.pm9421
#print axioms M2.SectionB.Compound9.pm95
#print axioms M2.SectionB.Compound9.pm9501
#print axioms M2.SectionB.Compound9.pm951
#print axioms M2.SectionB.Compound9.pm9511
#print axioms M2.SectionB.Compound9.pm952
#print axioms M2.SectionB.Compound9.pm9521
#print axioms M2.SectionB.Compound9.Ux_mat
#print axioms M2.SectionB.Compound9.supX
#print axioms M2.SectionB.Compound9.pm923_compound_example
#print axioms M2.SectionB.Compound9.compound_is_not_a_term
