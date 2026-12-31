import Research.M3.Star37F
import Research.M3.Star37Lim
/-
∗37 · R_∈, and ·35, ·353 with "(γ)" (pp. 296–305).
Experimental, AI-drafted, provisional. What Codex reviewed, and what it did not: `handover/star37/ROUTES.md` §9. No existing file is changed.

  `reF a b r`  α = R‘‘β as a function of α and β, "xRy" being r: **∗37·02**       `rE a b r`  α R_∈ β, by ∗21·08·081
  R‘‘‘κ is R_∈‘‘κ, **∗37·04**: `im (cl (A1 b)) (isM (.cs b) κ.f) (rE a b r)`. (R̆)_∈ is `reF b a ∊R.cnv`, and **∗37·03** gives the reading of "R̆_∈" without brackets.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d s t u v : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-- **∗37·02** -/
def reF (a b : RTy) [Prd b] (r : RF) : RF := EqS id (A1 a) (lN (A1 a) (cv (A1 a))) (imF b (gv (.tm b)) r)
abbrev rE (a b : RTy) [Prd a] [Prd b] (r : RF) : RF := isR (.cs a) (.cs b) (reF a b r)

section Re
variable [F0 : Red12 G Ax] [Prd a] [Prd b] [Prd c] [Prd s] [Prd t] [Prd u] [Prd v] {φ ψ χ r r' q p C : RF} {x y z g h : Nat} {K : Kd s} {L : Kd t} {M : Kd u}
/-- "y ∈ β", β being a name of a class. -/
abbrev nm (b : RTy) [Prd b] (y : Nat) : RF := isM (.tm b) (lett (A1 b) y)
theorem ty_reF (hr : TY G (pushN (A2 a b) rnil) r) : TY G (pushN (A2 (cl (A1 a)) (cl (A1 b))) rnil) (reF a b r) :=
  q_EqS (law_id _) PrA.pa (q_lN (as := A1 a) (cv_typed (A1 a) rnil) _) (ty_imF (ty_gv (.tm b) _) hr)
theorem reF_at (hr : TY G (pushN (A2 a b) rnil) r) (hy : G y = some (cl (A1 b))) : rat2 x y (reF a b r) = eq1 (.tm a) (lett (A1 a) x) (im b (nm b y) r) := by
  show rapply _ (rapply _ (EqS id (A1 a) _ _)) = _
  rw [apply_EqS (law_id _), apply_EqS (law_id _), apply_lN, open_cv, open_lN]
  refine congrArg (EqS id (A1 a) (lett (A1 a) x)) ?_
  show rapply (under _) (rapply (under (under _)) (imF b (gv (.tm b)) r)) = _
  rw [fix2 (a := cl (A1 b)) (b := a) (ty_imF (ty_gv (.tm b) rnil) hr) (fun _ => rfl) rfl rfl, at_imF (ty_gv (.tm b) rnil) hr hy, at_gv]
/-- α = K and α′ = α give α′ = K. -/
theorem eqNm (hx : G x = some (cl (A1 a))) (hy : G y = some (cl (A1 a))) (hq : TY G (rpush a rnil) q) : Pr G Ax (Eqn (.cs a) x y ⊃ᶠ (eq1 (.tm a) (lett (A1 a) x) q ⊃ᶠ eq1 (.tm a) (lett (A1 a) y) q)) := by
  have lx := q_lett (as := A1 a) hx; have ly := q_lett (as := A1 a) hy
  have o1 := ok_Eqn (.cs a) hx hy; have o2 := ok_eq1 (G := G) (.tm a) lx hq
  have k := eq1_I (Ax := Ax) (.tm a) ly hq (C := Eqn (.cs a) x y ⋏ eq1 (.tm a) (lett (A1 a) x) q) ⟨o1, o2⟩ fun z hz => by
    have i := eq1_E (Ax := Ax) (.tm a) lx ly hz
    rw [Eqn_cs] at *
    have i : Pr G Ax (EqS id (A1 a) (lett (A1 a) x) (lett (A1 a) y) ⊃ᶠ _) := i
    exact by5 F0.cc [i, eq1_E (Ax := Ax) (.tm a) lx hq hz]
  exact by5 F0.cc [k]
theorem nmC (hy : G y = some (cl (A1 b))) : Cla G Ax (.tm b) (nm b y) := gvC (.tm b) hy
theorem reR (hr : TY G (pushN (A2 a b) rnil) r) : Rela G Ax (.cs a) (.cs b) (reF a b r) := by
  refine ⟨ty_reF hr, fun x x' y hx hx' hy => ?_, fun x y y' hx hy hy' => ?_⟩
  · rw [reF_at hr hy, reF_at hr hy]; exact eqNm hx hx' (im_cla (Ax := Ax) (nmC hy) (relT hr)).ty
  · rw [reF_at hr hy, reF_at hr hy']
    have c := im_cla (Ax := Ax) (nmC hy) (relT hr); have c' := im_cla (Ax := Ax) (nmC hy') (relT hr); have lx := q_lett (as := A1 a) hx
    have o1 := ok_Eqn (.cs b) hy hy'; have o2 := ok_eq1 (G := G) (.tm a) lx c.ty
    have k := eq1_I (Ax := Ax) (.tm a) lx c'.ty (C := Eqn (.cs b) y y' ⋏ eq1 (.tm a) (lett (A1 a) x) (im b (nm b y) r)) ⟨o1, o2⟩ fun z hz => by
      have e : Pr G Ax (Eqn (.cs b) y y' ⊃ᶠ (Im b (nm b y) r z ≡ᶠ Im b (nm b y') r z)) := Im_iffK (nmC (Ax := Ax) hy).ty (nmC (Ax := Ax) hy').ty hr hz o1 fun w hw => by
        have o := ok2 hr hz hw
        have i := eq1_E (Ax := Ax) (.tm b) (q_lett (as := A1 b) hy) (q_lett (as := A1 b) hy') hw
        rw [Eqn_cs]
        have i : Pr G Ax (EqS id (A1 b) (lett (A1 b) y) (lett (A1 b) y') ⊃ᶠ _) := i
        exact by5 F0.cc [i]
      exact by5 F0.cc [eq1_E (Ax := Ax) (.tm a) lx c.ty hz, k37_1 (Ax := Ax) (K := .tm a) (nmC hy) (relT hr) hz, k37_1 (Ax := Ax) (K := .tm a) (nmC hy') (relT hr) hz, e]
    exact by5 F0.cc [k]
theorem rER (hr : TY G (pushN (A2 a b) rnil) r) : Rela G Ax (.cs a) (.cs b) (rE a b r) := ⟨ty_isR _ _ (ty_reF hr), isR_ext _ _ (ty_reF hr)⟩
/-- **∗37·101**: α R_∈ β .≡. α = R‘‘β [∗21·3 . (∗37·02)]. -/
theorem k37_101 (hr : TY G (pushN (A2 a b) rnil) r) (hx : G x = some (cl (A1 a))) (hy : G y = some (cl (A1 b))) : Pr G Ax (rat2 x y (rE a b r) ≡ᶠ eq1 (.tm a) (lett (A1 a) x) (im b (nm b y) r)) := by
  have k := isR_3 (Ax := Ax) (.cs a) (.cs b) (ty_reF hr) (reR hr).ex hx hy; rwa [reF_at hr hy] at k
/-- α = K, K being what a function determines, is transported to a name. -/
theorem eqR1 (hg : G g = some (cl (A1 a))) (hx : G x = some (cl (A1 a))) (hq : TY G (rpush a rnil) q) : Pr G Ax (eq1 (.tm a) (lett (A1 a) g) q ⊃ᶠ (eq1 (.tm a) (lett (A1 a) x) q ≡ᶠ Eqn (.cs a) x g)) := by
  have lx := q_lett (as := A1 a) hx; have lg := q_lett (as := A1 a) hg
  have o1 := ok_eq1 (G := G) (.tm a) lg hq; have o2 := ok_eq1 (G := G) (.tm a) lx hq; have o3 := ok_Eqn (.cs a) hx hg
  have k : Pr G Ax (eq1 (.tm a) (lett (A1 a) g) q ⋏ eq1 (.tm a) (lett (A1 a) x) q ⊃ᶠ Eqn (.cs a) x g) := by
    have j := eq1_I (Ax := Ax) (.tm a) lx lg (C := eq1 (.tm a) (lett (A1 a) g) q ⋏ eq1 (.tm a) (lett (A1 a) x) q) ⟨o1, o2⟩ fun z hz => by
      exact by5 F0.cc [eq1_E (Ax := Ax) (.tm a) lg hq hz, eq1_E (Ax := Ax) (.tm a) lx hq hz]
    rw [Eqn_cs]; exact j
  exact by5 F0.cc [k, eqNm (Ax := Ax) hg hx hq, Eqn_symm (Ax := Ax) (.cs a) hx hg]
/-- R‘‘β is the value of R_∈ for β. -/
theorem V_re (hr : TY G (pushN (A2 a b) rnil) r) (hg : G g = some (cl (A1 a))) (hy : G y = some (cl (A1 b))) : Pr G Ax (Val (.cs a) (rE a b r) g y ≡ᶠ eq1 (.tm a) (lett (A1 a) g) (im b (nm b y) r)) := by
  have c := im_cla (Ax := Ax) (K := .tm a) (nmC hy) (relT hr); have R := rER (Ax := Ax) hr
  have o1 := ok_eq1 (G := G) (.tm a) (q_lett (as := A1 a) hg) c.ty
  have k1 := V_I (Ax := Ax) (.cs a) R.ty hg hy o1 fun x hx => by exact by5 F0.cc [k37_101 (Ax := Ax) hr hx hy, eqR1 (Ax := Ax) hg hx c.ty]
  exact by5 F0.cc [k1, V_mem (Ax := Ax) (.cs a) R.ty hg hy, k37_101 (Ax := Ax) hr hg hy]
/-- "[R‘y] . R‘y = K", K given by q. -/
def isDe (a : RTy) [Prd a] (w q : RF) : RF := .ex (cl (A1 a)) (the (.cs a) w ⋏ isV id (A1 a) q)
/-- "[R‘y] . K = R‘y". -/
def deIs (a : RTy) [Prd a] (w q : RF) : RF := .ex (cl (A1 a)) (the (.cs a) w ⋏ visV id (A1 a) q)
omit [Prd t] in
/-- [R‘y] . R‘y = K, and … K = R‘y, where the value of R‘y has a name. -/
theorem V_isDe (hp : TY G (pushN (A2 (cl (A1 a)) t) rnil) p) (hq : TY G (rpush a rnil) q) (hy : G y = some t) (hg : G g = some (cl (A1 a))) :
    Pr G Ax (Val (.cs a) p g y ⊃ᶠ (isDe a (rat y p) q ≡ᶠ eq1 (.tm a) (lett (A1 a) g) q) ⋏ (deIs a (rat y p) q ≡ᶠ eq1 (.tm a) (lett (A1 a) g) q)) := by
  have lg := q_lett (as := A1 a) hg
  have t1 := q_isV (G := G) (law_id (A1 a)) (B := rnil) hq; have t2 := q_visV (G := G) (law_id (A1 a)) (B := rnil) hq
  have e1 : ∀ x, rat x (isV id (A1 a) q) = eq1 (.tm a) (lett (A1 a) x) q := fun x => open_isV (law_id _) x q
  have e2 : ∀ x, rat x (visV id (A1 a) q) = eq1 (.tm a) q (lett (A1 a) x) := fun x => open_visV (law_id _) x q
  have sy : ∀ {p q : RF}, TY G (rpush a rnil) p → TY G (rpush a rnil) q → Pr G Ax (eq1 (.tm a) p q ⊃ᶠ eq1 (.tm a) q p) := fun hp hq => eq1_I (.tm a) hq hp (ok_eq1 _ hp hq) fun z hz => by exact by5 F0.cc [eq1_E (Ax := Ax) (.tm a) hp hq hz]
  have x1 : Exl G Ax (.cs a) (isV id (A1 a) q) := fun x y hx hy => by rw [e1, e1]; exact eqNm hx hy hq
  have x2 : Exl G Ax (.cs a) (visV id (A1 a) q) := fun x y hx hy => by
    rw [e2, e2]; have lx := q_lett (as := A1 a) hx; have ly := q_lett (as := A1 a) hy
    exact by5 F0.cc [eqNm (Ax := Ax) hx hy hq, sy hq lx, sy ly hq]
  have k1 := V_DV (Ax := Ax) (.cs a) hp t1 x1 hy hg; have k2 := V_DV (Ax := Ax) (.cs a) hp t2 x2 hy hg
  rw [at_DV _ t1, e1] at k1; rw [at_DV _ t2, e2] at k2
  have k1 : Pr G Ax (_ ⊃ᶠ (isDe a (rat y p) q ≡ᶠ _)) := k1; have k2 : Pr G Ax (_ ⊃ᶠ (deIs a (rat y p) q ≡ᶠ _)) := k2
  exact by5 F0.cc [k1, k2, sy hq lg, sy lg hq]
omit [Prd t] in
theorem ty_isDe (hp : TY G (pushN (A2 (cl (A1 a)) t) rnil) p) (hq : TY G (rpush a rnil) q) (hy : G y = some t) : OK G (isDe a (rat y p) q) ∧ OK G (deIs a (rat y p) q) := by
  have t1 := q_isV (G := G) (law_id (A1 a)) (B := rnil) hq; have t2 := q_visV (G := G) (law_id (A1 a)) (B := rnil) hq
  exact ⟨⟨cl_pred PrA.pa, ty_the _ (ty_at2 hp hy), t1⟩, ⟨cl_pred PrA.pa, ty_the _ (ty_at2 hp hy), t2⟩⟩
/-- **∗37·11**: R_∈‘β = R‘‘β [∗37·101 . ∗30·3]. -/
theorem k37_11 (hr : TY G (pushN (A2 a b) rnil) r) (hy : G y = some (cl (A1 b))) : Pr G Ax (isDe a (rat y (rE a b r)) (im b (nm b y) r)) := by
  have c := im_cla (Ax := Ax) (K := .tm a) (nmC hy) (relT hr); have R := rER (Ax := Ax) hr
  exact has_name (.tm a) c.ty (ty_isDe R.ty c.ty hy).1 fun g hg => by exact by5 F0.cc [V_re (Ax := Ax) hr hg hy, V_isDe (Ax := Ax) R.ty c.ty hy hg]
/-- **∗37·111**: E!R_∈‘β [∗37·11 . ∗14·21]. ∗14·21 is used at "[R_∈‘β] . R_∈‘β = R‘‘β", which ∗37·11 asserts; no name is taken for R‘‘β here. -/
theorem k37_111 (hr : TY G (pushN (A2 a b) rnil) r) (hy : G y = some (cl (A1 b))) : Pr G Ax (rat y (EV (.cs a) (rE a b r))) := by
  have R := rER (Ax := Ax) hr
  have t := q_isV (G := G) (law_id (A1 a)) (B := rnil) (im_cla (Ax := Ax) (K := .tm a) (nmC hy) (relT hr)).ty
  have l1 : Pr G Ax (isDe a (rat y (rE a b r)) (im b (nm b y) r)) := k37_11 hr hy -- ∗37·11
  have l2 := k14_21 (Ax := Ax) (.cs a) R.ty t hy -- ∗14·21
  rw [at_DV _ t] at l2
  exact .mp l1 l2
end Re
end M3

#print axioms M3.ty_reF
#print axioms M3.reF_at
#print axioms M3.eqNm
#print axioms M3.nmC
#print axioms M3.reR
#print axioms M3.rER
#print axioms M3.k37_101
#print axioms M3.eqR1
#print axioms M3.V_re
#print axioms M3.V_isDe
#print axioms M3.ty_isDe
#print axioms M3.k37_11
#print axioms M3.k37_111
