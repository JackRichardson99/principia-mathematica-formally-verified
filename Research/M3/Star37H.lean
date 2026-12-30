import Research.M3.Star37G
/-
∗37 · R_∈: ·12 to ·14, ·34, ·351 to ·355, ·47, ·5 in general form (pp. 297–305).
Experimental, AI-drafted, pending review by Codex. No existing file is changed.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d s t u v : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-- "[R‘y] . K(y) = R‘y" as a function of y, K(y) being given by Q. -/
def deF (a : RTy) [Prd a] (q Q : RF) : RF := .ex (cl (A1 a)) (the (.cs a) (exch q) ⋏ EqS id (A1 a) (lift1 Q) (cv (A1 a)))
/-- "(κ) . R‘‘κ = P‘‘Q‘‘κ". -/
def q35 (K : Kd s) (L : Kd t) (M : Kd u) (r p q : RF) : RF := .all (cl (A1 u)) (EqS (op1 K) (A1 s) (imF u (gv M) r) (imF t (isM L (imF u (gv M) q)) p))
/-- "(κ) . R‘‘S‘‘κ = P‘‘Q‘‘κ". -/
def q353 (K : Kd s) (L : Kd t) (M : Kd u) (N : Kd v) (r w p q : RF) : RF := .all (cl (A1 u)) (EqS (op1 K) (A1 s) (imF v (isM N (imF u (gv M) w)) r) (imF t (isM L (imF u (gv M) q)) p))
/-- "xP(Q‘‘α)" as a function of x and α. -/
def pQ (b c : RTy) [Prd c] (p q : RF) : RF := Cl0 (A1 b) (imF c (gv (.tm c)) q) (p⟪bound 2, bound 0⟫)
/-- "[R‘z] . ψ(R‘z, z)" as a function of z. -/
def DVV (K : Kd s) (p ψ : RF) : RF := .ex s (the K (exch p) ⋏ exch ψ)

section Re
variable [F0 : Red12 G Ax] [Prd a] [Prd b] [Prd c] [Prd s] [Prd t] [Prd u] [Prd v] {φ ψ χ r r' q q' p p' w f f' C Q : RF} {x y z g h : Nat} {K : Kd s} {L : Kd t} {M : Kd u} {N : Kd v}
/-! ### "(γ)" -/
omit [Prd s] in
theorem ty_nest {B : RCtx} (L : Kd t) (M : Kd u) (hp : TY G (pushN (A2 s t) rnil) p) (hq : TY G (pushN (A2 t u) rnil) q) : TY G (rpush s (rpush (cl (A1 u)) B)) (imF t (isM L (imF u (gv M) q)) p) := ty_imF (ty_isMB L (ty_imF (ty_gv M B) hq)) hp
omit [Prd s] [Prd t] in
theorem at_nest (L : Kd t) (M : Kd u) (hp : TY G (pushN (A2 s t) rnil) p) (hq : TY G (pushN (A2 t u) rnil) q) (hg : G g = some (cl (A1 u))) :
    rapply (under (openA (free g))) (imF t (isM L (imF u (gv M) q)) p) = im t (isM L (im u (isM M (lett (A1 u) g)) q)) p := by
  rw [at_imF (ty_isMB L (ty_imF (ty_gv M rnil) hq)) hp hg, isM_sub, at_imF (ty_gv M rnil) hq hg, at_gv]
theorem ty35 (hr : TY G (pushN (A2 s u) rnil) r) (hp : TY G (pushN (A2 s t) rnil) p) (hq : TY G (pushN (A2 t u) rnil) q) : TY G (rpush (cl (A1 u)) rnil) (EqS (op1 K) (A1 s) (imF u (gv M) r) (imF t (isM L (imF u (gv M) q)) p)) :=
  q_EqS (law1 K) PrA.pa (ty_imF (ty_gv M _) hr) (ty_nest L M hp hq)
omit [Prd s] [Prd t] in
theorem at35 (hr : TY G (pushN (A2 s u) rnil) r) (hp : TY G (pushN (A2 s t) rnil) p) (hq : TY G (pushN (A2 t u) rnil) q) (hg : G g = some (cl (A1 u))) :
    rat g (EqS (op1 K) (A1 s) (imF u (gv M) r) (imF t (isM L (imF u (gv M) q)) p)) = eq1 K (im u (isM M (lett (A1 u) g)) r) (im t (isM L (im u (isM M (lett (A1 u) g)) q)) p) := by
  show rapply _ (EqS _ _ _ _) = _
  rw [apply_EqS (law1 K)]
  show EqS _ _ (rapply (under (openA (free g))) (imF u (gv M) r)) (rapply (under (openA (free g))) (imF t (isM L (imF u (gv M) q)) p)) = _
  rw [at_imF (ty_gv M rnil) hr hg, at_gv, at_nest L M hp hq hg]; rfl
/-- **∗37·35**: (z) . R‘z = P‘Q‘z .⊃. (γ) . R‘‘γ = P‘‘Q‘‘γ. -/
theorem k37_35g (hr : Rela G Ax K M r) (hp : Rela G Ax K L p) (hq : Rela G Ax L M q) : Pr G Ax (.all u (DDV K r (cmp L p q)) ⊃ᶠ q35 K L M r p q) :=
  genC F0.rich (cl_pred PrA.pa) ⟨Prd.pr, ty_DDV hr.ty K (ty_cmp hp.ty L hq.ty)⟩ (ty35 hr.ty hp.ty hq.ty) fun g hg => by
    rw [at35 hr.ty hp.ty hq.ty hg]; exact k37_35 (gvC M hg) hr hp hq
theorem ty353 (hr : TY G (pushN (A2 s v) rnil) r) (hw : TY G (pushN (A2 v u) rnil) w) (hp : TY G (pushN (A2 s t) rnil) p) (hq : TY G (pushN (A2 t u) rnil) q) : TY G (rpush (cl (A1 u)) rnil) (EqS (op1 K) (A1 s) (imF v (isM N (imF u (gv M) w)) r) (imF t (isM L (imF u (gv M) q)) p)) :=
  q_EqS (law1 K) PrA.pa (ty_nest N M hr hw) (ty_nest L M hp hq)
/-- **∗37·353**: (z) . R‘S‘z = P‘Q‘z .⊃. (γ) . R‘‘S‘‘γ = P‘‘Q‘‘γ. -/
theorem k37_353g (hr : Rela G Ax K N r) (hw : Rela G Ax N M w) (hp : Rela G Ax K L p) (hq : Rela G Ax L M q) : Pr G Ax (.all u (DDV K (cmp N r w) (cmp L p q)) ⊃ᶠ q353 K L M N r w p q) :=
  genC F0.rich (cl_pred PrA.pa) ⟨Prd.pr, ty_DDV (ty_cmp hr.ty N hw.ty) K (ty_cmp hp.ty L hq.ty)⟩ (ty353 hr.ty hw.ty hp.ty hq.ty) fun g hg => by
    show Pr G Ax (_ ⊃ᶠ rapply _ (EqS _ _ _ _))
    rw [apply_EqS (law1 K)]
    have k := k37_353 (Ax := Ax) (N := N) (gvC M hg) hr hw hp hq
    rw [← at_nest N M hr.ty hw.ty hg, ← at_nest L M hp.ty hq.ty hg] at k; exact k

/-! ### ∗30·42, ∗37·12·131·14 -/
omit [Prd t] in
/-- Two descriptions that are the same at every x and y have the same values. -/
theorem V_cong (hq : TY G (pushN (A2 s t) rnil) q) (hq' : TY G (pushN (A2 s t) rnil) q') (hg : G g = some s) (hy : G y = some t) (oC : OK G C) (k : ∀ x, G x = some s → Pr G Ax (C ⊃ᶠ (rat2 x y q ≡ᶠ rat2 x y q'))) :
    Pr G Ax (C ⊃ᶠ (Val K q g y ≡ᶠ Val K q' g y)) := by
  have o1 := ok_Val K hq hg hy; have o2 := ok_Val K hq' hg hy
  have k1 := V_I (Ax := Ax) K hq' hg hy (C := C ⋏ Val K q g y) ⟨oC, o1⟩ fun x hx => by exact by5 F0.cc [k x hx, V_at (Ax := Ax) K hq hg hy hx]
  have k2 := V_I (Ax := Ax) K hq hg hy (C := C ⋏ Val K q' g y) ⟨oC, o2⟩ fun x hx => by exact by5 F0.cc [k x hx, V_at (Ax := Ax) K hq' hg hy hx]
  exact by5 F0.cc [k1, k2]
omit [Prd t] in
theorem DDV_cong (hp : TY G (pushN (A2 s t) rnil) p) (hq : TY G (pushN (A2 s t) rnil) q) (hq' : TY G (pushN (A2 s t) rnil) q') (hy : G y = some t) (k : ∀ x, G x = some s → Pr G Ax (rat2 x y q ≡ᶠ rat2 x y q')) :
    Pr G Ax (rat y (DDV K p q) ≡ᶠ rat y (DDV K p q')) := by
  have o1 := qrat_ok hy (ty_DDV hp K hq); have o2 := qrat_ok hy (ty_DDV hp K hq')
  have c : ∀ g, G g = some s → Pr G Ax (Val K q g y ≡ᶠ Val K q' g y) := fun g hg => by
    have o := ok_Val K hq hg hy; have oo : OK G (Val K q g y ⊃ᶠ Val K q g y) := ⟨o, o⟩
    have j := V_cong (Ax := Ax) (K := K) hq hq' hg hy oo fun x hx => by exact by5 F0.cc [k x hx]
    exact by5 F0.cc [j]
  have k1 := DDV_E (Ax := Ax) K hp hq hy o2 fun g hg => by exact by5 F0.cc [c g hg, V_DDV (Ax := Ax) K hp hq' hy hg]
  have k2 := DDV_E (Ax := Ax) K hp hq' hy o1 fun g hg => by exact by5 F0.cc [c g hg, V_DDV (Ax := Ax) K hp hq hy hg]
  exact by5 F0.cc [k1, k2]
omit F0 in
theorem all_at' {p : RF} (hp : TY G (rpush t rnil) p) (hy : G y = some t) : Pr G Ax (.all t p ⊃ᶠ rat y p) := QTrace.inst (Ax := Ax) hy hp Prd.pr
/-- **∗30·42**: (y) . E!R‘y .⊃: (y) . R‘y = Q‘y .≡. R = Q. -/
theorem k30_42 (hf : TY G (pushN (A2 s t) rnil) f) (hf' : TY G (pushN (A2 s t) rnil) f') : Pr G Ax (.all t (EV K (isR K L f)) ⊃ᶠ (.all t (DDV K (isR K L f) (isR K L f')) ≡ᶠ eq2 K L f f')) := by
  have tr := ty_isR K L hf; have tr' := ty_isR K L hf'; have tD := ty_DDV tr K tr'
  have o1 : OK G (.all t (EV K (isR K L f))) := ⟨Prd.pr, ty_EV tr K⟩; have o2 : OK G (.all t (DDV K (isR K L f) (isR K L f'))) := ⟨Prd.pr, tD⟩; have o3 := ok_eq2 (G := G) K L hf hf'
  have k1 := eq2_I (Ax := Ax) K L hf hf' o2 fun x y hx hy => by
    exact by5 F0.cc [all_at' (Ax := Ax) tD hy, k14_21d (Ax := Ax) K tr tr' hy, k30_4 (Ax := Ax) K tr hx hy, k14_142 (Ax := Ax) K tr tr' hx hy, k30_4 (Ax := Ax) K tr' hx hy]
  have k2 := genC F0.rich Prd.pr (C := .all t (EV K (isR K L f)) ⋏ eq2 K L f f') ⟨o1, o3⟩ tD fun y hy => by
    have oD := qrat_ok hy tD
    have j := EV_E (Ax := Ax) K tr hy (C := eq2 K L f f' ⊃ᶠ rat y (DDV K (isR K L f) (isR K L f'))) ⟨o3, oD⟩ fun g hg => by
      exact by5 F0.cc [V_cong (Ax := Ax) (K := K) tr tr' hg hy o3 fun x hx => eq2_E K L hf hf' hx hy, V_DDV (Ax := Ax) K tr tr' hy hg]
    exact by5 F0.cc [j, all_at' (Ax := Ax) (ty_EV tr K) hy]
  exact by5 F0.cc [k1, k2]
omit [Prd t] in
theorem ty_deF (hq : TY G (pushN (A2 (cl (A1 a)) t) rnil) q) (hQ : TY G (rpush a (rpush t rnil)) Q) : TY G (rpush t rnil) (deF a q Q) := ⟨cl_pred PrA.pa, ty_the _ (q_swap hq), q_EqS (law_id _) PrA.pa (q_lift hQ _) (cv_typed _ _)⟩
omit [Prd t] in
theorem at_deF : rat y (deF a q Q) = deIs a (rat y q) (rapply (under (openA (free y))) Q) := by
  show RF.ex _ (rapply (under _) (the _ _) ⋏ rapply (under _) (EqS _ _ _ _)) = _
  rw [act_the _ (fun _ => rfl), apply_EqS (law_id _), under_cv', show rapply (under (openA (free y))) (exch q) = rat y q from ex_at y q]
  exact congrArg (fun w => RF.ex _ (the _ _ ⋏ EqS id (A1 a) w (cv (A1 a)))) (lift1_under _ _)
/-- [Q‘y] . R‘‘β = Q‘y is R_∈‘β = Q‘β, by ∗37·11. -/
theorem deF_DDV (hr : TY G (pushN (A2 a b) rnil) r) (hq : TY G (pushN (A2 (cl (A1 a)) (cl (A1 b))) rnil) q) (hy : G y = some (cl (A1 b))) :
    Pr G Ax (rat y (deF a q (imF b (gv (.tm b)) r)) ≡ᶠ rat y (DDV (.cs a) (rE a b r) q)) := by
  have tI := ty_imF (G := G) (ty_gv (.tm b) rnil) hr; have R := rER (Ax := Ax) hr; have c := im_cla (Ax := Ax) (K := .tm a) (nmC hy) (relT hr)
  have o1 := qrat_ok hy (ty_deF hq tI); have o2 := qrat_ok hy (ty_DDV R.ty (.cs a) hq)
  rw [at_deF, at_imF (ty_gv (.tm b) rnil) hr hy, at_gv] at *
  have k2 := DDV_E (Ax := Ax) (.cs a) R.ty hq hy o1 fun g hg => by exact by5 F0.cc [V_re (Ax := Ax) hr hg hy, V_isDe (Ax := Ax) hq c.ty hy hg]
  have k1 : Pr G Ax (deIs a (rat y q) (im b (nm b y) r) ⊃ᶠ rat y (DDV (.cs a) (rE a b r) q)) := by
    have t2 := q_visV (G := G) (law_id (A1 a)) (B := rnil) c.ty
    refine exE F0.rich (cl_pred PrA.pa) o2 (u := the (.cs a) (rat y q) ⋏ visV id (A1 a) (im b (nm b y) r)) ⟨ty_the _ (ty_at2 hq hy), t2⟩ fun g hg => ?_
    show Pr G Ax (rat g (the (.cs a) (rat y q)) ⋏ rat g (visV id (A1 a) (im b (nm b y) r)) ⊃ᶠ _)
    rw [Val_eq]
    have i := QTrace.exI (Ax := Ax) hg (u := the (.cs a) (rat y q) ⋏ visV id (A1 a) (im b (nm b y) r)) ⟨ty_the _ (ty_at2 hq hy), t2⟩ (cl_pred PrA.pa)
    have i : Pr G Ax (rat g (the (.cs a) (rat y q)) ⋏ rat g (visV id (A1 a) (im b (nm b y) r)) ⊃ᶠ deIs a (rat y q) (im b (nm b y) r)) := i
    rw [Val_eq] at i
    exact by5 F0.cc [i, V_re (Ax := Ax) hr hg hy, V_isDe (Ax := Ax) hq c.ty hy hg, V_DDV (Ax := Ax) (.cs a) R.ty hq hy hg]
  exact by5 F0.cc [k1, k2]
/-- **∗37·12**: (β) . R‘‘β = Q‘β .≡. R_∈ = Q [∗30·42 . ∗37·111·11]. -/
theorem k37_12 (hr : TY G (pushN (A2 a b) rnil) r) (hf : TY G (pushN (A2 (cl (A1 a)) (cl (A1 b))) rnil) f) :
    Pr G Ax (.all (cl (A1 b)) (deF a (isR (.cs a) (.cs b) f) (imF b (gv (.tm b)) r)) ≡ᶠ eq2 (.cs a) (.cs b) (reF a b r) f) := by
  have tq := ty_isR (.cs a) (.cs b) hf; have R := rER (Ax := Ax) hr
  have l1 : Pr G Ax (.all (cl (A1 b)) (EV (.cs a) (rE a b r))) := gen0 F0.rich (cl_pred PrA.pa) fun y hy => k37_111 hr hy
  have l2 := all_iff (Ax := Ax) F0.rich F0.cc (cl_pred PrA.pa) (ty_deF tq (ty_imF (ty_gv (.tm b) rnil) hr)) (ty_DDV R.ty (.cs a) tq) fun y hy => deF_DDV hr tq hy
  exact by5 F0.cc [l1, l2, k30_42 (Ax := Ax) (K := .cs a) (L := .cs b) (ty_reF hr) hf]
/-- α = K .≡. α = K′, if K = K′. -/
theorem eq1_put (hx : G x = some (cl (A1 a))) (hp : TY G (rpush a rnil) p) (hq : TY G (rpush a rnil) q) : Pr G Ax (eq1 (.tm a) p q ⊃ᶠ (eq1 (.tm a) (lett (A1 a) x) p ≡ᶠ eq1 (.tm a) (lett (A1 a) x) q)) := by
  have lx := q_lett (as := A1 a) hx; have o := ok_eq1 (G := G) (.tm a) hp hq
  have o1 := ok_eq1 (G := G) (.tm a) lx hp; have o2 := ok_eq1 (G := G) (.tm a) lx hq
  have k1 := eq1_I (Ax := Ax) (.tm a) lx hq (C := eq1 (.tm a) p q ⋏ eq1 (.tm a) (lett (A1 a) x) p) ⟨o, o1⟩ fun z hz => by exact by5 F0.cc [eq1_E (Ax := Ax) (.tm a) hp hq hz, eq1_E (Ax := Ax) (.tm a) lx hp hz]
  have k2 := eq1_I (Ax := Ax) (.tm a) lx hp (C := eq1 (.tm a) p q ⋏ eq1 (.tm a) (lett (A1 a) x) q) ⟨o, o2⟩ fun z hz => by exact by5 F0.cc [eq1_E (Ax := Ax) (.tm a) hp hq hz, eq1_E (Ax := Ax) (.tm a) lx hq hz]
  exact by5 F0.cc [k1, k2]
/-- **∗37·13** with "xPy" by ∗21·08. -/
theorem k37_13r (hφ : Cla G Ax L φ) (hf : TY G (pushN (A2 s t) rnil) f) (hf' : TY G (pushN (A2 s t) rnil) f') : Pr G Ax (eq2 K L f f' ⊃ᶠ eq1 K (im t φ (isR K L f)) (im t φ (isR K L f'))) := by
  have oH := ok_eq2 (G := G) K L hf hf'; have R : Rela G Ax K L (isR K L f) := ⟨ty_isR K L hf, isR_ext K L hf⟩; have R' : Rela G Ax K L (isR K L f') := ⟨ty_isR K L hf', isR_ext K L hf'⟩
  refine clsEq (im_cla hφ R) (im_cla hφ R') oH fun x hx => ?_
  rw [at_im hφ.ty, at_im hφ.ty]
  exact im_iffC hφ.ty R.ty R'.ty hx oH fun y hy => by
    have o := qrat_ok hy hφ.ty; exact by5 F0.cc [eq2_E (Ax := Ax) K L hf hf' hx hy]
/-- **∗37·131**: P = Q .⊃. P_∈ = Q_∈. -/
theorem k37_131 (hf : TY G (pushN (A2 a b) rnil) f) (hf' : TY G (pushN (A2 a b) rnil) f') : Pr G Ax (eq2 (.tm a) (.tm b) f f' ⊃ᶠ eq2 (.cs a) (.cs b) (reF a b (isR (.tm a) (.tm b) f)) (reF a b (isR (.tm a) (.tm b) f'))) := by
  have t1 := ty_isR (.tm a) (.tm b) hf; have t2 := ty_isR (.tm a) (.tm b) hf'
  refine eq2_I (.cs a) (.cs b) (ty_reF t1) (ty_reF t2) (ok_eq2 _ _ hf hf') fun x y hx hy => ?_
  exact by5 F0.cc [k37_13r (Ax := Ax) (K := .tm a) (L := .tm b) (nmC hy) hf hf', eq1_put (Ax := Ax) hx (im_cla (Ax := Ax) (nmC hy) (relT t1)).ty (im_cla (Ax := Ax) (nmC hy) (relT t2)).ty, k37_101 (Ax := Ax) t1 hx hy, k37_101 (Ax := Ax) t2 hx hy]
/-- **∗37·14**: P = Q .≡. P_∈ = Q_∈. -/
theorem k37_14 (hf : TY G (pushN (A2 a b) rnil) f) (hf' : TY G (pushN (A2 a b) rnil) f') : Pr G Ax (eq2 (.tm a) (.tm b) f f' ≡ᶠ eq2 (.cs a) (.cs b) (reF a b (isR (.tm a) (.tm b) f)) (reF a b (isR (.tm a) (.tm b) f'))) := by
  have t1 := ty_isR (.tm a) (.tm b) hf; have t2 := ty_isR (.tm a) (.tm b) hf'
  have oH := ok_eq2 (G := G) (.cs a) (.cs b) (ty_reF t1) (ty_reF t2)
  -- (1): ∗13·183 . ∗37·1 . ∗20·15 . ∗10·1 at ẑ(z = w) . ∗20·3 . ∗13·195
  have l1 := eq2_I (Ax := Ax) (.tm a) (.tm b) hf hf' oH fun x w hx hw => by
    have ts : TY G (rpush b rnil) (identT b (bound 0) (free w)) := q_ident Prd.pr (.idx rfl) (.var hw)
    have o1 := ok2 t1 hx hw; have o2 := ok2 t2 hx hw
    refine has_name (.tm b) ts ⟨oH, ⟨o1, o2⟩, o2, o1⟩ fun y hy => ?_
    have oy := ok_eq1 (G := G) (.tm b) (q_lett (as := A1 b) hy) ts
    have one : ∀ {r : RF}, TY G (pushN (A2 a b) rnil) r → Pr G Ax (eq1 (.tm b) (lett (A1 b) y) (identT b (bound 0) (free w)) ⊃ᶠ (Im b (nm b y) r x ≡ᶠ rat2 x w r)) := fun {r} hr => by
      have o3 := ok2 hr hx hw; have oI := ok_Im hx (nmC (Ax := Ax) hy).ty hr
      have m : ∀ z, G z = some b → Pr G Ax (eq1 (.tm b) (lett (A1 b) y) (identT b (bound 0) (free w)) ⊃ᶠ (rat z (nm b y) ≡ᶠ Eqn (.tm b) z w)) := fun z hz => by
        have k := isM_3 (Ax := Ax) (.tm b) ts (Exl_tm ts) hz
        rw [show rat z (identT b (bound 0) (free w)) = Eqn (.tm b) z w from by rw [Eqn_tm]; show rapply _ _ = _; rw [r_ident]; rfl] at k
        exact by5 F0.cc [k, eq1_E (Ax := Ax) (.tm b) (q_lett (as := A1 b) hy) ts hz]
      have j1 := Im_E (Ax := Ax) hx (nmC (Ax := Ax) hy).ty hr F0.rich (C := eq1 (.tm b) (lett (A1 b) y) (identT b (bound 0) (free w)) ⊃ᶠ rat2 x w r) ⟨oy, o3⟩ fun z hz => by
        exact by5 F0.cc [m z hz, (relT (Ax := Ax) hr).ex.2 x z w hx hz hw]
      exact by5 F0.cc [j1, m w hw, Eqn_refl (Ax := Ax) (.tm b) hw, Im_I (Ax := Ax) hx (nmC (Ax := Ax) hy).ty hr hw]
    have c1 := im_cla (Ax := Ax) (nmC hy) (relT t1); have c2 := im_cla (Ax := Ax) (nmC hy) (relT t2)
    have k := has_name (Ax := Ax) (.tm a) c1.ty (C := eq2 (.cs a) (.cs b) (reF a b (isR (.tm a) (.tm b) f)) (reF a b (isR (.tm a) (.tm b) f')) ⊃ᶠ (rat x (isM (.tm a) (im b (nm b y) (isR (.tm a) (.tm b) f))) ≡ᶠ rat x (isM (.tm a) (im b (nm b y) (isR (.tm a) (.tm b) f'))))) (by
        have a1 := qrat_ok hx (ty_isM (.tm a) c1.ty); have a2 := qrat_ok hx (ty_isM (.tm a) c2.ty); exact ⟨oH, ⟨a1, a2⟩, a2, a1⟩) fun g hg => by
      exact by5 F0.cc [k37_101 (Ax := Ax) t1 hg hy, k37_101 (Ax := Ax) t2 hg hy, eq2_E (Ax := Ax) (.cs a) (.cs b) (ty_reF t1) (ty_reF t2) hg hy, eq1_E (Ax := Ax) (.tm a) (q_lett (as := A1 a) hg) c1.ty hx, eq1_E (Ax := Ax) (.tm a) (q_lett (as := A1 a) hg) c2.ty hx]
    exact by5 F0.cc [k, one t1, one t2, k37_1 (Ax := Ax) (K := .tm a) (nmC hy) (relT t1) hx, k37_1 (Ax := Ax) (K := .tm a) (nmC hy) (relT t2) hx]
  exact by5 F0.cc [l1, k37_131 (Ax := Ax) hf hf'] -- (2) . ∗37·131
/-! ### ∗37·34 -/
/-- (P | Q)_∈‘γ = P_∈‘Q_∈‘γ, line (1) of ∗37·34. -/
theorem l37_34 (hp : TY G (pushN (A2 a b) rnil) p) (hq : TY G (pushN (A2 b c) rnil) q) (hz : G z = some (cl (A1 c))) :
    Pr G Ax (rat z (DDV (.cs a) (rE a c (prd b p q)) (cmp (.cs b) (rE a b p) (rE b c q)))) := by
  have hP := ty_prd hp hq; have Rp := rER (Ax := Ax) hp; have Rq := rER (Ax := Ax) hq; have RP := rER (Ax := Ax) hP; have tc := ty_cmp Rp.ty (.cs b) Rq.ty
  have c1 := im_cla (Ax := Ax) (K := .tm b) (nmC hz) (relT hq); have c2 := im_cla (Ax := Ax) (K := .tm a) (mCla c1) (relT hp); have c3 := im_cla (Ax := Ax) (K := .tm a) (nmC hz) (relT hP)
  have oD := qrat_ok hz (ty_DDV RP.ty (.cs a) tc)
  refine has_name (.tm b) c1.ty oD fun h hh => ?_
  have ch := im_cla (Ax := Ax) (K := .tm a) (nmC hh) (relT hp)
  have oh := ok_eq1 (G := G) (.tm b) (q_lett (as := A1 b) hh) c1.ty
  refine has_name (.tm a) ch.ty ⟨oh, oD⟩ fun g hg => ?_
  have lg := q_lett (as := A1 a) hg
  have og := ok_eq1 (G := G) (.tm a) lg ch.ty
  -- ∗37·11·33·11
  have e1 : Pr G Ax (eq1 (.tm b) (lett (A1 b) h) (im c (nm c z) q) ⋏ eq1 (.tm a) (lett (A1 a) g) (im b (nm b h) p) ⊃ᶠ eq1 (.tm a) (lett (A1 a) g) (im c (nm c z) (prd b p q))) := eq1_I (.tm a) lg c3.ty ⟨oh, og⟩ fun x hx => by
    have e : Pr G Ax (eq1 (.tm b) (lett (A1 b) h) (im c (nm c z) q) ⊃ᶠ (Im b (nm b h) p x ≡ᶠ Im b (isM (.tm b) (im c (nm c z) q)) p x)) := Im_iffK (nmC (Ax := Ax) hh).ty (mCla c1).ty hp hx oh fun y hy => by
      have o := ok2 hp hx hy; exact by5 F0.cc [eq1_E (Ax := Ax) (.tm b) (q_lett (as := A1 b) hh) c1.ty hy]
    exact by5 F0.cc [eq1_E (Ax := Ax) (.tm a) lg ch.ty hx, k37_1 (Ax := Ax) (K := .tm a) (nmC hh) (relT hp) hx, k37_1 (Ax := Ax) (K := .tm a) (mCla c1) (relT hp) hx, e, k37_33 (Ax := Ax) (K := .tm a) (nmC hz) (relT hp) (relT hq) hx]
  have ov := ok_Val (.cs b) Rq.ty hh hz; have ow := ok_Val (.cs a) Rp.ty hg hh
  have e2 := V_I (Ax := Ax) (.cs a) tc hg hz (C := Val (.cs b) (rE b c q) h z ⋏ Val (.cs a) (rE a b p) g h) ⟨ov, ow⟩ fun x hx => by
    exact by5 F0.cc [cmp_V (Ax := Ax) (.cs b) Rp.ty (fun y y' hy hy' => Rp.ex.2 x y y' hx hy hy') Rq.ty hx hz hh, V_at (Ax := Ax) (.cs a) Rp.ty hg hh hx]
  exact by5 F0.cc [e1, e2, V_re (Ax := Ax) hq hh hz, V_re (Ax := Ax) hp hg hh, V_re (Ax := Ax) hP hg hz, V_DDV (Ax := Ax) (.cs a) RP.ty tc hz hg]
/-- **∗37·34**: (P | Q)_∈ = P_∈ | Q_∈. -/
theorem k37_34 (hp : TY G (pushN (A2 a b) rnil) p) (hq : TY G (pushN (A2 b c) rnil) q) : Pr G Ax (eq2 (.cs a) (.cs c) (reF a c (prd b p q)) (prd (cl (A1 b)) (rE a b p) (rE b c q))) := by
  have hP := ty_prd hp hq; have Rp := rER (Ax := Ax) hp; have Rq := rER (Ax := Ax) hq; have RP := rER (Ax := Ax) hP; have tc := ty_cmp Rp.ty (.cs b) Rq.ty; have R2 := prdR Rp Rq
  have l2 : Pr G Ax (.all (cl (A1 c)) (DDV (.cs a) (rE a c (prd b p q)) (cmp (.cs b) (rE a b p) (rE b c q)))) := gen0 F0.rich (cl_pred PrA.pa) fun z hz => l37_34 hp hq hz -- ∗10·11
  have o : OK G (.all (cl (A1 c)) (DDV (.cs a) (rE a c (prd b p q)) (cmp (.cs b) (rE a b p) (rE b c q)))) := ⟨cl_pred PrA.pa, ty_DDV RP.ty _ tc⟩
  have k := eq2_I (Ax := Ax) (.cs a) (.cs c) (ty_reF hP) R2.ty o fun x z hx hz => by -- ∗34·42
    exact by5 F0.cc [all_at' (Ax := Ax) (ty_DDV RP.ty (.cs a) tc) hz, k34_42 (Ax := Ax) (.cs a) (.cs b) Rp.ty Rp.ex Rq.ty RP.ty hx hz, isR_3 (Ax := Ax) (.cs a) (.cs c) R2.ty R2.ex hx hz]
  exact .mp l2 k
/-- α = R‘‘β for relations that are the same at every x and y. -/
theorem reF_cong (hr : TY G (pushN (A2 a b) rnil) r) (hr' : TY G (pushN (A2 a b) rnil) r') (k : ∀ x y, G x = some a → G y = some b → Pr G Ax (rat2 x y r ≡ᶠ rat2 x y r')) :
    ∀ x y, G x = some (cl (A1 a)) → G y = some (cl (A1 b)) → Pr G Ax (rat2 x y (rE a b r) ≡ᶠ rat2 x y (rE a b r')) := fun x y hx hy => by
  have c := im_cla (Ax := Ax) (K := .tm a) (nmC hy) (relT hr); have c' := im_cla (Ax := Ax) (K := .tm a) (nmC hy) (relT hr')
  have e : Pr G Ax (eq1 (.tm a) (im b (nm b y) r) (im b (nm b y) r')) := by
    have o := ok_eq1 (G := G) (.tm a) c.ty c.ty; have oo : OK G (eq1 (.tm a) (im b (nm b y) r) (im b (nm b y) r) ⊃ᶠ eq1 (.tm a) (im b (nm b y) r) (im b (nm b y) r)) := ⟨o, o⟩
    have j := clsEq (Ax := Ax) c c' oo fun z hz => by
      rw [at_im (nmC (Ax := Ax) hy).ty, at_im (nmC (Ax := Ax) hy).ty]
      exact im_iffC (nmC (Ax := Ax) hy).ty hr hr' hz oo fun w hw => by
        have o := qrat_ok hw (nmC (Ax := Ax) hy).ty; exact by5 F0.cc [k z w hz hw]
    exact by5 F0.cc [j]
  exact by5 F0.cc [e, eq1_put (Ax := Ax) hx c.ty c'.ty, k37_101 (Ax := Ax) hr hx hy, k37_101 (Ax := Ax) hr' hx hy]
/-! ### ∗37·351 to ·355: "xP(Q‘‘α)" is "xP(Q_∈‘α)" -/
omit [Prd s] in
theorem ty_pQ (hp : TY G (pushN (A2 s (cl (A1 b))) rnil) p) (hq : TY G (pushN (A2 b c) rnil) q) : TY G (pushN (A2 s (cl (A1 c))) rnil) (pQ b c p q) :=
  q_Cl0 PrA.pa (ty_imF (ty_gv (.tm c) _) hq) (ty_put2 hp (.idx rfl) (.idx rfl))
omit [Prd b] [Prd s] in
theorem pQ_at (hp : TY G (pushN (A2 s (cl (A1 b))) rnil) p) (hq : TY G (pushN (A2 b c) rnil) q) (hz : G z = some (cl (A1 c))) : rat2 x z (pQ b c p q) = Cl0 (A1 b) (im c (nm c z) q) (atx x p) := by
  show rapply _ (rapply _ (Cl0 _ _ _)) = _
  rw [apply_Cl0, apply_Cl0, put2_act (fun _ => rfl), put2_act (fun _ => rfl)]
  refine (congrArg (fun w => Cl0 (A1 b) w _) ?_).trans (congrArg (Cl0 (A1 b) _) (show atx x p = _ from act2 hp fun _ => rfl).symm)
  show rapply (under _) (rapply (under (under _)) (imF c (gv (.tm c)) q)) = _
  rw [fix2 (a := cl (A1 c)) (b := b) (ty_imF (ty_gv (.tm c) rnil) hq) (fun _ => rfl) rfl rfl, at_imF (ty_gv (.tm c) rnil) hq hz, at_gv]
omit [Prd s] in
theorem pQ_cmp (hp : Rela G Ax K (.cs b) p) (hq : TY G (pushN (A2 b c) rnil) q) (hx : G x = some s) (hz : G z = some (cl (A1 c))) : Pr G Ax (rat2 x z (pQ b c p q) ≡ᶠ rat2 x z (cmp (.cs b) p (rE b c q))) := by
  have Rq := rER (Ax := Ax) hq; have c1 := im_cla (Ax := Ax) (K := .tm b) (nmC hz) (relT hq); have tc := ty_cmp hp.ty (.cs b) Rq.ty
  have o1 := ok2 (ty_pQ hp.ty hq) hx hz; have o2 := ok2 tc hx hz
  refine has_name (.tm b) c1.ty ⟨⟨o1, o2⟩, o2, o1⟩ fun h hh => ?_
  have lh := q_lett (as := A1 b) hh; have tp := q_at hp.ty hx
  have e1 : Pr G Ax (eq1 (.tm b) (lett (A1 b) h) (im c (nm c z) q) ≡ᶠ Coex (A1 b) (lett (A1 b) h) (im c (nm c z) q)) := eqS_co (Lid Ax) lh c1.ty (red_predicative PrA.pa F0.rich F0.cc hh)
  have e2 : Pr G Ax (Coex (A1 b) (lett (A1 b) h) (im c (nm c z) q) ⊃ᶠ (Cl0 (A1 b) (lett (A1 b) h) (atx x p) ≡ᶠ Cl0 (A1 b) (im c (nm c z) q) (atx x p))) := p20_11 F0.rich F0.cc PrA.pa lh c1.ty tp
  have e3 : Pr G Ax (Cl0 (A1 b) (lett (A1 b) h) (atx x p) ≡ᶠ rat2 x h p) := cl0_ext tp (fun y y' hy hy' => hp.ex.2 x y y' hx hy hy') hh
  rw [pQ_at hp.ty hq hz]
  exact by5 F0.cc [e1, e2, e3, V_re (Ax := Ax) hq hh hz, cmp_V (Ax := Ax) (.cs b) hp.ty (fun y y' hy hy' => hp.ex.2 x y y' hx hy hy') Rq.ty hx hz hh]
/-- What holds of all α if the same is said of them. -/
theorem all_cong {p q : RF} (hp : TY G (rpush t rnil) p) (hq : TY G (rpush t rnil) q) (k : ∀ y, G y = some t → Pr G Ax (rat y p ≡ᶠ rat y q)) : Pr G Ax (.all t p ≡ᶠ .all t q) := all_iff F0.rich F0.cc Prd.pr hp hq k
/-- **∗37·351**: (α) . R‘α = P‘Q‘‘α .⊃. (κ) . R‘‘κ = P‘‘Q‘‘‘κ [∗37·35 Q_∈/Q . ∗37·11]. -/
theorem k37_351 (hr : Rela G Ax K (.cs c) r) (hp : Rela G Ax K (.cs b) p) (hq : TY G (pushN (A2 b c) rnil) q) : Pr G Ax (.all (cl (A1 c)) (DDV K r (pQ b c p q)) ⊃ᶠ q35 K (.cs b) (.cs c) r p (rE b c q)) := by
  have Rq := rER (Ax := Ax) hq; have tc := ty_cmp hp.ty (.cs b) Rq.ty
  have e := all_cong (Ax := Ax) (ty_DDV hr.ty K (ty_pQ hp.ty hq)) (ty_DDV hr.ty K tc) fun y hy => DDV_cong hr.ty (ty_pQ hp.ty hq) tc hy fun x hx => pQ_cmp hp hq hx hy
  exact by5 F0.cc [e, k37_35g (Ax := Ax) hr hp Rq]
/-- **∗37·352**: (α) . R‘‘α = P‘Q‘‘α .⊃. (κ) . R‘‘‘κ = P‘‘Q‘‘‘κ [∗37·351 R_∈/R . ∗37·11]. -/
theorem k37_352 (hr : TY G (pushN (A2 a c) rnil) r) (hp : Rela G Ax (.cs a) (.cs b) p) (hq : TY G (pushN (A2 b c) rnil) q) :
    Pr G Ax (.all (cl (A1 c)) (deF a (pQ b c p q) (imF c (gv (.tm c)) r)) ⊃ᶠ q35 (.cs a) (.cs b) (.cs c) (rE a c r) p (rE b c q)) := by
  have R := rER (Ax := Ax) hr; have t := ty_pQ hp.ty hq
  have e := all_cong (Ax := Ax) (ty_deF t (ty_imF (ty_gv (.tm c) rnil) hr)) (ty_DDV R.ty (.cs a) t) fun y hy => deF_DDV hr t hy
  exact by5 F0.cc [e, k37_351 (Ax := Ax) R hp hq]
/-- **∗37·354**: (α) . R‘S‘α = P‘Q‘‘α .⊃. (κ) . R‘‘S‘‘κ = P‘‘Q‘‘‘κ [∗37·353 Q_∈/Q]. -/
theorem k37_354 (hr : Rela G Ax K N r) (hw : Rela G Ax N (.cs c) w) (hp : Rela G Ax K (.cs b) p) (hq : TY G (pushN (A2 b c) rnil) q) :
    Pr G Ax (.all (cl (A1 c)) (DDV K (cmp N r w) (pQ b c p q)) ⊃ᶠ q353 K (.cs b) (.cs c) N r w p (rE b c q)) := by
  have Rq := rER (Ax := Ax) hq; have tc := ty_cmp hp.ty (.cs b) Rq.ty; have tr := ty_cmp hr.ty N hw.ty
  have e := all_cong (Ax := Ax) (ty_DDV tr K (ty_pQ hp.ty hq)) (ty_DDV tr K tc) fun y hy => DDV_cong tr (ty_pQ hp.ty hq) tc hy fun x hx => pQ_cmp hp hq hx hy
  exact by5 F0.cc [e, k37_353g (Ax := Ax) hr hw hp Rq]
omit [Prd t] in
theorem ty_DVV (hp : TY G (pushN (A2 s t) rnil) p) (hψ : TY G (pushN (A2 s t) rnil) ψ) : TY G (rpush t rnil) (DVV K p ψ) := ⟨Prd.pr, ty_the K (q_swap hp), q_swap hψ⟩
omit [Prd s] in
theorem at_DVV (y : Nat) : rat y (DVV K p ψ) = .ex s (the K (rat y p) ⋏ rat y ψ) := by
  show RF.ex _ (rapply (under _) (the _ _) ⋏ rapply (under _) (exch ψ)) = _
  rw [act_the _ (fun _ => rfl), show rapply (under (openA (free y))) (exch p) = rat y p from ex_at y p, show rapply (under (openA (free y))) (exch ψ) = rat y ψ from ex_at y ψ]
/-- **∗37·355**: (z) . R‘S‘z = P‘‘Q‘z .⊃. (γ) . R‘‘S‘‘γ = P‘‘‘Q‘‘γ [∗37·353 P_∈/P]. The scope of Q‘z is the equation "R‘S‘z = P‘‘Q‘z". -/
theorem k37_355 (hr : Rela G Ax (.cs a) N r) (hw : Rela G Ax N M w) (hp : TY G (pushN (A2 a b) rnil) p) (hq : Rela G Ax (.cs b) M q) :
    Pr G Ax (.all u (DVV (.cs a) (cmp N r w) (cmp (.cs b) (reF a b p) q)) ⊃ᶠ q353 (.cs a) (.cs b) M N r w (rE a b p) q) := by
  have Rp := rER (Ax := Ax) hp; have tr := ty_cmp hr.ty N hw.ty; have tc := ty_cmp Rp.ty (.cs b) hq.ty; have t0 := ty_reF hp; have tc0 := ty_cmp t0 (.cs b) hq.ty
  have t1 := ty_DVV (K := .cs a) tr tc0; have t2 := ty_DDV tr (.cs a) tc
  have e : Pr G Ax (.all u (DVV (.cs a) (cmp N r w) (cmp (.cs b) (reF a b p) q)) ⊃ᶠ .all u (DDV (.cs a) (cmp N r w) (cmp (.cs b) (rE a b p) q))) := genC F0.rich Prd.pr ⟨Prd.pr, t1⟩ t2 fun z hz => by
    have o := qrat_ok hz t2
    have j : Pr G Ax (rat z (DVV (.cs a) (cmp N r w) (cmp (.cs b) (reF a b p) q)) ⊃ᶠ rat z (DDV (.cs a) (cmp N r w) (cmp (.cs b) (rE a b p) q))) := by
      rw [at_DVV]
      refine exE F0.rich (cl_pred PrA.pa) o (u := the (.cs a) (rat z (cmp N r w)) ⋏ rat z (cmp (.cs b) (reF a b p) q)) ⟨ty_the _ (ty_at2 tr hz), ty_at2 tc0 hz⟩ fun g hg => ?_
      show Pr G Ax (rat g (the (.cs a) (rat z (cmp N r w))) ⋏ rat g (rat z (cmp (.cs b) (reF a b p) q)) ⊃ᶠ _)
      rw [Val_eq, open_swap, at_cmp (.cs b) t0 hq.ty]
      have ov := ok_Val (.cs a) tr hg hz
      have i := exE (Ax := Ax) F0.rich (cl_pred PrA.pa) (C := Val (.cs a) (cmp N r w) g z ⊃ᶠ rat z (DDV (.cs a) (cmp N r w) (cmp (.cs b) (rE a b p) q))) ⟨ov, o⟩ (u := the (.cs b) (rat z q) ⋏ atx g (reF a b p)) ⟨ty_the _ (ty_at2 hq.ty hz), q_at t0 hg⟩ fun h hh => by
        show Pr G Ax (rat h (the (.cs b) (rat z q)) ⋏ rat2 g h (reF a b p) ⊃ᶠ _)
        rw [Val_eq, reF_at hp hh]
        have ch := im_cla (Ax := Ax) (K := .tm a) (nmC hh) (relT hp); have oh := ok_eq1 (G := G) (.tm a) (q_lett (as := A1 a) hg) ch.ty; have ow := ok_Val (.cs b) hq.ty hh hz
        have m := V_I (Ax := Ax) (.cs a) tc hg hz (C := Val (.cs b) q h z ⋏ eq1 (.tm a) (lett (A1 a) g) (im b (nm b h) p)) ⟨ow, oh⟩ fun x hx => by
          exact by5 F0.cc [cmp_V (Ax := Ax) (.cs b) Rp.ty (fun y y' hy hy' => Rp.ex.2 x y y' hx hy hy') hq.ty hx hz hh, k37_101 (Ax := Ax) hp hx hh, eqR1 (Ax := Ax) hg hx ch.ty]
        exact by5 F0.cc [m, V_DDV (Ax := Ax) (.cs a) tr tc hz hg]
      exact by5 F0.cc [i]
    exact by5 F0.cc [j, all_at' (Ax := Ax) t1 hz]
  exact by5 F0.cc [e, k37_353g (Ax := Ax) hr hw Rp hq]
/-! ### ∗37·47, ·5 -/
/-- (1) of ∗37·47: ∃!α .≡. ∃!R‘‘‘α [∗37·45·111 . (∗37·04)]. -/
theorem k37_47 (hr : TY G (pushN (A2 a b) rnil) r) (κ : Kls G (A1 (cl (A1 b)))) : Pr G Ax (.ex (cl (A1 b)) (isM (.cs b) κ.f) ≡ᶠ .ex (cl (A1 a)) (isM (.cs a) (im (cl (A1 b)) (isM (.cs b) κ.f) (rE a b r)))) := by
  have l1 : Pr G Ax (.all (cl (A1 b)) (EV (.cs a) (rE a b r))) := gen0 F0.rich (cl_pred PrA.pa) fun y hy => k37_111 hr hy
  exact by5 F0.cc [l1, k37_45 (Ax := Ax) (claM (.cs b) κ) (rER (Ax := Ax) hr)]
/-- "(κ) . R‘‘κ = Q‘‘κ". -/
def q5 (K : Kd s) (M : Kd u) (r q : RF) : RF := .all (cl (A1 u)) (EqS (op1 K) (A1 s) (imF u (gv M) r) (imF u (gv M) q))
/-- **∗37·5**: (β) . P‘‘β = Q‘β .⊃. (κ) . P‘‘‘κ = Q‘‘κ. -/
theorem k37_5 (hr : TY G (pushN (A2 a b) rnil) r) (hf : TY G (pushN (A2 (cl (A1 a)) (cl (A1 b))) rnil) f) :
    Pr G Ax (.all (cl (A1 b)) (deF a (isR (.cs a) (.cs b) f) (imF b (gv (.tm b)) r)) ⊃ᶠ q5 (.cs a) (.cs b) (rE a b r) (isR (.cs a) (.cs b) f)) := by
  have tq := ty_isR (.cs a) (.cs b) hf; have R := rER (Ax := Ax) hr
  have o : OK G (.all (cl (A1 b)) (deF a (isR (.cs a) (.cs b) f) (imF b (gv (.tm b)) r))) := ⟨cl_pred PrA.pa, ty_deF tq (ty_imF (ty_gv (.tm b) rnil) hr)⟩
  refine genC F0.rich (cl_pred PrA.pa) o (q_EqS (law1 (.cs a)) PrA.pa (ty_imF (ty_gv (.cs b) _) R.ty) (ty_imF (ty_gv (.cs b) _) tq)) fun g hg => ?_
  show Pr G Ax (_ ⊃ᶠ rapply _ (EqS _ _ _ _))
  rw [apply_EqS (law1 (.cs a))]
  show Pr G Ax (_ ⊃ᶠ EqS _ _ (rapply (under (openA (free g))) (imF _ (gv (.cs b)) (rE a b r))) (rapply (under (openA (free g))) (imF _ (gv (.cs b)) (isR (.cs a) (.cs b) f))))
  rw [at_imF (ty_gv (.cs b) rnil) R.ty hg, at_imF (ty_gv (.cs b) rnil) tq hg, at_gv]
  have k : Pr G Ax (_ ⊃ᶠ EqS _ _ _ _) := k37_13r (Ax := Ax) (K := .cs a) (gvC (.cs b) hg) (ty_reF hr) hf
  exact by5 F0.cc [k, k37_12 (Ax := Ax) hr hf]
end Re
end M3

#print axioms M3.deF
#print axioms M3.q35
#print axioms M3.q353
#print axioms M3.pQ
#print axioms M3.DVV
#print axioms M3.ty_nest
#print axioms M3.at_nest
#print axioms M3.ty35
#print axioms M3.at35
#print axioms M3.k37_35g
#print axioms M3.ty353
#print axioms M3.k37_353g
#print axioms M3.V_cong
#print axioms M3.DDV_cong
#print axioms M3.all_at'
#print axioms M3.k30_42
#print axioms M3.ty_deF
#print axioms M3.at_deF
#print axioms M3.deF_DDV
#print axioms M3.k37_12
#print axioms M3.eq1_put
#print axioms M3.k37_13r
#print axioms M3.k37_131
#print axioms M3.k37_14
#print axioms M3.l37_34
#print axioms M3.k37_34
#print axioms M3.reF_cong
#print axioms M3.ty_pQ
#print axioms M3.pQ_at
#print axioms M3.pQ_cmp
#print axioms M3.all_cong
#print axioms M3.k37_351
#print axioms M3.k37_352
#print axioms M3.k37_354
#print axioms M3.ty_DVV
#print axioms M3.at_DVV
#print axioms M3.k37_355
#print axioms M3.k37_47
#print axioms M3.q5
#print axioms M3.k37_5
