import Research.M3.Star37De
/-
∗37, plural descriptive functions (pp. 293–310): E!!R‘‘β, for terms and for classes. ∗37·104, ·35, ·353, ·45 and ·6 to ·69.
Experimental, AI-drafted, provisional. What Codex reviewed, and what it did not: `handover/star37/ROUTES.md` §9. No existing file is changed.

`φ` is "y ∈ β" and `r` is "xRy", as functions; `K`, `L` say of what kind x and y are (`Star37Kd`). β may be given in any way: `Cla` asks only that "y ∈ β" is a function of y
that does not depend on how y is given, `Rel` the same of "xRy". `R‘‘β` is `im t φ r`, x̂{(∃y) . y ∈ β . xRy}: ∗37·01. The propositions as printed, for letters, are at the end of each section.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d s t u v : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-- "y ∈ β" and "xRy". -/
structure Cla (G : RCtx) (Ax : RF → Prop) (K : Kd s) (φ : RF) : Prop where
  ty : TY G (rpush s rnil) φ
  ex : Exl G Ax K φ
structure Rela (G : RCtx) (Ax : RF → Prop) (K : Kd s) (L : Kd t) (r : RF) : Prop where
  ty : TY G (pushN (A2 s t) rnil) r
  ex : Exl2 G Ax K L r
/-- **∗37·01**: R‘‘β = x̂{(∃y) . y ∈ β . xRy}. -/
def im (t : RTy) (φ r : RF) : RF := .ex t (φ ⋏ r)
/-- **∗37·05**: E!!R‘‘β .=: y ∈ β .⊃ᵧ. E!R‘y. -/
def EE (K : Kd s) (t : RTy) (φ r : RF) : RF := .all t (φ ⊃ᶠ EV K r)
/-- α ⊂ β, ∗22·01. -/
abbrev sb (s : RTy) (φ ψ : RF) : RF := .all s (φ ⊃ᶠ ψ)

section Kit
variable [F0 : Red12 G Ax] [Prd s] [Prd t] [Prd u] {φ ψ χ r q p C : RF} {x y z g : Nat} {K : Kd s} {L : Kd t} {M : Kd u}
theorem claM (K : Kd s) (α : Kls G (A1 s)) : Cla G Ax K (isM K α.f) := ⟨ty_isM K α.ty, isM_ext K α.ty⟩
theorem relR (K : Kd s) (L : Kd t) (R : Rl G s t) : Rela G Ax K L (isR K L R.f) := ⟨ty_isR K L R.ty, isR_ext K L R.ty⟩
theorem claT [Prd a] (h : TY G (rpush a rnil) φ) : Cla G Ax (.tm a) φ := ⟨h, Exl_tm h⟩
theorem relT [Prd a] [Prd b] (h : TY G (pushN (A2 a b) rnil) r) : Rela G Ax (.tm a) (.tm b) r := ⟨h, Exl2_tm1 h, Exl2_tm2 h⟩
theorem op1_same (K : Kd s) (h : TY G (rpush s rnil) φ) : Cla G Ax K (op1 K φ) := by
  refine ⟨(law1 K).ty (B := rnil) h, fun x y hx hy => ?_⟩
  exact by5 F0.cc [isM_ext (Ax := Ax) K h x y hx hy, r1 (Ax := Ax) K h hx, r1 (Ax := Ax) K h hy]
omit [Prd s] in
theorem ty_im (hφ : TY G (rpush t rnil) φ) (hr : TY G (pushN (A2 s t) rnil) r) : TY G (rpush s rnil) (im t φ r) := ⟨Prd.pr, q_more hφ _, hr⟩
omit [Prd t] in
theorem at_im (hφ : TY G (rpush t rnil) φ) (r : RF) (x : Nat) : rat x (im t φ r) = Im t φ r x := by
  show RF.ex t (rapply _ φ ⋏ _) = _; rw [fix1 hφ (fun _ => rfl) rfl]; rfl
omit [Prd s] in
theorem im_cla (hφ : Cla G Ax L φ) (hr : Rela G Ax K L r) : Cla G Ax K (im t φ r) := by
  refine ⟨ty_im hφ.ty hr.ty, fun x x' hx hx' => ?_⟩
  rw [at_im hφ.ty, at_im hφ.ty]
  exact ex_impC F0.rich F0.cc Prd.pr (ok_Eqn K hx hx') (u := φ ⋏ atx x r) (w := φ ⋏ atx x' r) ⟨hφ.ty, q_at hr.ty hx⟩ ⟨hφ.ty, q_at hr.ty hx'⟩ fun y hy => by
      have o := qrat_ok hy hφ.ty
      show Pr G Ax (_ ⊃ᶠ (rat y φ ⋏ rat2 x y r ⊃ᶠ rat y φ ⋏ rat2 x' y r))
      exact by5 F0.cc [hr.ex.1 x x' y hx hx' hy]
/-- **∗37·1**: x ∈ R‘‘β .≡. (∃y) . y ∈ β . xRy. -/
theorem k37_1 (hφ : Cla G Ax L φ) (hr : Rela G Ax K L r) (hx : G x = some s) : Pr G Ax (rat x (isM K (im t φ r)) ≡ᶠ Im t φ r x) := by
  have h := im_cla hφ hr; have k := isM_3 K h.ty h.ex hx; rwa [at_im hφ.ty] at k
omit [Prd t] in
theorem ty_EE (K : Kd s) (hφ : TY G (rpush t rnil) φ) (hr : TY G (pushN (A2 s t) rnil) r) : TY G (rpush t rnil) (φ ⊃ᶠ EV K r) := ⟨hφ, ty_EV hr K⟩
theorem ok_EE (K : Kd s) (hφ : TY G (rpush t rnil) φ) (hr : TY G (pushN (A2 s t) rnil) r) : OK G (EE K t φ r) := ⟨Prd.pr, ty_EE K hφ hr⟩
omit F0 in
theorem EE_at (K : Kd s) (hφ : TY G (rpush t rnil) φ) (hr : TY G (pushN (A2 s t) rnil) r) (hy : G y = some t) : Pr G Ax (EE K t φ r ⊃ᶠ (rat y φ ⊃ᶠ rat y (EV K r))) := QTrace.inst (Ax := Ax) hy (ty_EE K hφ hr) Prd.pr
omit F0 in
theorem all_at {p : RF} (hφ : TY G (rpush t rnil) φ) (hp : TY G (rpush t rnil) p) (hy : G y = some t) : Pr G Ax (.all t (φ ⊃ᶠ p) ⊃ᶠ (rat y φ ⊃ᶠ rat y p)) := QTrace.inst (Ax := Ax) hy (u := φ ⊃ᶠ p) ⟨hφ, hp⟩ Prd.pr
omit [Prd t] in
theorem eqV_cla (hr : TY G (pushN (A2 s t) rnil) r) : ∀ x x' y, G x = some s → G x' = some s → G y = some t → Pr G Ax (Eqn K x x' ⊃ᶠ (rat2 x y (eqV K r) ⊃ᶠ rat2 x' y (eqV K r))) := fun x x' y hx hx' hy => by
  have o1 := ok_Eqn K hx hx'; have o2 := ok2 (ty_eqV hr K) hx' hy
  have E := Exl_eqx (Ax := Ax) K hx
  have k : Pr G Ax (rat2 x y (eqV K r) ⊃ᶠ (Eqn K x x' ⊃ᶠ rat2 x' y (eqV K r))) := by
    rw [at_eqV K hr x y, ← at_DV K E.2.1 y]
    refine DV_E K hr E.2.1 hy ⟨o1, o2⟩ fun g hg => ?_
    rw [E.2.2]
    exact by5 F0.cc [V_eqV (Ax := Ax) K hr hx' hy hg, Eqn_symm (Ax := Ax) K hx hx', Eqn_trans (Ax := Ax) K hx' hx hg]
  exact by5 F0.cc [k]
/-- "(∃y) . y ∈ β . x = R‘y" does not depend on how x is given. -/
theorem imeq_cla (hφ : TY G (rpush t rnil) φ) (hr : TY G (pushN (A2 s t) rnil) r) : Cla G Ax K (im t φ (eqV K r)) := by
  have te := ty_eqV hr K
  refine ⟨ty_im hφ te, fun x x' hx hx' => ?_⟩
  rw [at_im hφ, at_im hφ]
  exact ex_impC F0.rich F0.cc Prd.pr (ok_Eqn K hx hx') (u := φ ⋏ atx x (eqV K r)) (w := φ ⋏ atx x' (eqV K r)) ⟨hφ, q_at te hx⟩ ⟨hφ, q_at te hx'⟩ fun y hy => by
    have o := qrat_ok hy hφ
    show Pr G Ax (_ ⊃ᶠ (rat y φ ⋏ rat2 x y (eqV K r) ⊃ᶠ rat y φ ⋏ rat2 x' y (eqV K r)))
    exact by5 F0.cc [eqV_cla (K := K) hr x x' y hx hx' hy]
omit [Prd s] in
/-- (∃y) . y ∈ β . f(x,y) .≡. (∃y) . y ∈ β . g(x,y), under a hypothesis: ∗10·281. -/
theorem im_iffC (hφ : TY G (rpush t rnil) φ) (hr : TY G (pushN (A2 s t) rnil) r) (hq : TY G (pushN (A2 s t) rnil) q) (hx : G x = some s) (oC : OK G C)
    (k : ∀ y, G y = some t → Pr G Ax (C ⊃ᶠ (rat y φ ⋏ rat2 x y r ≡ᶠ rat y φ ⋏ rat2 x y q))) : Pr G Ax (C ⊃ᶠ (Im t φ r x ≡ᶠ Im t φ q x)) :=
  ex_iffC F0.rich F0.cc Prd.pr oC (u := φ ⋏ atx x r) (w := φ ⋏ atx x q) ⟨hφ, q_at hr hx⟩ ⟨hφ, q_at hq hx⟩ k
/-- **∗20·43**, and **∗20·33**: Hp .⊃: x ∈ κ .≡ₓ. x ∈ λ gives Hp .⊃. κ = λ. -/
theorem clsEq (hφ : Cla G Ax K φ) (hψ : Cla G Ax K ψ) (oC : OK G C) (k : ∀ x, G x = some s → Pr G Ax (C ⊃ᶠ (rat x φ ≡ᶠ rat x ψ))) : Pr G Ax (C ⊃ᶠ eq1 K φ ψ) :=
  eq1_I K hφ.ty hψ.ty oC fun x hx => by5 F0.cc [k x hx, isM_3 K hφ.ty hφ.ex hx, isM_3 K hψ.ty hψ.ex hx]
end Kit

section Six
variable [F0 : Red12 G Ax] [Prd s] [Prd t] [Prd u] [Prd v] {φ ψ χ r q p w : RF} {x y z g : Nat} {K : Kd s} {L : Kd t} {M : Kd u}
/-- **∗37·6**: E!!R‘‘β .⊃. R‘‘β = x̂{(∃y) . y ∈ β . x = R‘y}. -/
theorem k37_6 (hφ : Cla G Ax L φ) (hr : Rela G Ax K L r) : Pr G Ax (EE K t φ r ⊃ᶠ eq1 K (im t φ r) (im t φ (eqV K r))) := by
  have oE := ok_EE K hφ.ty hr.ty; have te := ty_eqV hr.ty K
  refine clsEq (im_cla hφ hr) (imeq_cla hφ.ty hr.ty) oE fun x hx => ?_ -- ∗10·11·21 . ∗20·33
  rw [at_im hφ.ty, at_im hφ.ty]
  exact im_iffC hφ.ty hr.ty te hx oE fun y hy => by -- ∗10·281
    have o := qrat_ok hy hφ.ty
    exact by5 F0.cc [EE_at (Ax := Ax) K hφ.ty hr.ty hy, k30_4 (Ax := Ax) K hr.ty hx hy] -- ∗37·104 . ∗30·4 . ∗5·32
/-- **∗37·61**: E!!R‘‘β .⊃:. R‘‘β ⊂ α .≡: y ∈ β .⊃ᵧ. R‘y ∈ α. -/
theorem k37_63a (hφ : Cla G Ax L φ) (hr : Rela G Ax K L r) (hψ : Cla G Ax K ψ) : Pr G Ax (EE K t φ r ⊃ᶠ (sb s (isM K (im t φ r)) ψ ≡ᶠ .all t (φ ⊃ᶠ DV K r ψ))) := by
  have oE := ok_EE K hφ.ty hr.ty; have tI := im_cla hφ hr; have tm' := ty_isM K tI.ty; have tD := ty_DV hr.ty K hψ.ty
  have o1 : OK G (sb s (isM K (im t φ r)) ψ) := ⟨Prd.pr, tm', hψ.ty⟩
  have t2 : TY G (rpush t rnil) (φ ⊃ᶠ .all s (exch r ⊃ᶠ ψ)) := ⟨hφ.ty, Prd.pr, q_swap hr.ty, q_more hψ.ty _⟩
  have e2 : ∀ y, rat y (.all s (exch r ⊃ᶠ ψ)) = .all s (rat y r ⊃ᶠ ψ) := fun y => by
    show RF.all s (rapply _ (exch r) ⊃ᶠ rapply _ ψ) = _
    rw [fix1 hψ.ty (fun _ => rfl) rfl, show rapply (under (openA (free y))) (exch r) = rat y r from exch_at (a := s) r y]
  have o2 : OK G (.all t (φ ⊃ᶠ .all s (exch r ⊃ᶠ ψ))) := ⟨Prd.pr, t2⟩
  -- (1): ∗37·1 (·17) . ∗10·23 . ∗11·2·62
  have k1 : Pr G Ax (sb s (isM K (im t φ r)) ψ ⊃ᶠ .all t (φ ⊃ᶠ .all s (exch r ⊃ᶠ ψ))) := genC F0.rich Prd.pr o1 t2 fun y hy => by
    show Pr G Ax (_ ⊃ᶠ (rat y φ ⊃ᶠ rat y (.all s (exch r ⊃ᶠ ψ)))); rw [e2]
    have oy := qrat_ok hy hφ.ty; have oa : OK G (.all s (rat y r ⊃ᶠ ψ)) := ⟨Prd.pr, (ty_30_33 hr.ty hψ.ty hy).1⟩
    have j : Pr G Ax (sb s (isM K (im t φ r)) ψ ⋏ rat y φ ⊃ᶠ .all s (rat y r ⊃ᶠ ψ)) := genC F0.rich Prd.pr ⟨o1, oy⟩ (ty_30_33 hr.ty hψ.ty hy).1 fun x hx => by
      show Pr G Ax (_ ⊃ᶠ (rat x (rat y r) ⊃ᶠ rat x ψ)); rw [open_swap]
      exact by5 F0.cc [all_at (Ax := Ax) tm' hψ.ty hx, k37_1 (Ax := Ax) hφ hr hx, Im_I (Ax := Ax) hx hφ.ty hr.ty hy]
    exact by5 F0.cc [j]
  have k2 : Pr G Ax (.all t (φ ⊃ᶠ .all s (exch r ⊃ᶠ ψ)) ⊃ᶠ sb s (isM K (im t φ r)) ψ) := genC F0.rich Prd.pr o2 (u := isM K (im t φ r) ⊃ᶠ ψ) ⟨tm', hψ.ty⟩ fun x hx => by
    show Pr G Ax (_ ⊃ᶠ (rat x (isM K (im t φ r)) ⊃ᶠ rat x ψ))
    have ox := qrat_ok hx hψ.ty
    have j := Im_E (Ax := Ax) hx hφ.ty hr.ty F0.rich (C := .all t (φ ⊃ᶠ .all s (exch r ⊃ᶠ ψ)) ⊃ᶠ rat x ψ) ⟨o2, ox⟩ fun y hy => by
      have i := all_at (Ax := Ax) hφ.ty (p := .all s (exch r ⊃ᶠ ψ)) t2.2 hy
      rw [e2] at i
      have i2 : Pr G Ax (.all s (rat y r ⊃ᶠ ψ) ⊃ᶠ (rat x (rat y r) ⊃ᶠ rat x ψ)) := QTrace.inst (Ax := Ax) hx (ty_30_33 hr.ty hψ.ty hy).1 Prd.pr
      rw [open_swap] at i2
      have oy := qrat_ok hy hφ.ty; have o3 := ok2 hr.ty hx hy
      exact by5 F0.cc [i, i2]
    exact by5 F0.cc [j, k37_1 (Ax := Ax) hφ hr hx]
  -- (2): ∗37·104 . ∗30·33
  have k3 : Pr G Ax (EE K t φ r ⊃ᶠ (.all t (φ ⊃ᶠ DV K r ψ) ≡ᶠ .all t (φ ⊃ᶠ .all s (exch r ⊃ᶠ ψ)))) := all_iffC F0.rich F0.cc Prd.pr oE (u := φ ⊃ᶠ DV K r ψ) ⟨hφ.ty, tD⟩ t2 fun y hy => by
    show Pr G Ax (_ ⊃ᶠ ((rat y φ ⊃ᶠ rat y (DV K r ψ)) ≡ᶠ (rat y φ ⊃ᶠ rat y (.all s (exch r ⊃ᶠ ψ))))); rw [e2]
    have oy := qrat_ok hy hφ.ty
    exact by5 F0.cc [EE_at (Ax := Ax) K hφ.ty hr.ty hy, k30_33 (Ax := Ax) K hr.ty hψ.ty hψ.ex hy]
  exact by5 F0.cc [k1, k2, k3]
/-- **∗37·64**: E!!R‘‘α .⊃: (∃y) . y ∈ α . ψ(R‘y) .≡. (∃x) . x ∈ R‘‘α . ψx. -/
theorem k37_64 (hφ : Cla G Ax L φ) (hr : Rela G Ax K L r) (hψ : Cla G Ax K ψ) : Pr G Ax (EE K t φ r ⊃ᶠ (.ex t (φ ⋏ DV K r ψ) ≡ᶠ .ex s (isM K (im t φ r) ⋏ ψ))) := by
  have oE := ok_EE K hφ.ty hr.ty; have tI := im_cla hφ hr; have tm' := ty_isM K tI.ty; have tD := ty_DV hr.ty K hψ.ty
  have t2 : TY G (rpush t rnil) (φ ⋏ .ex s (exch r ⋏ ψ)) := ⟨hφ.ty, Prd.pr, q_swap hr.ty, q_more hψ.ty _⟩
  have t3 : TY G (rpush s rnil) (isM K (im t φ r) ⋏ ψ) := ⟨tm', hψ.ty⟩
  have e2 : ∀ y, rat y (.ex s (exch r ⋏ ψ)) = .ex s (rat y r ⋏ ψ) := fun y => by
    show RF.ex s (rapply _ (exch r) ⋏ rapply _ ψ) = _
    rw [fix1 hψ.ty (fun _ => rfl) rfl, show rapply (under (openA (free y))) (exch r) = rat y r from exch_at (a := s) r y]
  -- (1) . ∗10·11·21·281, by ∗30·33 . ∗5·32
  have k1 : Pr G Ax (EE K t φ r ⊃ᶠ (.ex t (φ ⋏ DV K r ψ) ≡ᶠ .ex t (φ ⋏ .ex s (exch r ⋏ ψ)))) := ex_iffC F0.rich F0.cc Prd.pr oE (u := φ ⋏ DV K r ψ) ⟨hφ.ty, tD⟩ t2 fun y hy => by
    show Pr G Ax (_ ⊃ᶠ (rat y φ ⋏ rat y (DV K r ψ) ≡ᶠ rat y φ ⋏ rat y (.ex s (exch r ⋏ ψ)))); rw [e2]
    have oy := qrat_ok hy hφ.ty
    exact by5 F0.cc [EE_at (Ax := Ax) K hφ.ty hr.ty hy, k30_33' (Ax := Ax) K hr.ty hψ.ty hψ.ex hy]
  -- ∗11·6 . ∗37·1
  have o2 : OK G (.ex t (φ ⋏ .ex s (exch r ⋏ ψ))) := ⟨Prd.pr, t2⟩; have o3 : OK G (.ex s (isM K (im t φ r) ⋏ ψ)) := ⟨Prd.pr, t3⟩
  have k2 : Pr G Ax (.ex t (φ ⋏ .ex s (exch r ⋏ ψ)) ⊃ᶠ .ex s (isM K (im t φ r) ⋏ ψ)) := exE F0.rich Prd.pr o3 t2 fun y hy => by
    show Pr G Ax (rat y φ ⋏ rat y (.ex s (exch r ⋏ ψ)) ⊃ᶠ _); rw [e2]
    have oy := qrat_ok hy hφ.ty; have oa : OK G (.ex s (rat y r ⋏ ψ)) := ⟨Prd.pr, (ty_30_33 hr.ty hψ.ty hy).2⟩
    have j := exE (Ax := Ax) F0.rich Prd.pr (C := rat y φ ⊃ᶠ .ex s (isM K (im t φ r) ⋏ ψ)) ⟨oy, o3⟩ (ty_30_33 hr.ty hψ.ty hy).2 fun x hx => by
      show Pr G Ax (rat x (rat y r) ⋏ rat x ψ ⊃ᶠ _); rw [open_swap]
      have i : Pr G Ax (rat x (isM K (im t φ r)) ⋏ rat x ψ ⊃ᶠ _) := QTrace.exI (Ax := Ax) hx t3 Prd.pr
      exact by5 F0.cc [i, k37_1 (Ax := Ax) hφ hr hx, Im_I (Ax := Ax) hx hφ.ty hr.ty hy]
    exact by5 F0.cc [j]
  have k3 : Pr G Ax (.ex s (isM K (im t φ r) ⋏ ψ) ⊃ᶠ .ex t (φ ⋏ .ex s (exch r ⋏ ψ))) := exE F0.rich Prd.pr o2 t3 fun x hx => by
    show Pr G Ax (rat x (isM K (im t φ r)) ⋏ rat x ψ ⊃ᶠ _)
    have ox := qrat_ok hx hψ.ty
    have j := Im_E (Ax := Ax) hx hφ.ty hr.ty F0.rich (C := rat x ψ ⊃ᶠ .ex t (φ ⋏ .ex s (exch r ⋏ ψ))) ⟨ox, o2⟩ fun y hy => by
      have i : Pr G Ax (rat x (rat y r) ⋏ rat x ψ ⊃ᶠ _) := QTrace.exI (Ax := Ax) hx (ty_30_33 hr.ty hψ.ty hy).2 Prd.pr
      have i2 : Pr G Ax (rat y φ ⋏ rat y (.ex s (exch r ⋏ ψ)) ⊃ᶠ _) := QTrace.exI (Ax := Ax) hy t2 Prd.pr
      rw [e2] at i2; rw [open_swap] at i
      exact by5 F0.cc [i, i2]
    exact by5 F0.cc [j, k37_1 (Ax := Ax) hφ hr hx]
  exact by5 F0.cc [k1, k2, k3]
/-- **∗37·62**: E!R‘y . y ∈ α .⊃. R‘y ∈ R‘‘α. -/
theorem k37_62 (hφ : Cla G Ax L φ) (hr : Rela G Ax K L r) (hy : G y = some t) : Pr G Ax (rat y (EV K r) ⋏ rat y φ ⊃ᶠ rat y (DV K r (isM K (im t φ r)))) := by
  have tI := im_cla hφ hr; have tm' := ty_isM K tI.ty
  have oy := qrat_ok hy hφ.ty
  have l1 := k30_33 (Ax := Ax) K hr.ty tm' (isM_ext K tI.ty) hy -- (1): ∗30·33
  have l3 : Pr G Ax (rat y φ ⊃ᶠ .all s (rat y r ⊃ᶠ isM K (im t φ r))) := genC F0.rich Prd.pr oy (ty_30_33 hr.ty tm' hy).1 fun x hx => by -- (3): ∗10·11·21
    show Pr G Ax (_ ⊃ᶠ (rat x (rat y r) ⊃ᶠ rat x (isM K (im t φ r)))); rw [open_swap]
    exact by5 F0.cc [Im_I (Ax := Ax) hx hφ.ty hr.ty hy, k37_1 (Ax := Ax) hφ hr hx] -- (2): ∗3·2 . ∗10·24 . ∗37·1
  exact by5 F0.cc [l1, l3]
/-- **∗37·601**, V being any class to which every y belongs: (y) . E!R‘y .⊃. R‘‘V = x̂{(∃y) . x = R‘y}. -/
theorem k37_601 (hφ : Cla G Ax L φ) (hV : ∀ y, G y = some t → Pr G Ax (rat y φ)) (hr : Rela G Ax K L r) : Pr G Ax (.all t (EV K r) ⊃ᶠ eq1 K (im t φ r) (.ex t (eqV K r))) := by
  have te := ty_eqV hr.ty K; have o : OK G (.all t (EV K r)) := ⟨Prd.pr, ty_EV hr.ty K⟩; have oE := ok_EE K hφ.ty hr.ty
  have l1 : Pr G Ax (.all t (EV K r) ⊃ᶠ EE K t φ r) := genC F0.rich Prd.pr o (ty_EE K hφ.ty hr.ty) fun y hy => by -- ∗2·02 . ∗10·11·27 . ∗37·104
    have i : Pr G Ax (.all t (EV K r) ⊃ᶠ rat y (EV K r)) := QTrace.inst (Ax := Ax) hy (ty_EV hr.ty K) Prd.pr
    have oy := qrat_ok hy hφ.ty
    show Pr G Ax (_ ⊃ᶠ (rat y φ ⊃ᶠ rat y (EV K r))); exact by5 F0.cc [i]
  have tq : TY G (rpush s rnil) (.ex t (eqV K r)) := ⟨Prd.pr, te⟩
  have cq := imeq_cla (Ax := Ax) (K := K) hφ.ty hr.ty
  have e : ∀ x, G x = some s → Pr G Ax (Im t φ (eqV K r) x ≡ᶠ rat x (.ex t (eqV K r))) := fun x hx => -- ∗24·104 . ∗4·73 . ∗10·11·281
    ex_iff F0.rich F0.cc Prd.pr (u := φ ⋏ atx x (eqV K r)) (w := atx x (eqV K r)) ⟨hφ.ty, q_at te hx⟩ (q_at te hx) fun y hy => by
      have o2 := ok2 te hx hy
      show Pr G Ax (rat y φ ⋏ rat2 x y (eqV K r) ≡ᶠ rat2 x y (eqV K r)); exact by5 F0.cc [hV y hy]
  have cq' : Cla G Ax K (.ex t (eqV K r)) := ⟨tq, fun x x' hx hx' => by
    have k := cq.ex x x' hx hx'; rw [at_im hφ.ty, at_im hφ.ty] at k
    exact by5 F0.cc [k, e x hx, e x' hx']⟩
  refine eq1_I K (im_cla hφ hr).ty tq o fun x hx => ?_
  have k := eq1_E (Ax := Ax) K (im_cla hφ hr).ty cq.ty hx -- (1): ∗37·6
  have m := isM_3 K cq.ty cq.ex hx; rw [at_im hφ.ty] at m
  exact by5 F0.cc [l1, k37_6 (Ax := Ax) hφ hr, k, m, isM_3 K tq cq'.ex hx, e x hx] -- (2): ∗20·15
/-- **∗37·65**: E!!R‘‘β . α ⊂ R‘‘β .⊃. α = R‘‘(R̆‘‘α ∩ β), the last class being χ. -/
theorem k37_65 (hφ : Cla G Ax L φ) (hr : Rela G Ax K L r) (ha : TY G (rpush s rnil) p) (hχ : Cla G Ax L χ) (h : ∀ y, G y = some t → Pr G Ax (rat y χ ≡ᶠ .ex s (isM K p ⋏ rat y r) ⋏ rat y φ)) :
    Pr G Ax (EE K t φ r ⋏ sb s (isM K p) (isM K (im t φ r)) ⊃ᶠ eq1 K p (im t χ r)) := by
  have oE := ok_EE K hφ.ty hr.ty; have tI := im_cla hφ hr; have tm' := ty_isM K tI.ty; have ta := ty_isM K ha; have tC := im_cla hχ hr
  have oS : OK G (sb s (isM K p) (isM K (im t φ r))) := ⟨Prd.pr, ta, tm'⟩
  refine eq1_I K ha tC.ty ⟨oE, oS⟩ fun x hx => ?_
  have ox := qrat_ok hx ta
  have l : Pr G Ax (EE K t φ r ⊃ᶠ (Im t χ r x ≡ᶠ rat x (isM K p) ⋏ Im t φ r x)) := by
    have o1 := ok_Im hx hφ.ty hr.ty; have o2 := ok_Im hx hχ.ty hr.ty
    have key : ∀ y, G y = some t → Pr G Ax (EE K t φ r ⊃ᶠ (rat y χ ⋏ rat2 x y r ≡ᶠ rat x (isM K p) ⋏ (rat y φ ⋏ rat2 x y r))) := fun y hy => by
      have oy := qrat_ok hy hφ.ty; have o3 := ok2 hr.ty hx hy; have o4 := qrat_ok hy (ty_EV hr.ty K)
      have tz : TY G (rpush s rnil) (isM K p ⋏ rat y r) := ⟨ta, ty_at2 hr.ty hy⟩
      have ez : OK G (.ex s (isM K p ⋏ rat y r)) := ⟨Prd.pr, tz⟩
      -- (1): ∗30·21 . ∗3·27; ∗4·71 . ∗13·194 . ∗13·195
      have j : Pr G Ax (.ex s (isM K p ⋏ rat y r) ⊃ᶠ (rat y (EV K r) ⋏ rat2 x y r ⊃ᶠ rat x (isM K p))) := exE F0.rich Prd.pr ⟨⟨o4, o3⟩, ox⟩ tz fun z hz => by
        show Pr G Ax (rat z (isM K p) ⋏ rat z (rat y r) ⊃ᶠ _); rw [open_swap]
        exact by5 F0.cc [k30_21 (Ax := Ax) K hr.ty hz hx hy, isM_ext (Ax := Ax) K ha z x hz hx]
      have i : Pr G Ax (rat x (isM K p) ⋏ rat x (rat y r) ⊃ᶠ _) := QTrace.exI (Ax := Ax) hx tz Prd.pr
      rw [open_swap] at i
      exact by5 F0.cc [h y hy, EE_at (Ax := Ax) K hφ.ty hr.ty hy, j, i]
    have a1 := Im_E (Ax := Ax) hx hχ.ty hr.ty F0.rich (C := EE K t φ r ⊃ᶠ rat x (isM K p) ⋏ Im t φ r x) ⟨oE, ox, o1⟩ fun y hy => by exact by5 F0.cc [key y hy, Im_I (Ax := Ax) hx hφ.ty hr.ty hy]
    have a2 := Im_E (Ax := Ax) hx hφ.ty hr.ty F0.rich (C := EE K t φ r ⊃ᶠ (rat x (isM K p) ⊃ᶠ Im t χ r x)) ⟨oE, ox, o2⟩ fun y hy => by exact by5 F0.cc [key y hy, Im_I (Ax := Ax) hx hχ.ty hr.ty hy]
    exact by5 F0.cc [a1, a2]
  exact by5 F0.cc [l, k37_1 (Ax := Ax) hχ hr hx, k37_1 (Ax := Ax) hφ hr hx, all_at (Ax := Ax) ta tm' hx] -- ∗4·71 . Hp
/-- **∗37·69**: y ∈ β .⊃ᵧ. R‘y = S‘y :⊃. R‘‘β = S‘‘β. -/
theorem k37_69 (hφ : Cla G Ax L φ) (hr : Rela G Ax K L r) (hq : Rela G Ax K L q) : Pr G Ax (.all t (φ ⊃ᶠ DDV K r q) ⊃ᶠ eq1 K (im t φ r) (im t φ q)) := by
  have tD := ty_DDV hr.ty K hq.ty; have oH : OK G (.all t (φ ⊃ᶠ DDV K r q)) := ⟨Prd.pr, hφ.ty, tD⟩
  refine clsEq (im_cla hφ hr) (im_cla hφ hq) oH fun x hx => ?_
  rw [at_im hφ.ty, at_im hφ.ty]
  exact im_iffC hφ.ty hr.ty hq.ty hx oH fun y hy => by -- (2) . ∗10·11·21·281
    have o := qrat_ok hy hφ.ty
    exact by5 F0.cc [all_at (Ax := Ax) hφ.ty tD hy, k14_21d (Ax := Ax) K hr.ty hq.ty hy, k30_4 (Ax := Ax) K hr.ty hx hy, k14_142 (Ax := Ax) K hr.ty hq.ty hx hy, k30_4 (Ax := Ax) K hq.ty hx hy]
/-- **∗37·45**: (y) . E!R‘y .⊃: ∃!R‘‘β .≡. ∃!β. For arguments that may be classes, and as an auxiliary to ·47 and ·73. This is a direct proof by the witnesses and not PM's; theirs, by ∗33·431 and ∗37·43, is followed in `p37_45`. -/
theorem k37_45 (hφ : Cla G Ax L φ) (hr : Rela G Ax K L r) : Pr G Ax (.all t (EV K r) ⊃ᶠ (.ex s (isM K (im t φ r)) ≡ᶠ .ex t φ)) := by
  have tI := im_cla hφ hr; have tm' := ty_isM K tI.ty
  have oH : OK G (.all t (EV K r)) := ⟨Prd.pr, ty_EV hr.ty K⟩; have o1 : OK G (.ex s (isM K (im t φ r))) := ⟨Prd.pr, tm'⟩; have o2 : OK G (.ex t φ) := ⟨Prd.pr, hφ.ty⟩
  have a1 := exE (Ax := Ax) F0.rich Prd.pr o2 tm' fun x hx => by
    have j := Im_E (Ax := Ax) hx hφ.ty hr.ty F0.rich (C := .ex t φ) o2 fun y hy => by
      have o3 := ok2 hr.ty hx hy; exact by5 F0.cc [QTrace.exI (Ax := Ax) hy hφ.ty Prd.pr]
    exact by5 F0.cc [j, k37_1 (Ax := Ax) hφ hr hx]
  have a2 := exE (Ax := Ax) F0.rich Prd.pr (C := .all t (EV K r) ⊃ᶠ .ex s (isM K (im t φ r))) ⟨oH, o1⟩ hφ.ty fun y hy => by
    have oy := qrat_ok hy hφ.ty
    have i : Pr G Ax (.all t (EV K r) ⊃ᶠ rat y (EV K r)) := QTrace.inst (Ax := Ax) hy (ty_EV hr.ty K) Prd.pr
    have j := EV_E (Ax := Ax) K hr.ty hy (C := rat y φ ⊃ᶠ .ex s (isM K (im t φ r))) ⟨oy, o1⟩ fun g hg => by
      exact by5 F0.cc [V_mem (Ax := Ax) K hr.ty hg hy, Im_I (Ax := Ax) hg hφ.ty hr.ty hy, k37_1 (Ax := Ax) hφ hr hg, QTrace.exI (Ax := Ax) hg tm' Prd.pr]
    exact by5 F0.cc [i, j]
  exact by5 F0.cc [a1, a2]
omit [Prd s] [Prd u] in
/-- R | Q is a relation: what is said of it does not depend on how its terms are given. -/
theorem prdR (hr : Rela G Ax K L r) (hq : Rela G Ax L M q) : Rela G Ax K M (prd t r q) := ⟨ty_prd hr.ty hq.ty, prd_ext K L M hr.ty hr.ex hq.ty hq.ex⟩
theorem mCla (hφ : Cla G Ax L φ) : Cla G Ax L (isM L φ) := ⟨ty_isM L hφ.ty, isM_ext L hφ.ty⟩
/-- **∗37·33**: x ∈ (P | Q)‘‘γ .≡. x ∈ P‘‘Q‘‘γ. -/
theorem k37_33 (hχ : Cla G Ax M χ) (hp : Rela G Ax K L p) (hq : Rela G Ax L M q) (hx : G x = some s) :
    Pr G Ax (rat x (isM K (im u χ (prd t p q))) ≡ᶠ rat x (isM K (im t (isM L (im u χ q)) p))) := by
  have hP := prdR hp hq; have h2 := mCla (im_cla hχ hq)
  have o2 := ok_Im hx h2.ty hp.ty; have o1 := ok_Im hx hχ.ty hP.ty
  have a1 := Im_E (Ax := Ax) hx hχ.ty hP.ty F0.rich (C := Im t (isM L (im u χ q)) p x) o2 fun z hz => by
    have oz := qrat_ok hz hχ.ty
    have tq : TY G (rpush t rnil) (atx x p ⋏ rat z q) := ⟨q_at hp.ty hx, ty_at2 hq.ty hz⟩
    have j := exE (Ax := Ax) F0.rich Prd.pr (C := rat z χ ⊃ᶠ Im t (isM L (im u χ q)) p x) ⟨oz, o2⟩ tq fun y hy => by
      show Pr G Ax (rat2 x y p ⋏ rat y (rat z q) ⊃ᶠ _); rw [open_swap]
      exact by5 F0.cc [Im_I (Ax := Ax) hy hχ.ty hq.ty hz, k37_1 (Ax := Ax) hχ hq hy, Im_I (Ax := Ax) hx h2.ty hp.ty hy]
    rw [at_prd hp.ty hq.ty]
    exact by5 F0.cc [j]
  have a2 := Im_E (Ax := Ax) hx h2.ty hp.ty F0.rich (C := Im u χ (prd t p q) x) o1 fun y hy => by
    have o3 := ok2 hp.ty hx hy
    have j := Im_E (Ax := Ax) hy hχ.ty hq.ty F0.rich (C := rat2 x y p ⊃ᶠ Im u χ (prd t p q) x) ⟨o3, o1⟩ fun z hz => by
      have tq : TY G (rpush t rnil) (atx x p ⋏ rat z q) := ⟨q_at hp.ty hx, ty_at2 hq.ty hz⟩
      have i : Pr G Ax (rat2 x y p ⋏ rat y (rat z q) ⊃ᶠ _) := QTrace.exI (Ax := Ax) hy tq Prd.pr
      have k := Im_I (Ax := Ax) hx hχ.ty hP.ty hz
      rw [open_swap] at i; rw [at_prd hp.ty hq.ty] at k
      exact by5 F0.cc [i, k]
    exact by5 F0.cc [j, k37_1 (Ax := Ax) hχ hq hy]
  exact by5 F0.cc [a1, a2, k37_1 (Ax := Ax) hχ hP hx, k37_1 (Ax := Ax) h2 hp hx]
/-- **∗37·67**: z ∈ γ .⊃ᵤ. E!R‘S‘z :⊃. R‘‘S‘‘γ = x̂{(∃z) . z ∈ γ . x = R‘S‘z}. -/
theorem k37_67 (hχ : Cla G Ax M χ) (hr : Rela G Ax K L r) (hq : Rela G Ax L M q) :
    Pr G Ax (.all u (χ ⊃ᶠ EV K (cmp L r q)) ⊃ᶠ eq1 K (im t (isM L (im u χ q)) r) (im u χ (eqV K (cmp L r q)))) := by
  have tc := ty_cmp hr.ty L hq.ty; have hP := prdR hr hq; have h2 := mCla (im_cla hχ hq); have cI := im_cla h2 hr; have cq := imeq_cla (Ax := Ax) (K := K) hχ.ty tc; have cp := imeq_cla (Ax := Ax) (K := K) hχ.ty hP.ty
  have oH : OK G (.all u (χ ⊃ᶠ EV K (cmp L r q))) := ⟨Prd.pr, hχ.ty, ty_EV tc K⟩; have oE := ok_EE K hχ.ty hP.ty
  have d1 : ∀ z, G z = some u → Pr G Ax (.all u (χ ⊃ᶠ EV K (cmp L r q)) ⊃ᶠ (rat z χ ⊃ᶠ rat z (DDV K (cmp L r q) (prd t r q)))) := fun z hz => by -- (1): ∗34·41
    have o := qrat_ok hz hχ.ty
    exact by5 F0.cc [all_at (Ax := Ax) hχ.ty (ty_EV tc K) hz, k34_41 (Ax := Ax) K L hr.ty hr.ex hq.ty hz]
  have d2 : Pr G Ax (.all u (χ ⊃ᶠ EV K (cmp L r q)) ⊃ᶠ EE K u χ (prd t r q)) := genC F0.rich Prd.pr oH (ty_EE K hχ.ty hP.ty) fun z hz => by -- (2): (1) . ∗14·21
    show Pr G Ax (_ ⊃ᶠ (rat z χ ⊃ᶠ rat z (EV K (prd t r q))))
    exact by5 F0.cc [d1 z hz, k14_21d (Ax := Ax) K tc hP.ty hz]
  refine eq1_I K cI.ty cq.ty oH fun x hx => ?_
  have e := im_iffC (Ax := Ax) hχ.ty (ty_eqV hP.ty K) (ty_eqV tc K) hx oH fun z hz => by
    have o := qrat_ok hz hχ.ty
    exact by5 F0.cc [d1 z hz, k14_142 (Ax := Ax) K tc hP.ty hx hz]
  have m1 := isM_3 K cp.ty cp.ex hx; have m2 := isM_3 K cq.ty cq.ex hx; rw [at_im hχ.ty] at m1 m2
  exact by5 F0.cc [d2, k37_6 (Ax := Ax) hχ hP, eq1_E (Ax := Ax) K (im_cla hχ hP).ty cp.ty hx, m1, m2, e, k37_33 (Ax := Ax) hχ hr hq hx] -- (3) . (4): ∗37·6 . ∗37·33
/-- **∗37·68**: z ∈ γ .⊃ᵤ. P‘Q‘z = R‘z :⊃. P‘‘Q‘‘γ = R‘‘γ. -/
theorem k37_68 (hχ : Cla G Ax M χ) (hp : Rela G Ax K L p) (hq : Rela G Ax L M q) (hr : Rela G Ax K M r) :
    Pr G Ax (.all u (χ ⊃ᶠ DDV K (cmp L p q) r) ⊃ᶠ eq1 K (im t (isM L (im u χ q)) p) (im u χ r)) := by
  have tc := ty_cmp hp.ty L hq.ty; have hP := prdR hp hq; have h2 := mCla (im_cla hχ hq); have cI := im_cla h2 hp; have cp := imeq_cla (Ax := Ax) (K := K) hχ.ty hP.ty; have cr := imeq_cla (Ax := Ax) (K := K) hχ.ty hr.ty
  have tD := ty_DDV tc K hr.ty
  have oH : OK G (.all u (χ ⊃ᶠ DDV K (cmp L p q) r)) := ⟨Prd.pr, hχ.ty, tD⟩
  -- (1) . (2): ∗14·21 . ∗34·41 . ∗14·21·131·144
  have d : ∀ z, G z = some u → Pr G Ax (.all u (χ ⊃ᶠ DDV K (cmp L p q) r) ⊃ᶠ (rat z χ ⊃ᶠ rat z (DDV K (prd t p q) r) ⋏ (rat z (EV K (prd t p q)) ⋏ rat z (EV K r)))) := fun z hz => by
    have o := qrat_ok hz hχ.ty
    exact by5 F0.cc [all_at (Ax := Ax) hχ.ty tD hz, k14_21d (Ax := Ax) K tc hr.ty hz, k34_41 (Ax := Ax) K L hp.ty hp.ex hq.ty hz, k14_131 (Ax := Ax) K tc hP.ty hz, k14_144 (Ax := Ax) K hP.ty tc hr.ty hz, k14_21d (Ax := Ax) K tc hP.ty hz]
  have d2 : Pr G Ax (.all u (χ ⊃ᶠ DDV K (cmp L p q) r) ⊃ᶠ EE K u χ (prd t p q)) := genC F0.rich Prd.pr oH (ty_EE K hχ.ty hP.ty) fun z hz => by
    show Pr G Ax (_ ⊃ᶠ (rat z χ ⊃ᶠ rat z (EV K (prd t p q)))); exact by5 F0.cc [d z hz]
  have d3 : Pr G Ax (.all u (χ ⊃ᶠ DDV K (cmp L p q) r) ⊃ᶠ EE K u χ r) := genC F0.rich Prd.pr oH (ty_EE K hχ.ty hr.ty) fun z hz => by
    show Pr G Ax (_ ⊃ᶠ (rat z χ ⊃ᶠ rat z (EV K r))); exact by5 F0.cc [d z hz]
  refine eq1_I K cI.ty (im_cla hχ hr).ty oH fun x hx => ?_
  have e := im_iffC (Ax := Ax) hχ.ty (ty_eqV hP.ty K) (ty_eqV hr.ty K) hx oH fun z hz => by
    have o := qrat_ok hz hχ.ty
    exact by5 F0.cc [d z hz, k14_142 (Ax := Ax) K hP.ty hr.ty hx hz]
  have m1 := isM_3 K cp.ty cp.ex hx; have m2 := isM_3 K cr.ty cr.ex hx; rw [at_im hχ.ty] at m1 m2
  exact by5 F0.cc [d2, d3, k37_6 (Ax := Ax) hχ hP, eq1_E (Ax := Ax) K (im_cla hχ hP).ty cp.ty hx, k37_6 (Ax := Ax) hχ hr, eq1_E (Ax := Ax) K (im_cla hχ hr).ty cr.ty hx, m1, m2, e, k37_33 (Ax := Ax) hχ hp hq hx]
/-- **∗37·13**: P = Q .⊃. P‘‘β = Q‘‘β. -/
theorem k37_13 (hφ : Cla G Ax L φ) (hr : Rela G Ax K L r) (hq : Rela G Ax K L q) : Pr G Ax (eq2 K L r q ⊃ᶠ eq1 K (im t φ r) (im t φ q)) := by
  have oH := ok_eq2 K L hr.ty hq.ty
  refine clsEq (im_cla hφ hr) (im_cla hφ hq) oH fun x hx => ?_
  rw [at_im hφ.ty, at_im hφ.ty]
  exact im_iffC hφ.ty hr.ty hq.ty hx oH fun y hy => by
    have o := qrat_ok hy hφ.ty
    exact by5 F0.cc [eq2_E (Ax := Ax) K L hr.ty hq.ty hx hy, isR_3 (Ax := Ax) K L hr.ty hr.ex hx hy, isR_3 (Ax := Ax) K L hq.ty hq.ex hx hy]
/-- **∗34·42**: (z) . R‘z = P‘Q‘z .⊃. R = P | Q. -/
theorem k34_42e (hr : Rela G Ax K M r) (hp : Rela G Ax K L p) (hq : Rela G Ax L M q) : Pr G Ax (.all u (DDV K r (cmp L p q)) ⊃ᶠ eq2 K M r (prd t p q)) := by
  have tc := ty_cmp hp.ty L hq.ty; have hP := prdR hp hq; have tD := ty_DDV hr.ty K tc
  exact eq2_I K M hr.ty hP.ty ⟨Prd.pr, tD⟩ fun x z hx hz => by
    have i : Pr G Ax (.all u (DDV K r (cmp L p q)) ⊃ᶠ rat z (DDV K r (cmp L p q))) := QTrace.inst (Ax := Ax) hz tD Prd.pr
    exact by5 F0.cc [i, k34_42 (Ax := Ax) K L hp.ty hp.ex hq.ty hr.ty hx hz, isR_3 (Ax := Ax) K M hr.ty hr.ex hx hz, isR_3 (Ax := Ax) K M hP.ty hP.ex hx hz]
/-- **∗37·35**, at a class γ: (z) . R‘z = P‘Q‘z .⊃. R‘‘γ = P‘‘Q‘‘γ. -/
theorem k37_35 (hχ : Cla G Ax M χ) (hr : Rela G Ax K M r) (hp : Rela G Ax K L p) (hq : Rela G Ax L M q) :
    Pr G Ax (.all u (DDV K r (cmp L p q)) ⊃ᶠ eq1 K (im u χ r) (im t (isM L (im u χ q)) p)) := by
  have hP := prdR hp hq; have tD := ty_DDV hr.ty K (ty_cmp hp.ty L hq.ty)
  exact eq1_I K (im_cla hχ hr).ty (im_cla (mCla (im_cla hχ hq)) hp).ty ⟨Prd.pr, tD⟩ fun x hx => by
    exact by5 F0.cc [k34_42e (Ax := Ax) hr hp hq, k37_13 (Ax := Ax) hχ hr hP, eq1_E (Ax := Ax) K (im_cla hχ hr).ty (im_cla hχ hP).ty hx, k37_33 (Ax := Ax) hχ hp hq hx]
/-- **∗37·353**, at a class γ: (z) . R‘S‘z = P‘Q‘z .⊃. R‘‘S‘‘γ = P‘‘Q‘‘γ. -/
theorem k37_353 {N : Kd v} (hχ : Cla G Ax M χ) (hr : Rela G Ax K N r) (hw : Rela G Ax N M w) (hp : Rela G Ax K L p) (hq : Rela G Ax L M q) :
    Pr G Ax (.all u (DDV K (cmp N r w) (cmp L p q)) ⊃ᶠ eq1 K (im v (isM N (im u χ w)) r) (im t (isM L (im u χ q)) p)) := by
  have hP := prdR hr hw; have tc := ty_cmp hp.ty L hq.ty; have tc' := ty_cmp hr.ty N hw.ty; have tD := ty_DDV tc' K tc; have tD' := ty_DDV hP.ty K tc
  have c1 := im_cla (mCla (im_cla hχ hw)) hr; have c2 := im_cla (mCla (im_cla hχ hq)) hp
  have oH : OK G (.all u (DDV K (cmp N r w) (cmp L p q))) := ⟨Prd.pr, tD⟩
  have d : Pr G Ax (.all u (DDV K (cmp N r w) (cmp L p q)) ⊃ᶠ .all u (DDV K (prd v r w) (cmp L p q))) := genC F0.rich Prd.pr oH tD' fun z hz => by
    have i : Pr G Ax (.all u (DDV K (cmp N r w) (cmp L p q)) ⊃ᶠ rat z (DDV K (cmp N r w) (cmp L p q))) := QTrace.inst (Ax := Ax) hz tD Prd.pr
    exact by5 F0.cc [i, k14_21d (Ax := Ax) K tc' tc hz, k34_41 (Ax := Ax) K N hr.ty hr.ex hw.ty hz, k14_131 (Ax := Ax) K tc' hP.ty hz, k14_144 (Ax := Ax) K hP.ty tc' tc hz]
  exact eq1_I K c1.ty c2.ty oH fun x hx => by
    exact by5 F0.cc [d, k37_35 (Ax := Ax) hχ hP hp hq, eq1_E (Ax := Ax) K (im_cla hχ hP).ty c2.ty hx, k37_33 (Ax := Ax) hχ hr hw hx]
end Six
end M3

#print axioms M3.claM
#print axioms M3.relR
#print axioms M3.claT
#print axioms M3.relT
#print axioms M3.op1_same
#print axioms M3.ty_im
#print axioms M3.at_im
#print axioms M3.im_cla
#print axioms M3.k37_1
#print axioms M3.ty_EE
#print axioms M3.ok_EE
#print axioms M3.EE_at
#print axioms M3.all_at
#print axioms M3.eqV_cla
#print axioms M3.imeq_cla
#print axioms M3.im_iffC
#print axioms M3.clsEq
#print axioms M3.k37_6
#print axioms M3.k37_63a
#print axioms M3.k37_64
#print axioms M3.k37_62
#print axioms M3.k37_601
#print axioms M3.k37_65
#print axioms M3.k37_69
#print axioms M3.k37_45
#print axioms M3.prdR
#print axioms M3.mCla
#print axioms M3.k37_33
#print axioms M3.k37_67
#print axioms M3.k37_68
#print axioms M3.k37_13
#print axioms M3.k34_42e
#print axioms M3.k37_35
#print axioms M3.k37_353
