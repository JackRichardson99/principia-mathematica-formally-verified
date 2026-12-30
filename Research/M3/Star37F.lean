import Research.M3.Star37E
/-
∗37 · Classes as variables, and R_∈ (∗37·02·03·04).
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

  `gv M`        "z ∈ γ", γ the loose variable next after z; z is of kind M
  `imF t φ r`   x̂{(∃y) . y ∈ β . xRy} where β has the loose variable next after x
  `reF a b r`   α = x̂{(∃y) . y ∈ β . xRy} as a function of α and β: **∗37·02**, R_∈ = α̂β̂(α = R‘‘β)
A name of a class, "α", is `lett (A1 a) x`: PM's convention at ∗37·231, that a Greek letter stands for ẑ(φ!z).
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d s t u v : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

section Loose
theorem coUp_sub (as : Args) (f : Action) (χ : RF) : rapply (under f) (CoUp as χ) = CoUp as (rapply (under f) χ) := by
  show RF.all _ (.iff (rapply (under (under f)) (cel (.cls as (.base (cv as)) (.base (lift1 (lift1 χ)))))) (rapply (under (under f)) (cel (.cls as (.base (cv as)) (.base (.atom (app (bound 2) (bound 0)))))))) = .all _ (.iff (cel (.cls as (.base (cv as)) (.base (lift1 (lift1 _))))) _)
  rw [p20_1, p20_1, p20_1, apply_Cl0, apply_Cl0, lift1_under, lift1_under, under_cv']; rfl
theorem isM_sub (K : Kd s) (f : Action) (p : RF) : rapply (under f) (isM K p) = isM K (rapply (under f) p) := by
  cases K with
  | tm _ => exact apply_inC (A1 _) f p
  | cs a =>
    show RF.ex _ (.conj (rapply (under (under f)) (lift1 (CoUp (A1 a) p))) (rapply (under (under f)) (Cl0 _ _ _))) = _
    rw [lift1_under, coUp_sub, apply_Cl0, apply_lN, under_cv']; rfl
theorem ty_coUp {as : Args} (pa : PredicativeA as) {B : RCtx} {χ : RF} (h : TY G (rpush (cl as) B) χ) : TY G (rpush (cl (A1 (cl as))) B) (CoUp as χ) := by
  have t1 : TY G (rpush (cl as) (rpush (cl (A1 (cl as))) B)) (cel (clv as (.base (lift1 χ)))) := cel_typed (t_clv (f := .base (lift1 χ)) pa (q_lift h _))
  have t2 : TY G (rpush (cl as) (rpush (cl (A1 (cl as))) B)) (cel (.cls as (.base (cv as)) (.base (.atom (app (bound 2) (bound 0)))))) := cel_typed (c := .cls as (.base _) (.base _)) ⟨pa, cv_typed as _, _, .ap (.idx rfl) (.idx rfl)⟩
  exact ⟨cl_pred pa, ⟨t1, t2⟩, t2, t1⟩
theorem ty_isMB (K : Kd s) {B : RCtx} {p : RF} (h : TY G (rpush s B) p) : TY G (rpush s B) (isM K p) := by
  cases K with
  | tm a => exact in_typed (as := A1 _) PrA.pa h
  | cs a => exact ⟨cl_pred (pa1 (cl_pred PrA.pa)), q_lift (ty_coUp PrA.pa h) _, q_Cl0 PrA.pa (q_lN (cv_typed _ _) _) ⟨_, .ap (.idx rfl) (.idx rfl)⟩⟩

def gv (M : Kd u) : RF := isM M (cv (A1 u))
theorem ty_gv (M : Kd u) (B : RCtx) : TY G (rpush u (rpush (cl (A1 u)) B)) (gv M) := ty_isMB M (cv_typed (A1 u) B)
theorem at_gv (M : Kd u) (g : Nat) : rapply (under (openA (free g))) (gv M) = isM M (lett (A1 u) g) := by
  rw [gv, isM_sub]; exact congrArg _ (open_cv (A1 u) g)
def imF (t : RTy) (φ r : RF) : RF := .ex t (lift1 φ ⋏ r)
theorem at_imF {φ r : RF} {e : RTy} (hφ : TY G (rpush t (rpush e rnil)) φ) (hr : TY G (pushN (A2 s t) rnil) r) {g : Nat} (hg : G g = some e) : rapply (under (openA (free g))) (imF t φ r) = im t (rapply (under (openA (free g))) φ) r := by
  show RF.ex t (rapply (under (under _)) (lift1 φ) ⋏ rapply (under (under _)) r) = _
  rw [lift1_under, fix2 hr (fun _ => rfl) rfl rfl, show lift1 (rapply (under (openA (free g))) φ) = _ from fix1 (q_at hφ hg) (fun _ => rfl) rfl]; rfl
variable [Prd s] [Prd t] [Prd u]
omit [Prd s] in
theorem ty_imF {φ r : RF} {e : RTy} {B : RCtx} (hφ : TY G (rpush t (rpush e B)) φ) (hr : TY G (pushN (A2 s t) rnil) r) : TY G (rpush s (rpush e B)) (imF t φ r) := ⟨Prd.pr, q_lift hφ s, q_more2 hr _⟩
end Loose

section Names
variable [F0 : Red12 G Ax] [Prd s] [Prd t] [Prd u] {φ ψ χ r q p C : RF} {x y z g : Nat} {K : Kd s} {L : Kd t} {M : Kd u}
theorem gvC (M : Kd u) (hg : G g = some (cl (A1 u))) : Cla G Ax M (isM M (lett (A1 u) g)) := ⟨ty_isM M (q_lett (as := A1 u) hg), isM_ext M (q_lett (as := A1 u) hg)⟩
/-- What is said of every class γ may be said of the class that p determines: ∗12·1, as at ∗20·6. -/
theorem has_name (K : Kd s) (hp : TY G (rpush s rnil) p) (oC : OK G C)
    (k : ∀ g, G g = some (cl (A1 s)) → Pr G Ax (eq1 K (lett (A1 s) g) p ⊃ᶠ C)) : Pr G Ax C := by
  have d : RedAt G Ax (A1 s) p := F0.red PrA.pa hp
  refine some_S (Ax := Ax) (lawful1 K) hp d oC fun g hg => ?_
  have o := q_CoS (G := G) (B := rnil) (law1 K) PrA.pa (q_lett (as := A1 s) hg) hp
  have e : Pr G Ax (eq1 K (lett (A1 s) g) p ≡ᶠ CoS (op1 K) (A1 s) (lett (A1 s) g) p) := eqS_co (Ax := Ax) (lawful1 K) (q_lett (as := A1 s) hg) hp (red_predicative PrA.pa F0.rich F0.cc hg)
  exact by5 F0.cc [k g hg, e]
theorem ok_and (h : OK G p) (k : OK G q) : OK G (p ⋏ q) := ⟨h, k⟩
omit [Prd s] in
/-- ∗10·281 with another class for β. -/
theorem Im_iffK (hφ : TY G (rpush t rnil) φ) (hψ : TY G (rpush t rnil) ψ) (hr : TY G (pushN (A2 s t) rnil) r) (hx : G x = some s) (oC : OK G C)
    (k : ∀ y, G y = some t → Pr G Ax (C ⊃ᶠ (rat y φ ⋏ rat2 x y r ≡ᶠ rat y ψ ⋏ rat2 x y r))) : Pr G Ax (C ⊃ᶠ (Im t φ r x ≡ᶠ Im t ψ r x)) :=
  ex_iffC F0.rich F0.cc Prd.pr oC (u := φ ⋏ atx x r) (w := ψ ⋏ atx x r) ⟨hφ, q_at hr hx⟩ ⟨hψ, q_at hr hx⟩ k

/-! ## ∗37·66, ·35 and ·353, γ being a variable -/

/-- (∃γ) . γ ⊂ β . α = R‘‘γ, α being given by p and "y ∈ β" being φ. -/
def ex66 (K : Kd s) (L : Kd t) (p φ r : RF) : RF := .ex (cl (A1 t)) (.all t (gv L ⊃ᶠ φ) ⋏ EqS (op1 K) (A1 s) p (imF t (gv L) r))
theorem ty66 (K : Kd s) (L : Kd t) (hp : TY G (rpush s rnil) p) (hφ : TY G (rpush t rnil) φ) (hr : TY G (pushN (A2 s t) rnil) r) : TY G (rpush (cl (A1 t)) rnil) (.all t (gv L ⊃ᶠ φ) ⋏ EqS (op1 K) (A1 s) p (imF t (gv L) r)) :=
  ⟨⟨Prd.pr, ty_gv L _, q_more hφ _⟩, q_EqS (law1 K) PrA.pa (q_more hp _) (ty_imF (ty_gv L _) hr)⟩
omit [Prd s] [Prd t] in
theorem at66 (K : Kd s) (L : Kd t) (hp : TY G (rpush s rnil) p) (hφ : TY G (rpush t rnil) φ) (hr : TY G (pushN (A2 s t) rnil) r) (hg : G g = some (cl (A1 t))) :
    rat g (.all t (gv L ⊃ᶠ φ) ⋏ EqS (op1 K) (A1 s) p (imF t (gv L) r)) = (sb t (isM L (lett (A1 t) g)) φ ⋏ eq1 K p (im t (isM L (lett (A1 t) g)) r)) := by
  show (RF.all t (rapply (under _) (gv L) ⊃ᶠ rapply (under _) φ) ⋏ rapply _ (EqS _ _ _ _)) = _
  rw [at_gv, fix1 hφ (fun _ => rfl) rfl, apply_EqS (law1 K)]
  show (_ ⋏ EqS (op1 K) (A1 s) (rapply (under (openA (free g))) p) (rapply (under (openA (free g))) (imF t (gv L) r))) = _
  rw [fix1 hp (fun _ => rfl) rfl, at_imF (ty_gv L rnil) hr hg, at_gv]; rfl
omit F0 [Prd s] [Prd t] [Prd u] in
theorem ex_at (y : Nat) (r : RF) : atx y (exch r) = rat y r := exch_at (a := .ind) r y
omit F0 [Prd s] [Prd t] in
theorem Rela.flip (hr : Rela G Ax K L r) : Rela G Ax L K (exch r) := by
  have e : ∀ x y, rat2 y x (exch r) = rat2 x y r := fun x y => by show rat x (atx y (exch r)) = _; rw [ex_at, open_swap]
  exact ⟨q_swap hr.ty, fun y y' x hy hy' hx => by rw [e, e]; exact hr.ex.2 x y y' hx hy hy', fun y x x' hy hx hx' => by rw [e, e]; exact hr.ex.1 x x' y hx hx' hy⟩
omit [Prd s] in
theorem Cla.and (h : Cla G Ax K φ) (k : Cla G Ax K ψ) : Cla G Ax K (φ ⋏ ψ) := ⟨⟨h.ty, k.ty⟩, fun x y hx hy => by
  have o1 := qrat_ok hx h.ty; have o2 := qrat_ok hx k.ty
  show Pr G Ax (_ ⊃ᶠ (rat x φ ⋏ rat x ψ ⊃ᶠ rat y φ ⋏ rat y ψ)); exact by5 F0.cc [h.ex x y hx hy, k.ex x y hx hy]⟩
/-- "y ∈ R̆‘‘α ∩ β". -/
def cls65 (K : Kd s) (p φ r : RF) : RF := im s (isM K p) (exch r) ⋏ φ
omit [Prd t] in
theorem cls65C (hφ : Cla G Ax L φ) (hr : Rela G Ax K L r) (hp : TY G (rpush s rnil) p) : Cla G Ax L (cls65 K p φ r) := (im_cla (claM K ⟨p, hp⟩) hr.flip).and hφ
omit [Prd t] in
theorem cls65_at (hφ : Cla G Ax L φ) (hr : Rela G Ax K L r) (hp : TY G (rpush s rnil) p) (hy : G y = some t) : Pr G Ax (rat y (cls65 K p φ r) ≡ᶠ .ex s (isM K p ⋏ rat y r) ⋏ rat y φ) := by
  have o := qrat_ok hy (cls65C hφ hr hp).ty
  have e : rat y (cls65 K p φ r) = (.ex s (isM K p ⋏ rat y r) ⋏ rat y φ) := by
    show (rat y (im s (isM K p) (exch r)) ⋏ _) = _
    rw [at_im (ty_isM K hp)]; show (RF.ex s (isM K p ⋏ atx y (exch r)) ⋏ _) = _; rw [ex_at]
  rw [← e]; exact iff_rr o
/-- **∗37·66**: E!!R‘‘β .⊃: α ⊂ R‘‘β .≡. (∃γ) . γ ⊂ β . α = R‘‘γ. -/
theorem k37_66 (hφ : Cla G Ax L φ) (hr : Rela G Ax K L r) (hp : TY G (rpush s rnil) p) : Pr G Ax (EE K t φ r ⊃ᶠ (sb s (isM K p) (isM K (im t φ r)) ≡ᶠ ex66 K L p φ r)) := by
  have oE := ok_EE K hφ.ty hr.ty; have tp := ty_isM K hp; have tI := ty_isM K (im_cla hφ hr).ty
  have oS : OK G (sb s (isM K p) (isM K (im t φ r))) := ⟨Prd.pr, tp, tI⟩
  have t6 := ty66 K L hp hφ.ty hr.ty; have o6 : OK G (ex66 K L p φ r) := ⟨cl_pred PrA.pa, t6⟩
  have c := cls65C hφ hr hp; have cI := im_cla c hr
  -- (1): ∗37·65 . Exp . ∗13·195 . ∗22·43
  have l1 : Pr G Ax (EE K t φ r ⊃ᶠ (sb s (isM K p) (isM K (im t φ r)) ⊃ᶠ ex66 K L p φ r)) := has_name L c.ty ⟨oE, oS, o6⟩ fun g hg => by
    have G0 := gvC (Ax := Ax) L hg; have GI := im_cla G0 hr
    have oe := ok_eq1 (G := G) L (q_lett (as := A1 t) hg) c.ty
    have i : Pr G Ax (rat g _ ⊃ᶠ ex66 K L p φ r) := QTrace.exI (Ax := Ax) hg t6 (cl_pred PrA.pa)
    rw [at66 K L hp hφ.ty hr.ty hg] at i
    have m : ∀ y, G y = some t → Pr G Ax (eq1 L (lett (A1 t) g) (cls65 K p φ r) ⊃ᶠ (rat y (isM L (lett (A1 t) g)) ≡ᶠ rat y (cls65 K p φ r))) := fun y hy => by
      exact by5 F0.cc [eq1_E (Ax := Ax) L (q_lett (as := A1 t) hg) c.ty hy, isM_3 L c.ty c.ex hy]
    have j1 : Pr G Ax (eq1 L (lett (A1 t) g) (cls65 K p φ r) ⊃ᶠ sb t (isM L (lett (A1 t) g)) φ) := genC F0.rich Prd.pr oe (u := isM L (lett (A1 t) g) ⊃ᶠ φ) ⟨G0.ty, hφ.ty⟩ fun y hy => by
      show Pr G Ax (_ ⊃ᶠ (rat y (isM L (lett (A1 t) g)) ⊃ᶠ rat y φ)); exact by5 F0.cc [m y hy, cls65_at (Ax := Ax) hφ hr hp hy]
    have j2 : Pr G Ax (eq1 L (lett (A1 t) g) (cls65 K p φ r) ⊃ᶠ (EE K t φ r ⋏ sb s (isM K p) (isM K (im t φ r)) ⊃ᶠ eq1 K p (im t (isM L (lett (A1 t) g)) r))) := by
      have o2 := ok_eq1 (G := G) K hp GI.ty
      have q := eq1_I (Ax := Ax) K hp GI.ty (C := eq1 L (lett (A1 t) g) (cls65 K p φ r) ⋏ (EE K t φ r ⋏ sb s (isM K p) (isM K (im t φ r)))) ⟨oe, oE, oS⟩ fun x hx => by
        have e2 : Pr G Ax (eq1 L (lett (A1 t) g) (cls65 K p φ r) ⊃ᶠ (Im t (isM L (lett (A1 t) g)) r x ≡ᶠ Im t (cls65 K p φ r) r x)) := Im_iffK G0.ty c.ty hr.ty hx oe fun y hy => by
          have o := ok2 hr.ty hx hy; exact by5 F0.cc [m y hy]
        exact by5 F0.cc [k37_65 (Ax := Ax) hφ hr hp c fun y hy => cls65_at hφ hr hp hy, eq1_E (Ax := Ax) K hp cI.ty hx, k37_1 (Ax := Ax) c hr hx, k37_1 (Ax := Ax) G0 hr hx, e2]
      exact by5 F0.cc [q]
    exact by5 F0.cc [i, j1, j2]
  -- (2): ∗37·2 . ∗13·13 . ∗10·11·23
  have l2 : Pr G Ax (ex66 K L p φ r ⊃ᶠ sb s (isM K p) (isM K (im t φ r))) := exE F0.rich (cl_pred PrA.pa) oS t6 fun g hg => by
    have G0 := gvC (Ax := Ax) L hg; have GI := im_cla G0 hr
    rw [at66 K L hp hφ.ty hr.ty hg]
    have o1 : OK G (sb t (isM L (lett (A1 t) g)) φ) := ⟨Prd.pr, G0.ty, hφ.ty⟩; have o2 := ok_eq1 (G := G) K hp GI.ty
    refine genC F0.rich Prd.pr ⟨o1, o2⟩ (u := isM K p ⊃ᶠ isM K (im t φ r)) ⟨tp, tI⟩ fun x hx => ?_
    show Pr G Ax (_ ⊃ᶠ (rat x (isM K p) ⊃ᶠ rat x (isM K (im t φ r))))
    have oI := ok_Im hx hφ.ty hr.ty
    have j := Im_E (Ax := Ax) hx G0.ty hr.ty F0.rich (C := sb t (isM L (lett (A1 t) g)) φ ⊃ᶠ Im t φ r x) ⟨o1, oI⟩ fun y hy => by
      exact by5 F0.cc [all_at (Ax := Ax) G0.ty hφ.ty hy, Im_I (Ax := Ax) hx hφ.ty hr.ty hy]
    exact by5 F0.cc [j, eq1_E (Ax := Ax) K hp GI.ty hx, k37_1 (Ax := Ax) G0 hr hx, k37_1 (Ax := Ax) hφ hr hx]
  exact by5 F0.cc [l1, l2]
end Names
end M3

#print axioms M3.coUp_sub
#print axioms M3.isM_sub
#print axioms M3.ty_coUp
#print axioms M3.ty_isMB
#print axioms M3.gv
#print axioms M3.ty_gv
#print axioms M3.at_gv
#print axioms M3.imF
#print axioms M3.at_imF
#print axioms M3.ty_imF
#print axioms M3.gvC
#print axioms M3.has_name
#print axioms M3.ok_and
#print axioms M3.Im_iffK
#print axioms M3.ex66
#print axioms M3.ty66
#print axioms M3.at66
#print axioms M3.ex_at
#print axioms M3.Rela.flip
#print axioms M3.Cla.and
#print axioms M3.cls65
#print axioms M3.cls65C
#print axioms M3.cls65_at
#print axioms M3.k37_66
