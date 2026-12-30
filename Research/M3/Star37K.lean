import Research.M3.Star37J
/-
∗37 · R⃗‘‘β and R⃖‘‘α, ∗37·7 to ·791; and ∗37·31·311, where R⃗ stands beside R_∈.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

R⃗ is `sect R.hat` and R⃖ is `sect R.cnv` (∗32·01·02), so what is needed is proved once of `sect P`, for any P. The hypothesis "E!!R⃗‘‘β", which PM leave out from ∗37·7 on
because it "is always verified, in virtue of ∗32·12·121" (p. 308), is discharged by `EE_of`: ∗32·12 (or ·121) . ∗2·02 . ∗10·11, and (∗37·05).
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d s t u v : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

section K
variable [F0 : Red12 G Ax] [Prd a] [Prd b] [Prd c] [Prd s] [Prd t] [Prd u] {x y z g h : Nat} {K : Kd s} {L : Kd t} {M : Kd u} {r q p φ ψ C k : RF}
instance (P : Rl G a b) : RdC Ax (sect P) := ⟨F0.red PrA.pa (sect P).ty⟩
instance (P : Rl G a b) : Sec1 Ax P := ⟨fun y hy => ⟨F0.red PrA.pa (P.sec y hy).ty⟩⟩
/-- "αR⃗y". -/
abbrev ar (P : Rl G a b) : RF := isR (.cs a) (.tm b) (sect P).f
theorem arR (P : Rl G a b) : Rela G Ax (.cs a) (.tm b) (ar P) := relR _ _ (sect P)

/-! ## 1. Relations whose values are the classes k(y) -/
omit [Prd u] in
/-- If αRy .≡. α = k(y), the value of R for y is k(y). -/
theorem V_of (R : Rela G Ax (.cs a) M r) (hy : G y = some u) (hk : TY G (rpush a rnil) k) (e : ∀ x, G x = some (cl (A1 a)) → Pr G Ax (rat2 x y r ≡ᶠ eq1 (.tm a) (lett (A1 a) x) k)) (hg : G g = some (cl (A1 a))) :
    Pr G Ax (Val (.cs a) r g y ≡ᶠ eq1 (.tm a) (lett (A1 a) g) k) := by
  have o1 := ok_eq1 (G := G) (.tm a) (q_lett (as := A1 a) hg) hk
  have k1 := V_I (Ax := Ax) (.cs a) R.ty hg hy o1 fun x hx => by exact by5 F0.cc [e x hx, eqR1 (Ax := Ax) hg hx hk]
  exact by5 F0.cc [k1, V_mem (Ax := Ax) (.cs a) R.ty hg hy, e g hg]
theorem ar_at (P : Rl G a b) (hy : G y = some b) (hx : G x = some (cl (A1 a))) : Pr G Ax (rat2 x y (ar P) ≡ᶠ eq1 (.tm a) (lett (A1 a) x) (rat y P.f)) := by
  show Pr G Ax (rat2 x y (memVV (A1 a) b (sect P).f) ≡ᶠ _)
  rw [open_memVV (sect P).ty]; exact q1 P (Kls.var (A1 a) x hx) hy
theorem V_ar (P : Rl G a b) (hy : G y = some b) (hg : G g = some (cl (A1 a))) : Pr G Ax (Val (.cs a) (ar P) g y ≡ᶠ eq1 (.tm a) (lett (A1 a) g) (rat y P.f)) :=
  V_of (arR P) hy (P.sec y hy).ty (fun _ hx => ar_at P hy hx) hg
omit [Prd s] in
/-- E!!R⃗‘‘β, from ∗32·12 (∗32·121): the step from (y) . E!R⃗‘y is ∗2·02 . ∗10·11, as ∗2·02 . ∗10·11·27 at ∗37·601. -/
theorem EE_of (hφ : TY G (rpush t rnil) φ) (e : ∀ y, G y = some t → Pr G Ax (rat y (EV K r))) : Pr G Ax (EE K t φ r) :=
  gen0 F0.rich Prd.pr (u := φ ⊃ᶠ EV K r) fun y hy => by
    have o := qrat_ok hy hφ
    show Pr G Ax (rat y φ ⊃ᶠ rat y (EV K r)); exact by5 F0.cc [e y hy]
/-- E!R⃗‘y is `RefE`. -/
theorem EV_ar (P : Rl G a b) (y : Nat) : rat y (EV (.cs a) (ar P)) = RefE P y := at_EV _ _ _
theorem E12 (R : Rl G a b) : ∀ y, G y = some b → Pr G Ax (rat y (EV (.cs a) (ar R.hat))) := fun y hy => by rw [EV_ar]; exact p32_12 R hy
theorem E121 (R : Rl G a b) : ∀ x, G x = some a → Pr G Ax (rat x (EV (.cs b) (ar R.cnv))) := fun x hx => by rw [EV_ar]; exact p32_121 R hx
/-- "y ∈ R⃗‘z" with a name for R⃗‘z. -/
theorem inRef_V (P : Rl G b c) (hz : G z = some c) (hh : G h = some (cl (A1 b))) (hy : G y = some b) : Pr G Ax (eq1 (.tm b) (lett (A1 b) h) (rat z P.f) ⊃ᶠ (rat y (inRef P z) ≡ᶠ rat y (nm b h))) := by
  have m1 : Pr G Ax (rat y (inRef P z) ≡ᶠ rat2 y z P.f) := by rw [open_xIn (ty_refV P hz)]; exact q18_at P hz hy
  have tk : TY G (rpush b rnil) (rat z P.f) := (P.sec z hz).ty
  have m2 := eq1_E (Ax := Ax) (.tm b) (q_lett (as := A1 b) hh) tk hy
  have m3 : Pr G Ax (rat y (isM (.tm b) (rat z P.f)) ≡ᶠ rat y (rat z P.f)) := (f20_3 (Ax := Ax) (P.sec z hz)).at1 hy
  rw [open_swap] at m3
  have o := ok_eq1 (G := G) (.tm b) (q_lett (as := A1 b) hh) tk
  exact by5 F0.cc [m1, m2, m3]
/-- (z) . P_∈‘Q⃗‘z = R‘z, if the value of R for z is k and k = P‘‘Q⃗‘z. -/
theorem l72 (R : Rela G Ax (.cs a) (.tm c) r) (hz : G z = some c) (hk : TY G (rpush a rnil) k) (e : ∀ x, G x = some (cl (A1 a)) → Pr G Ax (rat2 x z r ≡ᶠ eq1 (.tm a) (lett (A1 a) x) k)) (hp : TY G (pushN (A2 a b) rnil) p) (Q : Rl G b c) :
    Pr G Ax (eq1 (.tm a) k (im b (inRef Q z) p) ⊃ᶠ rat z (DDV (.cs a) (cmp (.cs b) (rE a b p) (ar Q)) r)) := by
  have Rp := rER (Ax := Ax) hp; have Rq := arR (Ax := Ax) Q; have tc := ty_cmp Rp.ty (.cs b) Rq.ty; have tQ : TY G (rpush b rnil) (rat z Q.f) := (Q.sec z hz).ty
  have tI := ty_im (s := a) (ty_inRef Q hz) hp
  have oD := qrat_ok hz (ty_DDV tc (.cs a) R.ty); have oE := ok_eq1 (G := G) (.tm a) hk tI
  refine has_name (.tm b) tQ ⟨oE, oD⟩ fun h hh => ?_
  have ch := im_cla (Ax := Ax) (K := .tm a) (nmC hh) (relT hp)
  have oh := ok_eq1 (G := G) (.tm b) (q_lett (as := A1 b) hh) tQ
  refine has_name (.tm a) ch.ty ⟨oh, oE, oD⟩ fun g hg => ?_
  have lg := q_lett (as := A1 a) hg
  have og := ok_eq1 (G := G) (.tm a) lg ch.ty
  have e1 : Pr G Ax (eq1 (.tm b) (lett (A1 b) h) (rat z Q.f) ⋏ eq1 (.tm a) (lett (A1 a) g) (im b (nm b h) p) ⋏ eq1 (.tm a) k (im b (inRef Q z) p) ⊃ᶠ eq1 (.tm a) (lett (A1 a) g) k) := eq1_I (.tm a) lg hk ⟨oh, og, oE⟩ fun x hx => by
    have m : Pr G Ax (eq1 (.tm b) (lett (A1 b) h) (rat z Q.f) ⊃ᶠ (Im b (inRef Q z) p x ≡ᶠ Im b (nm b h) p x)) := Im_iffK (ty_inRef Q hz) (nmC (Ax := Ax) hh).ty hp hx oh fun y hy => by
      have o := ok2 hp hx hy; exact by5 F0.cc [inRef_V (Ax := Ax) Q hz hh hy]
    have m1 : Pr G Ax (rat x (isM (.tm a) (im b (inRef Q z) p)) ≡ᶠ Im b (inRef Q z) p x) := k37_1 (Ax := Ax) (K := .tm a) (claT (ty_inRef Q hz)) (relT hp) hx
    exact by5 F0.cc [eq1_E (Ax := Ax) (.tm a) lg ch.ty hx, eq1_E (Ax := Ax) (.tm a) hk tI hx, m, m1, k37_1 (Ax := Ax) (K := .tm a) (nmC hh) (relT hp) hx]
  have ov := ok_Val (.cs b) Rq.ty hh hz; have ow := ok_Val (.cs a) Rp.ty hg hh
  have e2 := V_I (Ax := Ax) (.cs a) tc hg hz (C := Val (.cs b) (ar Q) h z ⋏ Val (.cs a) (rE a b p) g h) ⟨ov, ow⟩ fun x hx => by
    exact by5 F0.cc [cmp_V (Ax := Ax) (.cs b) Rp.ty (fun y y' hy hy' => Rp.ex.2 x y y' hx hy hy') Rq.ty hx hz hh, V_at (Ax := Ax) (.cs a) Rp.ty hg hh hx]
  exact by5 F0.cc [e1, e2, V_ar (Ax := Ax) Q hz hh, V_re (Ax := Ax) hp hg hh, V_of (Ax := Ax) R hz hk e hg, V_DDV (Ax := Ax) (.cs a) tc R.ty hz hg]

/-! ## 2. ∗37·31·311 -/
instance {a b c d : RTy} [Prd a] [Prd b] [Prd c] [Prd d] (W : Arr G Ax a b c d) : Sg11 W := ⟨F0.red PrA.pa (ty_sgF W)⟩
section Sg
variable [Prd d]
/-- "α{sg‘R}y", sg‘R being a description: `W` is sg or gs. -/
abbrev sgR (W : Arr G Ax a b c d) (S : Rl G c d) : RF := xDD a b (sgV W S)
theorem sgR_at (W : Arr G Ax a b c d) (S : Rl G c d) (hy : G y = some b) (hx : G x = some (cl (A1 a))) : Pr G Ax (rat2 x y (sgR W S) ≡ᶠ eq1 (.tm a) (lett (A1 a) x) (rat y (W.obj S).f)) := by
  rw [open_xDD (ty_sgV W S)]
  exact iff_syll F0.cc (putK (ty_sgV W S) (sect (W.obj S)) (g23_all W S) hx hy) (q1 (W.obj S) (Kls.var (A1 a) x hx) hy)
theorem sgRR (W : Arr G Ax a b c d) (S : Rl G c d) : Rela G Ax (.cs a) (.tm b) (sgR W S) :=
  (arR (W.obj S)).of (ty_xDD (ty_sgV W S)) fun x y hx hy => by
    have o := ok_eq1 (G := G) (.tm a) (q_lett (as := A1 a) hx) ((W.obj S).sec y hy).ty
    exact iff_syll F0.cc (sgR_at W S hy hx) (iff_comm' F0.cc (ar_at (W.obj S) hy hx))
end Sg
omit [Prd u] in
/-- The lines of ∗37·31 and ·311: from {sg‘S}‘z = P‘‘Q⃗‘z, for every z, to sg‘S = P_∈ | Q⃗. -/
theorem l31 [Prd u] [Prd v] (W : Arr G Ax a c u v) (S : Rl G u v) (hp : TY G (pushN (A2 a b) rnil) p) (Q : Rl G b c)
    (e : ∀ z (hz : G z = some c), Pr G Ax (SgY W S z (isK (imgK (ty_inRef Q hz) hp)))) :
    Pr G Ax (SgD W S (isV (So a) (Xs a c) (prd (cl (A1 b)) (rE a b p) (ar Q)))) := by
  have Rs := sgRR (Ax := Ax) W S; have Rp := rER (Ax := Ax) hp; have Rq := arR (Ax := Ax) Q; have tc := ty_cmp Rp.ty (.cs b) Rq.ty; have R2 := prdR Rp Rq
  have l1 : Pr G Ax (.all c (DDV (.cs a) (sgR W S) (cmp (.cs b) (rE a b p) (ar Q)))) := gen0 F0.rich Prd.pr fun z hz => by -- (1): ∗37·11·3
    have tk : TY G (rpush a rnil) (rat z (W.obj S).f) := ((W.obj S).sec z hz).ty
    have k1 : Pr G Ax (eq1 (.tm a) (rat z (W.obj S).f) (im b (inRef Q z) p)) := by_iff F0.cc (e z hz) (putS_eq (Lid Ax) (ty_sgY W S hz) ((W.obj S).sec z hz).ty (F0.red PrA.pa ((W.obj S).sec z hz).ty) (sgY_all W S hz) (imgK (ty_inRef Q hz) hp).ty)
    exact .mp (.mp k1 (l72 Rs hz tk (fun x hx => sgR_at W S hz hx) hp Q)) (k14_131 (.cs a) tc Rs.ty hz)
  have l2 : Pr G Ax (eq2 (.cs a) (.tm c) (sgR W S) (prd (cl (A1 b)) (rE a b p) (ar Q))) := .mp l1 (k34_42e Rs Rp Rq) -- ∗34·42
  have t0 := (sect (W.obj S)).ty
  have l3 : Pr G Ax (eq2 (.cs a) (.tm c) (sect (W.obj S)).f (prd (cl (A1 b)) (rE a b p) (ar Q))) := eq2_cong Rs.ty t0 R2.ty R2.ty (fun x z hx hz => by -- sg‘S being a description: uncited, ∗21·57
    have o := ok2 (ty_isR (.cs a) (.tm c) Rs.ty) hx hz
    exact by5 F0.cc [isR_3 (Ax := Ax) (.cs a) (.tm c) Rs.ty Rs.ex hx hz, sgR_at (Ax := Ax) W S hz hx, ar_at (Ax := Ax) (W.obj S) hz hx]) (fun x z hx hz => iff_rr (ok2 (ty_isR (.cs a) (.tm c) R2.ty) hx hz)) l2
  exact by_iff F0.cc l3 (iff_comm' F0.cc (putS_eq Lso (ty_sgV W S) t0 (F0.red PrA.pa t0) (g23_all W S) R2.ty))
/-- **∗37·31**: sg‘(P | Q) = P_∈ | Q⃗. -/
theorem p37_31 (P : Rl G a b) (Q : Rl G b c) : Pr G Ax (SgD (sgW G Ax a c) (P.prod Q) (isV (So a) (Xs a c) (prd (cl (A1 b)) (rE a b ∊P) (ar Q.hat)))) := l31 (sgW G Ax a c) (P.prod Q) (tyM P) Q.hat fun _ hz => p37_3 P Q hz
/-- **∗37·311**: gs‘(P | Q) = (Q̆)_∈ | P⃖. "Similar proof." -/
theorem p37_311 (P : Rl G a b) (Q : Rl G b c) : Pr G Ax (SgD (gsW G Ax a c) (P.prod Q) (isV (So c) (Xs c a) (prd (cl (A1 b)) (rE c b ∊Q.cnv) (ar P.cnv)))) := l31 (gsW G Ax a c) (P.prod Q) (tyM Q.cnv) P.cnv fun _ hx => p37_301 P Q hx

/-! ## 3. Λ, "∃!α", "α ∈ Cls" and Cnv‘R⃗ at these types -/
/-- **∗24·01·02** at any kind: V = x̂(x = x), Λ = −V. -/
def vcK (K : Kd s) : RF := (eqv K)⟪bound 0, bound 0⟫
def lcK (K : Kd s) : RF := .neg (isM K (vcK K))
omit [Prd s] in
theorem vcK_at (K : Kd s) (x : Nat) : rat x (vcK K) = Eqn K x x := by
  show _ = rat2 x x (eqv K); rw [rat22 (G := fun _ => none) (a := s) (b := s) (ty_eqv K rnil)]; exact put2_act (s := openA (free x)) fun _ => rfl
omit [Prd s] in
theorem vcC (K : Kd s) : Cla G Ax K (vcK K) := ⟨ty_put2 (a := s) (b := s) (ty_eqv K rnil) (.idx rfl) (.idx rfl), fun x y hx hy => by
  rw [vcK_at, vcK_at]; have o := ok_Eqn K hx hy; exact by5 F0.cc [Eqn_refl (Ax := Ax) K hx, Eqn_refl (Ax := Ax) K hy]⟩
/-- **∗24·104·105**: x ∈ V, x ∼∈ Λ. -/
theorem inVK (K : Kd s) (hx : G x = some s) : Pr G Ax (rat x (isM K (vcK K))) := by
  have c := vcC (G := G) (Ax := Ax) K; have k := isM_3 (Ax := Ax) K c.ty c.ex hx; rw [vcK_at] at k
  exact by5 F0.cc [k, Eqn_refl (Ax := Ax) K hx]
theorem lcC (K : Kd s) : Cla G Ax K (lcK K) := ⟨(mCla (vcC (G := G) (Ax := Ax) K)).ty, fun x y hx hy => by
  show Pr G Ax (_ ⊃ᶠ (∼ᶠ(rat x (isM K (vcK K))) ⊃ᶠ ∼ᶠ(rat y (isM K (vcK K))))); have o := ok_Eqn K hx hy; exact by5 F0.cc [inVK (Ax := Ax) K hx, inVK (Ax := Ax) K hy]⟩
theorem ninL (K : Kd s) (hx : G x = some s) : Pr G Ax (∼ᶠ(rat x (isM K (lcK K)))) := by
  have c := lcC (G := G) (Ax := Ax) K; have k := isM_3 (Ax := Ax) K c.ty c.ex hx
  have k : Pr G Ax (rat x (isM K (lcK K)) ≡ᶠ ∼ᶠ(rat x (isM K (vcK K)))) := k
  exact by5 F0.cc [k, inVK (Ax := Ax) K hx]
/-- **∗24·51**: ∼∃!κ .≡. κ = Λ. -/
theorem k24_51 (K : Kd s) (hp : TY G (rpush s rnil) p) : Pr G Ax (∼ᶠ(.ex s (isM K p)) ≡ᶠ eq1 K p (lcK K)) := by
  have c := lcC (G := G) (Ax := Ax) K; have tp := ty_isM K hp; have tl := ty_isM K c.ty
  have oX : OK G (.ex s (isM K p)) := ⟨Prd.pr, tp⟩; have oE := ok_eq1 K hp c.ty
  have k1 := eq1_I (Ax := Ax) K hp c.ty (C := ∼ᶠ(.ex s (isM K p))) oX fun x hx => by
    have i := QTrace.exI (Ax := Ax) hx tp Prd.pr
    have i : Pr G Ax (rat x (isM K p) ⊃ᶠ .ex s (isM K p)) := i
    exact by5 F0.cc [i, ninL (Ax := Ax) K hx]
  have k2 := exE (Ax := Ax) F0.rich Prd.pr (u := isM K p) (C := ∼ᶠ(eq1 K p (lcK K))) oE tp fun x hx => by exact by5 F0.cc [eq1_E (Ax := Ax) K hp c.ty hx, ninL (Ax := Ax) K hx]
  exact by5 F0.cc [k1, k2]
/-- "∃!α" and "α ∈ Cls" say of α what does not depend on the function by which it is given. -/
theorem exVC : Cla G Ax (.cs a) (exV (A1 a)) := ⟨ty_exV, fun x y hx hy => by
  rw [open_exV hx, open_exV hy, Eqn_cs]
  show Pr G Ax (eq1 (.tm a) (lett (A1 a) x) (lett (A1 a) y) ⊃ᶠ _)
  have tx := ty_isM (.tm a) (q_lett (G := G) (as := A1 a) hx); have ty' := ty_isM (.tm a) (q_lett (G := G) (as := A1 a) hy)
  exact ex_impC F0.rich F0.cc Prd.pr (ok_eq1 (.tm a) (q_lett (as := A1 a) hx) (q_lett (as := A1 a) hy)) (u := isM (.tm a) (lett (A1 a) x)) (w := isM (.tm a) (lett (A1 a) y)) tx ty' fun z hz => by
    exact by5 F0.cc [eq1_E (Ax := Ax) (.tm a) (q_lett (as := A1 a) hx) (q_lett (as := A1 a) hy) hz]⟩
/-- "y(Cnv‘R)x" as a function of y and x, Cnv‘R being a description: ∗30·01 with ∗21·072. -/
def cnvR (K : Kd s) (L : Kd t) (r : RF) : RF := .ex (cl (A2 t s)) (.conj (IsVS (op2 L K) (A2 t s) (vO (op2 L K) (op2 K L) (A2 t s) (A2 s t) (pC K L) r)) (rapply rot3 (isRv L K (cv (A2 t s)))))
include F0 in
theorem ty_cnvR (hr : TY G (pushN (A2 s t) rnil) r) : TY G (pushN (A2 t s) rnil) (cnvR K L r) := by
  refine ⟨cl_pred PrA.pa, q_more (q_IsVS (law2 L K) (ty_vO (lawful2 (Ax := Ax) L K) (lawful2 (Ax := Ax) K L) (fnC_ (Ax := Ax) K L).ty hr)) _, ?_⟩
  exact qtyped_apply (B := pushN (A2 t s) (rpush (cl (A2 t s)) rnil)) ⟨fun _ _ e => .var e, fun i c e => by match i, e with | 0, e => exact .idx e | 1, e => exact .idx e | 2, e => exact .idx e | i+3, e => cases e⟩ (ty_isRv L K (cv_typed (A2 t s) rnil))
/-- **∗31·131** at these types: y(Cnv‘R)x .≡. xRy. -/
theorem cnvR_at (hr : TY G (pushN (A2 s t) rnil) r) (hx : G x = some s) (hy : G y = some t) : Pr G Ax (rat2 y x (cnvR K L r) ≡ᶠ rat2 x y (isR K L r)) := by
  have tv := q_IsVS (G := G) (law2 L K) (ty_vO (lawful2 (Ax := Ax) L K) (lawful2 (Ax := Ax) K L) (fnC_ (Ax := Ax) K L).ty hr)
  have e : rat2 y x (cnvR K L r) = CCo K L r (rapply ⟨free, fun | 0 => free x | 1 => free y | i+2 => bound i⟩ (isRv L K (cv (A2 t s)))) := by
    show RF.ex _ (.conj (rapply _ (rapply _ (IsVS _ _ _))) (rapply _ (rapply _ (rapply rot3 _)))) = _
    rw [fix1 tv (fun _ => rfl) rfl, fix1 tv (fun _ => rfl) rfl]
    refine congrArg (fun w => RF.ex (cl (A2 t s)) (.conj (IsVS (op2 L K) (A2 t s) (vO (op2 L K) (op2 K L) (A2 t s) (A2 s t) (pC K L) r)) w)) ?_
    rw [rapply_then (e := ⟨free, fun | 0 => bound 0 | 1 => free x | 2 => free y | i+3 => bound (i+1)⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | 2 => rfl | _+3 => rfl⟩]
    exact rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | 2 => rfl | _+3 => rfl⟩
  have tR := ty_isRv (G := G) L K (cv_typed (A2 t s) rnil)
  rw [e]
  refine putC K L hr (qtyped_apply ⟨fun _ _ e => .var e, fun i c e => by match i, e with | 0, e => cases e; exact .var hx | 1, e => cases e; exact .var hy | 2, e => exact .idx e | i+3, e => cases e⟩ tR) (ok2 (ty_isR K L hr) hx hy) fun g hg => ?_
  have lg := q_lett (as := A2 t s) hg
  have e2 : rat g (rapply ⟨free, fun | 0 => free x | 1 => free y | i+2 => bound i⟩ (isRv L K (cv (A2 t s)))) = rat2 y x (isR L K (lett (A2 t s) g)) := by
    rw [← open_Rv L K hg]
    show rapply _ (rapply _ _) = rapply _ (rapply _ (rapply _ _))
    rw [rapply_then (e := ⟨free, fun | 0 => free x | 1 => free y | 2 => free g | i+3 => bound i⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | 2 => rfl | _+3 => rfl⟩]
    rw [rapply_then (e := ⟨free, fun | 0 => bound 0 | 1 => free y | 2 => free g | i+3 => bound (i+1)⟩) (d := under (openA (free y))) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | 2 => rfl | _+3 => rfl⟩]
    exact (rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | 2 => rfl | _+3 => rfl⟩).symm
  rw [e2]
  have Rf : Rela G Ax L K (exch (isR K L r)) := (relR (Ax := Ax) K L ⟨r, hr⟩).flip
  have m := coS2_E (Ax := Ax) L K lg Rf.ty hy hx
  have m2 := isR_3 (Ax := Ax) L K Rf.ty Rf.ex hy hx; rw [at_flip] at m2
  have o := ok_coS2 L K lg Rf.ty; have o1 := ok2 (ty_isR L K lg) hy hx; have o2 := ok2 (ty_isR K L hr) hx hy
  show Pr G Ax (CoS (op2 L K) (A2 t s) (lett (A2 t s) g) (exch (isR K L r)) ⊃ᶠ _)
  exact by5 F0.cc [m, m2]

/-! ## 4. ∗37·7 to ·713 -/
section Seven
variable (R P : Rl G a b) (Q : Rl G b c) (α : Kls G (A1 a)) (β : Kls G (A1 b)) (κ : Kls G (A1 (cl (A1 a)))) (μ : Kls G (A1 (cl (A1 b))))
/-- E!!R⃗‘‘β and E!!R⃖‘‘α, by the sentence of p. 308. -/
theorem E308 : Pr G Ax (EE (.cs a) b ∊β (ar R.hat)) := EE_of (tyM β) (E12 R)
theorem E308' : Pr G Ax (EE (.cs b) a ∊α (ar R.cnv)) := EE_of (tyM α) (E121 R)
/-- **∗37·7**: R⃗‘‘β = α̂{(∃y) . y ∈ β . α = R⃗‘y} [∗37·6 . ∗32·12]. -/
theorem p37_7 : Pr G Ax (eq1 (.cs a) (im b ∊β (ar R.hat)) (im b ∊β (eqV (.cs a) (ar R.hat)))) := .mp (E308 R β) (p37_6 (K := .cs a) (L := .tm b) R.arr β)
/-- **∗37·701**: R⃖‘‘α = β̂{(∃x) . x ∈ α . β = R⃖‘x} [∗37·6 . ∗32·121]. -/
theorem p37_701 : Pr G Ax (eq1 (.cs b) (im a ∊α (ar R.cnv)) (im a ∊α (eqV (.cs b) (ar R.cnv)))) := .mp (E308' R α) (p37_6 (K := .cs b) (L := .tm a) R.arl α)
/-- **∗37·702**: R⃗‘‘β ⊂ κ .≡: y ∈ β .⊃ᵧ. R⃗‘y ∈ κ [∗37·61]. -/
theorem p37_702 : Pr G Ax (sb (cl (A1 a)) (isM (.cs a) (im b ∊β (ar R.hat))) (inn (.cs a) κ) ≡ᶠ .all b (∊β ⊃ᶠ DV (.cs a) (ar R.hat) (inn (.cs a) κ))) := .mp (E308 R β) (p37_61 (K := .cs a) (L := .tm b) R.arr κ β)
/-- **∗37·703**: R⃖‘‘β ⊂ κ .≡: x ∈ β .⊃ₓ. R⃖‘x ∈ κ [∗37·61]. -/
theorem p37_703 : Pr G Ax (sb (cl (A1 b)) (isM (.cs b) (im a ∊α (ar R.cnv))) (inn (.cs b) μ) ≡ᶠ .all a (∊α ⊃ᶠ DV (.cs b) (ar R.cnv) (inn (.cs b) μ))) := .mp (E308' R α) (p37_61 (K := .cs b) (L := .tm a) R.arl μ α)
/-- **∗37·704**: y ∈ α .⊃. R⃗‘y ∈ R⃗‘‘α [∗37·62 . ∗32·12]. -/
theorem p37_704 (hy : G y = some b) : Pr G Ax (rat y ∊β ⊃ᶠ rat y (DV (.cs a) (ar R.hat) (isM (.cs a) (im b ∊β (ar R.hat))))) := by
  have k : Pr G Ax (rat y (EV (.cs a) (ar R.hat)) ⋏ rat y ∊β ⊃ᶠ rat y (DV (.cs a) (ar R.hat) (isM (.cs a) (im b ∊β (ar R.hat))))) := p37_62 (K := .cs a) (L := .tm b) R.arr β hy
  exact by5 F0.cc [k, E12 (Ax := Ax) R y hy]
/-- **∗37·705**: x ∈ α .⊃. R⃖‘x ∈ R⃖‘‘α [∗37·62 . ∗32·121]. -/
theorem p37_705 (hx : G x = some a) : Pr G Ax (rat x ∊α ⊃ᶠ rat x (DV (.cs b) (ar R.cnv) (isM (.cs b) (im a ∊α (ar R.cnv))))) := by
  have k : Pr G Ax (rat x (EV (.cs b) (ar R.cnv)) ⋏ rat x ∊α ⊃ᶠ rat x (DV (.cs b) (ar R.cnv) (isM (.cs b) (im a ∊α (ar R.cnv))))) := p37_62 (K := .cs b) (L := .tm a) R.arl α hx
  exact by5 F0.cc [k, E121 (Ax := Ax) R x hx]
/-- **∗37·706**: α ∈ R⃗‘‘β .⊃ₐ. ψα :≡: y ∈ β .⊃ᵧ. ψ(R⃗‘y) [∗37·63]. -/
theorem p37_706 (h : TY G (rpush (cl (A1 a)) rnil) ψ) : Pr G Ax (sb (cl (A1 a)) (isM (.cs a) (im b ∊β (ar R.hat))) (op1 (.cs a) ψ) ≡ᶠ .all b (∊β ⊃ᶠ DV (.cs a) (ar R.hat) (op1 (.cs a) ψ))) := .mp (E308 R β) (p37_63 (K := .cs a) (L := .tm b) R.arr β h)
/-- **∗37·707**: β ∈ R⃖‘‘α .⊃ᵦ. ψβ :≡: x ∈ α .⊃ₓ. ψ(R⃖‘x) [∗37·63]. -/
theorem p37_707 (h : TY G (rpush (cl (A1 b)) rnil) ψ) : Pr G Ax (sb (cl (A1 b)) (isM (.cs b) (im a ∊α (ar R.cnv))) (op1 (.cs b) ψ) ≡ᶠ .all a (∊α ⊃ᶠ DV (.cs b) (ar R.cnv) (op1 (.cs b) ψ))) := .mp (E308' R α) (p37_63 (K := .cs b) (L := .tm a) R.arl α h)
/-- **∗37·708**: (∃α) . α ∈ R⃗‘‘β . ψα .≡. (∃y) . y ∈ β . ψ(R⃗‘y) [∗37·64]. -/
theorem p37_708 (h : TY G (rpush (cl (A1 a)) rnil) ψ) : Pr G Ax (.ex (cl (A1 a)) (isM (.cs a) (im b ∊β (ar R.hat)) ⋏ op1 (.cs a) ψ) ≡ᶠ .ex b (∊β ⋏ DV (.cs a) (ar R.hat) (op1 (.cs a) ψ))) := iff_comm' F0.cc (.mp (E308 R β) (p37_64 (K := .cs a) (L := .tm b) R.arr β h))
/-- **∗37·709**: (∃α) . α ∈ R⃖‘‘β . ψα .≡. (∃x) . x ∈ β . ψ(R⃖‘x) [∗37·64]. -/
theorem p37_709 (h : TY G (rpush (cl (A1 b)) rnil) ψ) : Pr G Ax (.ex (cl (A1 b)) (isM (.cs b) (im a ∊α (ar R.cnv)) ⋏ op1 (.cs b) ψ) ≡ᶠ .ex a (∊α ⋏ DV (.cs b) (ar R.cnv) (op1 (.cs b) ψ))) := iff_comm' F0.cc (.mp (E308' R α) (p37_64 (K := .cs b) (L := .tm a) R.arl α h))
/-- ∗37·65 with (Cnv‘R)‘‘α ∩ β in place of R̆‘‘α ∩ β, when E!!R‘‘β. -/
theorem l71 (S : Rl G s t) (α : Kls G (A1 s)) (β : Kls G (A1 t)) (e : Pr G Ax (EE K t (inn L β) (rl K L S))) : Pr G Ax (sb s (inn K α) (isM K (im t (inn L β) (rl K L S))) ⊃ᶠ eq1 K α.f (im t (cap65 K L α.f β.f (cnvR K L S.f)) (rl K L S))) := by
  have h := cap65_ok (Ax := Ax) α β (relR K L S) (ty_cnvR (Ax := Ax) S.ty) fun x y hx hy => cnvR_at S.ty hx hy
  have k := k37_65 (Ax := Ax) (claM L β) (relR K L S) α.ty h.1 h.2
  have cB := claM (Ax := Ax) L β; have cI := im_cla (Ax := Ax) cB (relR K L S)
  have o1 : OK G (sb s (inn K α) (isM K (im t (inn L β) (rl K L S)))) := ⟨Prd.pr, (claM (Ax := Ax) K α).ty, ty_isM K cI.ty⟩
  exact by5 F0.cc [e, k]
/-- **∗37·71**: κ ⊂ R⃗‘‘β .⊃. κ = R⃗‘‘{(Cnv‘R⃗)‘‘κ ∩ β} [∗37·65]. -/
theorem p37_71 : Pr G Ax (sb (cl (A1 a)) (inn (.cs a) κ) (isM (.cs a) (im b ∊β (ar R.hat))) ⊃ᶠ eq1 (.cs a) κ.f (im b (cap65 (.cs a) (.tm b) κ.f β.f (cnvR (.cs a) (.tm b) R.arr.f)) (ar R.hat))) := l71 (K := .cs a) (L := .tm b) R.arr κ β (E308 R β)
/-- **∗37·711**: κ ⊂ R⃖‘‘β .⊃. κ = R⃖‘‘{(Cnv‘R⃖)‘‘κ ∩ β} [∗37·65]. -/
theorem p37_711 : Pr G Ax (sb (cl (A1 b)) (inn (.cs b) μ) (isM (.cs b) (im a ∊α (ar R.cnv))) ⊃ᶠ eq1 (.cs b) μ.f (im a (cap65 (.cs b) (.tm a) μ.f α.f (cnvR (.cs b) (.tm a) R.arl.f)) (ar R.cnv))) := l71 (K := .cs b) (L := .tm a) R.arl μ α (E308' R α)
/-- **∗37·712**: κ ⊂ R⃗‘‘β .≡. (∃γ) . γ ⊂ β . κ = R⃗‘‘γ [∗37·66]. -/
theorem p37_712 : Pr G Ax (sb (cl (A1 a)) (inn (.cs a) κ) (isM (.cs a) (im b ∊β (ar R.hat))) ≡ᶠ ex66 (.cs a) (.tm b) κ.f ∊β (ar R.hat)) := .mp (E308 R β) (p37_66 (K := .cs a) (L := .tm b) R.arr κ β)
/-- **∗37·713**: κ ⊂ R⃖‘‘β .≡. (∃γ) . γ ⊂ β . κ = R⃖‘‘γ [∗37·66]. -/
theorem p37_713 : Pr G Ax (sb (cl (A1 b)) (inn (.cs b) μ) (isM (.cs b) (im a ∊α (ar R.cnv))) ≡ᶠ ex66 (.cs b) (.tm a) μ.f ∊α (ar R.cnv)) := .mp (E308' R α) (p37_66 (K := .cs b) (L := .tm a) R.arl μ α)
end Seven

/-! ## 5. ∗37·72 to ·791 -/
section Rest
omit [Prd s] in
theorem eq1_sym (K : Kd s) [Prd s] (hp : TY G (rpush s rnil) p) (hq : TY G (rpush s rnil) q) : Pr G Ax (eq1 K p q ⊃ᶠ eq1 K q p) :=
  eq1_I K hq hp (ok_eq1 K hp hq) fun x hx => by
    have o := qrat_ok hx (ty_isM K hp); have o' := qrat_ok hx (ty_isM K hq); have k := eq1_E (Ax := Ax) K hp hq hx; have oE := ok_eq1 (G := G) K hp hq
    exact by5 F0.cc [k]
/-- The lines of ∗37·72 and ·721: Hp .⊃. (z) . P_∈‘Q⃗‘z = R⃗‘z .⊃. P_∈‘‘Q⃗‘‘γ = R⃗‘‘γ. -/
theorem l72' (R : Rl G a c) (hp : TY G (pushN (A2 a b) rnil) p) (Q : Rl G b c) (γ : Kls G (A1 c)) (oC : OK G C)
    (e : ∀ z, G z = some c → Pr G Ax (C ⊃ᶠ eq1 (.tm a) (rat z R.f) (im b (inRef Q z) p))) :
    Pr G Ax (C ⊃ᶠ eq1 (.cs a) (im c ∊γ (ar R)) (im (cl (A1 b)) (isM (.cs b) (im c ∊γ (ar Q))) (rE a b p))) := by
  have Rp := rER (Ax := Ax) hp; have Rq := arR (Ax := Ax) Q; have Rr := arR (Ax := Ax) R; have tc := ty_cmp Rp.ty (.cs b) Rq.ty; have cγ := claM (Ax := Ax) (.tm c) γ
  have tD := ty_DDV (t := c) tc (.cs a) Rr.ty; have c1 := mCla (im_cla cγ Rq); have c2 := im_cla c1 Rp; have c3 := im_cla cγ Rr
  have l1 : Pr G Ax (C ⊃ᶠ .all c (∊γ ⊃ᶠ DDV (.cs a) (cmp (.cs b) (rE a b p) (ar Q)) (ar R))) := genC F0.rich Prd.pr oC (u := ∊γ ⊃ᶠ DDV (.cs a) (cmp (.cs b) (rE a b p) (ar Q)) (ar R)) ⟨cγ.ty, tD⟩ fun z hz => by
    have tk : TY G (rpush a rnil) (rat z R.f) := (R.sec z hz).ty
    have k := l72 (Ax := Ax) Rr hz tk (fun x hx => ar_at R hz hx) hp Q
    have o1 := qrat_ok hz cγ.ty
    show Pr G Ax (_ ⊃ᶠ (rat z ∊γ ⊃ᶠ rat z (DDV (.cs a) (cmp (.cs b) (rE a b p) (ar Q)) (ar R))))
    have o1 : OK G (rat z ∊γ) := o1
    exact by5 F0.cc [e z hz, k]
  have l2 : Pr G Ax (.all c (∊γ ⊃ᶠ DDV (.cs a) (cmp (.cs b) (rE a b p) (ar Q)) (ar R)) ⊃ᶠ eq1 (.cs a) (im (cl (A1 b)) (isM (.cs b) (im c ∊γ (ar Q))) (rE a b p)) (im c ∊γ (ar R))) := k37_68 cγ Rp Rq Rr -- ∗37·68
  exact s_impT F0.cc (s_impT F0.cc l1 l2) (eq1_sym (.cs a) c2.ty c3.ty)
/-- **∗37·72**: R = P | Q .⊃. R⃗‘‘γ = P‘‘‘Q⃗‘‘γ [∗37·11·302, ∗37·68, (∗37·04)]. The last line of PM has the two sides the other way about. -/
theorem p37_72 (R : Rl G a c) (P : Rl G a b) (Q : Rl G b c) (γ : Kls G (A1 c)) :
    Pr G Ax (R ≐ P.prod Q ⊃ᶠ eq1 (.cs a) (im c ∊γ (ar R.hat)) (im (cl (A1 b)) (isM (.cs b) (im c ∊γ (ar Q.hat))) (rE a b ∊P))) := by
  obtain ⟨x, _, hx⟩ := F0.rich a (predicative_wf _ Prd.pr) 0
  have oC : OK G (R ≐ P.prod Q) := okE R (P.prod Q)
  refine l72' R.hat (tyM P) Q.hat γ oC fun z hz => ?_
  have k := p37_302 (Ax := Ax) (R := R) P Q hx hz
  have r1 : Pr G Ax (RrD R z (isK (imgK (ty_inRef Q.hat hz) (tyM P))) ≡ᶠ eq1 (.tm a) (rat z R.hat.f) (im b (inRef Q.hat z) ∊P)) := ref_iff R.hat hz _
  exact by5 F0.cc [k, r1]
/-- **∗37·721**: R = P | Q .⊃. R⃖‘‘γ = Q̆‘‘‘P⃖‘‘γ. "Proof as in ∗37·72." -/
theorem p37_721 (R : Rl G a c) (P : Rl G a b) (Q : Rl G b c) (γ : Kls G (A1 a)) :
    Pr G Ax (R ≐ P.prod Q ⊃ᶠ eq1 (.cs c) (im a ∊γ (ar R.cnv)) (im (cl (A1 b)) (isM (.cs b) (im a ∊γ (ar P.cnv))) (rE c b ∊Q.cnv))) := by
  obtain ⟨z, _, hz⟩ := F0.rich c (predicative_wf _ Prd.pr) 0
  have oC : OK G (R ≐ P.prod Q) := okE R (P.prod Q)
  refine l72' R.cnv (tyM Q.cnv) P.cnv γ oC fun x hx => ?_
  have k := p37_302 (Ax := Ax) (R := R) P Q hx hz
  have r1 : Pr G Ax (RlD R x (isK (imgK (ty_inRef P.cnv hx) (tyM Q.cnv))) ≡ᶠ eq1 (.tm c) (rat x R.cnv.f) (im b (inRef P.cnv x) ∊Q.cnv)) := ref_iff R.cnv hx _
  exact by5 F0.cc [k, r1]
/-- (y) . E!R⃗‘y -/
theorem A12 (R : Rl G a b) : Pr G Ax (.all b (EV (.cs a) (ar R.hat))) := gen0 F0.rich Prd.pr (u := EV (.cs a) (ar R.hat)) (E12 R)
theorem A121 (R : Rl G a b) : Pr G Ax (.all a (EV (.cs b) (ar R.cnv))) := gen0 F0.rich Prd.pr (u := EV (.cs b) (ar R.cnv)) (E121 R)
/-- **∗37·73**: ∃!β .≡. ∃!R⃗‘‘β .≡. ∃!R⃖‘‘β [∗37·45 . ∗32·12·121]. -/
theorem p37_73 (R : Rl G a a) (β : Kls G (A1 a)) : Pr G Ax ((∃!ᶜ β ≡ᶠ .ex (cl (A1 a)) (isM (.cs a) (im a ∊β (ar R.hat)))) ⋏ (.ex (cl (A1 a)) (isM (.cs a) (im a ∊β (ar R.hat))) ≡ᶠ .ex (cl (A1 a)) (isM (.cs a) (im a ∊β (ar R.cnv))))) := by
  have cβ := claM (Ax := Ax) (.tm a) β
  have k1 : Pr G Ax (.ex (cl (A1 a)) (isM (.cs a) (im a ∊β (ar R.hat))) ≡ᶠ ∃!ᶜ β) := .mp (A12 R) (k37_45 cβ (arR R.hat))
  have k2 : Pr G Ax (.ex (cl (A1 a)) (isM (.cs a) (im a ∊β (ar R.cnv))) ≡ᶠ ∃!ᶜ β) := .mp (A121 R) (k37_45 cβ (arR R.cnv))
  exact by5 F0.cc [k1, k2]
/-- **∗37·731**: β = Λ .≡. R⃗‘‘β = Λ .≡. R⃖‘‘β = Λ [∗37·73 . Transp]; uncited: ∗24·51. The first Λ is of another type than the second and the third (p. 310). -/
theorem p37_731 (R : Rl G a a) (β : Kls G (A1 a)) : Pr G Ax ((β ≐ 𝚲 ≡ᶠ eq1 (.cs a) (im a ∊β (ar R.hat)) (lcK (.cs a))) ⋏ (eq1 (.cs a) (im a ∊β (ar R.hat)) (lcK (.cs a)) ≡ᶠ eq1 (.cs a) (im a ∊β (ar R.cnv)) (lcK (.cs a)))) := by
  haveI : RdC Ax β := ⟨F0.red PrA.pa β.ty⟩
  have cβ := claM (Ax := Ax) (.tm a) β
  have k1 : Pr G Ax (∼ᶠ(.ex (cl (A1 a)) (isM (.cs a) (im a ∊β (ar R.hat)))) ≡ᶠ eq1 (.cs a) (im a ∊β (ar R.hat)) (lcK (.cs a))) := k24_51 (.cs a) (im_cla cβ (arR (Ax := Ax) R.hat)).ty
  have k2 : Pr G Ax (∼ᶠ(.ex (cl (A1 a)) (isM (.cs a) (im a ∊β (ar R.cnv)))) ≡ᶠ eq1 (.cs a) (im a ∊β (ar R.cnv)) (lcK (.cs a))) := k24_51 (.cs a) (im_cla cβ (arR (Ax := Ax) R.cnv)).ty
  have k0 : Pr G Ax (∼ᶠ∃!ᶜ β ≡ᶠ β ≐ 𝚲) := p24_51 β
  have k3 : Pr G Ax ((∃!ᶜ β ≡ᶠ .ex (cl (A1 a)) (isM (.cs a) (im a ∊β (ar R.hat)))) ⋏ (.ex (cl (A1 a)) (isM (.cs a) (im a ∊β (ar R.hat))) ≡ᶠ .ex (cl (A1 a)) (isM (.cs a) (im a ∊β (ar R.cnv))))) := p37_73 R β
  exact by5 F0.cc [k0, k1, k2, k3]
/-- "∃!(R⃗‘y)": with the scope of R⃗‘y the whole, or "x ∈ R⃗‘y" only. PM pass from the one to the other. -/
theorem DV_exV (P : Rl G a b) (hy : G y = some b) : Pr G Ax (rat y (DV (.cs a) (ar P) (exV (A1 a))) ≡ᶠ rat y (exR P)) := by
  have Rp := arR (Ax := Ax) P; have tk : TY G (rpush a rnil) (rat y P.f) := (P.sec y hy).ty
  have o1 := qrat_ok hy (ty_DV Rp.ty (.cs a) (ty_exV (G := G) (as := A1 a))); have o2 := qrat_ok hy (ty_exR (G := G) P)
  refine has_name (.tm a) tk ⟨⟨o1, o2⟩, o2, o1⟩ fun h hh => ?_
  have oE := ok_eq1 (G := G) (.tm a) (q_lett (as := A1 a) hh) tk
  have k1 := V_DV (Ax := Ax) (.cs a) Rp.ty ty_exV (exVC (Ax := Ax)).ex hy hh
  have k2 : Pr G Ax (eq1 (.tm a) (lett (A1 a) h) (rat y P.f) ⊃ᶠ (rat y (exR P) ≡ᶠ rat h (exV (A1 a)))) := by
    rw [open_exR P hy, open_exV hh]
    exact ex_iffC F0.rich F0.cc Prd.pr oE (u := inRef P y) (w := nm a h) (ty_inRef P hy) (nmC (Ax := Ax) hh).ty fun x hx => inRef_V P hy hh hx
  have o3 := qrat_ok hh (ty_exV (G := G) (as := A1 a))
  exact by5 F0.cc [k1, k2, V_ar (Ax := Ax) P hy hh]
/-- The first line of ∗37·74 and ·75: α ∈ R⃗‘‘β .⊃ₐ. ∃!α :≡: y ∈ β .⊃ᵧ. ∃!R⃗‘y. -/
theorem l74 (P : Rl G a b) (β : Kls G (A1 b)) (e : Pr G Ax (EE (.cs a) b ∊β (ar P))) : Pr G Ax (sb (cl (A1 a)) (isM (.cs a) (im b ∊β (ar P))) (exV (A1 a)) ≡ᶠ .all b (∊β ⊃ᶠ exR P)) := by
  have Rp := arR (Ax := Ax) P; have cβ := claM (Ax := Ax) (.tm b) β
  have l1 : Pr G Ax (sb (cl (A1 a)) (isM (.cs a) (im b ∊β (ar P))) (exV (A1 a)) ≡ᶠ .all b (∊β ⊃ᶠ DV (.cs a) (ar P) (exV (A1 a)))) := .mp e (k37_63a cβ Rp exVC) -- ∗37·706
  refine iff_syll F0.cc l1 (all_iff F0.rich F0.cc Prd.pr (u := ∊β ⊃ᶠ DV (.cs a) (ar P) (exV (A1 a))) (w := ∊β ⊃ᶠ exR P) ⟨cβ.ty, ty_DV Rp.ty (.cs a) ty_exV⟩ ⟨cβ.ty, ty_exR P⟩ fun y hy => ?_)
  have o := qrat_ok hy cβ.ty; have o : OK G (rat y ∊β) := o
  show Pr G Ax ((rat y ∊β ⊃ᶠ rat y (DV (.cs a) (ar P) (exV (A1 a)))) ≡ᶠ (rat y ∊β ⊃ᶠ rat y (exR P)))
  exact by5 F0.cc [DV_exV (Ax := Ax) P hy]
section
variable (R : Rl G a b) (α : Kls G (A1 a)) (β : Kls G (A1 b))
/-- **∗37·74**: β ⊂ ᗡ‘R .≡: α ∈ R⃗‘‘β .⊃ₐ. ∃!α [∗37·706, ∗33·31]. -/
theorem p37_74 : Pr G Ax (.all b (∊β ⊃ᶠ xIn b (uI Ax R)) ≡ᶠ sb (cl (A1 a)) (isM (.cs a) (im b ∊β (ar R.hat))) (exV (A1 a))) := by
  haveI : RdC Ax R := ⟨F0.red PrA.pa R.ty⟩
  exact iff_syll F0.cc (p33_31 R β) (iff_comm' F0.cc (l74 R.hat β (E308 R β)))
/-- **∗37·75**: α ⊂ D‘R .≡: β ∈ R⃖‘‘α .⊃ᵦ. ∃!β. "Proof as in ∗37·74." -/
theorem p37_75 : Pr G Ax (.all a (∊α ⊃ᶠ xIn a (uD Ax R)) ≡ᶠ sb (cl (A1 b)) (isM (.cs b) (im a ∊α (ar R.cnv))) (exV (A1 b))) := by
  haveI : RdC Ax R := ⟨F0.red PrA.pa R.ty⟩
  exact iff_syll F0.cc (p33_3 R α) (iff_comm' F0.cc (l74 R.cnv α (E308' R α)))
/-- The printed lines of ∗37·76 and ·761, with P for R or its converse. -/
theorem l76 (P : Rl G a b) (β : Kls G (A1 b)) (k7 : Pr G Ax (eq1 (.cs a) (im b ∊β (ar P)) (im b ∊β (eqV (.cs a) (ar P))))) : Pr G Ax (sb (cl (A1 a)) (isM (.cs a) (im b ∊β (ar P))) (isM (.cs a) (isCls (A1 a)))) := by
  have cβ := claM (Ax := Ax) (.tm b) β; have tβ : TY G (rpush b rnil) ∊β := cβ.ty; have Rp := arR (Ax := Ax) P; have te : TY G (pushN (A2 (cl (A1 a)) b) rnil) (eqV (.cs a) (ar P)) := ty_eqV Rp.ty (.cs a)
  have cI := im_cla cβ Rp; have tI : TY G (rpush (cl (A1 a)) rnil) (im b ∊β (ar P)) := cI.ty
  have ce : Cla G Ax (.cs a) (im b ∊β (eqV (.cs a) (ar P))) := imeq_cla tβ Rp.ty
  have tC : TY G (rpush (cl (A1 a)) rnil) (isCls (A1 a)) := isCls_typed PrA.pa rnil
  refine gen0 F0.rich Prd.pr (u := isM (.cs a) (im b ∊β (ar P)) ⊃ᶠ isM (.cs a) (isCls (A1 a))) fun x hx => ?_
  have lx := q_lett (as := A1 a) hx
  have te' := q_at te hx
  have oC := qrat_ok hx (ty_isM (.cs a) tC)
  -- ∗37·7: α ∈ R⃗‘‘β .⊃. (∃y) . y ∈ β . α = R⃗‘y
  have m1 := isM_3 (Ax := Ax) (.cs a) ce.ty ce.ex hx; rw [at_im tβ] at m1
  have l1 : Pr G Ax (rat x (isM (.cs a) (im b ∊β (ar P))) ⊃ᶠ Im b ∊β (eqV (.cs a) (ar P)) x) := by5 F0.cc [m1, eq1_E (Ax := Ax) (.cs a) tI ce.ty hx, k7]
  -- ∗10·5
  have l2 : Pr G Ax (Im b ∊β (eqV (.cs a) (ar P)) x ⊃ᶠ .ex b (atx x (eqV (.cs a) (ar P)))) := ex_imp F0.rich F0.cc Prd.pr (u := ∊β ⋏ atx x (eqV (.cs a) (ar P))) (w := atx x (eqV (.cs a) (ar P))) ⟨tβ, te'⟩ te' fun y hy => by
    have o := qrat_ok hy tβ; have o : OK G (rat y ∊β) := o; have o2 := ok2 te hx hy
    show Pr G Ax (rat y ∊β ⋏ rat2 x y (eqV (.cs a) (ar P)) ⊃ᶠ rat2 x y (eqV (.cs a) (ar P))); exact by5 F0.cc []
  have l3 : Pr G Ax (.ex b (atx x (eqV (.cs a) (ar P))) ⊃ᶠ rat x (isM (.cs a) (isCls (A1 a)))) := exE F0.rich Prd.pr oC te' fun y hy => by
    show Pr G Ax (rat2 x y (eqV (.cs a) (ar P)) ⊃ᶠ _)
    have tk : TY G (pushN (A1 a) rnil) (rat y P.f) := (P.sec y hy).ty
    have oe := ok2 te hx hy; have oq := ok_eq1 (G := G) (.tm a) lx tk
    -- ∗32·13: α = R⃗‘y .⊃. α = x̂(xRy), "h" being a name for the value of R⃗‘y
    have n1 : Pr G Ax (rat2 x y (eqV (.cs a) (ar P)) ⊃ᶠ eq1 (.tm a) (lett (A1 a) x) (rat y P.f)) := has_name (.tm a) tk ⟨oe, oq⟩ fun h hh => by
      exact by5 F0.cc [V_ar (Ax := Ax) P hy hh, V_eqV (Ax := Ax) (.cs a) Rp.ty hx hy hh, eqR1 (Ax := Ax) hh hx tk]
    -- ∗20·16: (∃φ) : α = x̂(xRy) .≡. α = x̂(φ ! x)
    have tf : TY G (rpush (cl (A1 a)) rnil) (cel (eqC (A1 a) (lN (A1 a) (lett (A1 a) x)) (cv (A1 a)))) := cel_typed (t_eqC PrA.pa (q_lN lx _) (cv_typed (A1 a) _))
    have oS : OK G (someEq (A1 a) (lett (A1 a) x)) := ⟨cl_pred PrA.pa, tf⟩
    have n2 : Pr G Ax (eq1 (.tm a) (lett (A1 a) x) (rat y P.f) ⊃ᶠ Cl0 (A1 a) (rat y P.f) (cel (eqC (A1 a) (lN (A1 a) (lett (A1 a) x)) (cv (A1 a))))) := by
      have oc : OK G (Cl0 (A1 a) (rat y P.f) (cel (eqC (A1 a) (lN (A1 a) (lett (A1 a) x)) (cv (A1 a))))) := q_Cl0 PrA.pa tk tf
      refine has_name (.tm a) tk ⟨oq, oc⟩ fun h hh => ?_
      have lh := q_lett (as := A1 a) hh
      have j := cl_I (Ax := Ax) PrA.pa tk tf hh; rw [open_someEq] at j
      have j1 : Pr G Ax (eq1 (.tm a) (lett (A1 a) h) (rat y P.f) ⊃ᶠ Coex (A1 a) (lett (A1 a) h) (rat y P.f)) := p20_14 F0.rich F0.cc PrA.pa lh tk (leib_subs F0.rich F0.cc PrA.pa lh (F0.cal1 Prd.pr).mm)
      have oh := ok_eq1 (G := G) (.tm a) lh tk
      have j2 : Pr G Ax (eq1 (.tm a) (lett (A1 a) h) (rat y P.f) ⋏ eq1 (.tm a) (lett (A1 a) x) (rat y P.f) ⊃ᶠ Eq0 (A1 a) (lett (A1 a) x) (lett (A1 a) h)) := eq1_I (.tm a) lx lh ⟨oh, oq⟩ fun z hz => by
        exact by5 F0.cc [eq1_E (Ax := Ax) (.tm a) lh tk hz, eq1_E (Ax := Ax) (.tm a) lx tk hz]
      exact by5 F0.cc [j, j1, j2]
    have n3 : Pr G Ax (Cl0 (A1 a) (rat y P.f) (cel (eqC (A1 a) (lN (A1 a) (lett (A1 a) x)) (cv (A1 a)))) ⊃ᶠ someEq (A1 a) (lett (A1 a) x)) := by
      have te1 : TY G (rpush (cl (A1 a)) rnil) (cel (clv (A1 a) (.base (cel (eqC (A1 a) (lN (A1 a) (lett (A1 a) x)) (cv (A1 a))))))) := cel_typed (t_clv PrA.pa tf)
      have t1 : TY G (rpush (cl (A1 a)) rnil) (Cl0 (A1 a) (lN (A1 a) (rat y P.f)) (lift1 (cel (eqC (A1 a) (lN (A1 a) (lett (A1 a) x)) (cv (A1 a)))))) := q_Cl0 PrA.pa (q_lN tk _) (q_lift tf _)
      have oc : OK G (Cl0 (A1 a) (rat y P.f) (cel (eqC (A1 a) (lN (A1 a) (lett (A1 a) x)) (cv (A1 a))))) := q_Cl0 PrA.pa tk tf
      refine .mp (p20_16 F0.rich F0.cc PrA.pa tk (F0.red PrA.pa tk) tf) (exE F0.rich (cl_pred PrA.pa) ⟨oc, oS⟩ ⟨⟨t1, te1⟩, te1, t1⟩ fun g hg => ?_)
      show Pr G Ax (.imp (.iff (rapply (openA (free g)) (Cl0 (A1 a) (lN (A1 a) (rat y P.f)) (lift1 (cel (eqC (A1 a) (lN (A1 a) (lett (A1 a) x)) (cv (A1 a))))))) (rat g (cel (clv (A1 a) (.base (cel (eqC (A1 a) (lN (A1 a) (lett (A1 a) x)) (cv (A1 a))))))))) _)
      rw [open_Cl0, open_lN, open_lift1, open_clv]
      have lg := q_lett (as := A1 a) hg
      have o3 : OK G (Cl0 (A1 a) (lett (A1 a) g) (cel (eqC (A1 a) (lN (A1 a) (lett (A1 a) x)) (cv (A1 a))))) := q_Cl0 PrA.pa lg tf
      have k : Pr G Ax (Cl0 (A1 a) (lett (A1 a) g) (cel (eqC (A1 a) (lN (A1 a) (lett (A1 a) x)) (cv (A1 a)))) ⊃ᶠ someEq (A1 a) (lett (A1 a) x)) := cl_E F0.rich PrA.pa oS lg tf fun h hh => by
        have oo := ok_same PrA.pa (q_lett (as := A1 a) hh) lg; have o4 := qrat_ok hh tf
        exact syll F0.cc (lin0 (by sig) (by prop)) (QTrace.exI (Ax := Ax) hh tf (cl_pred PrA.pa))
      exact by5 F0.cc [k]
    -- ∗20·4
    have n4 : Pr G Ax (rat x (isM (.cs a) (isCls (A1 a))) ≡ᶠ someEq (A1 a) (lett (A1 a) x)) := by
      show Pr G Ax (rat x (inKV (as := A1 a) (G := G) ⟨isCls (A1 a), tC⟩) ≡ᶠ _)
      rw [open_inKV _ hx]; exact p20_4 F0.rich F0.cc PrA.pa lx (F0.red PrA.pa tC)
    exact by5 F0.cc [n1, n2, n3, n4]
  exact s_impT F0.cc l1 (s_impT F0.cc l2 l3)
/-- **∗37·76**: R⃗‘‘β ⊂ Cls [∗37·7, ∗10·5, ∗32·13, ∗20·16, ∗20·4]. -/
theorem p37_76 : Pr G Ax (sb (cl (A1 a)) (isM (.cs a) (im b ∊β (ar R.hat))) (isM (.cs a) (isCls (A1 a)))) := l76 R.hat β (p37_7 R β)
/-- **∗37·761**: R⃖‘‘α ⊂ Cls. "Proof as in ∗37·76." -/
theorem p37_761 : Pr G Ax (sb (cl (A1 b)) (isM (.cs b) (im a ∊α (ar R.cnv))) (isM (.cs b) (isCls (A1 b)))) := l76 R.cnv α (p37_701 R α)
/-- y ∈ ᗡ‘R, ᗡ‘R being a description. -/
theorem cII (R : Rl G a b) : Cla G Ax (.tm b) (xIn b (uI Ax R)) := haveI : RdC Ax R := ⟨F0.red PrA.pa R.ty⟩; claT (iI (Ax := Ax) R).tyx
/-- **∗37·77**: α ∈ R⃗‘‘ᗡ‘R .⊃ₐ. ∃!α [∗37·74 . ∗22·42]; for one that is a description ∗37·74 is taken at the class that it is. -/
theorem l77 (P : Rl G a b) (I : Kls G (A1 b)) {p : RF} (hp : TY G (rpush b rnil) p) (m : ∀ y, G y = some b → Pr G Ax (rat y p ≡ᶠ rat y ∊I))
    (k : Pr G Ax (.all b (∊I ⊃ᶠ p) ≡ᶠ sb (cl (A1 a)) (isM (.cs a) (im b ∊I (ar P))) (exV (A1 a)))) : Pr G Ax (sb (cl (A1 a)) (isM (.cs a) (im b p (ar P))) (exV (A1 a))) := by
  have cI := claM (Ax := Ax) (.tm b) I; have cp := claT (Ax := Ax) hp; have Rp := arR (Ax := Ax) P
  have l1 : Pr G Ax (.all b (∊I ⊃ᶠ p)) := gen0 F0.rich Prd.pr (u := ∊I ⊃ᶠ p) fun y hy => by -- ∗22·42
    have o := qrat_ok hy cI.ty; have o : OK G (rat y ∊I) := o
    show Pr G Ax (rat y ∊I ⊃ᶠ rat y p); exact by5 F0.cc [m y hy]
  have l2 := by_iff F0.cc l1 k -- ∗37·74
  have t1 := ty_isM (.cs a) (im_cla cI Rp).ty; have t1 : TY G (rpush (cl (A1 a)) rnil) (isM (.cs a) (im b ∊I (ar P))) := t1
  refine gen0 F0.rich Prd.pr (u := isM (.cs a) (im b p (ar P)) ⊃ᶠ exV (A1 a)) fun x hx => ?_
  show Pr G Ax (rat x (isM (.cs a) (im b p (ar P))) ⊃ᶠ rat x (exV (A1 a)))
  have a1 : Pr G Ax (rat x (isM (.cs a) (im b ∊I (ar P))) ⊃ᶠ rat x (exV (A1 a))) := .mp l2 (QTrace.inst (Ax := Ax) hx (u := isM (.cs a) (im b ∊I (ar P)) ⊃ᶠ exV (A1 a)) ⟨t1, ty_exV⟩ Prd.pr)
  have a2 : Pr G Ax (Im b p (ar P) x ≡ᶠ Im b ∊I (ar P) x) := ex_iff F0.rich F0.cc Prd.pr (u := p ⋏ atx x (ar P)) (w := ∊I ⋏ atx x (ar P)) ⟨hp, q_at Rp.ty hx⟩ ⟨cI.ty, q_at Rp.ty hx⟩ fun y hy => by -- uncited
    have o := ok2 Rp.ty hx hy
    show Pr G Ax ((rat y p ⋏ rat2 x y (ar P)) ≡ᶠ (rat y ∊I ⋏ rat2 x y (ar P))); exact by5 F0.cc [m y hy]
  have a3 : Pr G Ax (rat x (isM (.cs a) (im b ∊I (ar P))) ≡ᶠ Im b ∊I (ar P) x) := k37_1 cI Rp hx
  exact by5 F0.cc [a1, a2, a3, k37_1 (Ax := Ax) cp Rp hx]
theorem p37_77 : Pr G Ax (sb (cl (A1 a)) (isM (.cs a) (im b (xIn b (uI Ax R)) (ar R.hat))) (exV (A1 a))) := by
  haveI : RdC Ax R := ⟨F0.red PrA.pa R.ty⟩
  exact l77 R.hat ((mI (Ax := Ax)).K R) (iI (Ax := Ax) R).tyx (fun y hy => (iI (Ax := Ax) R).mem.at1 hy) (p37_74 R _)
/-- **∗37·771**: β ∈ R⃖‘‘D‘R .⊃ᵦ. ∃!β. "Proof as in ∗37·77." -/
theorem p37_771 : Pr G Ax (sb (cl (A1 b)) (isM (.cs b) (im a (xIn a (uD Ax R)) (ar R.cnv))) (exV (A1 b))) := by
  haveI : RdC Ax R := ⟨F0.red PrA.pa R.ty⟩
  exact l77 R.cnv ((mD (Ax := Ax)).K R) (iD (Ax := Ax) R).tyx (fun y hy => (iD (Ax := Ax) R).mem.at1 hy) (p37_75 R _)
/-- R⃗‘‘ᗡ‘R and R⃖‘‘D‘R, as classes of classes. -/
def imCC (P : Rl G a b) {p : RF} (hp : TY G (rpush b rnil) p) : Kls G (A1 (cl (A1 a))) := ⟨im b p (isR (.cs a) (.tm b) (sect P).f), ty_im hp (ty_isR _ _ (sect P).ty)⟩
omit F0 in
theorem tyII [F0 : Red12 G Ax] (R : Rl G a b) : TY G (rpush b rnil) (xIn b (uI Ax R)) := (cII R).ty
theorem tyDD (R : Rl G a b) : TY G (rpush a rnil) (xIn a (uD Ax R)) := haveI : RdC Ax R := ⟨F0.red PrA.pa R.ty⟩; (iD (Ax := Ax) R).tyx
/-- **∗37·772**: Λ ∼∈ R⃗‘‘ᗡ‘R [∗37·77 . ∗24·63]. -/
theorem p37_772 : Pr G Ax (∼ᶠ((𝚲 : Kls G (A1 a)).inK (imCC R.hat (tyII (Ax := Ax) R)))) := iff_mp' F0.cc (p37_77 R) (p24_63 (imCC R.hat (tyII (Ax := Ax) R)))
/-- **∗37·773**: Λ ∼∈ R⃖‘‘D‘R [∗37·771 . ∗24·63]. -/
theorem p37_773 : Pr G Ax (∼ᶠ((𝚲 : Kls G (A1 b)).inK (imCC R.cnv (tyDD (Ax := Ax) R)))) := iff_mp' F0.cc (p37_771 R) (p24_63 (imCC R.cnv (tyDD (Ax := Ax) R)))
/-- ∗37·25·26·27·28 for a relation of any kind to terms: D‘R = R‘‘V. -/
theorem k37_28 (K : Kd s) (S : Rl G s b) : Pr G Ax (DDis K (.tm b) S.f (im b ∊(𝐕 : Kls G (A1 b)) (isR K (.tm b) S.f))) := by
  have Rs := relR (Ax := Ax) K (.tm b) S; have cV := claM (Ax := Ax) (.tm b) (𝐕 : Kls G (A1 b)); have tV : TY G (rpush b rnil) ∊(𝐕 : Kls G (A1 b)) := cV.ty
  have tD := ty_fD_ K (.tm b) S.ty; have tI := ty_fI_ K (.tm b) S.ty
  have tI : TY G (rpush b rnil) (fI_ K (.tm b) S.f) := tI
  have c := im_cla cV Rs
  refine by_iff F0.cc (eq1_all tD c.ty fun x hx => ?_) (iff_comm' F0.cc (DD_eq K (.tm b) S.ty c.ty))
  have tr := q_at Rs.ty hx
  have cD := claD (Ax := Ax) (K := K) (L := .tm b) S.ty
  have m1 : Pr G Ax (rat x (isM K (fD_ K (.tm b) S.f)) ≡ᶠ .ex b (atx x (isR K (.tm b) S.f))) := isM_3 K cD.ty cD.ex hx
  have m2 : Pr G Ax (rat x (isM K (im b ∊(𝐕 : Kls G (A1 b)) (isR K (.tm b) S.f))) ≡ᶠ Im b ∊(𝐕 : Kls G (A1 b)) (isR K (.tm b) S.f) x) := k37_1 cV Rs hx
  refine iff_syll F0.cc m1 (iff_syll F0.cc ?_ (iff_comm' F0.cc m2))
  have i : ∀ y, G y = some b → Pr G Ax (rat2 x y (isR K (.tm b) S.f) ⊃ᶠ rat y (fI_ K (.tm b) S.f)) := fun y hy => by
    have e : rat y (fI_ K (.tm b) S.f) = .ex s (rat y (isR K (.tm b) S.f)) := by show RF.ex s (rapply _ (exch _)) = _; rw [show rapply (under (openA (free y))) (exch (isR K (.tm b) S.f)) = rat y _ from exch_at (a := s) _ y]
    have k := QTrace.exI (Ax := Ax) hx (ty_at2 Rs.ty hy) Prd.pr; rw [open_swap] at k; rw [e]; exact k
  -- ∗37·25: D‘R = R‘‘ᗡ‘R
  have l1 : Pr G Ax (.ex b (atx x (isR K (.tm b) S.f)) ≡ᶠ Im b (fI_ K (.tm b) S.f) (isR K (.tm b) S.f) x) := ex_iff F0.rich F0.cc Prd.pr (u := atx x (isR K (.tm b) S.f)) (w := fI_ K (.tm b) S.f ⋏ atx x (isR K (.tm b) S.f)) tr ⟨tI, tr⟩ fun y hy => by
    show Pr G Ax (rat2 x y (isR K (.tm b) S.f) ≡ᶠ rat y (fI_ K (.tm b) S.f) ⋏ rat2 x y (isR K (.tm b) S.f)); exact by5 F0.cc [i y hy]
  -- ∗24·11 . ∗22·621: ᗡ‘R = V ∩ ᗡ‘R
  have l2 : Pr G Ax (Im b (fI_ K (.tm b) S.f) (isR K (.tm b) S.f) x ≡ᶠ Im b (∊(𝐕 : Kls G (A1 b)) ⋏ fI_ K (.tm b) S.f) (isR K (.tm b) S.f) x) := ex_iff F0.rich F0.cc Prd.pr (u := fI_ K (.tm b) S.f ⋏ atx x (isR K (.tm b) S.f)) (w := (∊(𝐕 : Kls G (A1 b)) ⋏ fI_ K (.tm b) S.f) ⋏ atx x (isR K (.tm b) S.f)) ⟨tI, tr⟩ ⟨⟨tV, tI⟩, tr⟩ fun y hy => by
    have v : Pr G Ax (rat y ∊(𝐕 : Kls G (A1 b))) := .mp (p24_104 (as := A1 b)) (QTrace.inst (Ax := Ax) hy tV Prd.pr)
    have o := ok2 Rs.ty hx hy; have o' := qrat_ok hy tI
    show Pr G Ax (rat y (fI_ K (.tm b) S.f) ⋏ rat2 x y (isR K (.tm b) S.f) ≡ᶠ (rat y ∊(𝐕 : Kls G (A1 b)) ⋏ rat y (fI_ K (.tm b) S.f)) ⋏ rat2 x y (isR K (.tm b) S.f)); exact by5 F0.cc [v]
  -- ∗37·26: R‘‘V = R‘‘(V ∩ ᗡ‘R)
  have l3 : Pr G Ax (Im b ∊(𝐕 : Kls G (A1 b)) (isR K (.tm b) S.f) x ≡ᶠ Im b (∊(𝐕 : Kls G (A1 b)) ⋏ fI_ K (.tm b) S.f) (isR K (.tm b) S.f) x) := ex_iff F0.rich F0.cc Prd.pr (u := ∊(𝐕 : Kls G (A1 b)) ⋏ atx x (isR K (.tm b) S.f)) (w := (∊(𝐕 : Kls G (A1 b)) ⋏ fI_ K (.tm b) S.f) ⋏ atx x (isR K (.tm b) S.f)) ⟨tV, tr⟩ ⟨⟨tV, tI⟩, tr⟩ fun y hy => by
    have o := qrat_ok hy tV; have o : OK G (rat y ∊(𝐕 : Kls G (A1 b))) := o
    show Pr G Ax (rat y ∊(𝐕 : Kls G (A1 b)) ⋏ rat2 x y (isR K (.tm b) S.f) ≡ᶠ (rat y ∊(𝐕 : Kls G (A1 b)) ⋏ rat y (fI_ K (.tm b) S.f)) ⋏ rat2 x y (isR K (.tm b) S.f)); exact by5 F0.cc [i y hy]
  exact iff_syll F0.cc (iff_syll F0.cc l1 l2) (iff_comm' F0.cc l3)
/-- **∗37·78**: D‘R⃗ = R⃗‘‘V [∗37·28]. -/
theorem p37_78 : Pr G Ax (DDis (.cs a) (.tm b) R.arr.f (im b ∊(𝐕 : Kls G (A1 b)) (ar R.hat))) := k37_28 (.cs a) R.arr
/-- **∗37·781**: D‘R⃖ = R⃖‘‘V [∗37·28]. -/
theorem p37_781 : Pr G Ax (DDis (.cs b) (.tm a) R.arl.f (im a ∊(𝐕 : Kls G (A1 a)) (ar R.cnv))) := k37_28 (.cs b) R.arl
/-- **∗37·79**: R⃗‘‘V = α̂{(∃y) . α = R⃗‘y} [∗37·601 . ∗32·12]. -/
theorem p37_79 : Pr G Ax (eq1 (.cs a) (im b ∊(𝐕 : Kls G (A1 b)) (ar R.hat)) (.ex b (eqV (.cs a) (ar R.hat)))) := .mp (A12 R) (p37_601 (K := .cs a) R.arr)
/-- **∗37·791**: R⃖‘‘V = β̂{(∃x) . β = R⃖‘x} [∗37·601 . ∗32·121]. -/
theorem p37_791 : Pr G Ax (eq1 (.cs b) (im a ∊(𝐕 : Kls G (A1 a)) (ar R.cnv)) (.ex a (eqV (.cs b) (ar R.cnv)))) := .mp (A121 R) (p37_601 (K := .cs b) R.arl)
end
end Rest
end K
end M3

#print axioms M3.ar
#print axioms M3.arR
#print axioms M3.V_of
#print axioms M3.ar_at
#print axioms M3.V_ar
#print axioms M3.EE_of
#print axioms M3.EV_ar
#print axioms M3.E12
#print axioms M3.E121
#print axioms M3.inRef_V
#print axioms M3.l72
#print axioms M3.sgR
#print axioms M3.sgR_at
#print axioms M3.sgRR
#print axioms M3.l31
#print axioms M3.p37_31
#print axioms M3.p37_311
#print axioms M3.vcK
#print axioms M3.lcK
#print axioms M3.vcK_at
#print axioms M3.vcC
#print axioms M3.inVK
#print axioms M3.lcC
#print axioms M3.ninL
#print axioms M3.k24_51
#print axioms M3.exVC
#print axioms M3.cnvR
#print axioms M3.ty_cnvR
#print axioms M3.cnvR_at
#print axioms M3.E308
#print axioms M3.E308'
#print axioms M3.p37_7
#print axioms M3.p37_701
#print axioms M3.p37_702
#print axioms M3.p37_703
#print axioms M3.p37_704
#print axioms M3.p37_705
#print axioms M3.p37_706
#print axioms M3.p37_707
#print axioms M3.p37_708
#print axioms M3.p37_709
#print axioms M3.l71
#print axioms M3.p37_71
#print axioms M3.p37_711
#print axioms M3.p37_712
#print axioms M3.p37_713
#print axioms M3.eq1_sym
#print axioms M3.l72'
#print axioms M3.p37_72
#print axioms M3.p37_721
#print axioms M3.A12
#print axioms M3.A121
#print axioms M3.p37_73
#print axioms M3.p37_731
#print axioms M3.DV_exV
#print axioms M3.l74
#print axioms M3.p37_74
#print axioms M3.p37_75
#print axioms M3.l76
#print axioms M3.p37_76
#print axioms M3.p37_761
#print axioms M3.cII
#print axioms M3.l77
#print axioms M3.p37_77
#print axioms M3.p37_771
#print axioms M3.imCC
#print axioms M3.tyII
#print axioms M3.tyDD
#print axioms M3.p37_772
#print axioms M3.p37_773
#print axioms M3.k37_28
#print axioms M3.p37_78
#print axioms M3.p37_781
#print axioms M3.p37_79
#print axioms M3.p37_791
