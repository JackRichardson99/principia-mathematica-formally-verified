import Research.M3.Star33Kit
/-
∗33, domains, converse domains and fields of relations (pp. 260–268), in printed order within each section of §3.
Experimental, AI-drafted, provisional. Codex's review of 30 December 2026 read this file and the records of ∗33, without running Lean; nothing here is independently verified.

PM print demonstrations at 28 of the 69 propositions, send the reader to a similar proof at 13, give references only at 15, and print nothing at 13 (·101 ·102 ·103 ·111 ·112 ·121 ·122
·131 ·132 ·151 ·152 ·61 ·62: see the note on p. 262). `CONCORDANCE.csv` in `handover/star33` has them one by one. What the print leaves out is marked "uncited".

  `DOM mD`  **∗33·01**: D = α̂R̂[α = x̂{(∃y) . xRy}]       `DOM mI`  **∗33·02**: ᗡ = β̂R̂[β = ŷ{(∃x) . xRy}]
  `DOM mC`  **∗33·03**: C = γ̂R̂[γ = x̂{(∃y) : xRy .∨. yRx}]   `EF`      **∗33·04**: F = x̂R̂{(∃y) : xRy .∨. yRx}
  `isD W α R`   αDR (αᗡR, αCR), by ∗21·08·081, D being a relation of classes to relations     `xF x R`   xFR
  `DoD W R h`   [D‘R] . h(D‘R), by ∗30·01 and ∗20·072                                         `DoE W R`  E! D‘R
  `uD R`, `uI R`, `uC R`   what D‘R, ᗡ‘R, C‘R are the descriptions of                          `xIn a u`  x ∈ D‘R as a function of x, the scope being the smallest
  `cupX`, `capX`   D‘R ∪ D‘S, D‘R ∩ D‘S, by ∗22·03·02, each description with the smallest scope    `inL W R α`  R ∈ D⃖‘α

D, ᗡ and C differ only in the function of two terms from which they are made: "xRy", "xRy as a function of y and x", and "xRy .∨. yRx". So §2 is proved once for any of them
(`Mk`) and §3 states each proposition for D, ᗡ or C. That is our economy and not PM's.
There is no term "D‘R": only propositions with their scope. `Is Ax u q` says that the description u is of the class q; its lemmas are ∗20·57 at D‘R, from ∗33·11 as it is printed,
D‘R = x̂{(∃y) . xRy}, turned round by ∗20·59.

Premisses, where a route asks for them: `Cal G Ax as` is what ∗22 to ∗25 rest on; `D11`, `DF11`, `DL11`, `Arr11`, `Conv11` are ∗12·11 and ∗12·1 at the functions that the
definitions put; `D1` is ∗12·1 at "(∃y) . xRy" as a function of x; `RdC Ax R` is ∗12·11 at the letter R; `HSymm` and `HSubs` (·45 ·46) are ∗13·16 and ∗13·101.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. Definitions -/

/-- What D, ᗡ and C do with a relation R: they make of it a function of x and y, "xRy", "yRx" or "xRy .∨. yRx", and take the x for which there is a y. -/
structure Mk (G : RCtx) (Ax : RF → Prop) (a b c d : RTy) [PrA (A2 a b)] [PrA (A2 c d)] where
  /-- R being the loose variable -/
  p : RF
  ty : QTyped Predicative G (pushN (A2 a b) (rpush (cl (A2 c d)) rnil)) p
  obj : Rl G c d → Rl G a b
  op : ∀ {g : Nat} (hg : G g = some (cl (A2 c d))), rapply (undN 2 (openA (free g))) p = (obj (Kls.var (A2 c d) g hg)).f
  /-- ∗21·43, for ᗡ and C with ∗11·2 -/
  ext : ∀ (R S : Rl G c d) [RdC Ax R] [RdC Ax S], QTrace Predicative G Ax (R ≐ S ⊃ᶠ allN (A2 a b) ((obj R).f ≡ᶠ (obj S).f))
section Mk
variable [P0 : PrA (A2 a b)]
/-- "xRy". -/
def mD [E0 : Cal G Ax (A2 a b)] : Mk G Ax a b a b where
  p := (wR (G := G) (Ax := Ax) (a := a) (b := b)).p
  ty := wR.ty
  obj R := R.hat
  op hg := (wR (G := G) (Ax := Ax)).op hg
  ext R S := s_iff1 E0.cc (k20_43 R S)
/-- "xRy" as a function of y and x. -/
def mI [P1 : PrA (A2 b a)] [E0 : Cal G Ax (A2 a b)] : Mk G Ax b a a b where
  p := (wL (G := G) (Ax := Ax) (a := a) (b := b)).p
  ty := wL.ty
  obj R := R.cnv
  op hg := (wL (G := G) (Ax := Ax)).op hg
  ext R S := s_iff1 E0.cc ((wL (G := G) (Ax := Ax)).iff R S)
end Mk
/-- "xRy .∨. yRx". -/
def Kls.sym [PrA (A2 a a)] (R : Rl G a a) : Rl G a a := ⟨R.hat.f ⋎ R.cnv.f, R.hat.ty, R.cnv.ty⟩
def mC [P0 : PrA (A2 a a)] [E0 : Cal G Ax (A2 a a)] : Mk G Ax a a a a where
  p := (wR (G := G) (Ax := Ax) (a := a) (b := a)).p ⋎ (wL (G := G) (Ax := Ax) (a := a) (b := a)).p
  ty := ⟨wR.ty, wL.ty⟩
  obj R := R.sym
  op hg := by
    show RF.disj (rapply _ _) (rapply _ _) = _
    rw [(wR (G := G) (Ax := Ax)).op hg, (wL (G := G) (Ax := Ax)).op hg]; rfl
  ext R S _ _ := by
    have k1 := s_iff1 E0.cc (k20_43 (Ax := Ax) R S)
    have k2 := s_iff1 E0.cc ((wL (G := G) (Ax := Ax)).iff R S)
    have k2 : Pr G Ax (R ≐ S ⊃ᶠ allN (A2 a a) (R.cnv.f ≡ᶠ S.cnv.f)) := k2
    have t1 := R.hat.ty; have t2 := S.hat.ty; have t3 := R.cnv.ty; have t4 := S.cnv.ty
    have k3 := lines_two (Ax := Ax) E0.rich E0.cc P0.pa f0 (p := R.hat.f ≡ᶠ S.hat.f) (q := R.cnv.f ≡ᶠ S.cnv.f) (r := R.sym.f ≡ᶠ S.sym.f) (tyI t1 t2) (tyI t3 t4) (tyI R.sym.ty S.sym.ty) (by
      intro v h h1 h2; simp only [Kls.sym, ↓pv_iff, ↓pv_disj] at *; exact or_congr h1 h2)
    have k1 : Pr G Ax (R ≐ S ⊃ᶠ allN (A2 a a) (R.hat.f ≡ᶠ S.hat.f)) := k1
    exact lin1 E0.cc k1 fun _ => lin1 E0.cc k2 fun _ => lin1 E0.cc k3 fun _ => lin0 (by sig) (by prop)

/-- The arguments of D: a class and a relation. -/
abbrev Zs (a c d : RTy) : Args := A2 (cl (A1 a)) (cl (A2 c d))
/-- [α] : [R] . p(α,R), for functions of a class and a relation. -/
abbrev Sd (a c d : RTy) : RF → RF := S2 id (A1 a) (A2 c d)
/-- "α = x̂{(∃y) . p(x,y)}", α being determined by the function that is its variable, and R the next variable. -/
def domF (a b : RTy) (p : RF) : RF := ClS id (A1 a) (.ex b p) (identT (cl (A1 a)) (bound 2) (bound 0))
section Dom
variable [P0 : PrA (A2 a b)] [Pc : PrA (A2 c d)] (W : Mk G Ax a b c d)
/-- x̂{(∃y) . xRy}, and the like. -/
def Mk.K (R : Rl G c d) : Kls G (A1 a) := ⟨.ex b (W.obj R).f, P0.pa.2.1, (W.obj R).ty⟩
variable [Pa : PrA (A1 a)]
theorem ty_domF : TY G (pushN (Zs a c d) rnil) (domF a b W.p) :=
  q_ClS (law_id _) Pa.pa (cs := A1 a) (B := rpush (cl (A2 c d)) (rpush (cl (A1 a)) rnil)) ⟨P0.pa.2.1, q_more1 W.ty _⟩ (q_ident (cl_pred Pa.pa) (.idx rfl) (.idx rfl))
/-- **∗33·01 ·02 ·03**: D = α̂R̂[α = x̂{(∃y) . xRy}], ᗡ, C. -/
def DOM : Rl G (cl (A1 a)) (cl (A2 c d)) := ⟨domF a b W.p, ty_domF W⟩
/-- "αDR", by ∗21·08·081. -/
def isD (α : Kls G (A1 a)) (R : Rl G c d) : RF := MemK2 id (A1 a) (A2 c d) (DOM W).f α.f R.f
/-- "αDR", α the loose variable: what "D‘R" is the description of. -/
def dV (R : Rl G c d) : RF := MemK2 id (A1 a) (A2 c d) (DOM W).f (cv (A1 a)) (lN (A2 c d) R.f)
theorem ty_dV (R : Rl G c d) : TY G (rpush (cl (A1 a)) rnil) (dV W R) :=
  q_ClS (law_S2 (law_id _) Pa.pa Pc.pa) (pa2 (cl_pred Pa.pa) (cl_pred Pc.pa)) (q_more2 (DOM W).ty _)
    (q_ClS (law_id _) Pa.pa (q_lN (cv_typed _ _) _) (q_Cl0 Pc.pa (q_lN (q_lN (q_lN R.ty _) _) _) ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩))
theorem open_dV (R : Rl G c d) (g : Nat) : rat g (dV W R) = MemK2 id (A1 a) (A2 c d) (DOM W).f (lett (A1 a) g) R.f := by
  show rapply _ (ClS _ _ _ _) = _
  rw [apply_ClS (law_S2 (law_id _) Pa.pa Pc.pa), lN_fix (DOM W).ty _ (fun _ => rfl), apply_ClS (law_id _), apply_lN, open_cv, apply_Cl0, apply_lN, apply_lN, open_lN]
  rfl
/-- [D‘R] . h(D‘R), by ∗30·01 and ∗20·072; E! D‘R. -/
def DoD (R : Rl G c d) (h : RF) : RF := IotaS id (A1 a) (dV W R) h
def DoE (R : Rl G c d) : RF := ES id (A1 a) (dV W R)
/-- "x ∈ D‘R" as a function of x. -/
abbrev inD (R : Rl G c d) : RF := xIn a (dV W R)
omit Pa in
/-- "α = x̂{(∃y) . xRy}", α a name and R the loose variable; and R a name too. -/
theorem open_domF (g : Nat) : rapply (under (openA (free g))) (domF a b W.p) = ClS id (A1 a) (.ex b W.p) (identT (cl (A1 a)) (free g) (bound 0)) := by
  show rapply _ (ClS _ _ _ _) = _
  rw [apply_ClS (law_id _)]
  have e : rapply (undN 2 (under (openA (free g)))) W.p = W.p := q_fix (fun _ => rfl) (fun j c e => by match j, e with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | _+3, e => cases e) W.ty
  have e : rapply (undN (lenA (A1 a)) (under (openA (free g)))) (.ex b W.p) = .ex b W.p := congrArg (RF.ex b) e
  rw [e, r_ident]; rfl
omit Pa in
theorem open_domF2 {h : Nat} (hh : G h = some (cl (A2 c d))) (g : Nat) :
    rat h (ClS id (A1 a) (.ex b W.p) (identT (cl (A1 a)) (free g) (bound 0))) = ClS id (A1 a) (W.K (Kls.var (A2 c d) h hh)).f (identT (cl (A1 a)) (free g) (bound 0)) := by
  show rapply _ (ClS _ _ _ _) = _
  rw [apply_ClS (law_id _)]
  have e : rapply (undN (lenA (A1 a)) (openA (free h))) (.ex b W.p) = (W.K (Kls.var (A2 c d) h hh)).f := congrArg (RF.ex b) (W.op hh)
  rw [e, r_ident]; rfl
theorem ok_isD (α : Kls G (A1 a)) (R : Rl G c d) : OK G (isD W α R) := ok_MemK2 (law_id _) α.ty R.ty (DOM W).ty
end Dom

/-- ∗12·11 where the definitions put a function: at "α = x̂{(∃y) . xRy}", as a function of α and R. -/
class D11 [PrA (A2 a b)] [PrA (A2 c d)] (W : Mk G Ax a b c d) : Prop where
  red : RedAt G Ax (Zs a c d) (domF a b W.p)
/-- ∗12·1 at "(∃y) . xRy" as a function of x, for an R that has a predicative function. -/
class D1 [PrA (A2 a b)] [PrA (A2 c d)] (W : Mk G Ax a b c d) : Prop where
  red : ∀ (R : Rl G c d) [RdC Ax R], RdC Ax (W.K R)
instance [PrA (A2 a b)] [PrA (A2 c d)] (W : Mk G Ax a b c d) [w : D1 W] (R : Rl G c d) [RdC Ax R] : RdC Ax (W.K R) := w.red R

/-! ## 2. αDR and D‘R, for D, ᗡ and C at once -/

section One
variable [P0 : PrA (A2 a b)] [Pc : PrA (A2 c d)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] (W : Mk G Ax a b c d) (α : Kls G (A1 a)) (R : Rl G c d)
  [Ea : Cal G Ax (A1 a)] [Ec : Cal G Ax (A2 c d)]
omit Ec in
/-- R ≐ S ⊃: (∃y) . xRy .≡ₓ. (∃y) . xSy. -/
theorem K_ext (S : Rl G c d) [RdC Ax R] [RdC Ax S] : Pr G Ax (R ≐ S ⊃ᶠ allN (A1 a) ((W.K R).f ≡ᶠ (W.K S).f)) := by
  have p1 := (W.obj R).ty; have p2 := (W.obj S).ty
  have t1 := (W.K R).ty; have t2 := (W.K S).ty
  refine s_impT Ea.cc (W.ext R S) (genC Ea.rich P0.pa.1 (allN_q P0.pa (p := (W.obj R).f ≡ᶠ (W.obj S).f) (tyI p1 p2)) (u := (W.K R).f ≡ᶠ (W.K S).f) (tyI t1 t2) fun x hx => ?_)
  have q1 := q_at (B := rnil) p1 hx; have q2 := q_at (B := rnil) p2 hx
  have o1 : OK G (allN (A1 b) (atx x (W.obj R).f ≡ᶠ atx x (W.obj S).f)) := allN_q Pb.pa (tyI (as := A1 b) q1 q2)
  exact s_impT Ea.cc (inst1 (tyI p1 p2) hx) (ex_iffC Ea.rich Ea.cc P0.pa.2.1 o1 (u := atx x (W.obj R).f) (w := atx x (W.obj S).f) q1 q2 fun y hy =>
    QTrace.inst (Ax := Ax) hy (u := atx x (W.obj R).f ≡ᶠ atx x (W.obj S).f) (tyI (as := A1 b) q1 q2) P0.pa.2.1)
/-- [R] . α = x̂{(∃y) . xRy} .≡. α = x̂{(∃y) . xRy} with R in its place, α a name: ∗12·11 at R. -/
theorem dom_scope [r : RdC Ax R] {g : Nat} (hg : G g = some (cl (A1 a))) :
    Pr G Ax (Cl0 (A2 c d) R.f (rapply (under (openA (free g))) (domF a b W.p)) ≡ᶠ ClS id (A1 a) (W.K R).f (identT (cl (A1 a)) (free g) (bound 0))) := by
  have ts : TY G (rpush (cl (A1 a)) rnil) (identT (cl (A1 a)) (free g) (bound 0)) := q_ident (cl_pred Pa.pa) (.var hg) (.idx rfl)
  refine scopeS (lawful_id G Ax Pc.pa) R.ty r.red (q_at (ty_domF W) hg) (q_ClS (B := rnil) (law_id _) Pa.pa (W.K R).ty ts) fun h hh => ?_
  rw [open_domF, open_domF2 W hh]
  haveI := rdVar (Ax := Ax) Pc Ec hh
  have k1 : Pr G Ax (Coex (A2 c d) (lett (A2 c d) h) R.f ≡ᶠ Kls.var (A2 c d) h hh ≐ R) := k20_15 (Kls.var (A2 c d) h hh) R
  exact s_impT Ec.cc (s_iff1 Ec.cc k1) (s_impT Ec.cc (K_ext W (Kls.var (A2 c d) h hh) R) (extS (Lid Ax) (W.K _).ty (W.K R).ty ts))
variable [w : D11 W] [r : RdC Ax R] [Py : PrA (Zs a c d)] [Ey : Cal G Ax (Zs a c d)]
/-- **∗33·1** (·101 ·102): αDR .≡. α = x̂{(∃y) . xRy} [∗21·3 . (∗33·01)]; uncited: the scope of R, `dom_scope`. -/
theorem d1 : Pr G Ax (isD W α R ≡ᶠ α ≐ W.K R) := by
  have k1 : Pr G Ax (isD W α R ≡ᶠ B2 id (A1 a) (A2 c d) α.f R.f (DOM W).f) := g21_3b (Lid Ax) α.ty R.ty (DOM W).ty w.red
  refine iff_syll Ec.cc k1 ?_
  have t1 := q_fitS (G := G) (B := rnil) (law_id (A1 a)) Pa.pa α.ty
  have t2 : TY G (rpush (cl (A1 a)) rnil) (Cl0 (A2 c d) (lN (A2 c d) R.f) (DOM W).f) := q_Cl0 Pc.pa (q_lN R.ty _) (DOM W).ty
  have t3 : TY G (rpush (cl (A1 a)) rnil) (ClS id (A1 a) (lN (A1 a) (W.K R).f) (identT (cl (A1 a)) (bound 1) (bound 0))) := q_ClS (law_id _) Pa.pa (q_lN (W.K R).ty _) (q_ident (cl_pred Pa.pa) (.idx rfl) (.idx rfl))
  refine ex_iff Ec.rich Ec.cc (cl_pred Pa.pa) (u := .conj (fitS id (A1 a) α.f) (Cl0 (A2 c d) (lN (A2 c d) R.f) (DOM W).f)) (w := .conj (fitS id (A1 a) α.f) (ClS id (A1 a) (lN (A1 a) (W.K R).f) (identT (cl (A1 a)) (bound 1) (bound 0)))) ⟨t1, t2⟩ ⟨t1, t3⟩ fun g hg => ?_
  have e : rat g (ClS id (A1 a) (lN (A1 a) (W.K R).f) (identT (cl (A1 a)) (bound 1) (bound 0))) = ClS id (A1 a) (W.K R).f (identT (cl (A1 a)) (free g) (bound 0)) := by
    show rapply _ (ClS _ _ _ _) = _
    rw [apply_ClS (law_id _), open_lN, r_ident]; rfl
  show Pr G Ax (.iff (.conj (rat g (fitS id (A1 a) α.f)) (rat g (Cl0 _ _ _))) (.conj (rat g (fitS id (A1 a) α.f)) (rat g (ClS _ _ _ _))))
  rw [open_Cl2, e]
  have o := qrat_ok hg t1
  have j : Pr G Ax (.iff (Cl0 (A2 c d) R.f (rapply (under (openA (free g))) (DOM W).f)) _) := dom_scope W R hg
  exact lin1 Ec.cc j fun _ => lin0 (by sig) (by prop)
/-- The same for every α. -/
theorem d1_all : Pr G Ax (IsCS id (A1 a) (dV W R) (W.K R).f) := by
  refine gen0 Ea.rich (cl_pred Pa.pa) (u := .iff (dV W R) (isV id (A1 a) (W.K R).f)) fun g hg => ?_
  show Pr G Ax (.iff (rat g (dV W R)) (rat g (isV id (A1 a) (W.K R).f)))
  rw [open_dV, open_isV (law_id _)]
  exact d1 W (Kls.var (A1 a) g hg) R
variable [k1 : D1 W]
/-- **∗33·11**: D‘R = x̂{(∃y) . xRy} [∗33·1 . ∗30·3 . ∗20·59]. -/
theorem d11 : Pr G Ax (DoD W R (isV id (A1 a) (W.K R).f)) := by
  have l1 : Pr G Ax (DoD W R (visV id (A1 a) (W.K R).f)) := iff_mp' Ea.cc (d1_all W R) (g30_3 (Lid Ax) (ty_dV W R) (W.K R).ty (k1.red R).red) -- ∗30·3
  exact by_iff Ea.cc l1 (g20_59 (Lid Ax) (ty_dV W R) (W.K R).ty (k1.red R).red) -- ∗20·59
/-- **∗33·12**: E! D‘R [∗33·11 . ∗14·21]. -/
theorem d12 : Pr G Ax (DoE W R) := .mp (d11 W R) (g14_21 (Lid Ax) (ty_dV W R) (q_isV (law_id _) (W.K R).ty))
/-- D‘R is x̂{(∃y) . xRy}, from ∗33·11 as it is printed: turned round by ∗20·59, then ∗30·3. -/
theorem dIs : Is Ax (dV W R) (W.K R) where
  ty := ty_dV W R
  red := k1.red R
  is := by_iff Ea.cc (iff_mp' Ea.cc (d11 W R) (g20_59 (Lid Ax) (ty_dV W R) (W.K R).ty (k1.red R).red)) (g30_3 (Lid Ax) (ty_dV W R) (W.K R).ty (k1.red R).red)
/-- **∗33·123**: αDR .≡. α = D‘R [∗30·4 . ∗33·12]; uncited: the scope of α, by ∗12·1, if α is any class. -/
theorem d123 [a' : RdC Ax α] : Pr G Ax (isD W α R ≡ᶠ DoD W R (visV id (A1 a) α.f)) := by
  refine iff_comm' Ea.cc (.mp (d12 W R) (g30_4 (Lid Ax) (ty_dV W R) α.ty a'.red (ok_isD W α R) fun g hg => ?_))
  rw [open_dV]
  have rg := rdVar (Ax := Ax) Pa Ea hg
  have k1 : Pr G Ax (MemK2 id (A1 a) (A2 c d) (DOM W).f (lett (A1 a) g) R.f ≡ᶠ EqS id (A1 a) (lett (A1 a) g) (W.K R).f) := d1 W (Kls.var (A1 a) g hg) R
  have k2 : Pr G Ax (isD W α R ≡ᶠ EqS id (A1 a) α.f (W.K R).f) := d1 W α R
  have k3 := eqS_1 (Lid Ax) (q_lett hg) α.ty (W.K R).ty rg.red a'.red
  exact lin1 Ea.cc k1 fun _ => lin1 Ea.cc k2 fun _ => lin1 Ea.cc k3 fun _ => lin0 (by sig) (by prop)
/-- **∗33·13**: x ∈ D‘R .≡. (∃y) . xRy [∗33·11 . ∗20·3·57], for every x. -/
theorem d13 : Fa G Ax (A1 a) (inD W R ≡ᶠ (W.K R).f) := (dIs W R).app
/-- **∗33·25** and ·251, p. 264, line by line. -/
theorem d25 (T S : Rl G c d) [RdC Ax T] [RdC Ax S] (h : Fa G Ax (A2 a b) ((W.obj T).f ≡ᶠ (W.obj R).f ⋏ (W.obj S).f)) : Pr G Ax (allN (A1 a) (inD W T ⊃ᶠ ∊(capX (ty_dV W R) (ty_dV W S)))) := by
  have p1 := (W.obj R).ty; have p2 := (W.obj S).ty
  have i0 := (dIs W T).tyx; have i1 := (dIs W R).tyx; have i2 := (dIs W S).tyx
  have t0 := (W.K T).ty; have t1 := (W.K R).ty; have t2 := (W.K S).ty
  have t3 : TY G (pushN (A1 a) rnil) (.ex b ((W.obj R).f ⋏ (W.obj S).f)) := tyE (p := (W.obj R).f ⋏ (W.obj S).f) ⟨p1, p2⟩
  have l1 := d13 W T -- ∗33·13
  have l2 : Fa G Ax (A1 a) (inD W T ≡ᶠ .ex b ((W.obj R).f ⋏ (W.obj S).f)) := mkF (fc l1 (fc (ex281 Ea.rich Ea.cc h) f0)) (tyI i0 t3) (fun v h => by
    have h1 := h _ (.head _); have h2 := h _ (.tail _ (.head _)); rw [pv_iff] at *; exact h1.trans h2) -- ∗10·281
  have l3 : Fa G Ax (A1 a) (inD W T ⊃ᶠ (W.K R).f ⋏ (W.K S).f) := mkF (fc l2 (fc (ex5 Ea.rich Ea.cc p1 p2) f0)) ⟨i0, t1, t2⟩ (fun v h => by
    have h1 := h _ (.head _); have h2 := h _ (.tail _ (.head _)); rw [pv_iff] at h1; rw [pv_imp] at *; exact fun k => h2 (h1.mp k)) -- ∗10·5
  have l4 : Fa G Ax (A1 a) (inD W T ⊃ᶠ inD W R ⋏ inD W S) := mkF (fc l3 (fc (d13 W R) (fc (d13 W S) f0))) ⟨i0, i1, i2⟩ (by tauto5) -- ∗33·13
  exact (mkF (fc l4 (fc ((dIs W R).cap33 (dIs W S)) f0)) (q := inD W T ⊃ᶠ ∊(capX (ty_dV W R) (ty_dV W S))) ⟨i0, tyM _⟩ (by tauto5)).2 -- ∗22·33
/-- **∗33·26** and ·261, p. 265, line by line. -/
theorem d26 (T S : Rl G c d) [RdC Ax T] [RdC Ax S] (h : Fa G Ax (A2 a b) ((W.obj T).f ≡ᶠ (W.obj R).f ⋎ (W.obj S).f)) : Pr G Ax (DoD W T (isK (cupX (ty_dV W R) (ty_dV W S)))) := by
  have p1 := (W.obj R).ty; have p2 := (W.obj S).ty
  have i0 := (dIs W T).tyx; have i1 := (dIs W R).tyx; have i2 := (dIs W S).tyx
  have t0 := (W.K T).ty; have t1 := (W.K R).ty; have t2 := (W.K S).ty
  have t3 : TY G (pushN (A1 a) rnil) (.ex b ((W.obj R).f ⋎ (W.obj S).f)) := tyE (p := (W.obj R).f ⋎ (W.obj S).f) ⟨p1, p2⟩
  haveI := (dIs W R).redCup (dIs W S)
  have l1 := d13 W T -- ∗33·13
  have l2 : Fa G Ax (A1 a) (inD W T ≡ᶠ .ex b ((W.obj R).f ⋎ (W.obj S).f)) := mkF (fc l1 (fc (ex281 Ea.rich Ea.cc h) f0)) (tyI i0 t3) (fun v h => by
    have h1 := h _ (.head _); have h2 := h _ (.tail _ (.head _)); rw [pv_iff] at *; exact h1.trans h2) -- ∗10·281
  have l3 : Fa G Ax (A1 a) (inD W T ≡ᶠ (W.K R).f ⋎ (W.K S).f) := mkF (fc l2 (fc (ex42 Ea.rich Ea.cc p1 p2) f0)) (tyI i0 ⟨t1, t2⟩) (fun v h => by
    have h1 := h _ (.head _); have h2 := h _ (.tail _ (.head _)); rw [pv_iff] at *; exact h1.trans h2) -- ∗10·42
  have l4 : Fa G Ax (A1 a) (inD W T ≡ᶠ inD W R ⋎ inD W S) := mkF (fc l3 (fc (d13 W R) (fc (d13 W S) f0))) (tyI i0 ⟨i1, i2⟩) (by tauto5) -- ∗33·13
  have l5 : Fa G Ax (A1 a) (inD W T ≡ᶠ ∊(cupX (ty_dV W R) (ty_dV W S))) := mkF (fc l4 (fc ((dIs W R).cup34 (dIs W S)) f0)) (tyI i0 (tyM _)) (by tauto5) -- (1), ∗22·34
  exact (dIs W T).ofF l5 -- ∗20·43
/-- **∗33·263** and ·264, p. 265, line by line. -/
theorem d263 (S : Rl G c d) [RdC Ax S] (h : Pr G Ax (R ⋐ S ⊃ᶠ allN (A2 a b) ((W.obj R).f ⊃ᶠ (W.obj S).f))) : Pr G Ax (R ⋐ S ⊃ᶠ allN (A1 a) (inD W R ⊃ᶠ inD W S)) := by
  have i1 := (dIs W R).tyx; have i2 := (dIs W S).tyx; have t1 := (W.K R).ty; have t2 := (W.K S).ty
  have l2 : Pr G Ax (R ⋐ S ⊃ᶠ allN (A1 a) ((W.K R).f ⊃ᶠ (W.K S).f)) := s_impT Ea.cc h (ex28 Ea.rich Ea.cc (W.obj R).ty (W.obj S).ty) -- ∗10·28·27
  exact s_impT Ea.cc l2 (lnI (fc (d13 W R) (fc (d13 W S) f0)) ⟨t1, t2⟩ ⟨i1, i2⟩ (by tauto5)) -- ∗33·13
theorem d13_at {x : Nat} (hx : G x = some a) : Pr G Ax (DoD W R (inAt a x) ≡ᶠ .ex b (atx x (W.obj R).f)) := (dIs W R).app_at hx
end One

theorem by_and1 (cc : Closed Predicative G Ax) {p q : RF} (h : Pr G Ax (p ⋏ q)) : Pr G Ax p := lin1 cc h fun _ => lin0 (by sig) (by prop)
theorem by_and2 (cc : Closed Predicative G Ax) {p q : RF} (h : Pr G Ax (p ⋏ q)) : Pr G Ax q := lin1 cc h fun _ => lin0 (by sig) (by prop)
theorem s_iff2 (cc : Closed Predicative G Ax) {p q : RF} (k : Pr G Ax (p ≡ᶠ q)) : Pr G Ax (q ⊃ᶠ p) := lin1 cc k fun _ => lin0 (by sig) (by prop)
theorem s_and (cc : Closed Predicative G Ax) {p q : RF} (h : Pr G Ax p) (k : Pr G Ax q) : Pr G Ax (p ⋏ q) := lin1 cc h fun _ => lin1 cc k fun _ => lin0 (by sig) (by prop)

theorem s_snd (cc : Closed Predicative G Ax) {p q r : RF} (h : Pr G Ax (p ⊃ᶠ q ⋏ r)) : Pr G Ax (p ⊃ᶠ r) := lin1 cc h fun _ => lin0 (by sig) (by prop)
theorem s_fst (cc : Closed Predicative G Ax) {p q r : RF} (h : Pr G Ax (p ⊃ᶠ q ⋏ r)) : Pr G Ax (p ⊃ᶠ q) := lin1 cc h fun _ => lin0 (by sig) (by prop)
theorem s_orL (cc : Closed Predicative G Ax) {p q r : RF} (oq : OK G q) (_or : OK G r) (h : Pr G Ax (p ≡ᶠ q ⋎ r)) : Pr G Ax (q ⊃ᶠ p) := lin1 cc h fun o => lin0 ⟨o, oq, o.1.1⟩ (by prop)
theorem s_orR (cc : Closed Predicative G Ax) {p q r : RF} (_oq : OK G q) (or : OK G r) (h : Pr G Ax (p ≡ᶠ q ⋎ r)) : Pr G Ax (r ⊃ᶠ p) := lin1 cc h fun o => lin0 ⟨o, or, o.1.1⟩ (by prop)

/-! ## 3. The propositions -/

abbrev uD (Ax : RF → Prop) [PrA (A2 a b)] [Cal G Ax (A2 a b)] [PrA (A1 a)] (R : Rl G a b) : RF := dV (mD (Ax := Ax)) R
abbrev uI (Ax : RF → Prop) [PrA (A2 a b)] [PrA (A2 b a)] [Cal G Ax (A2 a b)] [PrA (A1 b)] (R : Rl G a b) : RF := dV (mI (Ax := Ax)) R
abbrev uC (Ax : RF → Prop) [PrA (A2 a a)] [Cal G Ax (A2 a a)] [PrA (A1 a)] (R : Rl G a a) : RF := dV (mC (Ax := Ax)) R
/-- D‘R, ᗡ‘R, C‘R are the classes of ∗33·11 ·111 ·112. -/
theorem iD [PrA (A2 a b)] [PrA (A1 a)] [PrA (A1 b)] [PrA (Zs a a b)] [Cal G Ax (A2 a b)] [Cal G Ax (A1 a)] [Cal G Ax (Zs a a b)] [D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] (R : Rl G a b) [RdC Ax R] : Is Ax (uD Ax R) ((mD (Ax := Ax)).K R) := dIs _ R
theorem iI [PrA (A2 a b)] [PrA (A2 b a)] [PrA (A1 a)] [PrA (A1 b)] [PrA (Zs b a b)] [Cal G Ax (A2 a b)] [Cal G Ax (A1 b)] [Cal G Ax (Zs b a b)] [D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))] (R : Rl G a b) [RdC Ax R] : Is Ax (uI Ax R) ((mI (Ax := Ax)).K R) := dIs _ R
theorem iC [PrA (A2 a a)] [PrA (A1 a)] [PrA (Zs a a a)] [Cal G Ax (A2 a a)] [Cal G Ax (A1 a)] [Cal G Ax (Zs a a a)] [D11 (mC (G := G) (Ax := Ax) (a := a))] [D1 (mC (G := G) (Ax := Ax) (a := a))] (R : Rl G a a) [RdC Ax R] : Is Ax (uC Ax R) ((mC (Ax := Ax)).K R) := dIs _ R
/-- R⃗‘y is x̂(xRy), from ∗32·13. -/
theorem rIs [PrA (A2 a b)] [PrA (A1 a)] [PrA (Xs a b)] [Cal G Ax (A1 a)] [Cal G Ax (Xs a b)] (P : Rl G a b) {y : Nat} (hy : G y = some b) [RdC Ax (sect P)] [s : Sec1 Ax P] : Is Ax (refV P y) (P.sec y hy) :=
  ⟨ty_refV P hy, s.at_ y hy, q13_all P hy⟩

section Dm
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Py : PrA (Zs a a b)] [E0 : Cal G Ax (A2 a b)] [Ea : Cal G Ax (A1 a)] [Ey : Cal G Ax (Zs a a b)] [w : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [k : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))]
  (R S : Rl G a b) [r : RdC Ax R] [s : RdC Ax S] (α : Kls G (A1 a))
omit k in
theorem p33_1 : Pr G Ax (isD (mD (Ax := Ax)) α R ≡ᶠ α ≐ (mD (Ax := Ax)).K R) := d1 _ α R
theorem p33_11 : Pr G Ax (DoD (mD (Ax := Ax)) R (isK ((mD (Ax := Ax)).K R))) := d11 _ R
theorem p33_12 : Pr G Ax (DoE (mD (Ax := Ax)) R) := d12 _ R
theorem p33_123 [RdC Ax α] : Pr G Ax (isD (mD (Ax := Ax)) α R ≡ᶠ DoD (mD (Ax := Ax)) R (kIs α)) := d123 _ α R
theorem f13 : Fa G Ax (A1 a) (xIn a (uD Ax R) ≡ᶠ .ex b ∊R) := d13 mD R
theorem p33_13 {x : Nat} (hx : G x = some a) : Pr G Ax (DoD (mD (Ax := Ax)) R (inAt a x) ≡ᶠ .ex b (R.xat x)) := d13_at _ R hx
theorem p33_15 [PrA (Xs a b)] [Cal G Ax (Xs a b)] [Arr11 G Ax a b] {y : Nat} (hy : G y = some b) : Pr G Ax (allN (A1 a) (inRef R.hat y ⊃ᶠ xIn a (uD Ax R))) := by
  have t := ty_inRef R.hat hy; have t' := (iD (Ax := Ax) R).tyx
  have l1 : Fa G Ax (A1 a) (inRef R.hat y ≡ᶠ rat y ∊R) := q18 R.hat hy -- ∗32·18
  exact lnA (fc l1 (fc (ex24 Ea.rich (tyM R) hy) (fc (f13 R) f0))) ⟨t, t'⟩ (by tauto5)
theorem p33_25 : Pr G Ax (allN (A1 a) (xIn a (uD Ax (R ∩ᶜ S)) ⊃ᶠ ∊(capX (iD (Ax := Ax) R).ty (iD (Ax := Ax) S).ty))) := d25 mD R (R ∩ᶜ S) S (fcap R S)
theorem p33_26 : Pr G Ax (DoD (mD (Ax := Ax)) (R ∪ᶜ S) (isK (cupX (iD (Ax := Ax) R).ty (iD (Ax := Ax) S).ty))) := d26 mD R (R ∪ᶜ S) S (fcup R S)
theorem p33_263 : Pr G Ax (R ⋐ S ⊃ᶠ allN (A1 a) (xIn a (uD Ax R) ⊃ᶠ xIn a (uD Ax S))) := d263 mD R S (by
  have o := okS R S; show Pr G Ax (R ⋐ S ⊃ᶠ R ⋐ S); exact lin0 (by sig) (by prop))
theorem p33_35 : Pr G Ax (allN (A1 a) (xIn a (uD Ax R) ⊃ᶠ ∊α) ≡ᶠ allN (A2 a b) (∊R ⊃ᶠ rshift ∊α)) := by
  have i := (iD (Ax := Ax) R).tyx; have t : TY G (pushN (A1 a) rnil) (.ex b ∊R) := tyE (tyM R); have ta := tyM α
  have l1 : Pr G Ax (allN (A1 a) (xIn a (uD Ax R) ⊃ᶠ ∊α) ≡ᶠ allN (A1 a) (.ex b ∊R ⊃ᶠ ∊α)) := lnE (fc (f13 R) f0) ⟨i, ta⟩ ⟨t, ta⟩ (by tauto5) -- ∗33·13
  have k := ex23 (Ax := Ax) Ea.rich Ea.cc (tyM R) ta
  have l2 : Pr G Ax (allN (A1 a) (.ex b ∊R ⊃ᶠ ∊α) ≡ᶠ allN (A1 a) (.all b (∊R ⊃ᶠ rshift ∊α))) := lnE (fc k f0) ⟨t, ta⟩ k.1.1.1 (by tauto5) -- ∗10·23
  exact iff_syll Ea.cc l1 l2
section
variable [P1 : PrA (A2 b a)] [Pz : PrA (Xs b a)] [Ez : Cal G Ax (Xs b a)] [Conv11 G Ax a b] [Arr11 G Ax b a]
omit Py Ey w k r in
omit Pa E0 Ea in
/-- ∃! R⃖‘x .≡. (∃y) . xRy, for every x [∗32·181 . ∗24·5]. -/
theorem f5l [Eb : Cal G Ax (A1 b)] : Fa G Ax (A1 a) (exR R.cnv ≡ᶠ .ex b ∊R) := by
  have k := fexR (Ax := Ax) R.cnv
  have e : exch R.cnv.f = ∊R := exch2 _
  rwa [e] at k
theorem p33_3 [Eb : Cal G Ax (A1 b)] : Pr G Ax (allN (A1 a) (∊α ⊃ᶠ xIn a (uD Ax R)) ≡ᶠ allN (A1 a) (∊α ⊃ᶠ exR R.cnv)) := by
  have i := (iD (Ax := Ax) R).tyx; have t : TY G (pushN (A1 a) rnil) (.ex b ∊R) := tyE (tyM R); have ta := tyM α
  have te : TY G (pushN (A1 a) rnil) (exR R.cnv) := ty_exR R.cnv
  have l1 : Pr G Ax (allN (A1 a) (∊α ⊃ᶠ exR R.cnv) ≡ᶠ allN (A1 a) (∊α ⊃ᶠ .ex b ∊R)) := lnE (fc (f5l R) f0) ⟨ta, te⟩ ⟨ta, t⟩ (by tauto5) -- ∗32·181
  have l2 : Pr G Ax (allN (A1 a) (∊α ⊃ᶠ .ex b ∊R) ≡ᶠ allN (A1 a) (∊α ⊃ᶠ xIn a (uD Ax R))) := lnE (fc (f13 R) f0) ⟨ta, t⟩ ⟨ta, i⟩ (by tauto5) -- ∗33·13
  exact iff_comm' Ea.cc (iff_syll Ea.cc l1 l2)
theorem p33_4 [Eb : Cal G Ax (A1 b)] : Pr G Ax (DoD (mD (Ax := Ax)) R (isV id (A1 a) (exR R.cnv))) := by
  have i := (iD (Ax := Ax) R).tyx; have te : TY G (pushN (A1 a) rnil) (exR R.cnv) := ty_exR R.cnv
  have l1 : Fa G Ax (A1 a) (xIn a (uD Ax R) ≡ᶠ exR R.cnv) := mkF (fc (f13 R) (fc (f5l R) f0)) (tyI i te) (by tauto5) -- (1), ∗33·13 . ∗32·181 . ∗24·5
  exact iff_mp' Ea.cc l1.2 ((iD (Ax := Ax) R).eq33 te) -- ∗20·33
end
end Dm

section Im
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Py : PrA (Zs b a b)] [E0 : Cal G Ax (A2 a b)] [Eb : Cal G Ax (A1 b)] [Ey : Cal G Ax (Zs b a b)] [w : D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [k : D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))]
  (R S : Rl G a b) [r : RdC Ax R] [s : RdC Ax S] (β : Kls G (A1 b))
omit k in
theorem p33_101 : Pr G Ax (isD (mI (Ax := Ax)) β R ≡ᶠ β ≐ (mI (Ax := Ax)).K R) := d1 _ β R
theorem p33_111 : Pr G Ax (DoD (mI (Ax := Ax)) R (isK ((mI (Ax := Ax)).K R))) := d11 _ R
theorem p33_121 : Pr G Ax (DoE (mI (Ax := Ax)) R) := d12 _ R
theorem p33_124 [RdC Ax β] : Pr G Ax (isD (mI (Ax := Ax)) β R ≡ᶠ DoD (mI (Ax := Ax)) R (kIs β)) := d123 _ β R
theorem f131 : Fa G Ax (A1 b) (xIn b (uI Ax R) ≡ᶠ .ex a R.cv) := d13 mI R
theorem p33_131 {y : Nat} (hy : G y = some b) : Pr G Ax (DoD (mI (Ax := Ax)) R (inAt b y) ≡ᶠ .ex a (R.yat y)) := by
  have k := d13_at (Ax := Ax) mI R hy
  have e : atx y ((mI (Ax := Ax)).obj R).f = R.yat y := exch_at (a := a) ∊R y
  rwa [e] at k
theorem p33_151 [PrA (Xs b a)] [Cal G Ax (Xs b a)] [Conv11 G Ax a b] [Arr11 G Ax b a] {x : Nat} (hx : G x = some a) : Pr G Ax (allN (A1 b) (inRef R.cnv x ⊃ᶠ xIn b (uI Ax R))) := by
  have t := ty_inRef R.cnv hx; have t' := (iI (Ax := Ax) R).tyx
  have l1 : Fa G Ax (A1 b) (inRef R.cnv x ≡ᶠ rat x R.cv) := q18 R.cnv hx -- ∗32·181
  exact lnA (fc l1 (fc (ex24 (p := R.cv) Eb.rich R.cnv.ty hx) (fc (f131 R) f0))) ⟨t, t'⟩ (by tauto5)
theorem p33_251 : Pr G Ax (allN (A1 b) (xIn b (uI Ax (R ∩ᶜ S)) ⊃ᶠ ∊(capX (iI (Ax := Ax) R).ty (iI (Ax := Ax) S).ty))) := d25 mI R (R ∩ᶜ S) S (swapped (fcap R S))
theorem p33_261 : Pr G Ax (DoD (mI (Ax := Ax)) (R ∪ᶜ S) (isK (cupX (iI (Ax := Ax) R).ty (iI (Ax := Ax) S).ty))) := d26 mI R (R ∪ᶜ S) S (swapped (fcup R S))
theorem p33_264 : Pr G Ax (R ⋐ S ⊃ᶠ allN (A1 b) (xIn b (uI Ax R) ⊃ᶠ xIn b (uI Ax S))) := d263 mI R S (s_iff1 Eb.cc (c11_2 (p := ∊R ⊃ᶠ ∊S) ⟨tyM R, tyM S⟩))
theorem p33_351 : Pr G Ax (allN (A1 b) (xIn b (uI Ax R) ⊃ᶠ ∊β) ≡ᶠ allN (A2 a b) (∊R ⊃ᶠ ∊β)) := by
  have i := (iI (Ax := Ax) R).tyx; have t : TY G (pushN (A1 b) rnil) (.ex a R.cv) := tyE (P0 := P1) R.cnv.ty; have ta := tyM β
  have l1 : Pr G Ax (allN (A1 b) (xIn b (uI Ax R) ⊃ᶠ ∊β) ≡ᶠ allN (A1 b) (.ex a R.cv ⊃ᶠ ∊β)) := lnE (fc (f131 R) f0) ⟨i, ta⟩ ⟨t, ta⟩ (by tauto5) -- ∗33·131
  have k := ex23 (Ax := Ax) (P0 := P1) (p := R.cv) Eb.rich Eb.cc R.cnv.ty ta
  have l2 : Pr G Ax (allN (A1 b) (.ex a R.cv ⊃ᶠ ∊β) ≡ᶠ allN (A1 b) (.all a (R.cv ⊃ᶠ rshift ∊β))) := lnE (fc k f0) ⟨t, ta⟩ k.1.1.1 (by tauto5) -- ∗10·23
  have l3 := c11_2 (Ax := Ax) (p := ∊R ⊃ᶠ ∊β) ⟨tyM R, q_more ta _⟩ -- ∗11·2
  have e : exch (∊R ⊃ᶠ ∊β) = (R.cv ⊃ᶠ rshift ∊β) := by show RF.imp _ (exch ∊β) = _; rw [exch_one ta]; rfl
  rw [e] at l3
  exact iff_syll Eb.cc (iff_syll Eb.cc l1 l2) (iff_comm' Eb.cc l3)
section
variable [Pz : PrA (Xs a b)] [Ez : Cal G Ax (Xs a b)] [Arr11 G Ax a b] [Ea : Cal G Ax (A1 a)]
omit Py Ey w k r P1 in
omit Pb Eb in
/-- ∃! R⃗‘y .≡. (∃x) . xRy, for every y [∗32·18 . ∗24·5]. -/
theorem f5r : Fa G Ax (A1 b) (exR R.hat ≡ᶠ .ex a R.cv) := fexR (Ax := Ax) R.hat
theorem p33_31 : Pr G Ax (allN (A1 b) (∊β ⊃ᶠ xIn b (uI Ax R)) ≡ᶠ allN (A1 b) (∊β ⊃ᶠ exR R.hat)) := by
  have i := (iI (Ax := Ax) R).tyx; have t : TY G (pushN (A1 b) rnil) (.ex a R.cv) := tyE (P0 := P1) R.cnv.ty; have ta := tyM β
  have te : TY G (pushN (A1 b) rnil) (exR R.hat) := ty_exR R.hat
  have l1 : Pr G Ax (allN (A1 b) (∊β ⊃ᶠ exR R.hat) ≡ᶠ allN (A1 b) (∊β ⊃ᶠ .ex a R.cv)) := lnE (fc (f5r R) f0) ⟨ta, te⟩ ⟨ta, t⟩ (by tauto5) -- ∗32·18
  have l2 : Pr G Ax (allN (A1 b) (∊β ⊃ᶠ .ex a R.cv) ≡ᶠ allN (A1 b) (∊β ⊃ᶠ xIn b (uI Ax R))) := lnE (fc (f131 R) f0) ⟨ta, t⟩ ⟨ta, i⟩ (by tauto5) -- ∗33·131
  exact iff_comm' Eb.cc (iff_syll Eb.cc l1 l2)
theorem p33_41 : Pr G Ax (DoD (mI (Ax := Ax)) R (isV id (A1 b) (exR R.hat))) := by
  have i := (iI (Ax := Ax) R).tyx; have te : TY G (pushN (A1 b) rnil) (exR R.hat) := ty_exR R.hat
  have l1 : Fa G Ax (A1 b) (xIn b (uI Ax R) ≡ᶠ exR R.hat) := mkF (fc (f131 R) (fc (f5r R) f0)) (tyI i te) (by tauto5)
  exact iff_mp' Eb.cc l1.2 ((iI (Ax := Ax) R).eq33 te)
end
end Im

section Bo
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Py : PrA (Zs a a b)] [Pz : PrA (Zs b a b)] [E0 : Cal G Ax (A2 a b)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [Ey : Cal G Ax (Zs a a b)] [Ez : Cal G Ax (Zs b a b)]
  [w : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [k : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [w' : D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [k' : D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))]
  (R S : Rl G a b) [r : RdC Ax R] [s : RdC Ax S]
theorem p33_14 {x y : Nat} (hx : G x = some a) (hy : G y = some b) : Pr G Ax (rat2 x y ∊R ⊃ᶠ DoD (mD (Ax := Ax)) R (inAt a x) ⋏ DoD (mI (Ax := Ax)) R (inAt b y)) := by
  have cc := Ea.cc
  have l1 : Pr G Ax (rat2 x y ∊R ⊃ᶠ .ex b (R.xat x)) := QTrace.exI (Ax := Ax) hy (u := R.xat x) (ty_xat R hx) P0.pa.2.1
  have l2 : Pr G Ax (rat2 x y ∊R ⊃ᶠ .ex a (R.yat y)) := by
    have i := QTrace.exI (Ax := Ax) hx (u := R.yat y) (ty_yat R hy) P0.pa.1
    rwa [yat_xy] at i
  exact lin1 cc l1 fun _ => lin1 cc l2 fun _ => lin1 cc (p33_13 R hx) fun _ => lin1 cc (p33_131 R hy) fun _ => lin0 (by sig) (by prop)
end Bo

/-! ### Both, and the converse -/
section Cv
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [C : Conv11 G Ax a b] (R : Rl G a b) [r : RdC Ax R]
theorem p33_2 [PrA (Zs b a b)] [Cal G Ax (Zs b a b)] [PrA (Zs b b a)] [Cal G Ax (Zs b b a)] [D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [D11 (mD (G := G) (Ax := Ax) (a := b) (b := a))] [D1 (mD (G := G) (Ax := Ax) (a := b) (b := a))] :
    Pr G Ax (IotaEq id (A1 b) (uI Ax R) (uD Ax R.cnv)) := by
  have i := (iI (Ax := Ax) R).tyx; have j := (iD (Ax := Ax) R.cnv).tyx
  have l1 : Fa G Ax (A2 b a) (∊R.cnv ≡ᶠ R.cv) := f31_11 R -- ∗31·11 . ∗10·11
  have l2 : Fa G Ax (A1 b) (.ex a ∊R.cnv ≡ᶠ .ex a R.cv) := ex281 Ea.rich Ea.cc l1 -- ∗10·281
  have l3 : Fa G Ax (A1 b) (xIn b (uI Ax R) ≡ᶠ xIn b (uD Ax R.cnv)) := mkF (fc l2 (fc (f131 R) (fc (f13 R.cnv) f0))) (tyI i j) (by tauto5) -- (1), ∗33·13·131
  exact (iI (Ax := Ax) R).ofF2 (iD (Ax := Ax) R.cnv) l3 -- ∗20·43
omit Eb in
theorem p33_21 [PrA (Zs a a b)] [Cal G Ax (Zs a a b)] [PrA (Zs a b a)] [Cal G Ax (Zs a b a)] [D11 (mI (G := G) (Ax := Ax) (a := b) (b := a))] [D1 (mI (G := G) (Ax := Ax) (a := b) (b := a))] [D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] :
    Pr G Ax (IotaEq id (A1 a) (uD Ax R) (uI Ax R.cnv)) := by
  have i := (iD (Ax := Ax) R).tyx; have j := (iI (Ax := Ax) R.cnv).tyx
  have l1 : Fa G Ax (A2 a b) (R.cnv.cv ≡ᶠ ∊R) := by
    have k := swapped (Ax := Ax) (f31_11 (Ax := Ax) R)
    have e : exch (∊R.cnv ≡ᶠ R.cv) = (R.cnv.cv ≡ᶠ ∊R) := by show RF.iff _ (exch (exch _)) = _; rw [exch2]; rfl
    rwa [e] at k
  have l2 : Fa G Ax (A1 a) (.ex b R.cnv.cv ≡ᶠ .ex b ∊R) := ex281 Ea.rich Ea.cc l1
  have l3 : Fa G Ax (A1 a) (xIn a (uD Ax R) ≡ᶠ xIn a (uI Ax R.cnv)) := mkF (fc l2 (fc (f13 R) (fc (f131 R.cnv) f0))) (tyI i j) (by tauto5)
  exact (iD (Ax := Ax) R).ofF2 (iI (Ax := Ax) R.cnv) l3
end Cv

section Nul
variable [P0 : PrA (A2 a b)] [E0 : Cal G Ax (A2 a b)] (R S : Rl G a b)
/-- The proof of ∗33·32, p. 266, line by line, for D (K = D‘R ∩ D‘S) and ᗡ (K = ᗡ‘R ∩ ᗡ‘S). Uncited: ∗24·51, for "D‘R ∩ D‘S = Λ" is not ∼∃!(D‘R ∩ D‘S). -/
theorem d32 {e : RTy} [PrA (A1 e)] [Ee : Cal G Ax (A1 e)] (K : Kls G (A1 e)) [RdC Ax K] (h : ∀ x y, G x = some a → G y = some b → Pr G Ax (rat2 x y ∊(R ∩ᶜ S) ⊃ᶠ ∃!ᶜ K)) : Pr G Ax (K ≐ 𝚲 ⊃ᶠ R ∩ᶜ S ≐ 𝚲) := by
  have cc := E0.cc
  have l2 : ∀ x y, G x = some a → G y = some b → Pr G Ax (K ≐ 𝚲 ⊃ᶠ ∼ᶠ(rat2 x y ∊(R ∩ᶜ S))) := fun x y hx hy => -- (2), Transp, and ∗24·51
    lin1 cc (h x y hx hy) fun _ => lin1 cc (p24_51 (Ax := Ax) K) fun _ => lin0 (by sig) (by prop)
  have l3 : Pr G Ax (K ≐ 𝚲 ⊃ᶠ allN (A2 a b) ∼ᶠ∊(R ∩ᶜ S)) := genC2 E0.rich P0.pa.1 P0.pa.2.1 (u := ∼ᶠ∊(R ∩ᶜ S)) (tyM (R ∩ᶜ S)) (okE K 𝚲) l2 -- ∗11·11·3
  have l4 : Pr G Ax (allN (A2 a b) ∼ᶠ∊(R ∩ᶜ S) ≡ᶠ R ∩ᶜ S ≐ 𝚲) := p25_15 (R ∩ᶜ S) -- ∗25·15
  exact lin1 cc l3 fun _ => lin1 cc l4 fun _ => lin0 (by sig) (by prop)
/-- ∗23·33 at two names. -/
theorem r23_33 {x y : Nat} (hx : G x = some a) (hy : G y = some b) : Pr G Ax (rat2 x y ∊(R ∩ᶜ S) ≡ᶠ rat2 x y ∊R ⋏ rat2 x y ∊S) :=
  .mp (fcap R S).2 (at_two (a := a) (b := b) (u := ∊(R ∩ᶜ S) ≡ᶠ ∊R ⋏ ∊S) E0.cc P0.pa.1 P0.pa.2.1 (fcap (Ax := Ax) R S).1 hx hy)
variable [P1 : PrA (A2 b a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [Py : PrA (Zs a a b)] [Pz : PrA (Zs b a b)] [Ey : Cal G Ax (Zs a a b)] [Ez : Cal G Ax (Zs b a b)]
  [w : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [k : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [w' : D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [k' : D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [r : RdC Ax R] [s : RdC Ax S]
theorem p33_32 : Pr G Ax (capX (iD (Ax := Ax) R).ty (iD (Ax := Ax) S).ty ≐ 𝚲 ⊃ᶠ R ∩ᶜ S ≐ 𝚲) := by
  haveI := (iD (Ax := Ax) R).redCap (iD (Ax := Ax) S)
  refine d32 R S (capX (iD (Ax := Ax) R).ty (iD (Ax := Ax) S).ty) fun x y hx hy => ?_ -- (1)
  have l1 := r23_33 (Ax := Ax) R S hx hy -- ∗23·33
  have l2 := p33_14 (Ax := Ax) R hx hy; have l2' := p33_14 (Ax := Ax) S hx hy -- ∗33·14
  have l3 : Pr G Ax (rat x ∊(capX (iD (Ax := Ax) R).ty (iD (Ax := Ax) S).ty) ≡ᶠ DoD (mD (Ax := Ax)) R (inAt a x) ⋏ DoD (mD (Ax := Ax)) S (inAt a x)) := (iD (Ax := Ax) R).cap_at (iD (Ax := Ax) S) hx -- ∗22·33
  have l4 : Pr G Ax (rat x ∊(capX (iD (Ax := Ax) R).ty (iD (Ax := Ax) S).ty) ⊃ᶠ ∃!ᶜ (capX (iD (Ax := Ax) R).ty (iD (Ax := Ax) S).ty)) := QTrace.exI (Ax := Ax) hx (tyM (capX (iD (Ax := Ax) R).ty (iD (Ax := Ax) S).ty)) Pa.pa.1 -- ∗10·24
  have o1 := okX (capX (iD (Ax := Ax) R).ty (iD (Ax := Ax) S).ty); have o2 := qrat_ok hx (tyM (capX (iD (Ax := Ax) R).ty (iD (Ax := Ax) S).ty))
  exact lin1 Ea.cc l1 fun _ => lin1 Ea.cc l2 fun _ => lin1 Ea.cc l2'  fun _ => lin1 Ea.cc l3 fun _ => lin1 Ea.cc l4 fun _ => lin0 (by sig) (by prop)
theorem p33_33 : Pr G Ax (capX (iI (Ax := Ax) R).ty (iI (Ax := Ax) S).ty ≐ 𝚲 ⊃ᶠ R ∩ᶜ S ≐ 𝚲) := by
  haveI := (iI (Ax := Ax) R).redCap (iI (Ax := Ax) S)
  refine d32 R S (capX (iI (Ax := Ax) R).ty (iI (Ax := Ax) S).ty) fun x y hx hy => ?_
  have l1 := r23_33 (Ax := Ax) R S hx hy
  have l2 := p33_14 (Ax := Ax) R hx hy; have l2' := p33_14 (Ax := Ax) S hx hy
  have l3 : Pr G Ax (rat y ∊(capX (iI (Ax := Ax) R).ty (iI (Ax := Ax) S).ty) ≡ᶠ DoD (mI (Ax := Ax)) R (inAt b y) ⋏ DoD (mI (Ax := Ax)) S (inAt b y)) := (iI (Ax := Ax) R).cap_at (iI (Ax := Ax) S) hy
  have l4 : Pr G Ax (rat y ∊(capX (iI (Ax := Ax) R).ty (iI (Ax := Ax) S).ty) ⊃ᶠ ∃!ᶜ (capX (iI (Ax := Ax) R).ty (iI (Ax := Ax) S).ty)) := QTrace.exI (Ax := Ax) hy (tyM (capX (iI (Ax := Ax) R).ty (iI (Ax := Ax) S).ty)) Pb.pa.1
  have o1 := okX (capX (iI (Ax := Ax) R).ty (iI (Ax := Ax) S).ty); have o2 := qrat_ok hy (tyM (capX (iI (Ax := Ax) R).ty (iI (Ax := Ax) S).ty))
  exact lin1 Ea.cc l1 fun _ => lin1 Ea.cc l2 fun _ => lin1 Ea.cc l2'  fun _ => lin1 Ea.cc l3 fun _ => lin1 Ea.cc l4 fun _ => lin0 (by sig) (by prop)
end Nul

/-! ### The field: R is homogeneous -/
section Fld
variable [P0 : PrA (A2 a a)] [Pa : PrA (A1 a)] [Py : PrA (Zs a a a)] [E0 : Cal G Ax (A2 a a)] [Ea : Cal G Ax (A1 a)] [Ey : Cal G Ax (Zs a a a)]
  [w1 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [k1 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [w2 : D11 (mI (G := G) (Ax := Ax) (a := a) (b := a))] [k2 : D1 (mI (G := G) (Ax := Ax) (a := a) (b := a))]
  [w3 : D11 (mC (G := G) (Ax := Ax) (a := a))] [k3 : D1 (mC (G := G) (Ax := Ax) (a := a))] [C : Conv11 G Ax a a] (R S : Rl G a a) [r : RdC Ax R] [s : RdC Ax S] (γ : Kls G (A1 a))
omit w1 k1 w2 k2 k3 C in
theorem p33_102 : Pr G Ax (isD (mC (Ax := Ax)) γ R ≡ᶠ γ ≐ (mC (Ax := Ax)).K R) := d1 _ γ R
omit w1 k1 w2 k2 C in
theorem p33_112 : Pr G Ax (DoD (mC (Ax := Ax)) R (isK ((mC (Ax := Ax)).K R))) := d11 _ R
omit w1 k1 w2 k2 C in
theorem p33_122 : Pr G Ax (DoE (mC (Ax := Ax)) R) := d12 _ R
omit w1 k1 w2 k2 C in
theorem p33_125 [RdC Ax γ] : Pr G Ax (isD (mC (Ax := Ax)) γ R ≡ᶠ DoD (mC (Ax := Ax)) R (kIs γ)) := d123 _ γ R
omit w1 k1 w2 k2 C in
theorem f132 : Fa G Ax (A1 a) (xIn a (uC Ax R) ≡ᶠ .ex a (∊R ⋎ R.cv)) := d13 mC R
omit w1 k1 w2 k2 C in
theorem p33_132 {x : Nat} (hx : G x = some a) : Pr G Ax (DoD (mC (Ax := Ax)) R (inAt a x) ≡ᶠ .ex a (R.xat x ⋎ R.yat x)) := by
  have k := d13_at (Ax := Ax) mC R hx
  have e : atx x ((mC (Ax := Ax)).obj R).f = (R.xat x ⋎ R.yat x) := by
    show RF.disj (atx x ∊R) (atx x (exch ∊R)) = _
    rw [show atx x (exch ∊R) = R.yat x from exch_at (a := a) ∊R x]; rfl
  rwa [e] at k
omit w1 k1 w2 k2 in
theorem p33_152 [PrA (Xs a a)] [Cal G Ax (Xs a a)] [Arr11 G Ax a a] {x : Nat} (hx : G x = some a) : Pr G Ax (allN (A1 a) (∊(cupX (ty_refV R.hat hx) (ty_refV R.cnv hx)) ⊃ᶠ xIn a (uC Ax R))) := by
  have t := ty_inRef R.hat hx; have t' := ty_inRef R.cnv hx; have t'' := (iC (Ax := Ax) R).tyx
  have l0 := (rIs (Ax := Ax) R.hat hx).cup34 (rIs R.cnv hx) -- ∗22·34
  have l1 : Fa G Ax (A1 a) (inRef R.hat x ≡ᶠ rat x ∊R) := q18 R.hat hx -- ∗32·18
  have l2 : Fa G Ax (A1 a) (inRef R.cnv x ≡ᶠ rat x R.cv) := q18 R.cnv hx -- ∗32·181
  have l3 : Fa G Ax (A1 a) (rat x ∊R ⋎ rat x R.cv ⊃ᶠ .ex a (∊R ⋎ R.cv)) := ex24 (p := ∊R ⋎ R.cv) Ea.rich ⟨tyM R, R.cnv.ty⟩ hx -- ∗10·24
  exact lnA (fc l0 (fc l1 (fc l2 (fc l3 (fc (f132 R) f0))))) (q := ∊(cupX (ty_refV R.hat hx) (ty_refV R.cnv hx)) ⊃ᶠ xIn a (uC Ax R)) ⟨tyM _, t''⟩ (by tauto5)
/-- D‘R ∪ ᗡ‘R. -/
abbrev DI (Ax : RF → Prop) [PrA (A2 a a)] [Cal G Ax (A2 a a)] [PrA (A1 a)] (R : Rl G a a) : Kls G (A1 a) := cupX (ty_dV (mD (Ax := Ax)) R) (ty_dV (mI (Ax := Ax)) R)
instance : RdC Ax (DI Ax R) := (iD (Ax := Ax) R).redCup (iI (Ax := Ax) R)
omit C in
theorem p33_16 : Pr G Ax (DoD (mC (Ax := Ax)) R (isK (DI Ax R))) := by
  have i := (iD (Ax := Ax) R).tyx; have j := (iI (Ax := Ax) R).tyx; have m := (iC (Ax := Ax) R).tyx
  have t1 : TY G (pushN (A1 a) rnil) (.ex a ∊R) := tyE (tyM R); have t2 : TY G (pushN (A1 a) rnil) (.ex a R.cv) := tyE R.cnv.ty
  have k := ex42 (Ax := Ax) (p := ∊R) (q := R.cv) Ea.rich Ea.cc (tyM R) R.cnv.ty
  have l1 : Fa G Ax (A1 a) (xIn a (uC Ax R) ≡ᶠ .ex a ∊R ⋎ .ex a R.cv) := mkF (fc (f132 R) (fc k f0)) (tyI m ⟨t1, t2⟩) (fun v h => by
    have h1 := h _ (.head _); have h2 := h _ (.tail _ (.head _)); rw [pv_iff] at *; exact h1.trans h2) -- ∗33·132 . ∗10·42
  have l2 : Fa G Ax (A1 a) (xIn a (uC Ax R) ≡ᶠ xIn a (uD Ax R) ⋎ xIn a (uI Ax R)) := mkF (fc l1 (fc (f13 R) (fc (f131 R) f0))) (tyI m ⟨i, j⟩) (by tauto5) -- ∗33·13·131
  have l3 : Fa G Ax (A1 a) (xIn a (uC Ax R) ≡ᶠ ∊(DI Ax R)) := mkF (fc l2 (fc ((iD (Ax := Ax) R).cup34 (iI (Ax := Ax) R)) f0)) (tyI m (tyM _)) (by tauto5) -- (1), ∗22·34
  exact (iC (Ax := Ax) R).ofF l3 -- ∗10·11 . ∗20·43
omit C in
/-- ∗33·16 as x ∈ C‘R .≡ₓ. x ∈ D‘R ∪ ᗡ‘R, by ∗20·43. -/
theorem fC16 : Fa G Ax (A1 a) (xIn a (uC Ax R) ≡ᶠ ∊(DI Ax R)) := (iC (Ax := Ax) R).toF (p33_16 R)
omit w3 k3 C in
theorem f34 : Fa G Ax (A1 a) (∊(DI Ax R) ≡ᶠ xIn a (uD Ax R) ⋎ xIn a (uI Ax R)) := (iD (Ax := Ax) R).cup34 (iI (Ax := Ax) R)
omit C in
theorem p33_161 : Pr G Ax (allN (A1 a) (xIn a (uD Ax R) ⊃ᶠ xIn a (uC Ax R)) ⋏ allN (A1 a) (xIn a (uI Ax R) ⊃ᶠ xIn a (uC Ax R))) := by
  have i := (iD (Ax := Ax) R).tyx; have j := (iI (Ax := Ax) R).tyx; have m := (iC (Ax := Ax) R).tyx
  let q := (mD (Ax := Ax)).K R; let q' := (mI (Ax := Ax)).K R
  have l1 : Pr G Ax (q ⋐ q ∪ᶜ q' ⋏ q' ⋐ q ∪ᶜ q') := p22_58 Ea.rich Ea.cc Pa.pa Ea.three q.ty q'.ty (Ea.cup q q') -- ∗22·58
  have l2 : Pr G Ax (q ⋐ q ∪ᶜ q' ⊃ᶠ allN (A1 a) (xIn a (uD Ax R) ⊃ᶠ xIn a (uC Ax R))) := lnI (fc (iD R).mem (fc ((iD R).cupq (iI R)) (fc (fC16 R) f0))) (p := ∊q ⊃ᶠ ∊(q ∪ᶜ q')) ⟨tyM _, tyM _⟩ ⟨i, m⟩ (by tauto5) -- ∗33·16
  have l3 : Pr G Ax (q' ⋐ q ∪ᶜ q' ⊃ᶠ allN (A1 a) (xIn a (uI Ax R) ⊃ᶠ xIn a (uC Ax R))) := lnI (fc (iI R).mem (fc ((iD R).cupq (iI R)) (fc (fC16 R) f0))) (p := ∊q' ⊃ᶠ ∊(q ∪ᶜ q')) ⟨tyM _, tyM _⟩ ⟨j, m⟩ (by tauto5)
  exact lin1 Ea.cc l1 fun _ => lin1 Ea.cc l2 fun _ => lin1 Ea.cc l3 fun _ => lin0 (by sig) (by prop)
omit C in
theorem p33_17 {x y : Nat} (hx : G x = some a) (hy : G y = some a) : Pr G Ax (rat2 x y ∊R ⊃ᶠ DoD (mC (Ax := Ax)) R (inAt a x) ⋏ DoD (mC (Ax := Ax)) R (inAt a y)) := by
  have o1 : OK G (DoD (mC (Ax := Ax)) R (inAt a x)) := (iC (Ax := Ax) R).okAt hx
  have o2 : OK G (DoD (mC (Ax := Ax)) R (inAt a y)) := (iC (Ax := Ax) R).okAt hy
  have l1 : Pr G Ax (DoD (mD (Ax := Ax)) R (inAt a x) ⊃ᶠ DoD (mC (Ax := Ax)) R (inAt a x)) := .mp (by_and1 Ea.cc (p33_161 (Ax := Ax) R)) ((iD (Ax := Ax) R).le_at (iC (Ax := Ax) R) hx) -- ∗33·161
  have l2 : Pr G Ax (DoD (mI (Ax := Ax)) R (inAt a y) ⊃ᶠ DoD (mC (Ax := Ax)) R (inAt a y)) := .mp (by_and2 Ea.cc (p33_161 (Ax := Ax) R)) ((iI (Ax := Ax) R).le_at (iC (Ax := Ax) R) hy)
  exact lin1 Ea.cc (p33_14 (Ax := Ax) R hx hy) fun _ => lin1 Ea.cc l1 fun _ => lin1 Ea.cc l2 fun _ => lin0 (by sig) (by prop)
omit C in
/-- D‘R = D‘R ∪ ᗡ‘R .≡. D‘R = C‘R, by ∗33·16; and so for ᗡ. -/
theorem carry16 {u : RF} {q : Kls G (A1 a)} (I : Is Ax u q) : Pr G Ax (IotaS id (A1 a) u (isK (DI Ax R)) ≡ᶠ IotaEq id (A1 a) u (uC Ax R)) := by
  have i := I.tyx; have m := (iC (Ax := Ax) R).tyx
  have k := lnE (Ax := Ax) (fc (fC16 R) f0) (as := A1 a) (p := xIn a u ≡ᶠ ∊(DI Ax R)) (q := xIn a u ≡ᶠ xIn a (uC Ax R)) (tyI i (tyM _)) (tyI i m) (by tauto5)
  exact iff_syll Ea.cc (I.eqK (DI Ax R)) (iff_syll Ea.cc k (iff_comm' Ea.cc (I.eq43 (iC R))))
omit C in
theorem p33_18 : Pr G Ax (IotaEq id (A1 a) (uD Ax R) (uI Ax R) ⊃ᶠ IotaEq id (A1 a) (uD Ax R) (uC Ax R)) := by
  have i := (iD (Ax := Ax) R).tyx; have j := (iI (Ax := Ax) R).tyx
  let q := (mD (Ax := Ax)).K R; haveI : RdC Ax q := (iD R).red
  have k1 : Fa G Ax (A1 a) (∊(q ∪ᶜ q) ≡ᶠ ∊q) := ⟨tyI (tyM _) (tyM _), by_iff Ea.cc (p22_56 (Ax := Ax) Ea.rich Ea.cc Pa.pa Ea.three Ea.mm q.ty (iD R).red.red (Ea.cup q q)) (k20_43 (q ∪ᶜ q) q)⟩ -- ∗22·56
  have l1 : Pr G Ax (IotaEq id (A1 a) (uD Ax R) (uI Ax R) ⊃ᶠ DoD (mD (Ax := Ax)) R (isK (DI Ax R))) := by
    have k := lnI (Ax := Ax) (fc k1 (fc (fcup q q) (fc (iD R).mem (fc (f34 R) f0)))) (p := xIn a (uD Ax R) ≡ᶠ xIn a (uI Ax R)) (q := xIn a (uD Ax R) ≡ᶠ ∊(DI Ax R)) (tyI i j) (tyI i (tyM _)) (by tauto5)
    exact s_impT Ea.cc (s_iff1 Ea.cc ((iD (Ax := Ax) R).eq43 (iI R))) (s_impT Ea.cc k (s_iff2 Ea.cc ((iD (Ax := Ax) R).eqK (DI Ax R))))
  exact s_impT Ea.cc l1 (s_iff1 Ea.cc (carry16 R (iD R))) -- ∗33·16
omit P0 Py E0 Ey w1 k1 w2 k2 w3 k3 C in
/-- α ⊂ β .≡. β = β ∪ α (β = α ∪ β) at two descriptions: **∗22·62**, turned round, and with ∗22·57 where the sum is to stand in the other order. -/
theorem d62 {u w : RF} {q q' : Kls G (A1 a)} (I : Is Ax u q) (J : Is Ax w q') (K : Kls G (A1 a)) [RdC Ax K] (h : Fa G Ax (A1 a) (∊(q ∪ᶜ q') ≡ᶠ ∊K)) : Pr G Ax (allN (A1 a) (xIn a u ⊃ᶠ xIn a w) ≡ᶠ IotaS id (A1 a) w (isK K)) := by
  haveI := I.red; haveI := J.red
  have i := I.tyx; have j := J.tyx
  have l1 : Pr G Ax (q ⋐ q' ≡ᶠ q ∪ᶜ q' ≐ q') := k22_62 q q'
  have l2 : Pr G Ax (allN (A1 a) (xIn a u ⊃ᶠ xIn a w) ≡ᶠ q ⋐ q') := lnE (fc I.mem (fc J.mem f0)) ⟨i, j⟩ (q := ∊q ⊃ᶠ ∊q') ⟨tyM _, tyM _⟩ (by tauto5)
  have l3 := k20_43 (Ax := Ax) (q ∪ᶜ q') q'
  have l4 := lnE (Ax := Ax) (fc J.mem (fc h f0)) (p := ∊(q ∪ᶜ q') ≡ᶠ ∊q') (q := xIn a w ≡ᶠ ∊K) (tyI (tyM _) (tyM _)) (tyI j (tyM _)) (by tauto5)
  exact iff_syll Ea.cc l2 (iff_syll Ea.cc l1 (iff_syll Ea.cc l3 (iff_syll Ea.cc l4 (iff_comm' Ea.cc (J.eqK K)))))
omit P0 Py E0 Ey w1 k1 w2 k2 w3 k3 C in
/-- ∗22·57 at two descriptions: x ∈ α ∪ β .≡. x ∈ β ∪ α. -/
theorem f57 {u w : RF} {q q' : Kls G (A1 a)} (I : Is Ax u q) (J : Is Ax w q') : Fa G Ax (A1 a) (∊(cupX I.ty J.ty) ≡ᶠ ∊(cupX J.ty I.ty)) := by
  have k : Fa G Ax (A1 a) (∊(q ∪ᶜ q') ≡ᶠ ∊(q' ∪ᶜ q)) := ⟨tyI (tyM _) (tyM _), by_iff Ea.cc (k22_57 (Ax := Ax) q q') (k20_43 (q ∪ᶜ q') (q' ∪ᶜ q))⟩
  exact mkF (fc k (fc (I.cupq J) (fc (J.cupq I) f0))) (tyI (tyM _) (tyM _)) (by tauto5)
omit C in
theorem p33_181 : Pr G Ax (allN (A1 a) (xIn a (uI Ax R) ⊃ᶠ xIn a (uD Ax R)) ≡ᶠ IotaEq id (A1 a) (uD Ax R) (uC Ax R)) := by
  have h : Fa G Ax (A1 a) (∊((mI (Ax := Ax)).K R ∪ᶜ (mD (Ax := Ax)).K R) ≡ᶠ ∊(DI Ax R)) := mkF (fc ((iI R).cupq (iD R)) (fc (f57 (iI R) (iD R)) f0)) (tyI (tyM _) (tyM _)) (by tauto5) -- uncited: ∗22·57
  exact iff_syll Ea.cc (d62 (iI R) (iD R) (DI Ax R) h) (carry16 R (iD R)) -- ∗22·62, ∗33·16
omit C in
theorem p33_182 : Pr G Ax (allN (A1 a) (xIn a (uD Ax R) ⊃ᶠ xIn a (uI Ax R)) ≡ᶠ IotaEq id (A1 a) (uI Ax R) (uC Ax R)) :=
  iff_syll Ea.cc (d62 (iD R) (iI R) (DI Ax R) ((iD R).cupq (iI R))) (carry16 R (iI R))
theorem p33_22 : Pr G Ax (IotaEq id (A1 a) (uC Ax R) (uC Ax R.cnv)) := by
  have m := (iC (Ax := Ax) R).tyx; have m' := (iC (Ax := Ax) R.cnv).tyx
  let K := cupX (iI (Ax := Ax) R.cnv).ty (iD (Ax := Ax) R.cnv).ty
  haveI : RdC Ax K := (iI R.cnv).redCup (iD R.cnv)
  have j1 := (iI (Ax := Ax) R).toF2 (iD R.cnv) (p33_2 R); have j2 := (iD (Ax := Ax) R).toF2 (iI R.cnv) (p33_21 R) -- ∗33·2·21
  have l1 : Pr G Ax (DoD (mC (Ax := Ax)) R (isK K)) := (iC R).ofF (mkF (fc (fC16 R) (fc (f34 R) (fc j1 (fc j2 (fc ((iI R.cnv).cup34 (iD R.cnv)) f0))))) (tyI m (tyM _)) (by tauto5)) -- ∗33·16
  exact (iC R).ofF2 (iC R.cnv) (mkF (fc ((iC R).toF l1) (fc (f57 (iI R.cnv) (iD R.cnv)) (fc (fC16 R.cnv) f0))) (tyI m m') (by tauto5)) -- ∗33·16; uncited: ∗22·57
omit Py E0 Ey w1 k1 w2 k2 w3 k3 C in
/-- ∗11·7: (∃x,y) : φ(x,y) .∨. φ(y,x) .≡. (∃x,y) . φ(x,y). -/
theorem n11_7 {p : RF} (hp : TY G (pushN (A2 a a) rnil) p) : Pr G Ax (.ex a (.ex a (p ⋎ exch p)) ≡ᶠ .ex a (.ex a p)) := by
  have hq : TY G (pushN (A2 a a) rnil) (exch p) := q_swap hp
  have k := ex42 (Ax := Ax) (p := p) (q := exch p) Ea.rich Ea.cc hp hq
  have l1 : Pr G Ax (.ex a (.ex a (p ⋎ exch p)) ≡ᶠ .ex a (.ex a p ⋎ .ex a (exch p))) := n10_281 (as := A1 a) Ea.rich Ea.cc Pa.pa k.1.1.1 k.1.1.2 k.2
  have l2 : Pr G Ax (.ex a (.ex a p) ⋎ .ex a (.ex a (exch p)) ≡ᶠ .ex a (.ex a p ⋎ .ex a (exch p))) := n10_42 (as := A1 a) Ea.rich Ea.cc Pa.pa (tyE hp) (tyE hq)
  have l3 := ex11_2 (Ax := Ax) Ea.rich Ea.cc hp
  exact lin1 Ea.cc l1 fun _ => lin1 Ea.cc l2 fun _ => lin1 Ea.cc l3 fun _ => lin0 (by sig) (by prop)
omit w2 k2 w3 k3 C in
/-- ∃!D‘R .≡. ∃̇!R, line (1). -/
theorem l24_1 : Pr G Ax (.ex a (xIn a (uD Ax R)) ≡ᶠ ∃!ᶜ R) := by
  have l1 : Pr G Ax (.ex a (xIn a (uD Ax R)) ≡ᶠ .ex a (.ex a ∊R)) := n10_281 (as := A1 a) Ea.rich Ea.cc Pa.pa (iD R).tyx (tyE (tyM R)) (f13 R).2 -- ∗33·13
  exact iff_syll Ea.cc l1 (iff_comm' Ea.cc (p25_5 R)) -- ∗25·5
omit w1 k1 w3 k3 C in
theorem l24_2 : Pr G Ax (.ex a (xIn a (uI Ax R)) ≡ᶠ ∃!ᶜ R) := by
  have l1 : Pr G Ax (.ex a (xIn a (uI Ax R)) ≡ᶠ .ex a (.ex a R.cv)) := n10_281 (as := A1 a) Ea.rich Ea.cc Pa.pa (iI R).tyx (tyE R.cnv.ty) (f131 R).2 -- ∗33·131
  have l2 : Pr G Ax (.ex a (.ex a R.cv) ≡ᶠ .ex a (.ex a ∊R)) := iff_comm' Ea.cc (ex11_2 (p := ∊R) Ea.rich Ea.cc (tyM R)) -- ∗11·2
  exact iff_syll Ea.cc (iff_syll Ea.cc l1 l2) (iff_comm' Ea.cc (p25_5 R)) -- ∗25·5
omit w1 k1 w2 k2 C in
theorem l24_3 : Pr G Ax (.ex a (xIn a (uC Ax R)) ≡ᶠ ∃!ᶜ R) := by
  have l1 : Pr G Ax (.ex a (xIn a (uC Ax R)) ≡ᶠ .ex a (.ex a (∊R ⋎ R.cv))) := n10_281 (as := A1 a) Ea.rich Ea.cc Pa.pa (iC R).tyx (tyE (p := ∊R ⋎ R.cv) ⟨tyM R, R.cnv.ty⟩) (f132 R).2 -- ∗33·132
  exact iff_syll Ea.cc (iff_syll Ea.cc l1 (n11_7 (tyM R))) (iff_comm' Ea.cc (p25_5 R)) -- ∗11·7 . ∗25·5
omit C in
/-- "p ≡ q ≡ r ≡ s" is "p ≡ q . q ≡ r . r ≡ s". -/
theorem p33_24 : Pr G Ax ((.ex a (xIn a (uD Ax R)) ≡ᶠ .ex a (xIn a (uI Ax R))) ⋏ (.ex a (xIn a (uI Ax R)) ≡ᶠ .ex a (xIn a (uC Ax R))) ⋏ (.ex a (xIn a (uC Ax R)) ≡ᶠ ∃!ᶜ R)) :=
  lin1 Ea.cc (l24_1 (Ax := Ax) R) fun _ => lin1 Ea.cc (l24_2 (Ax := Ax) R) fun _ => lin1 Ea.cc (l24_3 (Ax := Ax) R) fun _ => lin0 (by sig) (by prop)
omit Py Ey w1 k1 w2 k2 w3 k3 C in
/-- (ια)(uα) = Λ, from ∗33·24 by Transp, ∗24·51 and ∗25·51. -/
theorem l241 {u : RF} {q : Kls G (A1 a)} (I : Is Ax u q) (h : Pr G Ax (.ex a (xIn a u) ≡ᶠ ∃!ᶜ R)) : Pr G Ax (IotaS id (A1 a) u (isK (𝚲 : Kls G (A1 a))) ≡ᶠ R ≐ 𝚲) := by
  have k1 := I.nul; have k2 := p25_51 (Ax := Ax) R
  exact lin1 Ea.cc k1 fun _ => lin1 Ea.cc k2 fun _ => lin1 Ea.cc h fun _ => lin0 (by sig) (by prop)
omit C in
theorem p33_241 : Pr G Ax ((DoD (mD (Ax := Ax)) R (isK (𝚲 : Kls G (A1 a))) ≡ᶠ DoD (mI (Ax := Ax)) R (isK (𝚲 : Kls G (A1 a)))) ⋏ (DoD (mI (Ax := Ax)) R (isK (𝚲 : Kls G (A1 a))) ≡ᶠ DoD (mC (Ax := Ax)) R (isK (𝚲 : Kls G (A1 a)))) ⋏ (DoD (mC (Ax := Ax)) R (isK (𝚲 : Kls G (A1 a))) ≡ᶠ R ≐ 𝚲)) := by
  have k1 : Pr G Ax (DoD (mD (Ax := Ax)) R (isK (𝚲 : Kls G (A1 a))) ≡ᶠ R ≐ 𝚲) := l241 R (iD R) (l24_1 R)
  have k2 : Pr G Ax (DoD (mI (Ax := Ax)) R (isK (𝚲 : Kls G (A1 a))) ≡ᶠ R ≐ 𝚲) := l241 R (iI R) (l24_2 R)
  have k3 : Pr G Ax (DoD (mC (Ax := Ax)) R (isK (𝚲 : Kls G (A1 a))) ≡ᶠ R ≐ 𝚲) := l241 R (iC R) (l24_3 R)
  exact lin1 Ea.cc k1 fun _ => lin1 Ea.cc k2 fun _ => lin1 Ea.cc k3 fun _ => lin0 (by sig) (by prop)
omit w1 k1 w2 k2 C in
theorem p33_252 : Pr G Ax (allN (A1 a) (xIn a (uC Ax (R ∩ᶜ S)) ⊃ᶠ ∊(capX (iC (Ax := Ax) R).ty (iC (Ax := Ax) S).ty))) := by
  have i0 := (iC (Ax := Ax) (R ∩ᶜ S)).tyx; have i1 := (iC (Ax := Ax) R).tyx; have i2 := (iC (Ax := Ax) S).tyx
  have t1 := R.cnv.ty; have t2 := S.cnv.ty; have t3 := tyM R; have t4 := tyM S
  let p : RF := (∊R ⋎ R.cv) ⋏ (∊S ⋎ S.cv)
  have tp : TY G (pushN (A2 a a) rnil) p := ⟨⟨t3, t1⟩, t4, t2⟩
  have ta : TY G (pushN (A2 a a) rnil) (∊(R ∩ᶜ S) ⋎ (R ∩ᶜ S).cv) := ⟨tyM _, (R ∩ᶜ S).cnv.ty⟩
  have l1 := f132 (Ax := Ax) (R ∩ᶜ S) -- ∗33·132
  have l2 : Pr G Ax (allN (A2 a a) (∊(R ∩ᶜ S) ⋎ (R ∩ᶜ S).cv ⊃ᶠ p)) := lnA (fc (fcap R S) (fc (swapped (fcap R S)) f0)) ⟨ta, tp⟩ (by
    intro v; show (∀ x ∈ [_, ((R ∩ᶜ S).cv ≡ᶠ R.cv ⋏ S.cv)], _) → _; revert v; show ∀ v, _ → pv v (_ ⊃ᶠ (∊R ⋎ R.cv) ⋏ (∊S ⋎ S.cv)); tauto5) -- ∗23·33
  have l3 : Pr G Ax (allN (A1 a) (.ex a (∊(R ∩ᶜ S) ⋎ (R ∩ᶜ S).cv) ⊃ᶠ .ex a p)) := .mp l2 (ex28 Ea.rich Ea.cc ta tp) -- ∗10·28
  have l4 : Fa G Ax (A1 a) (.ex a p ⊃ᶠ .ex a (∊R ⋎ R.cv) ⋏ .ex a (∊S ⋎ S.cv)) := ex5 Ea.rich Ea.cc (p := ∊R ⋎ R.cv) (q := ∊S ⋎ S.cv) ⟨t3, t1⟩ ⟨t4, t2⟩ -- ∗10·5
  have l3 : Fa G Ax (A1 a) (.ex a (∊(R ∩ᶜ S) ⋎ (R ∩ᶜ S).cv) ⊃ᶠ .ex a p) := ⟨⟨tyE ta, tyE tp⟩, l3⟩
  have l5 : Fa G Ax (A1 a) (xIn a (uC Ax (R ∩ᶜ S)) ⊃ᶠ xIn a (uC Ax R) ⋏ xIn a (uC Ax S)) := mkF (fc l1 (fc l3 (fc l4 (fc (f132 R) (fc (f132 S) f0))))) ⟨i0, i1, i2⟩ (by tauto5) -- ∗33·132
  exact (mkF (fc l5 (fc ((iC R).cap33 (iC S)) f0)) (q := xIn a (uC Ax (R ∩ᶜ S)) ⊃ᶠ ∊(capX (iC (Ax := Ax) R).ty (iC (Ax := Ax) S).ty)) ⟨i0, tyM _⟩ (by tauto5)).2 -- ∗22·33
omit C in
theorem p33_262 : Pr G Ax (DoD (mC (Ax := Ax)) (R ∪ᶜ S) (isK (cupX (iC (Ax := Ax) R).ty (iC (Ax := Ax) S).ty))) := by
  haveI := (iC (Ax := Ax) R).redCup (iC S); haveI := (iD (Ax := Ax) R).redCup (iD S); haveI := (iI (Ax := Ax) R).redCup (iI S)
  have k1 := (iD (Ax := Ax) (R ∪ᶜ S)).toF (p33_26 R S) -- ∗33·26
  have k2 := (iI (Ax := Ax) (R ∪ᶜ S)).toF (p33_261 R S) -- ∗33·261
  exact (iC (R ∪ᶜ S)).ofF (mkF (fc (fC16 (R ∪ᶜ S)) (fc (f34 (R ∪ᶜ S)) (fc k1 (fc k2 (fc ((iD R).cup34 (iD S)) (fc ((iI R).cup34 (iI S)) (fc (fC16 R) (fc (f34 R) (fc (fC16 S) (fc (f34 S) (fc ((iC R).cup34 (iC S)) f0))))))))))) (tyI (iC (R ∪ᶜ S)).tyx (tyM _)) (by tauto5)) -- ∗33·16; uncited: ∗22·57 ·7, here by the propositional calculus under ∗22·34
omit C in
theorem p33_265 : Pr G Ax (R ⋐ S ⊃ᶠ allN (A1 a) (xIn a (uC Ax R) ⊃ᶠ xIn a (uC Ax S))) := by
  let q1 := (mD (Ax := Ax)).K R; let q2 := (mI (Ax := Ax)).K R; let q3 := (mD (Ax := Ax)).K S; let q4 := (mI (Ax := Ax)).K S
  have k1 : Pr G Ax (R ⋐ S ⊃ᶠ q1 ⋐ q3) := s_impT Ea.cc (p33_263 R S) (lnI (fc (iD R).mem (fc (iD S).mem f0)) ⟨(iD R).tyx, (iD S).tyx⟩ (q := ∊q1 ⊃ᶠ ∊q3) ⟨tyM _, tyM _⟩ (by tauto5)) -- ∗33·263
  have k2 : Pr G Ax (R ⋐ S ⊃ᶠ q2 ⋐ q4) := s_impT Ea.cc (p33_264 R S) (lnI (fc (iI R).mem (fc (iI S).mem f0)) ⟨(iI R).tyx, (iI S).tyx⟩ (q := ∊q2 ⊃ᶠ ∊q4) ⟨tyM _, tyM _⟩ (by tauto5)) -- ∗33·264
  have k3 : Pr G Ax (q1 ⋐ q3 ⋏ q2 ⋐ q4 ⊃ᶠ q1 ∪ᶜ q2 ⋐ q3 ∪ᶜ q4) := p22_72 Ea.rich Ea.cc Pa.pa Ea.three q1.ty q2.ty q3.ty q4.ty (Ea.cup q1 q2) (Ea.cup q3 q4) -- ∗22·72
  have k4 : Pr G Ax (q1 ∪ᶜ q2 ⋐ q3 ∪ᶜ q4 ⊃ᶠ allN (A1 a) (xIn a (uC Ax R) ⊃ᶠ xIn a (uC Ax S))) := lnI (fc ((iD R).cupq (iI R)) (fc ((iD S).cupq (iI S)) (fc (fC16 R) (fc (fC16 S) f0)))) (p := ∊(q1 ∪ᶜ q2) ⊃ᶠ ∊(q3 ∪ᶜ q4)) ⟨tyM _, tyM _⟩ ⟨(iC R).tyx, (iC S).tyx⟩ (by tauto5) -- ∗33·16
  exact lin1 Ea.cc k1 fun _ => lin1 Ea.cc k2 fun _ => lin1 Ea.cc k3 fun _ => lin1 Ea.cc k4 fun _ => lin0 (by sig) (by prop)
theorem p33_27 : Pr G Ax (IotaEq id (A1 a) (uC Ax R) (uD Ax (R ∪ᶜ R.cnv))) := by
  haveI := (iD (Ax := Ax) R).redCup (iD R.cnv)
  have k1 := (iD (Ax := Ax) (R ∪ᶜ R.cnv)).toF (p33_26 R R.cnv) -- ∗33·26
  have k2 := (iI (Ax := Ax) R).toF2 (iD R.cnv) (p33_2 R) -- ∗33·2
  exact (iC R).ofF2 (iD (R ∪ᶜ R.cnv)) (mkF (fc (fC16 R) (fc (f34 R) (fc k2 (fc ((iD R).cup34 (iD R.cnv)) (fc k1 f0))))) (tyI (iC R).tyx (iD (R ∪ᶜ R.cnv)).tyx) (by tauto5)) -- ∗33·16
theorem p33_271 : Pr G Ax (IotaEq id (A1 a) (uC Ax R) (uI Ax (R ∪ᶜ R.cnv))) := by
  haveI := (iI (Ax := Ax) R).redCup (iI R.cnv)
  have k1 := (iI (Ax := Ax) (R ∪ᶜ R.cnv)).toF (p33_261 R R.cnv)
  have k2 := (iD (Ax := Ax) R).toF2 (iI R.cnv) (p33_21 R)
  exact (iC R).ofF2 (iI (R ∪ᶜ R.cnv)) (mkF (fc (fC16 R) (fc (f34 R) (fc k2 (fc ((iI R).cup34 (iI R.cnv)) (fc k1 f0))))) (tyI (iC R).tyx (iI (R ∪ᶜ R.cnv)).tyx) (by tauto5)) -- uncited: ∗22·57
/-- "α = β = γ = δ" is "α = β . β = γ . γ = δ". -/
theorem p33_272 : Pr G Ax (IotaEq id (A1 a) (uD Ax (R ∪ᶜ R.cnv)) (uI Ax (R ∪ᶜ R.cnv)) ⋏ IotaEq id (A1 a) (uI Ax (R ∪ᶜ R.cnv)) (uC Ax (R ∪ᶜ R.cnv)) ⋏ IotaEq id (A1 a) (uC Ax (R ∪ᶜ R.cnv)) (uC Ax R)) := by
  let T := R ∪ᶜ R.cnv
  have i := (iD (Ax := Ax) T).tyx; have j := (iI (Ax := Ax) T).tyx; have m := (iC (Ax := Ax) T).tyx; have m' := (iC (Ax := Ax) R).tyx
  have k1 := (iC (Ax := Ax) R).toF2 (iD T) (p33_27 R); have k2 := (iC (Ax := Ax) R).toF2 (iI T) (p33_271 R)
  have k3 := fC16 (Ax := Ax) T; have k4 := f34 (Ax := Ax) T
  exact s_and Ea.cc ((iD T).ofF2 (iI T) (mkF (fc k1 (fc k2 f0)) (tyI i j) (by tauto5))) (s_and Ea.cc ((iI T).ofF2 (iC T) (mkF (fc k1 (fc k2 (fc k3 (fc k4 f0)))) (tyI j m) (by tauto5)))
    ((iC T).ofF2 (iC R) (mkF (fc k1 (fc k2 (fc k3 (fc k4 f0)))) (tyI m m') (by tauto5)))) -- uncited: ∗22·56, here by the propositional calculus
omit C in
theorem p33_28 : Pr G Ax (IotaEq id (A1 a) (uD Ax (𝐕 : Rl G a a)) (uI Ax (𝐕 : Rl G a a)) ⋏ IotaEq id (A1 a) (uI Ax (𝐕 : Rl G a a)) (uC Ax (𝐕 : Rl G a a)) ⋏ DoD (mC (Ax := Ax)) (𝐕 : Rl G a a) (isK (𝐕 : Kls G (A1 a)))) := by
  let V : Rl G a a := 𝐕; let K : Kls G (A1 a) := 𝐕
  have i := (iD (Ax := Ax) V).tyx; have j := (iI (Ax := Ax) V).tyx; have m := (iC (Ax := Ax) V).tyx
  have v1 : Fa G Ax (A2 a a) ∊V := ⟨tyM V, p25_104⟩ -- ∗25·104
  have v2 : Fa G Ax (A2 a a) V.cv := swapped v1 -- uncited: an exchange, ∗11·2
  have l1 : Fa G Ax (A1 a) (.ex a ∊V) := ex25 Ea.rich (tyM V) v1.2 -- ∗10·25
  have l2 : Fa G Ax (A1 a) (.ex a V.cv) := ex25 Ea.rich V.cnv.ty v2.2
  have l3 : Fa G Ax (A1 a) (xIn a (uD Ax V)) := mkF (fc l1 (fc (f13 V) f0)) i (by tauto5) -- ∗33·13
  have l4 : Fa G Ax (A1 a) (xIn a (uI Ax V)) := mkF (fc l2 (fc (f131 V) f0)) j (by tauto5) -- ∗33·131
  have n1 : Pr G Ax (DoD (mD (Ax := Ax)) V (isK K)) := by_iff Ea.cc l3.2 (iD V).uni -- ∗24·14
  have n2 : Pr G Ax (DoD (mI (Ax := Ax)) V (isK K)) := by_iff Ea.cc l4.2 (iI V).uni
  have k1 := (iD (Ax := Ax) V).toF n1; have k2 := (iI (Ax := Ax) V).toF n2
  have w : Fa G Ax (A1 a) (∊(K ∪ᶜ K) ≡ᶠ ∊K) := ⟨tyI (tyM _) (tyM _), by_iff Ea.cc (p22_56 (Ax := Ax) Ea.rich Ea.cc Pa.pa Ea.three Ea.mm K.ty Ea.uni (Ea.cup K K)) (k20_43 (K ∪ᶜ K) K)⟩ -- ∗22·56
  have l5 : Fa G Ax (A1 a) (xIn a (uC Ax V) ≡ᶠ ∊(K ∪ᶜ K)) := mkF (fc (fC16 V) (fc (f34 V) (fc k1 (fc k2 (fc (fcup K K) f0))))) (tyI m (tyM _)) (by tauto5) -- ∗33·16
  have l6 : Fa G Ax (A1 a) (xIn a (uC Ax V) ≡ᶠ ∊K) := mkF (fc l5 (fc w f0)) (tyI m (tyM _)) (by tauto5) -- (2)
  exact s_and Ea.cc ((iD V).ofF2 (iI V) (mkF (fc k1 (fc k2 f0)) (tyI i j) (by tauto5))) (s_and Ea.cc ((iI V).ofF2 (iC V) (mkF (fc k2 (fc l6 f0)) (tyI j m) (by tauto5))) ((iC V).ofF l6))
omit C in
theorem p33_29 : Pr G Ax (IotaEq id (A1 a) (uD Ax (𝚲 : Rl G a a)) (uI Ax (𝚲 : Rl G a a)) ⋏ IotaEq id (A1 a) (uI Ax (𝚲 : Rl G a a)) (uC Ax (𝚲 : Rl G a a)) ⋏ DoD (mC (Ax := Ax)) (𝚲 : Rl G a a) (isK (𝚲 : Kls G (A1 a)))) := by
  let L : Rl G a a := 𝚲; let K : Kls G (A1 a) := 𝚲
  have i := (iD (Ax := Ax) L).tyx; have j := (iI (Ax := Ax) L).tyx; have m := (iC (Ax := Ax) L).tyx
  have e : Pr G Ax (L ≐ 𝚲) := k20_2 L -- ∗21·2
  have k := p33_241 (Ax := Ax) L -- ∗33·241
  have n3 := by_iff Ea.cc e (iff_comm' Ea.cc (by_and2 Ea.cc (by_and2 Ea.cc k)))
  have n2 := by_iff Ea.cc n3 (iff_comm' Ea.cc (by_and1 Ea.cc (by_and2 Ea.cc k)))
  have n1 := by_iff Ea.cc n2 (iff_comm' Ea.cc (by_and1 Ea.cc k))
  have k1 := (iD (Ax := Ax) L).toF (K := K) n1; have k2 := (iI (Ax := Ax) L).toF (K := K) n2; have k3 := (iC (Ax := Ax) L).toF (K := K) n3
  exact s_and Ea.cc ((iD L).ofF2 (iI L) (mkF (fc k1 (fc k2 f0)) (tyI i j) (by tauto5))) (s_and Ea.cc ((iI L).ofF2 (iC L) (mkF (fc k2 (fc k3 f0)) (tyI j m) (by tauto5))) n3)
omit C in
theorem p33_34 : Pr G Ax (capX (iC (Ax := Ax) R).ty (iC (Ax := Ax) S).ty ≐ 𝚲 ⊃ᶠ R ∩ᶜ S ≐ 𝚲) := by
  haveI := (iC (Ax := Ax) R).redCap (iC S); haveI := (iD (Ax := Ax) R).redCap (iD S)
  let K := capX (iC (Ax := Ax) R).ty (iC (Ax := Ax) S).ty; let L := capX (iD (Ax := Ax) R).ty (iD (Ax := Ax) S).ty
  let q1 := (mD (Ax := Ax)).K R; let q2 := (mC (Ax := Ax)).K R; let q3 := (mD (Ax := Ax)).K S; let q4 := (mC (Ax := Ax)).K S
  have k1 : Pr G Ax (q1 ⋐ q2) := .mp (by_and1 Ea.cc (p33_161 R)) (lnI (fc (iD R).mem (fc (iC R).mem f0)) ⟨(iD R).tyx, (iC R).tyx⟩ (q := ∊q1 ⊃ᶠ ∊q2) ⟨tyM _, tyM _⟩ (by tauto5)) -- ∗33·161
  have k2 : Pr G Ax (q3 ⋐ q4) := .mp (by_and1 Ea.cc (p33_161 S)) (lnI (fc (iD S).mem (fc (iC S).mem f0)) ⟨(iD S).tyx, (iC S).tyx⟩ (q := ∊q3 ⊃ᶠ ∊q4) ⟨tyM _, tyM _⟩ (by tauto5))
  have k3 : Pr G Ax (q1 ∩ᶜ q3 ⋐ q2 ∩ᶜ q4) := .mp (s_and Ea.cc k1 k2) (p22_49 Ea.rich Ea.cc Pa.pa Ea.three q1.ty q2.ty q3.ty q4.ty (Ea.cap q1 q3) (Ea.cap q2 q4)) -- ∗22·49
  have k4 : Fa G Ax (A1 a) (∊L ⊃ᶠ ∊K) := mkF (fc (as := A1 a) (p := ∊(q1 ∩ᶜ q3) ⊃ᶠ ∊(q2 ∩ᶜ q4)) ⟨⟨tyM _, tyM _⟩, k3⟩ (fc ((iD R).capq (iD S)) (fc ((iC R).capq (iC S)) f0))) ⟨tyM _, tyM _⟩ (by tauto5)
  have k5 : Pr G Ax (K ⋐ 𝚲 ⊃ᶠ L ⋐ 𝚲) := lnI (fc k4 f0) (p := ∊K ⊃ᶠ ∊(𝚲 : Kls G (A1 a))) (q := ∊L ⊃ᶠ ∊(𝚲 : Kls G (A1 a))) ⟨tyM _, tyM _⟩ ⟨tyM _, tyM _⟩ (by tauto5)
  have k6 : Pr G Ax (K ≐ 𝚲 ⊃ᶠ L ≐ 𝚲) := s_impT Ea.cc (s_impT Ea.cc (s_iff1 Ea.cc (p24_13 K)) k5) (s_iff2 Ea.cc (p24_13 L)) -- ∗24·13
  exact s_impT Ea.cc k6 (p33_32 R S) -- ∗33·32
omit C in
theorem p33_352 : Pr G Ax (allN (A1 a) (xIn a (uC Ax R) ⊃ᶠ ∊γ) ≡ᶠ allN (A2 a a) (∊R ⊃ᶠ rshift ∊γ ⋏ ∊γ)) := by
  let q := (mD (Ax := Ax)).K R; let q' := (mI (Ax := Ax)).K R
  have i := (iD (Ax := Ax) R).tyx; have j := (iI (Ax := Ax) R).tyx; have m := (iC (Ax := Ax) R).tyx; have t := tyM γ; have t0 := tyM R
  have k0 : Pr G Ax (q ⋐ γ ⋏ q' ⋐ γ ≡ᶠ q ∪ᶜ q' ⋐ γ) := k22_59 q q' γ -- ∗22·59
  have k1 : Pr G Ax (allN (A1 a) (xIn a (uD Ax R) ⊃ᶠ ∊γ) ≡ᶠ q ⋐ γ) := lnE (fc (iD R).mem f0) ⟨i, t⟩ (q := ∊q ⊃ᶠ ∊γ) ⟨tyM _, t⟩ (by tauto5)
  have k2 : Pr G Ax (allN (A1 a) (xIn a (uI Ax R) ⊃ᶠ ∊γ) ≡ᶠ q' ⋐ γ) := lnE (fc (iI R).mem f0) ⟨j, t⟩ (q := ∊q' ⊃ᶠ ∊γ) ⟨tyM _, t⟩ (by tauto5)
  have k3 : Pr G Ax (allN (A1 a) (xIn a (uC Ax R) ⊃ᶠ ∊γ) ≡ᶠ q ∪ᶜ q' ⋐ γ) := lnE (fc ((iD R).cupq (iI R)) (fc (fC16 R) f0)) ⟨m, t⟩ (q := ∊(q ∪ᶜ q') ⊃ᶠ ∊γ) ⟨tyM _, t⟩ (by tauto5) -- ∗33·16
  have l1 := p33_35 (Ax := Ax) R γ; have l2 := p33_351 (Ax := Ax) R γ -- ∗33·35·351
  have t1 : TY G (pushN (A2 a a) rnil) (∊R ⊃ᶠ rshift ∊γ) := ⟨t0, q_shift t a⟩
  have t2 : TY G (pushN (A2 a a) rnil) (∊R ⊃ᶠ ∊γ) := ⟨t0, q_more t _⟩
  have k4 : Pr G Ax (allN (A2 a a) (∊R ⊃ᶠ rshift ∊γ) ⋏ allN (A2 a a) (∊R ⊃ᶠ ∊γ) ≡ᶠ allN (A2 a a) (∊R ⊃ᶠ rshift ∊γ ⋏ ∊γ)) := by -- ∗11·391
    have z1 := n10_22 (Ax := Ax) Ea.rich Ea.cc P0.pa t1 t2
    have z2 : Pr G Ax (allN (A2 a a) ((∊R ⊃ᶠ rshift ∊γ) ⋏ (∊R ⊃ᶠ ∊γ)) ≡ᶠ allN (A2 a a) (∊R ⊃ᶠ rshift ∊γ ⋏ ∊γ)) := lnE f0 ⟨t1, t2⟩ ⟨t0, q_shift t a, q_more t _⟩ (by tauto5)
    exact iff_syll Ea.cc (iff_comm' Ea.cc z1) z2
  exact lin1 Ea.cc k0 fun _ => lin1 Ea.cc k1 fun _ => lin1 Ea.cc k2 fun _ => lin1 Ea.cc k3 fun _ => lin1 Ea.cc l1 fun _ => lin1 Ea.cc l2 fun _ => lin1 Ea.cc k4 fun _ => lin0 (by sig) (by prop)
section
variable [Px : PrA (Xs a a)] [Ex : Cal G Ax (Xs a a)] [Arr11 G Ax a a]
omit Px in
/-- ∃!(R⃗‘x ∪ R⃖‘x) as a function of x. -/
def exU [PrA (Xs a a)] (R : Rl G a a) : RF := .ex a (inC (A1 a) (inRef2 R.hat ⋎ inRef2 R.cnv))
omit Py E0 Ea Ey C Ex in
theorem ty_exU : TY G (pushN (A1 a) rnil) (exU R) := by
  have t : TY G (rpush a (rpush a rnil)) (inRef2 R.hat ⋎ inRef2 R.cnv) := ⟨ty_xIn2 (ty_refV2 R.hat), ty_xIn2 (ty_refV2 R.cnv)⟩
  exact ⟨P0.pa.1, in_typed (as := A1 a) Pa.pa t⟩
omit Py in
theorem open_exU {x : Nat} (hx : G x = some a) : rat x (exU R) = .ex a ∊(cupX (ty_refV R.hat hx) (ty_refV R.cnv hx)) := by
  show RF.ex a (rapply (undN (lenA (A1 a)) (openA (free x))) (inC (A1 a) _)) = _
  rw [apply_inC]
  show RF.ex a (inC (A1 a) (RF.disj (atx x (inRef2 R.hat)) (atx x (inRef2 R.cnv)))) = _
  rw [open_inRef2 R.hat hx, open_inRef2 R.cnv hx]; rfl
omit Py Ey w1 k1 w2 k2 w3 k3 r in
/-- ∗24·56, for every x: ∃!(R⃗‘x ∪ R⃖‘x) .≡: ∃!R⃗‘x .∨. ∃!R⃖‘x. -/
theorem fexU : Fa G Ax (A1 a) (exU R ≡ᶠ exR R.hat ⋎ exR R.cnv) := by
  refine ⟨tyI (ty_exU R) ⟨ty_exR R.hat, ty_exR R.cnv⟩, gen0 Ea.rich P0.pa.1 fun x hx => ?_⟩
  show Pr G Ax (rat x (exU R) ≡ᶠ rat x (exR R.hat) ⋎ rat x (exR R.cnv))
  rw [open_exU R hx, open_exR R.hat hx, open_exR R.cnv hx]
  exact (rIs R.hat hx).ex56 (rIs R.cnv hx)
theorem p33_42 : Pr G Ax (DoD (mC (Ax := Ax)) R (isV id (A1 a) (exU R))) := by
  have i := (iD (Ax := Ax) R).tyx; have j := (iI (Ax := Ax) R).tyx; have m := (iC (Ax := Ax) R).tyx
  have te1 : TY G (pushN (A1 a) rnil) (exR R.cnv) := ty_exR R.cnv; have te2 : TY G (pushN (A1 a) rnil) (exR R.hat) := ty_exR R.hat
  have k1 : Fa G Ax (A1 a) (xIn a (uD Ax R) ≡ᶠ exR R.cnv) := ⟨tyI i te1, by_iff Ea.cc (p33_4 R) ((iD (Ax := Ax) R).eq33 te1)⟩ -- ∗33·4
  have k2 : Fa G Ax (A1 a) (xIn a (uI Ax R) ≡ᶠ exR R.hat) := ⟨tyI j te2, by_iff Ea.cc (p33_41 R) ((iI (Ax := Ax) R).eq33 te2)⟩ -- ∗33·41
  have l1 : Fa G Ax (A1 a) (xIn a (uC Ax R) ≡ᶠ exR R.hat ⋎ exR R.cnv) := mkF (fc (fC16 R) (fc (f34 R) (fc k1 (fc k2 f0)))) (tyI m ⟨te2, te1⟩) (by tauto5) -- ∗33·16 . ∗22·391; uncited: ∗22·57
  have l2 : Fa G Ax (A1 a) (xIn a (uC Ax R) ≡ᶠ exU R) := mkF (fc l1 (fc (fexU R) f0)) (tyI m (ty_exU R)) (by tauto5) -- ∗24·56
  exact iff_mp' Ea.cc l2.2 ((iC (Ax := Ax) R).eq33 (ty_exU R)) -- ∗20·33 (∗20·15)
end
end Fld

/-! ### R‘y and R⃗‘y -/
section Ref
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [E0 : Cal G Ax (A2 a b)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [Py : PrA (Zs a a b)] [Pz : PrA (Zs b a b)] [Ey : Cal G Ax (Zs a a b)] [Ez : Cal G Ax (Zs b a b)]
  [w : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [k : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [w' : D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [k' : D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))] (R S : Rl G a b) [r : RdC Ax R] [s : RdC Ax S]
/-- [R‘y] . R‘y ∈ D‘R. -/
def rInD (Ax : RF → Prop) [PrA (A2 a b)] [Cal G Ax (A2 a b)] [PrA (A1 a)] (R : Rl G a b) (y : Nat) : RF := .ex a (.conj (isThe a (R.yat y)) (xIn a (uD Ax R)))
omit P1 Pb E0 Ea Eb Py Pz Ey Ez w k w' k' r s in
theorem ok_rInD [Cal G Ax (A2 a b)] {y : Nat} (hy : G y = some b) : OK G (rInD Ax R y) := ⟨P0.pa.1, q_isThe P0.pa.1 (ty_yat R hy), ty_xIn (ty_dV (mD (Ax := Ax)) R)⟩
theorem p33_43 {y : Nat} (hy : G y = some b) : Pr G Ax (elim (EDs R y) ⊃ᶠ DoD (mI (Ax := Ax)) R (inAt b y) ⋏ rInD Ax R y) := by
  have pa := P0.pa.1
  have t := q_isThe pa (ty_yat R hy); have t' := ty_yat R hy; have i := (iD (Ax := Ax) R).tyx
  have oI : OK G (DoD (mI (Ax := Ax)) R (inAt b y)) := (iI (Ax := Ax) R).okAt hy
  have oD := ok_rInD (Ax := Ax) R hy
  have l1 : Pr G Ax (elim (EDs R y) ≡ᶠ .ex a (isThe a (R.yat y) ⋏ R.yat y)) := p30_32 Ea.rich R hy -- ∗30·32
  have l2 : Pr G Ax (.ex a (isThe a (R.yat y) ⋏ R.yat y) ⊃ᶠ DoD (mI (Ax := Ax)) R (inAt b y) ⋏ rInD Ax R y) := by
    refine exE Ea.rich pa ⟨oI, oD⟩ (u := isThe a (R.yat y) ⋏ R.yat y) ⟨t, t'⟩ fun x hx => ?_
    have k1 := p33_14 (Ax := Ax) R hx hy -- ∗33·14
    rw [← yat_xy] at k1
    have k2 : Pr G Ax (rat x (isThe a (R.yat y)) ⋏ DoD (mD (Ax := Ax)) R (inAt a x) ⊃ᶠ rInD Ax R y) := by
      have j := QTrace.exI (Ax := Ax) hx (u := isThe a (R.yat y) ⋏ xIn a (uD Ax R)) ⟨t, i⟩ pa
      have j : Pr G Ax (rat x (isThe a (R.yat y)) ⋏ rat x (xIn a (uD Ax R)) ⊃ᶠ rInD Ax R y) := j
      rwa [open_xIn (iD (Ax := Ax) R).ty] at j
    show Pr G Ax (rat x (isThe a (R.yat y)) ⋏ rat x (R.yat y) ⊃ᶠ _)
    exact lin1 Ea.cc k1 fun _ => lin1 Ea.cc k2 fun _ => lin0 (by sig) (by prop)
  exact s_impT Ea.cc (s_iff1 Ea.cc l1) l2
/-- (y) . E!R‘y .⊃. y ∈ ᗡ‘R, for every y. -/
theorem l43 : Pr G Ax (elim (allE R) ⊃ᶠ allN (A1 b) (xIn b (uI Ax R))) := by
  have tE := ty_allE R; have pb : Predicative b := P0.pa.2.1
  refine genC Ea.rich pb ⟨pb, tE⟩ (u := xIn b (uI Ax R)) (iI (Ax := Ax) R).tyx fun y hy => ?_
  have i := QTrace.inst (Ax := Ax) hy tE pb
  rw [allE_at] at i
  rw [open_xIn (iI (Ax := Ax) R).ty]
  have k1 := p33_43 (Ax := Ax) R hy
  exact s_impT Ea.cc i (s_fst Ea.cc k1)
/-- ∗33·431 for one class β. -/
theorem l431 (β : Kls G (A1 b)) : Pr G Ax (elim (allE R) ⊃ᶠ allN (A1 b) (∊β ⊃ᶠ xIn b (uI Ax R))) :=
  s_impT Ea.cc (l43 R) (lnI f0 (iI (Ax := Ax) R).tyx ⟨tyM β, (iI (Ax := Ax) R).tyx⟩ (by tauto5)) -- Simp . ∗10·11·21
/-- "(β) . β ⊂ ᗡ‘R", β an apparent variable. -/
def allB (Ax : RF → Prop) [PrA (A2 a b)] [PrA (A2 b a)] [Cal G Ax (A2 a b)] [PrA (A1 b)] (R : Rl G a b) : RF := .all (cl (A1 b)) (.all b (inC (A1 b) (cv (A1 b)) ⊃ᶠ xIn b (uI Ax R)))
theorem p33_431 : Pr G Ax (elim (allE R) ⊃ᶠ allB Ax R) := by
  have i := (iI (Ax := Ax) R).tyx; have pb : Predicative b := P0.pa.2.1
  have t : TY G (rpush (cl (A1 b)) rnil) (.all b (inC (A1 b) (cv (A1 b)) ⊃ᶠ xIn b (uI Ax R))) := ⟨pb, in_typed (as := A1 b) Pb.pa (cv_typed (A1 b) rnil), q_more i _⟩
  refine genC Ea.rich (cl_pred Pb.pa) ⟨pb, ty_allE R⟩ t fun g hg => ?_
  have e : rat g (.all b (inC (A1 b) (cv (A1 b)) ⊃ᶠ xIn b (uI Ax R))) = allN (A1 b) (∊(Kls.var (A1 b) g hg) ⊃ᶠ xIn b (uI Ax R)) := by
    show RF.all b (rapply (undN (lenA (A1 b)) (openA (free g))) (inC (A1 b) (cv (A1 b))) ⊃ᶠ rapply (undN (lenA (A1 b)) (openA (free g))) (xIn b (uI Ax R))) = _
    rw [apply_inC, open_cv, lN_fix (as := A1 b) i _ (fun _ => rfl)]; rfl
  rw [e]
  exact l431 R (Kls.var (A1 b) g hg) -- (2) . ∗10·11·21
theorem p33_432 : Pr G Ax (elim (allE R) ⊃ᶠ DoD (mI (Ax := Ax)) R (isK (𝐕 : Kls G (A1 b)))) :=
  s_impT Ea.cc (l43 R) (s_iff1 Ea.cc (iI (Ax := Ax) R).uni) -- ∗24·14
end Ref
section Ref2
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [C : Conv11 G Ax a b] (R S : Rl G a b) [r : RdC Ax R] [s : RdC Ax S]
/-- [R˘‘x] . R˘‘x ∈ ᗡ‘R. -/
def rInI (Ax : RF → Prop) [PrA (A2 a b)] [PrA (A2 b a)] [Cal G Ax (A2 a b)] [PrA (A1 b)] (R : Rl G a b) (x : Nat) : RF := .ex b (.conj (isThe b (R.cnv.yat x)) (xIn b (uI Ax R)))
theorem p33_44 [PrA (Zs a a b)] [Cal G Ax (Zs a a b)] [PrA (Zs b a b)] [Cal G Ax (Zs b a b)] [PrA (Zs b b a)] [Cal G Ax (Zs b b a)] [PrA (Zs a b a)] [Cal G Ax (Zs a b a)]
    [D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))]
    [D11 (mD (G := G) (Ax := Ax) (a := b) (b := a))] [D1 (mD (G := G) (Ax := Ax) (a := b) (b := a))] [D11 (mI (G := G) (Ax := Ax) (a := b) (b := a))] [D1 (mI (G := G) (Ax := Ax) (a := b) (b := a))]
    {x : Nat} (hx : G x = some a) : Pr G Ax (elim (EDs R.cnv x) ⊃ᶠ DoD (mD (Ax := Ax)) R (inAt a x) ⋏ rInI Ax R x) := by
  have l1 : Pr G Ax (elim (EDs R.cnv x) ⊃ᶠ DoD (mI (Ax := Ax)) R.cnv (inAt a x) ⋏ rInD Ax R.cnv x) := p33_43 R.cnv hx -- ∗33·43
  have t := q_isThe P0.pa.2.1 (ty_yat R.cnv hx); have i := (iI (Ax := Ax) R).tyx; have j := (iD (Ax := Ax) R.cnv).tyx
  have k1 := (iD (Ax := Ax) R).toF2 (iI R.cnv) (p33_21 R); have k2 := (iI (Ax := Ax) R).toF2 (iD R.cnv) (p33_2 R) -- ∗33·2·21
  have l2 : Pr G Ax (DoD (mD (Ax := Ax)) R (inAt a x) ≡ᶠ DoD (mI (Ax := Ax)) R.cnv (inAt a x)) := by
    have z := QTrace.inst (Ax := Ax) hx (u := xIn a (uD Ax R) ≡ᶠ xIn a (uI Ax R.cnv)) k1.1 Pa.pa.1
    have z : Pr G Ax (allN (A1 a) (xIn a (uD Ax R) ≡ᶠ xIn a (uI Ax R.cnv)) ⊃ᶠ (rat x (xIn a (uD Ax R)) ≡ᶠ rat x (xIn a (uI Ax R.cnv)))) := z
    rw [open_xIn (iD (Ax := Ax) R).ty, open_xIn (iI (Ax := Ax) R.cnv).ty] at z
    exact .mp k1.2 z
  have l3 : Pr G Ax (rInI Ax R x ≡ᶠ rInD Ax R.cnv x) := by
    refine ex_iff Ea.rich Ea.cc P0.pa.2.1 (u := isThe b (R.cnv.yat x) ⋏ xIn b (uI Ax R)) (w := isThe b (R.cnv.yat x) ⋏ xIn b (uD Ax R.cnv)) ⟨t, i⟩ ⟨t, j⟩ fun y hy => ?_
    have o := qrat_ok hy t
    have z := QTrace.inst (Ax := Ax) hy (u := xIn b (uI Ax R) ≡ᶠ xIn b (uD Ax R.cnv)) k2.1 Pb.pa.1
    have z : Pr G Ax (rat y (xIn b (uI Ax R)) ≡ᶠ rat y (xIn b (uD Ax R.cnv))) := .mp k2.2 z
    show Pr G Ax (rat y (isThe b (R.cnv.yat x)) ⋏ rat y (xIn b (uI Ax R)) ≡ᶠ rat y (isThe b (R.cnv.yat x)) ⋏ rat y (xIn b (uD Ax R.cnv)))
    exact lin1 Ea.cc z fun _ => lin0 (by sig) (by prop)
  exact lin1 Ea.cc l1 fun _ => lin1 Ea.cc l2 fun _ => lin1 Ea.cc l3 fun _ => lin0 (by sig) (by prop)

omit Pa Ea in
/-- **∗13·195**: (∃c) . b = c . φc .≡. φb. -/
theorem n13_195 (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) (sa : HSymm G Ax a) {φ : RF} (hφ : TY G (rpush a rnil) φ) (sφ : HSubs G Ax a φ) {x : Nat} (hx : G x = some a) :
    Pr G Ax (.ex a (φ ⋏ identT a (free x) (bound 0)) ≡ᶠ rat x φ) := by
  have ti : TY G (rpush a rnil) (identT a (free x) (bound 0)) := q_ident pa (.var hx) (.idx rfl)
  have ox := qrat_ok hx hφ
  refine iff_intro cc (exE rich pa ox (u := φ ⋏ identT a (free x) (bound 0)) ⟨hφ, ti⟩ fun z hz => ?_) ?_
  · have k1 : Pr G Ax (.imp (ident' a x z) (ident' a z x)) := qtrace_predicative.mpr (sa hx hz)
    have k2 : Pr G Ax (.imp (ident' a z x) (.imp (rat z φ) (rat x φ))) := qtrace_predicative.mpr (sφ hz hx)
    show Pr G Ax (.imp (.conj (rat z φ) (ident' a x z)) (rat x φ))
    exact lin1 cc k1 fun _ => lin1 cc k2 fun _ => lin0 (by sig) (by prop)
  · have i := QTrace.exI (Ax := Ax) hx (u := φ ⋏ identT a (free x) (bound 0)) ⟨hφ, ti⟩ pa
    have i : Pr G Ax (.imp (.conj (rat x φ) (ident' a x x)) (.ex a (φ ⋏ identT a (free x) (bound 0)))) := i
    exact lin1 cc i fun _ => lin1 cc (q_refl (Ax := Ax) rich pa hx) fun _ => lin0 (by sig) (by prop)
omit P1 Pb E0 E1 Eb C r s in
omit Pa Ea in
/-- Line (1) of ∗33·45: R‘y = S‘y .⊃: xRy .≡ₓ. xSy. -/
theorem l45 (rich : Rich G) (cc : Closed Predicative G Ax) (sa : HSymm G Ax a) {y : Nat} (hy : G y = some b) (sS : HSubs G Ax a (isThe a (S.yat y))) : Pr G Ax (elim (DD R y S y) ⊃ᶠ allN (A1 a) (R.yat y ≡ᶠ S.yat y)) := by
  have pa : Predicative a := P0.pa.1
  have h := ty_yat R hy; have h' := ty_yat S hy
  have t := q_isThe pa h; have t' := q_isThe pa h'
  have te : TY G (rpush a rnil) (Ez a (S.yat y)) := by typ2
  have oA : OK G (allN (A1 a) (R.yat y ≡ᶠ S.yat y)) := ⟨pa, tyI (as := A1 a) h h'⟩
  have l1 : Pr G Ax (elim (DD R y S y) ≡ᶠ .ex a (isThe a (R.yat y) ⋏ Ez a (S.yat y))) := lin0 (p := .iff _ _) ⟨⟨⟨pa, t, te⟩, pa, t, te⟩, ⟨pa, t, te⟩, pa, t, te⟩ (by intro v; rw [pv_iff]; exact Iff.rfl) -- ∗30·11
  have l2 : Pr G Ax (.ex a (isThe a (R.yat y) ⋏ Ez a (S.yat y)) ≡ᶠ .ex a (isThe a (R.yat y) ⋏ isThe a (S.yat y))) := by -- ∗13·195
    refine ex_iff rich cc pa (u := isThe a (R.yat y) ⋏ Ez a (S.yat y)) (w := isThe a (R.yat y) ⋏ isThe a (S.yat y)) ⟨t, te⟩ ⟨t, t'⟩ fun x hx => ?_
    have o := qrat_ok hx t
    have k := n13_195 rich cc pa sa t' sS hx
    have e : rat x (Ez a (S.yat y)) = .ex a (isThe a (S.yat y) ⋏ identT a (free x) (bound 0)) := Ez_at a _ x
    show Pr G Ax (rat x (isThe a (R.yat y)) ⋏ rat x (Ez a (S.yat y)) ≡ᶠ rat x (isThe a (R.yat y)) ⋏ rat x (isThe a (S.yat y)))
    rw [e]
    exact lin1 cc k fun _ => lin0 (by sig) (by prop)
  have l3 : Pr G Ax (.ex a (isThe a (R.yat y) ⋏ isThe a (S.yat y)) ⊃ᶠ allN (A1 a) (R.yat y ≡ᶠ S.yat y)) := by -- ∗10·322
    refine exE rich pa oA (u := isThe a (R.yat y) ⋏ isThe a (S.yat y)) ⟨t, t'⟩ fun x hx => ?_
    have o1 := qrat_ok hx t; have o2 := qrat_ok hx t'
    refine genC rich pa ⟨o1, o2⟩ (u := R.yat y ≡ᶠ S.yat y) (tyI (as := A1 a) h h') fun z hz => ?_
    show Pr G Ax (rat x (isThe a (R.yat y)) ⋏ rat x (isThe a (S.yat y)) ⊃ᶠ (rat z (R.yat y) ≡ᶠ rat z (S.yat y)))
    have ti : TY G (rpush a rnil) (identT a (bound 0) (free x)) := q_ident pa (.idx rfl) (.var hx)
    have i : ∀ {φ : RF}, TY G (rpush a rnil) φ → Pr G Ax (rat x (isThe a φ) ⊃ᶠ (rat z φ ≡ᶠ ident' a z x)) := fun {φ} hφ => by
      rw [rat_isThe]
      exact QTrace.inst (Ax := Ax) hz (u := φ ≡ᶠ identT a (bound 0) (free x)) (tyI (as := A1 a) hφ ti) pa
    exact lin1 cc (i h) fun _ => lin1 cc (i h') fun _ => lin0 (by sig) (by prop)
  exact s_impT cc (s_iff1 cc l1) (s_impT cc (s_iff1 cc l2) l3)
/-- R‘y = S‘y as a function of y; "R‘y has the larger scope" (p. 268). -/
def ddF (R S : Rl G a b) : RF := elim (.scope a (.base R.cv) (.scope a (.base (lift1 S.cv)) (.base (identT a (bound 1) (bound 0)))))
omit P1 E0 E1 C r s in
omit Pa Ea in
/-- Line (2) of ∗33·45 and what follows, for ∗33·45 and ·46: U is ᗡ‘R ∪ ᗡ‘S, and holds of y if xRy or xSy. -/
theorem l452 (cc : Closed Predicative G Ax) (sa : HSymm G Ax a) (sS : ∀ y, G y = some b → HSubs G Ax a (isThe a (S.yat y))) {U : RF} (hU : TY G (rpush b rnil) U)
    (h1 : ∀ x y, G x = some a → G y = some b → Pr G Ax (rat2 x y ∊R ⊃ᶠ rat y U)) (h2 : ∀ x y, G x = some a → G y = some b → Pr G Ax (rat2 x y ∊S ⊃ᶠ rat y U)) :
    Pr G Ax (allN (A1 b) (U ⊃ᶠ ddF R S) ⊃ᶠ allN (A2 a b) (∊R ≡ᶠ ∊S)) := by
  have pa : Predicative a := P0.pa.1; have pb : Predicative b := P0.pa.2.1; have rich := Eb.rich
  have tD : TY G (rpush b rnil) (ddF R S) := ty_allDD R S
  have oH : OK G (allN (A1 b) (U ⊃ᶠ ddF R S)) := ⟨pb, hU, tD⟩
  refine genC2 rich pa pb (u := ∊R ≡ᶠ ∊S) (tyI (tyM R) (tyM S)) oH fun x y hx hy => ?_ -- ∗11·11·3
  have i := QTrace.inst (Ax := Ax) hy (u := U ⊃ᶠ ddF R S) ⟨hU, tD⟩ pb
  have i : Pr G Ax (allN (A1 b) (U ⊃ᶠ ddF R S) ⊃ᶠ (rat y U ⊃ᶠ rat y (ddF R S))) := i
  rw [show rat y (ddF R S) = elim (DD R y S y) from allDD_at R S y] at i
  have k1 := l45 R S rich cc sa hy (sS y hy)
  have k2 := QTrace.inst (Ax := Ax) hx (u := R.yat y ≡ᶠ S.yat y) (tyI (as := A1 a) (ty_yat R hy) (ty_yat S hy)) pa
  have k2 : Pr G Ax (allN (A1 a) (R.yat y ≡ᶠ S.yat y) ⊃ᶠ (rat x (R.yat y) ≡ᶠ rat x (S.yat y))) := k2
  rw [yat_xy, yat_xy] at k2
  have k3 := h1 x y hx hy; have k4 := h2 x y hx hy
  show Pr G Ax (_ ⊃ᶠ (rat2 x y ∊R ≡ᶠ rat2 x y ∊S))
  generalize elim (DD R y S y) = D at *
  exact lin1 cc i fun _ => lin1 cc k1 fun _ => lin1 cc k2 fun _ => lin1 cc k3 fun _ => lin1 cc k4 fun _ => lin0 (by sig) (by prop)
section
variable [Pz : PrA (Zs b a b)] [Ez : Cal G Ax (Zs b a b)] [Py : PrA (Zs a a b)] [Ey : Cal G Ax (Zs a a b)]
  [w : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [k : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [w' : D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [k' : D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))]
omit E1 C in
theorem p33_45 (sa : HSymm G Ax a) (sS : ∀ y, G y = some b → HSubs G Ax a (isThe a (S.yat y))) :
    Pr G Ax (allN (A1 b) (∊(cupX (iI (Ax := Ax) R).ty (iI (Ax := Ax) S).ty) ⊃ᶠ ddF R S) ⊃ᶠ R ≐ S) := by
  have k : ∀ {T : Rl G a b}, (∀ y, G y = some b → Pr G Ax (DoD (mI (Ax := Ax)) T (inAt b y) ⊃ᶠ rat y ∊(cupX (iI (Ax := Ax) R).ty (iI (Ax := Ax) S).ty))) → [RdC Ax T] → ∀ x y, G x = some a → G y = some b → Pr G Ax (rat2 x y ∊T ⊃ᶠ rat y ∊(cupX (iI (Ax := Ax) R).ty (iI (Ax := Ax) S).ty)) := fun {T} z _ x y hx hy =>
    s_impT Ea.cc (s_snd Ea.cc (p33_14 (Ax := Ax) T hx hy)) (z y hy) -- ∗33·14
  have c : ∀ y (hy : G y = some b), Pr G Ax (rat y ∊(cupX (iI (Ax := Ax) R).ty (iI (Ax := Ax) S).ty) ≡ᶠ DoD (mI (Ax := Ax)) R (inAt b y) ⋎ DoD (mI (Ax := Ax)) S (inAt b y)) := fun y hy => (iI (Ax := Ax) R).cup_at (iI S) hy
  have l := l452 (Ax := Ax) R S Eb.cc sa sS (tyM (cupX (iI (Ax := Ax) R).ty (iI (Ax := Ax) S).ty)) (k fun y hy => s_orL Ea.cc ((iI (Ax := Ax) R).okAt hy) ((iI (Ax := Ax) S).okAt hy) (c y hy)) (k fun y hy => s_orR Ea.cc ((iI (Ax := Ax) R).okAt hy) ((iI (Ax := Ax) S).okAt hy) (c y hy))
  exact s_impT Ea.cc l (s_iff2 Ea.cc (k20_43 R S)) -- ∗21·43
theorem p33_46 (sb : HSymm G Ax b) (sS : ∀ x, G x = some a → HSubs G Ax b (isThe b (S.cnv.yat x))) :
    Pr G Ax (allN (A1 a) (∊(cupX (iD (Ax := Ax) R).ty (iD (Ax := Ax) S).ty) ⊃ᶠ ddF R.cnv S.cnv) ⊃ᶠ R ≐ S) := by
  have k : ∀ {T : Rl G a b}, (∀ x, G x = some a → Pr G Ax (DoD (mD (Ax := Ax)) T (inAt a x) ⊃ᶠ rat x ∊(cupX (iD (Ax := Ax) R).ty (iD (Ax := Ax) S).ty))) → [RdC Ax T] → ∀ y x, G y = some b → G x = some a → Pr G Ax (rat2 y x ∊T.cnv ⊃ᶠ rat x ∊(cupX (iD (Ax := Ax) R).ty (iD (Ax := Ax) S).ty)) := fun {T} z _ y x hy hx => by
    have i := at_two (Ax := Ax) (a := b) (b := a) (u := ∊T.cnv ≡ᶠ T.cv) Ea.cc P0.pa.2.1 P0.pa.1 (f31_11 (Ax := Ax) T).1 hy hx
    have i : Pr G Ax (rat2 y x ∊T.cnv ≡ᶠ rat2 y x (exch ∊T)) := .mp (f31_11 (Ax := Ax) T).2 i -- ∗31·11
    rw [show rat2 y x (exch ∊T) = rat2 x y ∊T from (open_exch x y _).symm] at i
    exact s_impT Ea.cc (s_iff1 Ea.cc i) (s_impT Ea.cc (s_fst Ea.cc (p33_14 (Ax := Ax) T hx hy)) (z x hx)) -- ∗33·14
  have c : ∀ x (hx : G x = some a), Pr G Ax (rat x ∊(cupX (iD (Ax := Ax) R).ty (iD (Ax := Ax) S).ty) ≡ᶠ DoD (mD (Ax := Ax)) R (inAt a x) ⋎ DoD (mD (Ax := Ax)) S (inAt a x)) := fun x hx => (iD (Ax := Ax) R).cup_at (iD S) hx
  have l := l452 (Ax := Ax) (P0 := P1) R.cnv S.cnv Ea.cc sb sS (tyM (cupX (iD (Ax := Ax) R).ty (iD (Ax := Ax) S).ty)) (k fun x hx => s_orL Ea.cc ((iD (Ax := Ax) R).okAt hx) ((iD (Ax := Ax) S).okAt hx) (c x hx)) (k fun x hx => s_orR Ea.cc ((iD (Ax := Ax) R).okAt hx) ((iD (Ax := Ax) S).okAt hx) (c x hx))
  have m : Pr G Ax (allN (A2 b a) (∊R.cnv ≡ᶠ ∊S.cnv) ⊃ᶠ allN (A2 b a) (R.cv ≡ᶠ S.cv)) := lnI (fc (f31_11 R) (fc (f31_11 S) f0)) (tyI (tyM _) (tyM _)) (tyI R.cnv.ty S.cnv.ty) (by tauto5)
  exact s_impT Ea.cc (s_impT Ea.cc l m) (s_iff2 Ea.cc ((wL (Ax := Ax)).iff R S)) -- ∗11·2 . ∗21·43
end
end Ref2

/-! ### ∗33·47 ·48 -/
section Cls
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] [Ea : Cal G Ax (A1 a)] [Ex : Cal G Ax (Xs a b)] (P Q : Rl G a b)
/-- R⃗‘y = S⃗‘y as a function of y. -/
def refEqF (P Q : Rl G a b) : RF := IotaEq id (A1 a) (refV2 P) (refV2 Q)
omit P0 Px Ea Ex in
omit Pa in
theorem apply_IotaEq (s' : Action) (v w : RF) : rapply s' (IotaEq id (A1 a) v w) = IotaEq id (A1 a) (rapply (under s') v) (rapply (under s') w) := by
  show RF.ex _ (.conj (rapply (under s') (IsVS id (A1 a) v)) (.ex _ (.conj (rapply (under (under s')) (lift1 (IsVS id (A1 a) w))) (rapply (under (under s')) (EqS id (A1 a) (lN (A1 a) (cv (A1 a))) (cv (A1 a))))))) = _
  rw [apply_IsVS, lift1_under, apply_IsVS, apply_EqS (law_id _), apply_lN, under_cv', under_cv']; rfl
omit P0 Px Ea Ex in
theorem open_refEqF (y : Nat) : rat y (refEqF P Q) = RefEq P Q y := by
  show rapply _ (IotaEq _ _ _ _) = _
  rw [apply_IotaEq]
  show IotaEq _ _ (atx y (refV2 P)) (atx y (refV2 Q)) = _
  rw [open_refV2, open_refV2]; rfl
omit P0 Ea Ex in
theorem ty_refEqF : TY G (rpush b rnil) (refEqF P Q) := by
  have pc := cl_pred Pa.pa
  have t : ∀ {B : RCtx} {v : RF}, TY G (rpush (cl (A1 a)) B) v → TY G (rpush (cl (A1 a)) B) (IsVS id (A1 a) v) := fun {B v} hv => by
    have t := q_isV (G := G) (law_id (A1 a)) (cv_typed (A1 a) B)
    exact ⟨pc, ⟨q_lift hv _, t⟩, t, q_lift hv _⟩
  exact ⟨pc, t (ty_refV2 P), pc, q_lift (t (ty_refV2 Q)) _, q_EqS (law_id _) Pa.pa (q_lN (cv_typed (A1 a) _) _) (cv_typed (A1 a) _)⟩
variable [d1 : RdC Ax (sect P)] [d2 : RdC Ax (sect Q)] [s1 : Sec1 Ax P] [s2 : Sec1 Ax Q]
/-- **∗30·41** for the relations R⃗ and S⃗, whose values are classes: (y) . R⃗‘y = S⃗‘y .⊃. R⃗ = S⃗. -/
theorem l3041 : Pr G Ax (.all b (refEqF P Q) ⊃ᶠ eqRef (sect P) (sect Q)) := by
  have rich := Ea.rich; have cc := Ea.cc
  have pb : Predicative b := P0.pa.2.1; have pc := cl_pred Pa.pa
  have L := Lso (G := G) (Ax := Ax) (a := a) (b := b)
  have m1 := ty_memVV (as := A1 a) (b := b) (sect P).ty; have m2 := ty_memVV (as := A1 a) (b := b) (sect Q).ty
  have t1 := ty_So P; have t2 := ty_So Q; have tF := ty_refEqF P Q
  have f1 := f21_3 (Ax := Ax) (sect P).ty (RdC.red (Ax := Ax)); have f2 := f21_3 (Ax := Ax) (sect Q).ty (RdC.red (Ax := Ax))
  have k1 := eqS_co L (sect P).ty (sect Q).ty (RdC.red (Ax := Ax))
  have k2 : Pr G Ax (allN (Xs a b) (memVV (A1 a) b (sect P).f ≡ᶠ memVV (A1 a) b (sect Q).f) ⊃ᶠ allN (Xs a b) (So a (sect P).f ≡ᶠ So a (sect Q).f)) := lnI (fc f1 (fc f2 f0)) (tyI m1 m2) (tyI t1 t2) (by tauto5)
  have k3 : Pr G Ax (.all b (refEqF P Q) ⊃ᶠ allN (Xs a b) (memVV (A1 a) b (sect P).f ≡ᶠ memVV (A1 a) b (sect Q).f)) := by
    refine genC2 rich pc pb (u := memVV (A1 a) b (sect P).f ≡ᶠ memVV (A1 a) b (sect Q).f) (tyI (as := Xs a b) m1 m2) ⟨pb, tF⟩ fun g y hg hy => ?_
    show Pr G Ax (_ ⊃ᶠ (rat2 g y (memVV (A1 a) b (sect P).f) ≡ᶠ rat2 g y (memVV (A1 a) b (sect Q).f)))
    rw [open_memVV (sect P).ty, open_memVV (sect Q).ty]
    haveI : RdC Ax (Kls.var (A1 a) g hg) := rdVar (Ax := Ax) Pa Ea hg
    have i := QTrace.inst (Ax := Ax) hy tF pb
    have i : Pr G Ax (.all b (refEqF P Q) ⊃ᶠ rat y (refEqF P Q)) := i
    rw [open_refEqF] at i
    have j1 := q132 (Ax := Ax) P (Kls.var (A1 a) g hg) hy; have j2 := q132 (Ax := Ax) Q (Kls.var (A1 a) g hg) hy -- ∗32·132
    have j3 := putS_two (Lid Ax) (ty_refV P hy) (ty_refV Q hy) (P.sec y hy).ty (Q.sec y hy).ty (s1.at_ y hy).red (s2.at_ y hy).red (q13_all P hy) (q13_all Q hy)
    have j4 := eqS_co (Lid Ax) (P.sec y hy).ty (Q.sec y hy).ty (s1.at_ y hy).red
    have j5 := eqS_2 (Lid Ax) (P.sec y hy).ty (Q.sec y hy).ty (Kls.var (A1 a) g hg).ty (rdVar (Ax := Ax) Pa Ea hg).red
    have j1' : Pr G Ax (isRef P (Kls.var (A1 a) g hg) y ≡ᶠ EqS id (A1 a) (Kls.var (A1 a) g hg).f (P.sec y hy).f) := iff_syll cc (by_and1 cc j1) (by_and2 cc j1)
    have j2' : Pr G Ax (isRef Q (Kls.var (A1 a) g hg) y ≡ᶠ EqS id (A1 a) (Kls.var (A1 a) g hg).f (Q.sec y hy).f) := iff_syll cc (by_and1 cc j2) (by_and2 cc j2)
    show Pr G Ax (_ ⊃ᶠ (isRef P (Kls.var (A1 a) g hg) y ≡ᶠ isRef Q (Kls.var (A1 a) g hg) y))
    have j3 : Pr G Ax (RefEq P Q y ≡ᶠ EqS id (A1 a) (P.sec y hy).f (Q.sec y hy).f) := j3
    exact lin1 cc i fun _ => lin1 cc j1' fun _ => lin1 cc j2' fun _ => lin1 cc j3 fun _ => lin1 cc j4 fun _ => lin1 cc j5 fun _ => lin0 (by sig) (by prop)
  exact s_impT cc (s_impT cc k3 k2) (s_iff2 cc k1) -- ∗21·43
/-- The proof of ∗33·47, p. 268, line by line, for R⃗ and R⃖: U is ᗡ‘R ∪ ᗡ‘S or D‘R ∪ D‘S. -/
theorem l47 {U : RF} (hU : TY G (rpush b rnil) U) (h : ∀ y, G y = some b → Pr G Ax (∼ᶠ(rat y U) ⊃ᶠ ∼ᶠ(.ex a (inRef P y)) ⋏ ∼ᶠ(.ex a (inRef Q y)))) :
    Pr G Ax (allN (A1 b) (U ⊃ᶠ refEqF P Q) ⊃ᶠ eqRef (sect P) (sect Q)) := by
  have cc := Ea.cc; have pb : Predicative b := P0.pa.2.1; have tF := ty_refEqF P Q
  refine s_impT cc (genC Ea.rich pb (u := refEqF P Q) ⟨pb, hU, tF⟩ tF fun y hy => ?_) (l3041 P Q) -- ∗30·41
  have i := QTrace.inst (Ax := Ax) hy (u := U ⊃ᶠ refEqF P Q) ⟨hU, tF⟩ pb
  have i : Pr G Ax (allN (A1 b) (U ⊃ᶠ refEqF P Q) ⊃ᶠ (rat y U ⊃ᶠ rat y (refEqF P Q))) := i
  rw [open_refEqF] at i ⊢
  have I := rIs (Ax := Ax) P hy; have J := rIs (Ax := Ax) Q hy
  have t1 := I.tyx; have t2 := J.tyx; have t3 := tyM (𝚲 : Kls G (A1 a))
  have l1 := h y hy
  have n1 := I.nul; have n2 := J.nul -- (1); uncited: ∗24·51
  have e1 := I.eqK 𝚲; have e2 := J.eqK 𝚲; have e3 := I.eq43 J
  have m : Pr G Ax (allN (A1 a) (xIn a (refV P y) ≡ᶠ ∊(𝚲 : Kls G (A1 a))) ⋏ allN (A1 a) (xIn a (refV Q y) ≡ᶠ ∊(𝚲 : Kls G (A1 a))) ⊃ᶠ allN (A1 a) (xIn a (refV P y) ≡ᶠ xIn a (refV Q y))) := -- ∗13·172
    lines_two Ea.rich cc Pa.pa f0 (tyI t1 t3) (tyI t2 t3) (tyI t1 t2) (by tauto5)
  have e3 : Pr G Ax (RefEq P Q y ≡ᶠ _) := e3
  have l2 : Pr G Ax (∼ᶠ(rat y U) ⊃ᶠ RefEq P Q y) := by
    have n1 : Pr G Ax (∼ᶠ(.ex a (inRef P y)) ≡ᶠ _) := n1; have n2 : Pr G Ax (∼ᶠ(.ex a (inRef Q y)) ≡ᶠ _) := n2
    have a1 := iff_syll cc n1 e1; have a2 := iff_syll cc n2 e2
    exact lin1 cc l1 fun _ => lin1 cc a1 fun _ => lin1 cc a2 fun _ => lin1 cc m fun _ => lin1 cc e3 fun _ => lin0 (by sig) (by prop)
  exact lin1 cc i fun _ => lin1 cc l2 fun _ => lin0 (by sig) (by prop) -- ∗4·83
end Cls
section Cls2
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Px : PrA (Xs a b)] [Pz : PrA (Xs b a)] [E0 : Cal G Ax (A2 a b)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [Ex : Cal G Ax (Xs a b)] [Ez : Cal G Ax (Xs b a)]
  [K1 : Arr11 G Ax a b] [K2 : Arr11 G Ax b a] [C : Conv11 G Ax a b] (R S : Rl G a b) [r : RdC Ax R] [s : RdC Ax S]
omit Pz Ez K2 C in
theorem p33_47 [PrA (Zs b a b)] [Cal G Ax (Zs b a b)] [D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))] :
    Pr G Ax (allN (A1 b) (∊(cupX (iI (Ax := Ax) R).ty (iI (Ax := Ax) S).ty) ⊃ᶠ refEqF R.hat S.hat) ⊃ᶠ R ≐ S) := by
  have g : ∀ {T : Rl G a b} [RdC Ax T] {y : Nat} (hy : G y = some b), Pr G Ax (DoD (mI (Ax := Ax)) T (inAt b y) ≡ᶠ .ex a (inRef T.hat y)) := fun {T} _ {y} hy => by
    have te : TY G (pushN (A1 b) rnil) (exR T.hat) := ty_exR T.hat
    have k := by_iff Eb.cc (p33_41 T) ((iI (Ax := Ax) T).eq33 te) -- ∗33·41
    have z := QTrace.inst (Ax := Ax) hy (u := xIn b (uI Ax T) ≡ᶠ exR T.hat) (tyI (as := A1 b) (iI (Ax := Ax) T).tyx te) Pb.pa.1
    have z : Pr G Ax (rat y (xIn b (uI Ax T)) ≡ᶠ rat y (exR T.hat)) := .mp k z
    rwa [open_xIn (iI (Ax := Ax) T).ty, open_exR T.hat hy] at z
  refine s_impT Ea.cc (l47 R.hat S.hat (tyM (cupX (iI (Ax := Ax) R).ty (iI (Ax := Ax) S).ty)) fun y hy => ?_) (s_iff1 Ea.cc (p32_14 R S)) -- ∗32·14
  have c := (iI (Ax := Ax) R).cup_at (iI S) hy
  exact lin1 Ea.cc (g (T := R) hy) fun _ => lin1 Ea.cc (g (T := S) hy) fun _ => lin1 Ea.cc (p := rat y ∊(cupX (iI (Ax := Ax) R).ty (iI (Ax := Ax) S).ty) ≡ᶠ DoD (mI (Ax := Ax)) R (inAt b y) ⋎ DoD (mI (Ax := Ax)) S (inAt b y)) c fun _ => lin0 (by sig) (by prop)
omit Px Ex K1 in
theorem p33_48 [PrA (Zs a a b)] [Cal G Ax (Zs a a b)] [D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] :
    Pr G Ax (allN (A1 a) (∊(cupX (iD (Ax := Ax) R).ty (iD (Ax := Ax) S).ty) ⊃ᶠ refEqF R.cnv S.cnv) ⊃ᶠ R ≐ S) := by
  have g : ∀ {T : Rl G a b} [RdC Ax T] {x : Nat} (hx : G x = some a), Pr G Ax (DoD (mD (Ax := Ax)) T (inAt a x) ≡ᶠ .ex b (inRef T.cnv x)) := fun {T} _ {x} hx => by
    have te : TY G (pushN (A1 a) rnil) (exR T.cnv) := ty_exR T.cnv
    have k := by_iff Ea.cc (p33_4 T) ((iD (Ax := Ax) T).eq33 te) -- ∗33·4
    have z := QTrace.inst (Ax := Ax) hx (u := xIn a (uD Ax T) ≡ᶠ exR T.cnv) (tyI (as := A1 a) (iD (Ax := Ax) T).tyx te) Pa.pa.1
    have z : Pr G Ax (rat x (xIn a (uD Ax T)) ≡ᶠ rat x (exR T.cnv)) := .mp k z
    rwa [open_xIn (iD (Ax := Ax) T).ty, open_exR T.cnv hx] at z
  refine s_impT Ea.cc (l47 R.cnv S.cnv (tyM (cupX (iD (Ax := Ax) R).ty (iD (Ax := Ax) S).ty)) fun x hx => ?_) (s_iff1 Ea.cc (p32_15 R S)) -- ∗32·15
  have c := (iD (Ax := Ax) R).cup_at (iD S) hx
  exact lin1 Ea.cc (g (T := R) hx) fun _ => lin1 Ea.cc (g (T := S) hx) fun _ => lin1 Ea.cc (p := rat x ∊(cupX (iD (Ax := Ax) R).ty (iD (Ax := Ax) S).ty) ≡ᶠ DoD (mD (Ax := Ax)) R (inAt a x) ⋎ DoD (mD (Ax := Ax)) S (inAt a x)) c fun _ => lin0 (by sig) (by prop)
end Cls2

/-! ### F, and ∗33·5 ·51 -/
section Eff
variable [P0 : PrA (A2 a a)] [Pa : PrA (A1 a)] [Pf : PrA (A2 a (cl (A2 a a)))] [E0 : Cal G Ax (A2 a a)] [Ea : Cal G Ax (A1 a)] [Ef : Cal G Ax (A2 a (cl (A2 a a)))]
/-- "(∃y) : xRy .∨. yRx" as a function of x, R being the next variable. -/
def fldR (G : RCtx) (Ax : RF → Prop) (a : RTy) [PrA (A2 a a)] [Cal G Ax (A2 a a)] : RF := .ex a (mC (G := G) (Ax := Ax) (a := a)).p
omit Pa Pf Ea Ef in
theorem ty_fldR : TY G (rpush a (rpush (cl (A2 a a)) rnil)) (fldR G Ax a) := ⟨P0.pa.1, (mC (Ax := Ax)).ty⟩
/-- **∗33·04**: F = x̂R̂{(∃y) : xRy .∨. yRx}. -/
def EF (G : RCtx) (Ax : RF → Prop) (a : RTy) [PrA (A2 a a)] [Cal G Ax (A2 a a)] : Rl G a (cl (A2 a a)) := ⟨exch (fldR G Ax a), q_swap (ty_fldR (Ax := Ax))⟩
/-- xFR, by ∗21·08·081. -/
def xF (Ax : RF → Prop) [PrA (A2 a a)] [Cal G Ax (A2 a a)] (x : Nat) (R : Rl G a a) : RF := MemR a (A2 a a) (EF G Ax a).f x R.f
omit Pa Pf Ea Ef in
theorem open_EF (x : Nat) : atx x (EF G Ax a).f = rat x (fldR G Ax a) := exch_at (a := a) _ x
omit Pa Pf Ea Ef in
theorem open_fldR {h : Nat} (hh : G h = some (cl (A2 a a))) (x : Nat) : rat h (rat x (fldR G Ax a)) = rat x ((mC (Ax := Ax)).K (Kls.var (A2 a a) h hh)).f := by
  have e : rapply (under (openA (free h))) (fldR G Ax a) = ((mC (Ax := Ax)).K (Kls.var (A2 a a) h hh)).f := congrArg (RF.ex a) ((mC (Ax := Ax)).op hh)
  rw [← e]; exact open_swap h x _
/-- ∗12·11 at the definition of F. -/
class DF11 (G : RCtx) (Ax : RF → Prop) (a : RTy) [PrA (A2 a a)] [Cal G Ax (A2 a a)] : Prop where
  red : RedAt G Ax (A2 a (cl (A2 a a))) (EF G Ax a).f
variable [w : DF11 G Ax a] [C : Conv11 G Ax a a] (R : Rl G a a) [r : RdC Ax R]
omit C in
/-- **∗33·103**: xFR .≡: (∃y) : xRy .∨. yRx. PM print neither proof nor reference; ∗21·3 with (∗33·04), as at ∗33·1, and ∗12·11 for the scope of R, are our reconstruction. -/
theorem p33_103 {x : Nat} (hx : G x = some a) : Pr G Ax (xF Ax x R ≡ᶠ .ex a (R.xat x ⋎ R.yat x)) := by
  have pa := P0.pa.1
  have k1 := g21_3r (Ax := Ax) (EF G Ax a).ty w.red R.ty hx
  rw [open_EF] at k1
  have t := ty_fldR (G := G) (Ax := Ax) (a := a)
  have t1 : TY G (rpush (cl (A2 a a)) rnil) (rat x (fldR G Ax a)) := by
    have k := qtyped_apply (s := openA (free x)) (D := rpush (cl (A2 a a)) rnil) ⟨fun _ _ e => .var e, fun i c e => by match i, e with | 0, e => cases e; exact .var hx | _+1, e => exact .idx e⟩ t
    exact k
  have tK := ((mC (Ax := Ax)).K R).ty
  have e : rat x ((mC (Ax := Ax)).K R).f = .ex a (R.xat x ⋎ R.yat x) := by
    show RF.ex a (RF.disj (atx x ∊R) (atx x (exch ∊R))) = _
    rw [show atx x (exch ∊R) = R.yat x from exch_at (a := a) ∊R x]; rfl
  rw [← e]
  refine iff_syll Ea.cc k1 (scopeS (lawful_id G Ax P0.pa) R.ty r.red t1 (qrat_ok hx tK) fun h hh => ?_)
  haveI := rdVar (Ax := Ax) P0 E0 hh
  rw [open_fldR hh x]
  have j1 : Pr G Ax (Coex (A2 a a) (lett (A2 a a) h) R.f ≡ᶠ Kls.var (A2 a a) h hh ≐ R) := k20_15 (Kls.var (A2 a a) h hh) R
  have j2 := K_ext (Ax := Ax) (mC (Ax := Ax)) (Kls.var (A2 a a) h hh) R
  have tv := ((mC (Ax := Ax)).K (Kls.var (A2 a a) h hh)).ty
  have j3 := QTrace.inst (Ax := Ax) hx (u := ((mC (Ax := Ax)).K (Kls.var (A2 a a) h hh)).f ≡ᶠ ((mC (Ax := Ax)).K R).f) (tyI (as := A1 a) tv tK) pa
  exact s_impT Ea.cc (s_iff1 Ea.cc j1) (s_impT Ea.cc j2 j3)
variable [Py : PrA (Zs a a a)] [Ey : Cal G Ax (Zs a a a)] [w3 : D11 (mC (G := G) (Ax := Ax) (a := a))] [k3 : D1 (mC (G := G) (Ax := Ax) (a := a))]
omit C in
/-- **∗33·51** [∗33·132·103]: x ∈ C‘R .≡. xFR. -/
theorem p33_51 {x : Nat} (hx : G x = some a) : Pr G Ax (DoD (mC (Ax := Ax)) R (inAt a x) ≡ᶠ xF Ax x R) := iff_syll Ea.cc (p33_132 R hx) (iff_comm' Ea.cc (p33_103 R hx))
/-- F⃗ = α̂R̂{α = x̂(xFR)}: ∗32·01 at F. -/
def FV (G : RCtx) (Ax : RF → Prop) (a : RTy) [PrA (A2 a a)] [Pa : PrA (A1 a)] [PrA (A2 a (cl (A2 a a)))] [Cal G Ax (A2 a a)] : Rl G (cl (A1 a)) (cl (A2 a a)) :=
  ⟨ClS id (A1 a) (memRV a (A2 a a) (EF G Ax a).f) (identT (cl (A1 a)) (bound 2) (bound 0)), q_ClS (law_id _) Pa.pa (cs := A1 a) (B := rpush (cl (A2 a a)) (rpush (cl (A1 a)) rnil)) (ty_memRV (EF G Ax a).ty) (q_ident (cl_pred Pa.pa) (.idx rfl) (.idx rfl))⟩
omit k3 in
omit C in
/-- **∗33·5**: C = F⃗. PM's line (1), αF⃗R .≡. αCR, is proved here of the functions by which ∗33·03 and ∗32·01 define C and F⃗; ∗21·3 (∗32·1, ∗33·102) then goes with ∗21·43. -/
theorem p33_5 : Pr G Ax (EqS (Sd a a a) (Zs a a a) (DOM (mC (G := G) (Ax := Ax) (a := a))).f (FV G Ax a).f) := by
  have pc := cl_pred Pa.pa; have pd := cl_pred P0.pa
  have tC := (DOM (mC (G := G) (Ax := Ax) (a := a))).ty; have tF := (FV G Ax a).ty
  have L : Lawful G Ax (Sd a a a) (Zs a a a) := cong_S2 (Lid Ax)
  refine iff_mp' Ea.cc (.mp ?_ (cong_S2' (Lid Ax) tC tF)) (eqS_co L tC tF w3.red) -- ∗21·43
  refine gen0 Ea.rich pc (u := .all (cl (A2 a a)) ((DOM (mC (G := G) (Ax := Ax) (a := a))).f ≡ᶠ (FV G Ax a).f)) fun g hg => gen0 Ea.rich pd (u := rapply (under (openA (free g))) ((DOM (mC (G := G) (Ax := Ax) (a := a))).f ≡ᶠ (FV G Ax a).f)) fun h hh => ?_
  haveI := rdVar (Ax := Ax) P0 E0 hh
  let H : Rl G a a := Kls.var (A2 a a) h hh
  let i : RF := identT (cl (A1 a)) (free g) (bound 0)
  let m : RF := rapply (under (openA (free h))) (memRV a (A2 a a) (EF G Ax a).f)
  have e1 : rat h (rapply (under (openA (free g))) (DOM (mC (G := G) (Ax := Ax) (a := a))).f) = ClS id (A1 a) ((mC (Ax := Ax)).K H).f i := by
    show rat h (rapply (under (openA (free g))) (domF a a _)) = _
    rw [open_domF, open_domF2 (mC (Ax := Ax)) hh]
  have e0 : rapply (under (under (openA (free g)))) (memRV a (A2 a a) (EF G Ax a).f) = memRV a (A2 a a) (EF G Ax a).f :=
    q_fix (B := rpush a (rpush (cl (A2 a a)) rnil)) (fun _ => rfl) (fun j c e => by match j, e with | 0, _ => rfl | 1, _ => rfl | _+2, e => cases e) (ty_memRV (EF G Ax a).ty)
  have e2 : rat h (rapply (under (openA (free g))) (FV G Ax a).f) = ClS id (A1 a) m i := by
    show rapply _ (rapply _ (ClS _ _ _ _)) = _
    rw [apply_ClS (law_id _), apply_ClS (law_id _), show rapply (undN (lenA (A1 a)) (under (openA (free g)))) (memRV a (A2 a a) (EF G Ax a).f) = _ from e0, r_ident, r_ident]; rfl
  show Pr G Ax (rat h (rapply (under (openA (free g))) (DOM (mC (G := G) (Ax := Ax) (a := a))).f) ≡ᶠ rat h (rapply (under (openA (free g))) (FV G Ax a).f))
  rw [e1, e2]
  have ti : TY G (rpush (cl (A1 a)) rnil) i := q_ident pc (.var hg) (.idx rfl)
  have tm : TY G (rpush a rnil) m := qtyped_apply (s := under (openA (free h))) ⟨fun _ _ e => .var e, fun j c e => by match j, e with | 0, e => exact .idx e | 1, e => cases e; exact .var hh | _+2, e => cases e⟩ (ty_memRV (B := rnil) (EF G Ax a).ty)
  have tK := ((mC (Ax := Ax)).K H).ty
  have k : Pr G Ax (allN (A1 a) (((mC (Ax := Ax)).K H).f ≡ᶠ m)) := gen0 Ea.rich P0.pa.1 (u := ((mC (Ax := Ax)).K H).f ≡ᶠ m) fun x hx => by -- ∗33·103
    have e : rat x ((mC (Ax := Ax)).K H).f = .ex a (H.xat x ⋎ H.yat x) := by
      show RF.ex a (RF.disj (atx x ∊H) (atx x (exch ∊H))) = _
      rw [show atx x (exch ∊H) = H.yat x from exch_at (a := a) ∊H x]; rfl
    show Pr G Ax (rat x ((mC (Ax := Ax)).K H).f ≡ᶠ rat x m)
    rw [e, show rat x m = xF Ax x H from open_memRV (EF G Ax a).ty x h]
    exact iff_comm' Ea.cc (p33_103 H hx)
  exact .mp k (extS (Lid Ax) tK tm ti)
end Eff

/-! ### D⃖‘α, and ∗33·6 ·61 ·62 -/
section Rel
/-- The relations R with αDR: D⃖‘α and the rest are classes of relations. -/
abbrev Cs (c d : RTy) : Args := A1 (cl (A2 c d))
variable [P0 : PrA (A2 a b)] [Pc : PrA (A2 c d)] [Pa : PrA (A1 a)] (W : Mk G Ax a b c d)
/-- "αDR" as a function of R, α being given by ψ. -/
def aDR (ψ : RF) : RF := MemK2 id (A1 a) (A2 c d) (DOM W).f ψ (cv (A2 c d))
theorem ty_aDR {B : RCtx} {ψ : RF} (h : TY G (pushN (A1 a) (rpush (cl (A2 c d)) B)) ψ) : TY G (rpush (cl (A2 c d)) B) (aDR W ψ) :=
  q_ClS (law_S2 (law_id _) Pa.pa Pc.pa) (pa2 (cl_pred Pa.pa) (cl_pred Pc.pa)) (q_more2 (DOM W).ty _)
    (q_ClS (law_id _) Pa.pa (q_lN h _) (q_Cl0 Pc.pa (q_lN (q_lN (cv_typed _ _) _) _) ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩))
theorem under_aDR (s : Action) (n : ∀ z, s.name z = free z) (ψ : RF) : rapply (under s) (aDR W ψ) = aDR W (rapply (under (under s)) ψ) := by
  show rapply _ (ClS _ _ _ _) = _
  rw [apply_ClS (law_S2 (law_id _) Pa.pa Pc.pa), lN_fix (DOM W).ty _ (fun z => congrArg liftT (n z)), apply_ClS (law_id _), apply_lN, apply_Cl0, apply_lN, apply_lN, under_cv']
  rfl
theorem open_aDR (h : Nat) (ψ : RF) : rat h (aDR W ψ) = MemK2 id (A1 a) (A2 c d) (DOM W).f (rapply (under (openA (free h))) ψ) (lett (A2 c d) h) := by
  show rapply _ (ClS _ _ _ _) = _
  rw [apply_ClS (law_S2 (law_id _) Pa.pa Pc.pa), lN_fix (DOM W).ty _ (fun _ => rfl), apply_ClS (law_id _), apply_lN, apply_Cl0, apply_lN, apply_lN, open_cv]
  rfl
/-- R̂(αDR). -/
def Mk.J (α : Kls G (A1 a)) : Kls G (Cs c d) := ⟨aDR W α.f, ty_aDR W (q_more α.ty _)⟩
theorem open_J (α : Kls G (A1 a)) {h : Nat} (hh : G h = some (cl (A2 c d))) : rat h (W.J α).f = isD W α (Kls.var (A2 c d) h hh) := by
  show rat h (aDR W α.f) = _
  rw [open_aDR, show rapply (under (openA (free h))) α.f = α.f from lN_fix (as := A1 a) α.ty (openA (free h)) (fun _ => rfl)]; rfl
/-- **D⃖** = λ̂α̂{λ = R̂(αDR)}: ∗32·02 at D. -/
def relF : RF := ClS (Sr (A2 c d)) (Cs c d) (aDR W (lift1 (cv (A1 a)))) (identT (cl (Cs c d)) (bound 2) (bound 0))
variable [Pn : PrA (Cs c d)] [Pl : PrA (A2 (cl (Cs c d)) (cl (A1 a)))]
omit Pl in
theorem ty_relF : TY G (pushN (A2 (cl (Cs c d)) (cl (A1 a))) rnil) (relF W) :=
  q_ClS law_Sr1 Pn.pa (cs := Cs c d) (B := rpush (cl (A1 a)) (rpush (cl (Cs c d)) rnil)) (ty_aDR W (q_lift (cv_typed (A1 a) _) _)) (q_ident (cl_pred Pn.pa) (.idx rfl) (.idx rfl))
omit Pn Pl in
theorem open_relF (g : Nat) : rapply (under (openA (free g))) (relF W) = ClS (Sr (A2 c d)) (Cs c d) (aDR W (lift1 (cv (A1 a)))) (identT (cl (Cs c d)) (free g) (bound 0)) := by
  show rapply _ (ClS _ _ _ _) = _
  rw [apply_ClS law_Sr1]
  show ClS _ _ (rapply (under (under (openA (free g)))) (aDR W _)) _ = _
  rw [under_aDR W _ (fun _ => rfl), lift1_under, show rapply (under (under (openA (free g)))) (cv (A1 a)) = cv (A1 a) from under_cv' (A1 a) _, r_ident]; rfl
omit Pn Pl in
theorem open_relF2 (g : Nat) {h : Nat} (hh : G h = some (cl (A1 a))) : rat h (ClS (Sr (A2 c d)) (Cs c d) (aDR W (lift1 (cv (A1 a)))) (identT (cl (Cs c d)) (free g) (bound 0))) = ClS (Sr (A2 c d)) (Cs c d) (W.J (Kls.var (A1 a) h hh)).f (identT (cl (Cs c d)) (free g) (bound 0)) := by
  show rapply _ (ClS _ _ _ _) = _
  rw [apply_ClS law_Sr1]
  show ClS _ _ (rapply (under (openA (free h))) (aDR W _)) _ = _
  have e : lift1 (lett (A1 a) h) = lett (A1 a) h := q_fix (B := rpush a rnil) (fun _ => rfl) (fun j c e => by cases j with | zero => rfl | succ _ => cases e) (q_lett hh)
  rw [under_aDR W _ (fun _ => rfl), lift1_under, show rapply (under (openA (free h))) (cv (A1 a)) = lett (A1 a) h from open_cv (A1 a) h, e, r_ident]; rfl
/-- "λD⃖α", λ the loose variable. -/
def lamV (α : Kls G (A1 a)) : RF := MemK2 (Sr (A2 c d)) (Cs c d) (A1 a) (relF W) (cv (Cs c d)) (lN (A1 a) α.f)
theorem ty_lamV (α : Kls G (A1 a)) : TY G (rpush (cl (Cs c d)) rnil) (lamV W α) :=
  q_ClS (law_S2 law_Sr1 Pn.pa Pa.pa) Pl.pa (q_more2 (ty_relF W) _)
    (q_ClS law_Sr1 Pn.pa (q_lN (cv_typed _ _) _) (q_Cl0 Pa.pa (q_lN (q_lN (q_lN α.ty _) _) _) ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩))
omit Pl in
theorem open_lamV (α : Kls G (A1 a)) (g : Nat) : rat g (lamV W α) = MemK2 (Sr (A2 c d)) (Cs c d) (A1 a) (relF W) (lett (Cs c d) g) α.f := by
  show rapply _ (ClS _ _ _ _) = _
  rw [apply_ClS (law_S2 law_Sr1 Pn.pa Pa.pa), lN_fix (ty_relF W) _ (fun _ => rfl), apply_ClS law_Sr1, apply_lN, open_cv, apply_Cl0, apply_lN, apply_lN, open_lN]
  rfl
/-- [D⃖‘α] . R ∈ D⃖‘α. -/
def inL (R : Rl G c d) (α : Kls G (A1 a)) : RF := IotaS (Sr (A2 c d)) (Cs c d) (lamV W α) (Cl0 (A2 c d) (lN (A2 c d) R.f) (.atom (app (bound 1) (bound 0))))
/-- ∗12·11 where ∗32·02 puts a function at D, and ∗12·1 at αDR as a function of R. -/
class DL11 (W : Mk G Ax a b c d) : Prop where
  red : RedAt G Ax (A2 (cl (Cs c d)) (cl (A1 a))) (relF W)
  sec : ∀ (α : Kls G (A1 a)) [RdC Ax α], RedAt G Ax (Cs c d) (W.J α).f
variable [Pb : PrA (A1 b)] [Py : PrA (Zs a c d)] [Ea : Cal G Ax (A1 a)] [Ec : Cal G Ax (A2 c d)] [Ey : Cal G Ax (Zs a c d)] [En : Cal G Ax (Cs c d)] [El : Cal G Ax (A2 (cl (Cs c d)) (cl (A1 a)))]
  [w : D11 W] [k : D1 W] [w' : DL11 W] (α : Kls G (A1 a)) [rα : RdC Ax α] (R : Rl G c d) [r : RdC Ax R]
abbrev Lr (G : RCtx) (Ax : RF → Prop) (c d : RTy) [PrA (A2 c d)] [Ec : Cal G Ax (A2 c d)] : Lawful G Ax (Sr (A2 c d)) (Cs c d) := cong_Sr1 Ec.rich Ec.cc
omit Pn Pl En El k w' in
/-- α ≡ β :⊃: αDR .≡_R. βDR. -/
theorem J_ext (β : Kls G (A1 a)) [rβ : RdC Ax β] : Pr G Ax (Coex (A1 a) β.f α.f ⊃ᶠ allN (Cs c d) ((W.J β).f ≡ᶠ (W.J α).f)) := by
  have t1 := (W.J β).ty; have t2 := (W.J α).ty
  refine genC Ec.rich (cl_pred Pc.pa) (q_CoS (B := rnil) (law_id (A1 a)) Pa.pa β.ty α.ty) (u := (W.J β).f ≡ᶠ (W.J α).f) ⟨⟨t1, t2⟩, t2, t1⟩ fun h hh => ?_
  show Pr G Ax (_ ⊃ᶠ (rat h (W.J β).f ≡ᶠ rat h (W.J α).f))
  rw [open_J W β hh, open_J W α hh]
  haveI := rdVar (Ax := Ax) Pc Ec hh
  let H : Rl G c d := Kls.var (A2 c d) h hh
  have j1 : Pr G Ax (isD W β H ≡ᶠ EqS id (A1 a) β.f (W.K H).f) := d1 W β H
  have j2 : Pr G Ax (isD W α H ≡ᶠ EqS id (A1 a) α.f (W.K H).f) := d1 W α H
  have j3 : Pr G Ax (Coex (A1 a) β.f α.f ⊃ᶠ (EqS id (A1 a) β.f (W.K H).f ≡ᶠ EqS id (A1 a) α.f (W.K H).f)) := eqS_1 (Lid Ax) β.ty α.ty (W.K H).ty rβ.red rα.red
  show Pr G Ax (_ ⊃ᶠ (isD W β H ≡ᶠ isD W α H))
  exact lin1 Ea.cc j1 fun _ => lin1 Ea.cc j2 fun _ => lin1 Ea.cc j3 fun _ => lin0 (by sig) (by prop)
omit k in
/-- λD⃖α .≡. λ = R̂(αDR) [∗32·101 at D], λ a name; uncited: the scope of α. -/
theorem lam1 {g : Nat} (hg : G g = some (cl (Cs c d))) : Pr G Ax (MemK2 (Sr (A2 c d)) (Cs c d) (A1 a) (relF W) (lett (Cs c d) g) α.f ≡ᶠ EqS (Sr (A2 c d)) (Cs c d) (lett (Cs c d) g) (W.J α).f) := by
  have L := Lr G Ax c d
  have lg := q_lett (G := G) (as := Cs c d) hg
  have pn := cl_pred Pn.pa
  have k1 := g21_3b (Ax := Ax) L lg α.ty (ty_relF W) w'.red -- ∗21·3
  refine iff_syll Ec.cc k1 ?_
  have t1 := q_fitS (G := G) (B := rnil) L.toLaw Pn.pa lg
  have t2 : TY G (rpush (cl (Cs c d)) rnil) (Cl0 (A1 a) (lN (A1 a) α.f) (relF W)) := q_Cl0 Pa.pa (q_lN α.ty _) (ty_relF W)
  have t3 : TY G (rpush (cl (Cs c d)) rnil) (ClS (Sr (A2 c d)) (Cs c d) (lN (Cs c d) (W.J α).f) (identT (cl (Cs c d)) (bound 1) (bound 0))) := q_ClS L.toLaw Pn.pa (q_lN (W.J α).ty _) (q_ident pn (.idx rfl) (.idx rfl))
  refine ex_iff Ec.rich Ec.cc pn (u := .conj (fitS (Sr (A2 c d)) (Cs c d) (lett (Cs c d) g)) (Cl0 (A1 a) (lN (A1 a) α.f) (relF W))) (w := .conj (fitS (Sr (A2 c d)) (Cs c d) (lett (Cs c d) g)) (ClS (Sr (A2 c d)) (Cs c d) (lN (Cs c d) (W.J α).f) (identT (cl (Cs c d)) (bound 1) (bound 0)))) ⟨t1, t2⟩ ⟨t1, t3⟩ fun m hm => ?_
  have e : rat m (ClS (Sr (A2 c d)) (Cs c d) (lN (Cs c d) (W.J α).f) (identT (cl (Cs c d)) (bound 1) (bound 0))) = ClS (Sr (A2 c d)) (Cs c d) (W.J α).f (identT (cl (Cs c d)) (free m) (bound 0)) := by
    show rapply _ (ClS _ _ _ _) = _
    rw [apply_ClS L.toLaw, open_lN, r_ident]; rfl
  show Pr G Ax (.iff (.conj (rat m (fitS _ _ _)) (rat m (Cl0 _ _ _))) (.conj (rat m (fitS _ _ _)) (rat m (ClS _ _ _ _))))
  rw [open_Cl2, e]
  have o := qrat_ok hm t1
  have ti : TY G (rpush (cl (Cs c d)) rnil) (identT (cl (Cs c d)) (free m) (bound 0)) := q_ident pn (.var hm) (.idx rfl)
  have j : Pr G Ax (.iff (Cl0 (A1 a) α.f (rapply (under (openA (free m))) (relF W))) (ClS (Sr (A2 c d)) (Cs c d) (W.J α).f (identT (cl (Cs c d)) (free m) (bound 0)))) := by
    refine scopeS (Lid Ax) α.ty rα.red (q_at (ty_relF W) hm) (q_ClS (B := rnil) L.toLaw Pn.pa (W.J α).ty ti) fun h hh => ?_
    rw [open_relF, open_relF2 W m hh]
    haveI := rdVar (Ax := Ax) Pa Ea hh
    let H : Kls G (A1 a) := Kls.var (A1 a) h hh
    exact s_impT Ec.cc (s_impT Ec.cc (J_ext W α H) (L.cong (W.J H).ty (W.J α).ty)) (extS L (W.J H).ty (W.J α).ty ti)
  exact lin1 Ec.cc j fun _ => lin0 (by sig) (by prop)
omit k in
theorem lam1_all : Pr G Ax (IsCS (Sr (A2 c d)) (Cs c d) (lamV W α) (W.J α).f) := by
  refine gen0 Ea.rich (cl_pred Pn.pa) (u := .iff (lamV W α) (isV (Sr (A2 c d)) (Cs c d) (W.J α).f)) fun g hg => ?_
  show Pr G Ax (.iff (rat g (lamV W α)) (rat g (isV (Sr (A2 c d)) (Cs c d) (W.J α).f)))
  rw [open_lamV, open_isV law_Sr1]
  exact lam1 W α hg
omit k in
/-- D⃖‘α = R̂(αDR) [∗32·131 at D: ∗32·101 . ∗30·3 . ∗20·59]. -/
theorem lam131 : Pr G Ax (IotaS (Sr (A2 c d)) (Cs c d) (lamV W α) (isV (Sr (A2 c d)) (Cs c d) (W.J α).f)) := by
  have L := Lr G Ax c d
  have l1 := iff_mp' Ea.cc (lam1_all W α) (g30_3 L (ty_lamV W α) (W.J α).ty (w'.sec α))
  exact by_iff Ea.cc l1 (g20_59 L (ty_lamV W α) (W.J α).ty (w'.sec α))
omit k in
/-- **∗32·181** at D: R ∈ D⃖‘α .≡. αDR. -/
theorem lam181 : Pr G Ax (inL W R α ≡ᶠ isD W α R) := by
  have L := Lr G Ax c d; have rich := Ec.rich; have cc := Ec.cc
  have dr := w'.sec α (Ax := Ax)
  have tJ := (W.J α).ty
  have l1 := by_iff cc (iff_mp' cc (lam131 W α) (g20_59 L (ty_lamV W α) tJ dr)) (g30_3 L (ty_lamV W α) tJ dr) -- ∗20·59 . ∗30·3
  have th : TY G (rpush (cl (Cs c d)) rnil) (Cl0 (A2 c d) (lN (A2 c d) R.f) (.atom (app (bound 1) (bound 0)))) := q_Cl0 Pc.pa (q_lN R.ty _) ⟨_, .ap (.idx rfl) (.idx rfl)⟩
  have oL : OK G (Cl0 (A2 c d) R.f (W.J α).f) := q_Cl0 (B := rnil) Pc.pa R.ty tJ
  have l2 : Pr G Ax (inL W R α ≡ᶠ Cl0 (A2 c d) R.f (W.J α).f) := .mp l1 (iotaS_put L (ty_lamV W α) tJ dr th oL fun g hg => by -- ∗20·57 . ∗20·33
    have l := q_lett (G := G) (as := Cs c d) hg
    have e : rat g (Cl0 (A2 c d) (lN (A2 c d) R.f) (.atom (app (bound 1) (bound 0)))) = Cl0 (A2 c d) R.f (lett (Cs c d) g) := by
      show rapply _ _ = _
      rw [open_Cl0, open_lN]; rfl
    rw [e]
    have oC := q_CoS (G := G) (B := rnil) L.toLaw Pn.pa l tJ
    refine sr_any rich cc oC R.ty l tJ fun h hh => ?_
    have i := QTrace.inst (Ax := Ax) hh (u := .iff (Sr (A2 c d) (lett (Cs c d) g)) (Sr (A2 c d) (W.J α).f)) (tyI (as := Cs c d) (q_Sr l) (q_Sr tJ)) Pn.pa.1
    have i : Pr G Ax (.imp (CoS (Sr (A2 c d)) (Cs c d) (lett (Cs c d) g) (W.J α).f) (.iff (rat h (Sr (A2 c d) (lett (Cs c d) g))) (rat h (Sr (A2 c d) (W.J α).f)))) := i
    rw [open_Sr, open_Sr] at i
    exact i)
  have l3 : Pr G Ax (Cl0 (A2 c d) R.f (W.J α).f ≡ᶠ isD W α R) := scopeS (lawful_id G Ax Pc.pa) R.ty r.red tJ (ok_isD W α R) fun h hh => by -- uncited: the scope of R
    rw [open_J W α hh]
    haveI := rdVar (Ax := Ax) Pc Ec hh
    let H : Rl G c d := Kls.var (A2 c d) h hh
    have j0 : Pr G Ax (Coex (A2 c d) (lett (A2 c d) h) R.f ≡ᶠ H ≐ R) := k20_15 H R
    have j1 : Pr G Ax (isD W α H ≡ᶠ EqS id (A1 a) α.f (W.K H).f) := d1 W α H
    have j2 : Pr G Ax (isD W α R ≡ᶠ EqS id (A1 a) α.f (W.K R).f) := d1 W α R
    have j3 : Pr G Ax (allN (A1 a) ((W.K H).f ≡ᶠ (W.K R).f) ⊃ᶠ (EqS id (A1 a) α.f (W.K H).f ≡ᶠ EqS id (A1 a) α.f (W.K R).f)) := eqS_2 (Lid Ax) (W.K H).ty (W.K R).ty α.ty rα.red
    show Pr G Ax (_ ⊃ᶠ (isD W α H ≡ᶠ isD W α R))
    exact s_impT cc (s_iff1 cc j0) (s_impT cc (K_ext W H R) (lin1 cc j1 fun _ => lin1 cc j2 fun _ => lin1 cc j3 fun _ => lin0 (by sig) (by prop)))
  exact iff_syll cc l2 l3
/-- **∗33·6** (·61 ·62) [∗32·181 . ∗33·123]: R ∈ D⃖‘α .≡. α = D‘R. -/
theorem d6 : Pr G Ax (inL W R α ≡ᶠ DoD W R (kIs α)) := iff_syll Ec.cc (lam181 W α R) (d123 W α R)
end Rel
section Six
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Pn : PrA (Cs a b)] [E0 : Cal G Ax (A2 a b)] [En : Cal G Ax (Cs a b)] (R : Rl G a b) [r : RdC Ax R]
theorem p33_6 [PrA (Zs a a b)] [Cal G Ax (Zs a a b)] [PrA (A2 (cl (Cs a b)) (cl (A1 a)))] [Cal G Ax (A2 (cl (Cs a b)) (cl (A1 a)))] [Cal G Ax (A1 a)] [D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [DL11 (Ax := Ax) (mD (G := G) (Ax := Ax) (a := a) (b := b))]
    (α : Kls G (A1 a)) [RdC Ax α] : Pr G Ax (inL (mD (Ax := Ax)) R α ≡ᶠ DoD (mD (Ax := Ax)) R (kIs α)) := d6 _ α R
theorem p33_61 [PrA (A2 b a)] [PrA (Zs b a b)] [Cal G Ax (Zs b a b)] [PrA (A2 (cl (Cs a b)) (cl (A1 b)))] [Cal G Ax (A2 (cl (Cs a b)) (cl (A1 b)))] [Cal G Ax (A1 b)] [D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [DL11 (Ax := Ax) (mI (G := G) (Ax := Ax) (a := a) (b := b))]
    (α : Kls G (A1 b)) [RdC Ax α] : Pr G Ax (inL (mI (Ax := Ax)) R α ≡ᶠ DoD (mI (Ax := Ax)) R (kIs α)) := d6 _ α R
end Six
theorem p33_62 [PrA (A2 a a)] [PrA (A1 a)] [PrA (Cs a a)] [Cal G Ax (A2 a a)] [Cal G Ax (Cs a a)] (R : Rl G a a) [RdC Ax R] [PrA (Zs a a a)] [Cal G Ax (Zs a a a)] [PrA (A2 (cl (Cs a a)) (cl (A1 a)))] [Cal G Ax (A2 (cl (Cs a a)) (cl (A1 a)))] [Cal G Ax (A1 a)] [D11 (mC (G := G) (Ax := Ax) (a := a))] [D1 (mC (G := G) (Ax := Ax) (a := a))] [DL11 (Ax := Ax) (mC (G := G) (Ax := Ax) (a := a))]
    (α : Kls G (A1 a)) [RdC Ax α] : Pr G Ax (inL (mC (Ax := Ax)) R α ≡ᶠ DoD (mC (Ax := Ax)) R (kIs α)) := d6 _ α R

/-! ### The definitions, written out -/
section Defs
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [E0 : Cal G Ax (A2 a b)]
/-- **∗33·01**: what D is at names α and R: α = x̂{(∃y) . xRy}. -/
theorem star33_01 {g h : Nat} (hh : G h = some (cl (A2 a b))) :
    rat2 g h (DOM (mD (G := G) (Ax := Ax) (a := a) (b := b))).f = ClS id (A1 a) (.ex b ∊(Kls.var (A2 a b) h hh)) (identT (cl (A1 a)) (free g) (bound 0)) := by
  show rat h (rapply (under (openA (free g))) (domF a b _)) = _
  rw [open_domF, open_domF2 _ hh]; rfl
omit Pa in
/-- **∗33·02**: what ᗡ is at names β and R: β = ŷ{(∃x) . xRy}. -/
theorem star33_02 [P1 : PrA (A2 b a)] [Pb : PrA (A1 b)] {g h : Nat} (hh : G h = some (cl (A2 a b))) :
    rat2 g h (DOM (mI (G := G) (Ax := Ax) (a := a) (b := b))).f = ClS id (A1 b) (.ex a (exch ∊(Kls.var (A2 a b) h hh))) (identT (cl (A1 b)) (free g) (bound 0)) := by
  show rat h (rapply (under (openA (free g))) (domF b a _)) = _
  rw [open_domF, open_domF2 _ hh]; rfl
end Defs
section Defs
variable [P0 : PrA (A2 a a)] [E0 : Cal G Ax (A2 a a)]
/-- **∗33·03**: what C is at names γ and R: γ = x̂{(∃y) : xRy .∨. yRx}. -/
theorem star33_03 [Pa : PrA (A1 a)] {g h : Nat} (hh : G h = some (cl (A2 a a))) :
    rat2 g h (DOM (mC (G := G) (Ax := Ax) (a := a))).f = ClS id (A1 a) (.ex a (∊(Kls.var (A2 a a) h hh) ⋎ exch ∊(Kls.var (A2 a a) h hh))) (identT (cl (A1 a)) (free g) (bound 0)) := by
  show rat h (rapply (under (openA (free g))) (domF a a _)) = _
  rw [open_domF, open_domF2 _ hh]; rfl
/-- **∗33·04**: what F is at names x and R: (∃y) : xRy .∨. yRx. -/
theorem star33_04 {x h : Nat} (hh : G h = some (cl (A2 a a))) :
    rat h (atx x (EF G Ax a).f) = .ex a ((Kls.var (A2 a a) h hh).xat x ⋎ (Kls.var (A2 a a) h hh).yat x) := by
  rw [open_EF, open_fldR hh]
  show RF.ex a (RF.disj (atx x _) (atx x (exch _))) = _
  rw [show atx x (exch ∊(Kls.var (A2 a a) h hh)) = (Kls.var (A2 a a) h hh).yat x from exch_at (a := a) _ x]; rfl
end Defs
end M3

#print axioms M3.ty_domF
#print axioms M3.ty_dV
#print axioms M3.open_dV
#print axioms M3.open_domF
#print axioms M3.open_domF2
#print axioms M3.ok_isD
#print axioms M3.K_ext
#print axioms M3.dom_scope
#print axioms M3.d1
#print axioms M3.d1_all
#print axioms M3.d11
#print axioms M3.d12
#print axioms M3.dIs
#print axioms M3.d123
#print axioms M3.d13
#print axioms M3.d25
#print axioms M3.d26
#print axioms M3.d263
#print axioms M3.d13_at
#print axioms M3.by_and1
#print axioms M3.by_and2
#print axioms M3.s_iff2
#print axioms M3.s_and
#print axioms M3.s_snd
#print axioms M3.s_fst
#print axioms M3.s_orL
#print axioms M3.s_orR
#print axioms M3.iD
#print axioms M3.iI
#print axioms M3.iC
#print axioms M3.rIs
#print axioms M3.p33_1
#print axioms M3.p33_11
#print axioms M3.p33_12
#print axioms M3.p33_123
#print axioms M3.f13
#print axioms M3.p33_13
#print axioms M3.p33_15
#print axioms M3.p33_25
#print axioms M3.p33_26
#print axioms M3.p33_263
#print axioms M3.p33_35
#print axioms M3.f5l
#print axioms M3.p33_3
#print axioms M3.p33_4
#print axioms M3.p33_101
#print axioms M3.p33_111
#print axioms M3.p33_121
#print axioms M3.p33_124
#print axioms M3.f131
#print axioms M3.p33_131
#print axioms M3.p33_151
#print axioms M3.p33_251
#print axioms M3.p33_261
#print axioms M3.p33_264
#print axioms M3.p33_351
#print axioms M3.f5r
#print axioms M3.p33_31
#print axioms M3.p33_41
#print axioms M3.p33_14
#print axioms M3.p33_2
#print axioms M3.p33_21
#print axioms M3.d32
#print axioms M3.r23_33
#print axioms M3.p33_32
#print axioms M3.p33_33
#print axioms M3.p33_102
#print axioms M3.p33_112
#print axioms M3.p33_122
#print axioms M3.p33_125
#print axioms M3.f132
#print axioms M3.p33_132
#print axioms M3.p33_152
#print axioms M3.p33_16
#print axioms M3.fC16
#print axioms M3.f34
#print axioms M3.p33_161
#print axioms M3.p33_17
#print axioms M3.carry16
#print axioms M3.p33_18
#print axioms M3.d62
#print axioms M3.f57
#print axioms M3.p33_181
#print axioms M3.p33_182
#print axioms M3.p33_22
#print axioms M3.n11_7
#print axioms M3.l24_1
#print axioms M3.l24_2
#print axioms M3.l24_3
#print axioms M3.p33_24
#print axioms M3.l241
#print axioms M3.p33_241
#print axioms M3.p33_252
#print axioms M3.p33_262
#print axioms M3.p33_265
#print axioms M3.p33_27
#print axioms M3.p33_271
#print axioms M3.p33_272
#print axioms M3.p33_28
#print axioms M3.p33_29
#print axioms M3.p33_34
#print axioms M3.p33_352
#print axioms M3.ty_exU
#print axioms M3.open_exU
#print axioms M3.fexU
#print axioms M3.p33_42
#print axioms M3.ok_rInD
#print axioms M3.p33_43
#print axioms M3.l43
#print axioms M3.l431
#print axioms M3.p33_431
#print axioms M3.p33_432
#print axioms M3.p33_44
#print axioms M3.n13_195
#print axioms M3.l45
#print axioms M3.l452
#print axioms M3.p33_45
#print axioms M3.p33_46
#print axioms M3.apply_IotaEq
#print axioms M3.open_refEqF
#print axioms M3.ty_refEqF
#print axioms M3.l3041
#print axioms M3.l47
#print axioms M3.p33_47
#print axioms M3.p33_48
#print axioms M3.ty_fldR
#print axioms M3.open_EF
#print axioms M3.open_fldR
#print axioms M3.p33_103
#print axioms M3.p33_51
#print axioms M3.p33_5
#print axioms M3.ty_aDR
#print axioms M3.under_aDR
#print axioms M3.open_aDR
#print axioms M3.open_J
#print axioms M3.ty_relF
#print axioms M3.open_relF
#print axioms M3.open_relF2
#print axioms M3.ty_lamV
#print axioms M3.open_lamV
#print axioms M3.J_ext
#print axioms M3.lam1
#print axioms M3.lam1_all
#print axioms M3.lam131
#print axioms M3.lam181
#print axioms M3.d6
#print axioms M3.p33_6
#print axioms M3.p33_61
#print axioms M3.p33_62
#print axioms M3.star33_01
#print axioms M3.star33_02
#print axioms M3.star33_03
#print axioms M3.star33_04
