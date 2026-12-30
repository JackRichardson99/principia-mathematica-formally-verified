import Research.M3.Star37T
/-
∗37 · D‘R, ᗡ‘R and Cnv‘R when the terms of R may be classes: ∗33·01·02·11·111 and ∗31·02·12 at those types, by the lines of the propositions about terms.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d s t u v : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. "xRy", R being itself a variable -/
/-- `isR K L p` where p may contain the variable R. -/
def isRv : Kd s → Kd t → RF → RF
  | @Kd.tm a _, @Kd.tm b _, p => inC (A2 a b) p
  | @Kd.cs a _, @Kd.tm b _, p => memVV (A1 a) b p
  | @Kd.tm a _, @Kd.cs b _, p => exch (ClS (Sr (A1 b)) (A2 a (cl (A1 b))) (lN (A2 a (cl (A1 b))) (lN (A2 a (cl (A1 b))) p)) (Cl0 (A1 b) (lN (A1 b) (lN (A1 b) (cv (A1 b)))) (.atom (app (app (bound 1) (bound 2)) (bound 0)))))
  | @Kd.cs a _, @Kd.cs b _, p => ClS (S2 id (A1 a) (A1 b)) (A2 (cl (A1 a)) (cl (A1 b))) (lN (A2 (cl (A1 a)) (cl (A1 b))) (lN (A2 (cl (A1 a)) (cl (A1 b))) p)) (ClS id (A1 a) (lN (A1 a) (lN (A1 a) (cv (A1 a)))) (Cl0 (A1 b) (lN (A1 b) (lN (A1 b) (cv (A1 b)))) (.atom (app (app (bound 2) (bound 1)) (bound 0)))))
theorem isRv_eq {p : RF} (K : Kd s) (L : Kd t) (h : TY G (pushN (A2 s t) rnil) p) : isRv K L p = isR K L p := by
  cases K <;> cases L
  · rfl
  · rename_i b _
    show exch (ClS _ _ (lN _ (lN _ p)) _) = exch (ClS (Sr (A1 b)) (A2 s (cl (A1 b))) p (Cl0 (A1 b) (lN (A1 b) (lN (A1 b) (cv (A1 b)))) (.atom (app (app (bound 1) (bound 2)) (bound 0)))))
    rw [show lN (A2 s _) p = p from lN_fix h _ fun _ => rfl, show lN (A2 s _) p = p from lN_fix h _ fun _ => rfl]
  · rfl
  · show ClS _ _ (lN _ (lN _ p)) _ = ClS _ _ p _
    rw [show lN (A2 _ _) p = p from lN_fix h _ fun _ => rfl, show lN (A2 _ _) p = p from lN_fix h _ fun _ => rfl]
theorem isRv_sub (K : Kd s) (L : Kd t) (f : Action) (p : RF) : rapply (undN 2 f) (isRv K L p) = isRv K L (rapply (undN 2 f) p) := by
  cases K <;> cases L
  · exact apply_inC (A2 _ _) f p
  · show rapply (under (under f)) (exch _) = exch _
    rw [exch_under, apply_ClS (law_Sr2 _), apply_lN, apply_lN, apply_Cl0, apply_lN, apply_lN, under_cv']; rfl
  · exact apply_memVV f p
  · show rapply (under (under f)) (ClS _ _ _ _) = ClS _ _ _ _
    rw [apply_ClS (law_S2 (law_id _) PrA.pa PrA.pa), apply_lN, apply_lN, apply_ClS (law_id _), apply_lN, apply_lN, under_cv', apply_Cl0, apply_lN, apply_lN, under_cv']; rfl
theorem q_swapB {p : RF} {B : RCtx} (h : TY G (rpush b (rpush a B)) p) : TY G (rpush a (rpush b B)) (exch p) :=
  qtyped_apply ⟨fun _ _ e => .var e, fun i _ e => by match i, e with | 0, e => exact .idx e | 1, e => exact .idx e | _+2, e => exact .idx e⟩ h
theorem ty_isRv (K : Kd s) (L : Kd t) {B : RCtx} {p : RF} (h : TY G (pushN (A2 s t) B) p) : TY G (pushN (A2 s t) B) (isRv K L p) := by
  cases K <;> cases L
  · exact in_typed (as := A2 _ _) PrA.pa h
  · rename_i b _
    exact q_swapB (q_ClS (law_Sr2 s) PrA.pa (q_lN (as := A2 s (cl (A1 b))) (q_lN (as := A2 s (cl (A1 b))) h _) _) (q_Cl0 PrA.pa (q_lN (q_lN (cv_typed _ _) _) _) ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩))
  · exact ty_memVV h
  · rename_i a _ b _
    exact q_ClS (law_S2 (law_id _) PrA.pa PrA.pa) PrA.pa (q_lN (as := A2 (cl (A1 a)) (cl (A1 b))) (q_lN (as := A2 (cl (A1 a)) (cl (A1 b))) h _) _) (q_ClS (law_id _) PrA.pa (q_lN (q_lN (cv_typed _ _) _) _) (q_Cl0 PrA.pa (q_lN (q_lN (cv_typed _ _) _) _) ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩))

/-! ## 2. "The A that has to R the relation …", A being of any of the kinds -/
/-- What a definition "Ô = ÂR̂[A = F(R)]" gives: p is the function of A and R, F(R) the function that determines the class or relation. S and T say how A and R are put into a function. -/
structure Fnc (G : RCtx) (Ax : RF → Prop) (S T : RF → RF) (cs ds : Args) (p : RF) (F : RF → RF) : Prop where
  lc : lenA cs = 1 ∨ lenA cs = 2 := by first | exact .inl rfl | exact .inr rfl
  ld : lenA ds = 1 ∨ lenA ds = 2 := by first | exact .inl rfl | exact .inr rfl
  ty : TY G (pushN (A2 (cl cs) (cl ds)) rnil) p
  tyF : ∀ {r}, TY G (pushN ds rnil) r → TY G (pushN cs rnil) (F r)
  /-- A = F(R), at names. -/
  at_ : ∀ g h, G g = some (cl cs) → G h = some (cl ds) → Pr G Ax (rat2 g h p ≡ᶠ EqS S cs (lett cs g) (F (lett ds h)))
  ext : ∀ {r r'}, TY G (pushN ds rnil) r → TY G (pushN ds rnil) r' → Pr G Ax (CoS T ds r r' ⊃ᶠ CoS S cs (F r) (F r'))
/-- "A Ô R", A being the variable: what "O‘R" is the description of. -/
def vO (S T : RF → RF) (cs ds : Args) (p r : RF) : RF := MemKT S T cs ds p (cv cs) (lN ds r)
section Fn
variable {S T : RF → RF} {cs ds : Args} [Pc : PrA cs] [Pd : PrA ds] [Ec : Cal G Ax cs] [Ed : Cal G Ax ds] [F0 : Red12 G Ax] (L : Lawful G Ax S cs) (LT : Lawful G Ax T ds) {p r : RF} {F : RF → RF}
include L LT
omit Ec Ed F0 in
theorem ty_vO (hp : TY G (pushN (A2 (cl cs) (cl ds)) rnil) p) (hr : TY G (pushN ds rnil) r) : TY G (rpush (cl cs) rnil) (vO S T cs ds p r) :=
  q_ClS (law_S2T L.toLaw LT.toLaw Pc.pa Pd.pa) (pa2 (cl_pred Pc.pa) (cl_pred Pd.pa)) (q_more2 hp _)
    (q_ClS L.toLaw Pc.pa (q_lN (cv_typed _ _) _) (q_ClS LT.toLaw Pd.pa (q_lN (q_lN (q_lN hr _) _) _) ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩))
omit Ec Ed F0 in
theorem open_vO (hp : TY G (pushN (A2 (cl cs) (cl ds)) rnil) p) (r : RF) (g : Nat) : rat g (vO S T cs ds p r) = MemKT S T cs ds p (lett cs g) r := by
  show rapply _ (ClS _ _ _ _) = _
  rw [apply_ClS (law_S2T L.toLaw LT.toLaw Pc.pa Pd.pa), lN_fix hp _ (fun _ => rfl), apply_ClS L.toLaw, apply_lN, open_cv, apply_ClS LT.toLaw, apply_lN, apply_lN, open_lN]
  rfl
/-- **∗21·3**: A Ô R .≡. A = F(R), R being taken with the scope of the whole. -/
theorem vO_3 (f : Fnc G Ax S T cs ds p F) (hr : TY G (pushN ds rnil) r) {g : Nat} (hg : G g = some (cl cs)) : Pr G Ax (rat g (vO S T cs ds p r) ≡ᶠ EqS S cs (lett cs g) (F r)) := by
  have lg := q_lett (G := G) hg
  have dg := red_predicative Pc.pa F0.rich F0.cc hg (Ax := Ax)
  haveI : PrA (A2 (cl cs) (cl ds)) := ⟨pa2 (cl_pred Pc.pa) (cl_pred Pd.pa)⟩
  haveI : Cal G Ax (A2 (cl cs) (cl ds)) := inferInstance
  have o1 := ok_MemK2T (cs := cs) (ds := ds) L.toLaw LT.toLaw lg hr f.ty
  have o2 := q_EqS (B := rnil) L.toLaw Pc.pa lg (f.tyF hr)
  rw [open_vO L LT f.ty]
  have k := g21_3bT L LT lg hr f.ty (F0.red PrA.pa f.ty)
  have oB := ok_B2T (cs := cs) (ds := ds) L.toLaw LT.toLaw lg hr f.ty
  have k1 : Pr G Ax (B2T S T cs ds (lett cs g) r p ⊃ᶠ EqS S cs (lett cs g) (F r)) := B2_ET L LT lg hr f.ty o2 fun g' h hg' hh => by
    have lg' := q_lett (G := G) hg'; have lh := q_lett (G := G) hh
    have tF := f.tyF lh; have tF' := f.tyF hr
    have dg' := red_predicative Pc.pa F0.rich F0.cc hg' (Ax := Ax)
    exact by5 F0.cc [f.at_ g' h hg' hh, eqS_co L lg' tF dg', eqS_co L lg tF' dg, f.ext lh hr, coS_sym L lg' lg, coS_tr L lg lg' tF, coS_tr L lg tF tF']
  have k2 : Pr G Ax (EqS S cs (lett cs g) (F r) ⊃ᶠ B2T S T cs ds (lett cs g) r p) := some_S LT hr (F0.red Pd.pa hr f.ld) ⟨o2, oB⟩ fun h hh => by
    have lh := q_lett (G := G) hh
    have tF := f.tyF lh; have tF' := f.tyF hr
    exact by5 F0.cc [B2_IT L LT lg hr f.ty hg hh, f.at_ g h hg hh, eqS_co L lg tF dg, eqS_co L lg tF' dg, f.ext lh hr, coS_sym L tF tF', coS_tr L lg tF' tF, coS_refl L lg]
  exact by5 F0.cc [k, k1, k2]
/-- The same for every A. -/
theorem vO_all (f : Fnc G Ax S T cs ds p F) (hr : TY G (pushN ds rnil) r) : Pr G Ax (IsCS S cs (vO S T cs ds p r) (F r)) := by
  refine gen0 F0.rich (cl_pred Pc.pa) (u := vO S T cs ds p r ≡ᶠ isV S cs (F r)) fun g hg => ?_
  show Pr G Ax (rat g (vO S T cs ds p r) ≡ᶠ rat g (isV S cs (F r)))
  rw [open_isV L.toLaw]; exact vO_3 L LT f hr hg
/-- **∗33·11**, **∗31·12**: O‘R = F(R) [∗33·1 . ∗30·3 . ∗20·59]. -/
theorem vO_11 (f : Fnc G Ax S T cs ds p F) (hr : TY G (pushN ds rnil) r) : Pr G Ax (IotaS S cs (vO S T cs ds p r) (isV S cs (F r))) := by
  have t := ty_vO L LT f.ty hr; have d := F0.red Pc.pa (f.tyF hr) f.lc
  exact by_iff F0.cc (iff_mp' F0.cc (vO_all L LT f hr) (g30_3 L t (f.tyF hr) d)) (g20_59 L t (f.tyF hr) d)
end Fn

/-! ## 3. D, ᗡ and Cnv -/
section Dom
variable [Prd s] [Prd t] {r r' : RF}
/-- "(∃y) . xRy" and "(∃x) . xRy" as functions of x and of y. -/
def fD_ (K : Kd s) (L : Kd t) (r : RF) : RF := .ex t (isR K L r)
def fI_ (K : Kd s) (L : Kd t) (r : RF) : RF := .ex s (exch (isR K L r))
/-- "yRx". -/
def fC_ (K : Kd s) (L : Kd t) (r : RF) : RF := exch (isR K L r)
/-- **∗33·01**: D = α̂R̂[α = x̂{(∃y) . xRy}]; **∗33·02**: ᗡ = β̂R̂[β = ŷ{(∃x) . xRy}]. -/
def pD (K : Kd s) (L : Kd t) : RF := EqS (op1 K) (A1 s) (lN (A1 s) (cv (A1 s))) (.ex t (isRv K L (cv (A2 s t))))
def pI (K : Kd s) (L : Kd t) : RF := EqS (op1 L) (A1 t) (lN (A1 t) (cv (A1 t))) (.ex s (exch (isRv K L (cv (A2 s t)))))
/-- **∗31·02**: Cnv = Q̂P̂{xQy .≡ₓᵧ. yPx}. -/
def pC (K : Kd s) (L : Kd t) : RF := .all t (.all s (isRv L K (lN (A2 t s) (cv (A2 t s))) ≡ᶠ exch (isRv K L (cv (A2 s t)))))
theorem ty_fD_ (K : Kd s) (L : Kd t) (h : TY G (pushN (A2 s t) rnil) r) : TY G (pushN (A1 s) rnil) (fD_ K L r) := ⟨Prd.pr, ty_isR K L h⟩
theorem ty_fI_ (K : Kd s) (L : Kd t) (h : TY G (pushN (A2 s t) rnil) r) : TY G (pushN (A1 t) rnil) (fI_ K L r) := ⟨Prd.pr, q_swap (ty_isR K L h)⟩
theorem ty_fC_ (K : Kd s) (L : Kd t) (h : TY G (pushN (A2 s t) rnil) r) : TY G (pushN (A2 t s) rnil) (fC_ K L r) := q_swap (ty_isR K L h)
omit [Prd s] [Prd t] in
theorem open_Rv (K : Kd s) (L : Kd t) {h : Nat} (hh : G h = some (cl (A2 s t))) : rapply (undN 2 (openA (free h))) (isRv K L (cv (A2 s t))) = isR K L (lett (A2 s t) h) := by
  rw [isRv_sub, show rapply (undN 2 (openA (free h))) (cv (A2 s t)) = lett (A2 s t) h from open_cv (A2 s t) h]
  exact isRv_eq K L (q_lett hh)
omit [Prd s] [Prd t] in
theorem Rv_g (K : Kd s) (L : Kd t) (g : Nat) : rapply (undN 2 (under (openA (free g)))) (isRv K L (cv (A2 s t))) = isRv K L (cv (A2 s t)) := by
  rw [isRv_sub, show rapply (undN 2 (under (openA (free g)))) (cv (A2 s t)) = cv (A2 s t) from under_cv' (A2 s t) _]
omit [Prd s] [Prd t] in
theorem at_pD (K : Kd s) (L : Kd t) (g : Nat) {h : Nat} (hh : G h = some (cl (A2 s t))) : rat2 g h (pD K L) = EqS (op1 K) (A1 s) (lett (A1 s) g) (fD_ K L (lett (A2 s t) h)) := by
  show rapply _ (rapply _ (EqS _ _ _ _)) = _
  rw [apply_EqS (law1 K), apply_EqS (law1 K), apply_lN, open_cv, open_lN]
  show EqS _ _ _ (.ex t (rapply (undN 2 (openA (free h))) (rapply (undN 2 (under (openA (free g)))) _))) = _
  rw [Rv_g, open_Rv K L hh]; rfl
omit [Prd s] [Prd t] in
theorem at_pI (K : Kd s) (L : Kd t) (g : Nat) {h : Nat} (hh : G h = some (cl (A2 s t))) : rat2 g h (pI K L) = EqS (op1 L) (A1 t) (lett (A1 t) g) (fI_ K L (lett (A2 s t) h)) := by
  show rapply _ (rapply _ (EqS _ _ _ _)) = _
  rw [apply_EqS (law1 L), apply_EqS (law1 L), apply_lN, open_cv, open_lN]
  show EqS _ _ _ (.ex s (rapply (under (under (openA (free h)))) (rapply (under (under (under (openA (free g))))) (exch _)))) = _
  rw [exch_under, exch_under]
  show EqS _ _ _ (.ex s (exch (rapply (undN 2 (openA (free h))) (rapply (undN 2 (under (openA (free g)))) _)))) = _
  rw [Rv_g, open_Rv K L hh]; rfl
omit [Prd s] [Prd t] in
theorem at_pC (K : Kd s) (L : Kd t) {g h : Nat} (hg : G g = some (cl (A2 t s))) (hh : G h = some (cl (A2 s t))) : rat2 g h (pC K L) = .all t (.all s (isR L K (lett (A2 t s) g) ≡ᶠ exch (isR K L (lett (A2 s t) h)))) := by
  have e1 : rapply (undN 2 (openA (free h))) (rapply (undN 2 (under (openA (free g)))) (isRv L K (lN (A2 t s) (cv (A2 t s))))) = isR L K (lett (A2 t s) g) := by
    rw [isRv_sub, isRv_sub, show rapply (undN 2 (under (openA (free g)))) (lN (A2 t s) (cv (A2 t s))) = lN (A2 t s) (rapply (undN 2 (openA (free g))) (cv (A2 t s))) from apply_lN (A2 t s) _ _,
      show rapply (undN 2 (openA (free g))) (cv (A2 t s)) = lett (A2 t s) g from open_cv (A2 t s) g, show rapply (undN 2 (openA (free h))) (lN (A2 t s) (lett (A2 t s) g)) = lett (A2 t s) g from open_lN (A2 t s) h _]
    exact isRv_eq L K (q_lett hg)
  have e2 : rapply (under (under (openA (free h)))) (rapply (under (under (under (openA (free g))))) (exch (isRv K L (cv (A2 s t))))) = exch (isR K L (lett (A2 s t) h)) := by
    rw [exch_under, exch_under]
    show exch (rapply (undN 2 (openA (free h))) (rapply (undN 2 (under (openA (free g)))) _)) = _
    rw [Rv_g, open_Rv K L hh]
  show RF.all t (.all s (rapply (undN 2 (openA (free h))) (rapply (undN 2 (under (openA (free g)))) _) ≡ᶠ rapply (under (under (openA (free h)))) (rapply (under (under (under (openA (free g))))) _))) = _
  rw [e1, e2]
variable [F0 : Red12 G Ax]
/-- xRy ≡ xR′y at x and y, if R and R′ are determined by functions that are the same. -/
theorem coS2_E (K : Kd s) (L : Kd t) (hr : TY G (pushN (A2 s t) rnil) r) (hr' : TY G (pushN (A2 s t) rnil) r') {x y : Nat} (hx : G x = some s) (hy : G y = some t) : Pr G Ax (CoS (op2 K L) (A2 s t) r r' ⊃ᶠ (rat2 x y (isR K L r) ≡ᶠ rat2 x y (isR K L r'))) := by
  have o := ok_eq2 K L hr hr'; have o1 := ok2 (ty_isR K L hr) hx hy; have o2 := ok2 (ty_isR K L hr') hx hy
  have k := s_iff2 F0.cc (eqS_co (Ax := Ax) (lawful2 K L) hr hr' (F0.red PrA.pa hr))
  exact s_impT F0.cc k (eq2_E (Ax := Ax) K L hr hr' hx hy)
theorem ok_coS2 (K : Kd s) (L : Kd t) (hr : TY G (pushN (A2 s t) rnil) r) (hr' : TY G (pushN (A2 s t) rnil) r') : OK G (CoS (op2 K L) (A2 s t) r r') := q_CoS (G := G) (B := rnil) (law2 K L) PrA.pa hr hr'
omit [Prd s] [Prd t] in
theorem coS_ofAll {S : RF → RF} {p q C : RF} [Prd u] (L : Lawful G Ax S (A1 u)) (hp : TY G (rpush u rnil) p) (hq : TY G (rpush u rnil) q) (oC : OK G C) (k : ∀ x, G x = some u → Pr G Ax (C ⊃ᶠ (rat x p ≡ᶠ rat x q))) : Pr G Ax (C ⊃ᶠ CoS S (A1 u) p q) :=
  s_impT F0.cc (genC F0.rich Prd.pr oC (u := p ≡ᶠ q) ⟨⟨hp, hq⟩, hq, hp⟩ k) (L.cong hp hq)
theorem fnD_ (K : Kd s) (L : Kd t) : Fnc G Ax (op1 K) (op2 K L) (A1 s) (A2 s t) (pD K L) (fD_ K L) where
  ty := q_EqS (law1 K) PrA.pa (q_lN (cv_typed _ _) _) ⟨Prd.pr, ty_isRv K L (cv_typed (A2 s t) _)⟩
  tyF := ty_fD_ K L
  at_ g h hg hh := by rw [at_pD K L g hh]; exact iff_rr (q_EqS (B := rnil) (law1 K) PrA.pa (q_lett hg) (ty_fD_ K L (q_lett hh)))
  ext {r r'} hr hr' := coS_ofAll (lawful1 K) (ty_fD_ K L hr) (ty_fD_ K L hr') (ok_coS2 K L hr hr') fun x hx =>
    ex_iffC F0.rich F0.cc Prd.pr (ok_coS2 K L hr hr') (u := atx x (isR K L r)) (w := atx x (isR K L r')) (q_at (ty_isR K L hr) hx) (q_at (ty_isR K L hr') hx) fun y hy => coS2_E K L hr hr' hx hy
theorem fnI_ (K : Kd s) (L : Kd t) : Fnc G Ax (op1 L) (op2 K L) (A1 t) (A2 s t) (pI K L) (fI_ K L) where
  ty := q_EqS (law1 L) PrA.pa (q_lN (cv_typed _ _) _) ⟨Prd.pr, q_swapB (ty_isRv K L (cv_typed (A2 s t) _))⟩
  tyF := ty_fI_ K L
  at_ g h hg hh := by rw [at_pI K L g hh]; exact iff_rr (q_EqS (B := rnil) (law1 L) PrA.pa (q_lett hg) (ty_fI_ K L (q_lett hh)))
  ext {r r'} hr hr' := coS_ofAll (lawful1 L) (ty_fI_ K L hr) (ty_fI_ K L hr') (ok_coS2 K L hr hr') fun y hy =>
    ex_iffC F0.rich F0.cc Prd.pr (ok_coS2 K L hr hr') (u := atx y (exch (isR K L r))) (w := atx y (exch (isR K L r'))) (q_at (q_swap (ty_isR K L hr)) hy) (q_at (q_swap (ty_isR K L hr')) hy) fun x hx => by
      rw [ex_at, ex_at, open_swap, open_swap]; exact coS2_E K L hr hr' hx hy
theorem fnC_ (K : Kd s) (L : Kd t) : Fnc G Ax (op2 L K) (op2 K L) (A2 t s) (A2 s t) (pC K L) (fC_ K L) where
  ty := by
    have t1 := ty_isRv (G := G) L K (q_lN (cv_typed (A2 t s) rnil) (cl (A2 s t)))
    have t2 := q_swapB (ty_isRv (G := G) K L (cv_typed (A2 s t) (rpush (cl (A2 t s)) rnil)))
    exact ⟨Prd.pr, Prd.pr, ⟨t1, t2⟩, t2, t1⟩
  tyF := ty_fC_ K L
  at_ g h hg hh := by
    have lg := q_lett (G := G) hg; have lh := q_lett (G := G) hh
    have tC := ty_fC_ K L lh
    have t1 := ty_isR L K lg; have t2 := ty_isR L K tC
    rw [at_pC K L hg hh]
    refine iff_comm' F0.cc (iff_syll F0.cc (eq2_43 L K lg tC) ?_)
    refine all_iff F0.rich F0.cc Prd.pr (u := .all s (isR L K (lett (A2 t s) g) ≡ᶠ isR L K (fC_ K L (lett (A2 s t) h)))) (w := .all s (isR L K (lett (A2 t s) g) ≡ᶠ fC_ K L (lett (A2 s t) h))) ⟨Prd.pr, ⟨t1, t2⟩, t2, t1⟩ ⟨Prd.pr, ⟨t1, tC⟩, tC, t1⟩ fun y hy => ?_
    refine all_iff F0.rich F0.cc Prd.pr (u := atx y (isR L K (lett (A2 t s) g) ≡ᶠ isR L K (fC_ K L (lett (A2 s t) h)))) (w := atx y (isR L K (lett (A2 t s) g) ≡ᶠ fC_ K L (lett (A2 s t) h))) (q_at (B := rnil) (p := isR L K (lett (A2 t s) g) ≡ᶠ isR L K (fC_ K L (lett (A2 s t) h))) ⟨⟨t1, t2⟩, t2, t1⟩ hy) (q_at (B := rnil) (p := isR L K (lett (A2 t s) g) ≡ᶠ fC_ K L (lett (A2 s t) h)) ⟨⟨t1, tC⟩, tC, t1⟩ hy) fun x hx => ?_
    show Pr G Ax ((rat2 y x (isR L K (lett (A2 t s) g)) ≡ᶠ rat2 y x (isR L K (fC_ K L (lett (A2 s t) h)))) ≡ᶠ (rat2 y x (isR L K (lett (A2 t s) g)) ≡ᶠ rat2 y x (fC_ K L (lett (A2 s t) h))))
    have o1 := ok2 t1 hy hx
    exact by5 F0.cc [isR_3 (Ax := Ax) L K tC (Rela.flip ⟨ty_isR K L lh, isR_ext K L lh⟩).ex hy hx]
  ext {r r'} hr hr' := by
    have t1 := ty_fC_ K L hr; have t2 := ty_fC_ K L hr'
    refine s_impT F0.cc (genC2 F0.rich Prd.pr Prd.pr (u := fC_ K L r ≡ᶠ fC_ K L r') ⟨⟨t1, t2⟩, t2, t1⟩ (ok_coS2 K L hr hr') fun y x hy hx => ?_) ((lawful2 L K).cong t1 t2)
    show Pr G Ax (_ ⊃ᶠ (rat x (atx y (exch (isR K L r))) ≡ᶠ rat x (atx y (exch (isR K L r')))))
    rw [ex_at, ex_at, open_swap, open_swap]; exact coS2_E K L hr hr' hx hy

/-- "[D‘R] . h(D‘R)", "[ᗡ‘R] . h(ᗡ‘R)", "[Cnv‘R] . h(Cnv‘R)": ∗30·01 with ∗20·072, ∗21·072. -/
def DDo (K : Kd s) (L : Kd t) (r h : RF) : RF := IotaS (op1 K) (A1 s) (vO (op1 K) (op2 K L) (A1 s) (A2 s t) (pD K L) r) h
def IIo (K : Kd s) (L : Kd t) (r h : RF) : RF := IotaS (op1 L) (A1 t) (vO (op1 L) (op2 K L) (A1 t) (A2 s t) (pI K L) r) h
def CCo (K : Kd s) (L : Kd t) (r h : RF) : RF := IotaS (op2 L K) (A2 t s) (vO (op2 L K) (op2 K L) (A2 t s) (A2 s t) (pC K L) r) h
/-- D‘R = κ, ᗡ‘R = κ. -/
abbrev DDis (K : Kd s) (L : Kd t) (r q : RF) : RF := DDo K L r (isV (op1 K) (A1 s) q)
abbrev IIis (K : Kd s) (L : Kd t) (r q : RF) : RF := IIo K L r (isV (op1 L) (A1 t) q)
variable (K : Kd s) (L : Kd t) (hr : TY G (pushN (A2 s t) rnil) r)
include hr
/-- **∗33·11** at these types: D‘R = x̂{(∃y) . xRy}. -/
theorem kD11 : Pr G Ax (DDis K L r (fD_ K L r)) := vO_11 (lawful1 K) (lawful2 K L) (fnD_ K L) hr
/-- **∗33·111**: ᗡ‘R = ŷ{(∃x) . xRy}. -/
theorem kI11 : Pr G Ax (IIis K L r (fI_ K L r)) := vO_11 (lawful1 L) (lawful2 K L) (fnI_ K L) hr
/-- **∗31·12**: R̆ = Cnv‘R, turned. -/
theorem kC12 : Pr G Ax (CCo K L r (isV (op2 L K) (A2 t s) (fC_ K L r))) := vO_11 (lawful2 L K) (lawful2 K L) (fnC_ K L) hr
/-- What is said of D‘R is said of the class of ∗33·11: ∗20·57. -/
theorem putD {f C : RF} (hf : TY G (rpush (cl (A1 s)) rnil) f) (oC : OK G C) (e : ∀ g, G g = some (cl (A1 s)) → Pr G Ax (CoS (op1 K) (A1 s) (lett (A1 s) g) (fD_ K L r) ⊃ᶠ (rat g f ≡ᶠ C))) : Pr G Ax (DDo K L r f ≡ᶠ C) :=
  .mp (vO_all (Ax := Ax) (lawful1 (Ax := Ax) K) (lawful2 (Ax := Ax) K L) (fnD_ K L) hr) (iotaS_put (Ax := Ax) (lawful1 (Ax := Ax) K) (ty_vO (lawful1 (Ax := Ax) K) (lawful2 (Ax := Ax) K L) (fnD_ (Ax := Ax) K L).ty hr) (ty_fD_ K L hr) (F0.red PrA.pa (ty_fD_ K L hr)) hf oC e)
theorem putI {f C : RF} (hf : TY G (rpush (cl (A1 t)) rnil) f) (oC : OK G C) (e : ∀ g, G g = some (cl (A1 t)) → Pr G Ax (CoS (op1 L) (A1 t) (lett (A1 t) g) (fI_ K L r) ⊃ᶠ (rat g f ≡ᶠ C))) : Pr G Ax (IIo K L r f ≡ᶠ C) :=
  .mp (vO_all (Ax := Ax) (lawful1 (Ax := Ax) L) (lawful2 (Ax := Ax) K L) (fnI_ K L) hr) (iotaS_put (Ax := Ax) (lawful1 (Ax := Ax) L) (ty_vO (lawful1 (Ax := Ax) L) (lawful2 (Ax := Ax) K L) (fnI_ (Ax := Ax) K L).ty hr) (ty_fI_ K L hr) (F0.red PrA.pa (ty_fI_ K L hr)) hf oC e)
theorem putC {f C : RF} (hf : TY G (rpush (cl (A2 t s)) rnil) f) (oC : OK G C) (e : ∀ g, G g = some (cl (A2 t s)) → Pr G Ax (CoS (op2 L K) (A2 t s) (lett (A2 t s) g) (fC_ K L r) ⊃ᶠ (rat g f ≡ᶠ C))) : Pr G Ax (CCo K L r f ≡ᶠ C) :=
  .mp (vO_all (Ax := Ax) (lawful2 (Ax := Ax) L K) (lawful2 (Ax := Ax) K L) (fnC_ K L) hr) (iotaS_put (Ax := Ax) (lawful2 (Ax := Ax) L K) (ty_vO (lawful2 (Ax := Ax) L K) (lawful2 (Ax := Ax) K L) (fnC_ (Ax := Ax) K L).ty hr) (ty_fC_ K L hr) (F0.red PrA.pa (ty_fC_ K L hr)) hf oC e)
/-- D‘R = λ .≡. x̂{(∃y) . xRy} = λ. -/
theorem DD_eq {q : RF} (hq : TY G (rpush s rnil) q) : Pr G Ax (DDis K L r q ≡ᶠ eq1 K (fD_ K L r) q) :=
  putS_eq (lawful1 (Ax := Ax) K) (ty_vO (lawful1 (Ax := Ax) K) (lawful2 (Ax := Ax) K L) (fnD_ (Ax := Ax) K L).ty hr) (ty_fD_ K L hr) (F0.red PrA.pa (ty_fD_ K L hr)) (vO_all (lawful1 (Ax := Ax) K) (lawful2 (Ax := Ax) K L) (fnD_ K L) hr) hq
theorem II_eq {q : RF} (hq : TY G (rpush t rnil) q) : Pr G Ax (IIis K L r q ≡ᶠ eq1 L (fI_ K L r) q) :=
  putS_eq (lawful1 (Ax := Ax) L) (ty_vO (lawful1 (Ax := Ax) L) (lawful2 (Ax := Ax) K L) (fnI_ (Ax := Ax) K L).ty hr) (ty_fI_ K L hr) (F0.red PrA.pa (ty_fI_ K L hr)) (vO_all (lawful1 (Ax := Ax) L) (lawful2 (Ax := Ax) K L) (fnI_ K L) hr) hq
end Dom
end M3

#print axioms M3.isRv
#print axioms M3.isRv_eq
#print axioms M3.isRv_sub
#print axioms M3.q_swapB
#print axioms M3.ty_isRv
#print axioms M3.Fnc
#print axioms M3.vO
#print axioms M3.ty_vO
#print axioms M3.open_vO
#print axioms M3.vO_3
#print axioms M3.vO_all
#print axioms M3.vO_11
#print axioms M3.fD_
#print axioms M3.fI_
#print axioms M3.fC_
#print axioms M3.pD
#print axioms M3.pI
#print axioms M3.pC
#print axioms M3.ty_fD_
#print axioms M3.ty_fI_
#print axioms M3.ty_fC_
#print axioms M3.open_Rv
#print axioms M3.Rv_g
#print axioms M3.at_pD
#print axioms M3.at_pI
#print axioms M3.at_pC
#print axioms M3.coS2_E
#print axioms M3.ok_coS2
#print axioms M3.coS_ofAll
#print axioms M3.fnD_
#print axioms M3.fnI_
#print axioms M3.fnC_
#print axioms M3.DDo
#print axioms M3.IIo
#print axioms M3.CCo
#print axioms M3.DDis
#print axioms M3.IIis
#print axioms M3.kD11
#print axioms M3.kI11
#print axioms M3.kC12
#print axioms M3.putD
#print axioms M3.putI
#print axioms M3.putC
#print axioms M3.DD_eq
#print axioms M3.II_eq
