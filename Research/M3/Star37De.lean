import Research.M3.Star37Kd
/-
∗37 · Tools: descriptions R‘y whose terms may be classes. ∗14, ∗30 and ∗34·41·42 at both kinds.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

p, q, r are "xRy", "yQz", "xSz" as functions of two arguments, the first being the variable 1 and the second the variable 0.

  `DV K p ψ`   ψ(R‘y), as a function of y: ∗30·01, ∗14·01
  `EV K p`     E!R‘y, ∗14·02
  `eqV K p`    x = R‘y, of x and y
  `DDV K p q`  R‘y = S‘y, of y
  `cmp L p q`  xR(Q‘z), of x and z; so `EV K (cmp L p q)` is E!R‘Q‘z, ∗30·02
  `prd p q`    x(R | Q)z, ∗34·1
  `Val K p g y`  xRy .≡ₓ. x = g
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d s t u : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-- "ux .≡ₓ. x = c", c the loose variable. -/
abbrev the (K : Kd s) (w : RF) : RF := .all s (.iff (lift1 w) (eqv K))
theorem the_tm (a : RTy) [Prd a] (w : RF) : the (.tm a) w = isThe a w := rfl
theorem the_cs (a : RTy) [Prd a] (w : RF) : the (.cs a) w = IsVS id (A1 a) w := rfl
def DV (K : Kd s) (p ψ : RF) : RF := .ex s (.conj (the K (exch p)) ψ)
def EV (K : Kd s) (p : RF) : RF := .ex s (the K (exch p))
def eqV (K : Kd s) (p : RF) : RF := .ex s (.conj (the K (exch p)) ((eqv K)⟪bound 0, bound 2⟫))
def DDV (K : Kd s) (p q : RF) : RF := .ex s (.conj (the K (exch p)) (.ex s (.conj (the K (q⟪bound 0, bound 2⟫)) ((eqv K)⟪bound 0, bound 1⟫))))
def cmp (L : Kd t) (p q : RF) : RF := .ex t (.conj (the L (exch q)) (p⟪bound 2, bound 0⟫))
def prd (t : RTy) (p q : RF) : RF := .ex t (.conj (p⟪bound 2, bound 0⟫) (exch q))
def Val (K : Kd s) (p : RF) (g y : Nat) : RF := .all s (.iff (rat y p) (atx g (eqv K)))

section Open
variable {p q w ψ : RF} [Prd s] [Prd t] [Prd u]
omit [Prd s] in
theorem open_the (K : Kd s) (w : RF) (g : Nat) : rat g (the K w) = .all s (.iff w (atx g (eqv K))) := by
  show RF.all s (.iff (rapply _ (lift1 w)) _) = _; rw [open_lift1]
omit [Prd s] in
theorem act_the (K : Kd s) {f : Action} (n : ∀ z, f.name z = free z) (w : RF) : rapply (under f) (the K w) = the K (rapply (under f) w) := by
  show RF.all s (.iff (rapply _ (lift1 w)) (rapply _ (eqv K))) = _
  rw [lift1_under, fix2 (a := s) (b := s) (G := fun _ => none) (ty_eqv K rnil) (fun z => by show liftT (liftT (f.name z)) = _; rw [n]; rfl) rfl rfl]
omit [Prd s] in
theorem at_DV (K : Kd s) (hψ : TY G (rpush s rnil) ψ) (y : Nat) : rat y (DV K p ψ) = .ex s (.conj (the K (rat y p)) ψ) := by
  show RF.ex s (.conj (rapply _ (the K _)) (rapply _ ψ)) = _
  rw [act_the K (fun _ => rfl), fix1 hψ (fun _ => rfl) rfl, show rapply (under (openA (free y))) (exch p) = rat y p from exch_at (a := s) p y]
omit [Prd s] in
theorem at_EV (K : Kd s) (p : RF) (y : Nat) : rat y (EV K p) = .ex s (the K (rat y p)) := by
  show RF.ex s (rapply _ (the K _)) = _
  rw [act_the K (fun _ => rfl), show rapply (under (openA (free y))) (exch p) = rat y p from exch_at (a := s) p y]
omit [Prd s] in
theorem Val_eq (K : Kd s) (p : RF) (g y : Nat) : rat g (the K (rat y p)) = Val K p g y := open_the K _ g
omit [Prd s] in
omit [Prd t] in
theorem at_eqV (K : Kd s) {p : RF} (hp : TY G (pushN (A2 s t) rnil) p) (x y : Nat) : rat2 x y (eqV K p) = .ex s (.conj (the K (rat y p)) ((eqv K)⟪bound 0, free x⟫)) := by
  show RF.ex s (.conj (rapply _ (rapply _ (the K _))) (rapply _ (rapply _ _))) = _
  rw [act_the K (fun _ => rfl), act_the K (fun _ => rfl), put2_act (fun _ => rfl), put2_act (fun _ => rfl), exch_put hp, put2_act (fun _ => rfl), put2_act (fun _ => rfl), show rat y p = _ from act2 hp fun _ => rfl]
  rfl
omit [Prd s] in
omit [Prd t] in
theorem at_DDV (K : Kd s) {p q : RF} (hq : TY G (pushN (A2 s t) rnil) q) (y : Nat) : rat y (DDV K p q) = .ex s (.conj (the K (rat y p)) (.ex s (.conj (the K (rat y q)) ((eqv K)⟪bound 0, bound 1⟫)))) := by
  show RF.ex s (.conj (rapply _ (the K _)) (.ex s (.conj (rapply _ (the K _)) (rapply _ _)))) = _
  rw [act_the K (fun _ => rfl), act_the K (fun _ => rfl), put2_act (fun _ => rfl), put2_act (fun _ => rfl), show rapply (under (openA (free y))) (exch p) = rat y p from exch_at (a := s) p y, show rat y q = _ from act2 hq fun _ => rfl]
  rfl
omit [Prd t] in
omit [Prd s] [Prd u] in
theorem at_cmp (L : Kd t) {p q : RF} (hp : TY G (pushN (A2 s t) rnil) p) (hq : TY G (pushN (A2 t u) rnil) q) (x z : Nat) : rat2 x z (cmp L p q) = .ex t (.conj (the L (rat z q)) (atx x p)) := by
  show RF.ex t (.conj (rapply _ (rapply _ (the L _))) (rapply _ (rapply _ _))) = _
  rw [act_the L (fun _ => rfl), act_the L (fun _ => rfl), put2_act (fun _ => rfl), put2_act (fun _ => rfl), exch_put hq, put2_act (fun _ => rfl), put2_act (fun _ => rfl), show rat z q = _ from act2 hq fun _ => rfl, show atx x p = _ from act2 hp fun _ => rfl]
  rfl
omit [Prd s] [Prd t] [Prd u] in
theorem at_prd {p q : RF} (hp : TY G (pushN (A2 s t) rnil) p) (hq : TY G (pushN (A2 t u) rnil) q) (x z : Nat) : rat2 x z (prd t p q) = .ex t (.conj (atx x p) (rat z q)) := by
  show RF.ex t (.conj (rapply _ (rapply _ _)) (rapply _ (rapply _ _))) = _
  rw [put2_act (fun _ => rfl), put2_act (fun _ => rfl), exch_put hq, put2_act (fun _ => rfl), put2_act (fun _ => rfl), show rat z q = _ from act2 hq fun _ => rfl, show atx x p = _ from act2 hp fun _ => rfl]
  rfl
/-! Types -/
theorem ty_the (K : Kd s) {B : RCtx} (hw : TY G (rpush s B) w) : TY G (rpush s B) (the K w) := have t1 := q_lift hw s; have t2 := ty_eqv (G := G) K B; ⟨Prd.pr, ⟨t1, t2⟩, t2, t1⟩
variable (hp : TY G (pushN (A2 s t) rnil) p)
include hp
omit [Prd s] [Prd t] in
theorem ty_ex2 : TY G (rpush s (rpush t rnil)) (exch p) := q_swap hp
omit [Prd t] in
theorem ty_DV (K : Kd s) (hψ : TY G (rpush s rnil) ψ) : TY G (rpush t rnil) (DV K p ψ) := ⟨Prd.pr, ty_the K (q_swap hp), q_more hψ _⟩
omit [Prd t] in
theorem ty_EV (K : Kd s) : TY G (rpush t rnil) (EV K p) := ⟨Prd.pr, ty_the K (q_swap hp)⟩
omit [Prd t] in
theorem ty_eqV (K : Kd s) : TY G (pushN (A2 s t) rnil) (eqV K p) := by
  refine ⟨Prd.pr, ty_the K ?_, ty_put2 (a := s) (b := s) (ty_eqv K rnil) (.idx rfl) (.idx rfl)⟩
  rw [exch_put hp]; exact ty_put2 hp (.idx rfl) (.idx rfl)
omit [Prd t] in
theorem ty_DDV (K : Kd s) (hq : TY G (pushN (A2 s t) rnil) q) : TY G (rpush t rnil) (DDV K p q) :=
  ⟨Prd.pr, ty_the K (q_swap hp), Prd.pr, ty_the K (ty_put2 hq (.idx rfl) (.idx rfl)), ty_put2 (a := s) (b := s) (ty_eqv K rnil) (.idx rfl) (.idx rfl)⟩
omit [Prd s] [Prd u] in
theorem ty_cmp (L : Kd t) (hq : TY G (pushN (A2 t u) rnil) q) : TY G (pushN (A2 s u) rnil) (cmp L p q) := by
  refine ⟨Prd.pr, ty_the L ?_, ty_put2 hp (.idx rfl) (.idx rfl)⟩
  rw [exch_put hq]; exact ty_put2 hq (.idx rfl) (.idx rfl)
omit [Prd s] [Prd u] in
theorem ty_prd (hq : TY G (pushN (A2 t u) rnil) q) : TY G (pushN (A2 s u) rnil) (prd t p q) := by
  refine ⟨Prd.pr, ty_put2 hp (.idx rfl) (.idx rfl), ?_⟩
  rw [exch_put hq]; exact ty_put2 hq (.idx rfl) (.idx rfl)
end Open

/-! ## 1. ∗14 -/

section Laws
variable [F0 : Red12 G Ax] [Prd s] [Prd t] [Prd u] {p q r ψ C : RF} {x x' y z g h : Nat}
omit [Prd s] [Prd t] in
theorem ty_at2 (hp : TY G (pushN (A2 s t) rnil) p) (hy : G y = some t) : TY G (rpush s rnil) (rat y p) := qtyped_apply (open_maps hy) hp
omit [Prd s] in
theorem ty_eqg (K : Kd s) (hg : G g = some s) : TY G (rpush s rnil) (atx g (eqv K)) := q_at (ty_eqv K _) hg
omit [Prd s] [Prd t] in
theorem ty_Val (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hg : G g = some s) (hy : G y = some t) : TY G (rpush s rnil) (rat y p ≡ᶠ atx g (eqv K)) :=
  have t1 := ty_at2 hp hy; have t2 := ty_eqg K hg; ⟨⟨t1, t2⟩, t2, t1⟩
omit [Prd t] in
theorem ok_Val (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hg : G g = some s) (hy : G y = some t) : OK G (Val K p g y) := ⟨Prd.pr, ty_Val K hp hg hy⟩
omit [Prd t] in
omit F0 in
theorem V_at (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hg : G g = some s) (hy : G y = some t) (hx : G x = some s) : Pr G Ax (Val K p g y ⊃ᶠ (rat2 x y p ≡ᶠ Eqn K x g)) := by
  have i : Pr G Ax (Val K p g y ⊃ᶠ (rat x (rat y p) ≡ᶠ Eqn K x g)) := QTrace.inst (Ax := Ax) hx (ty_Val K hp hg hy) Prd.pr
  rwa [open_swap] at i
omit [Prd t] in
theorem V_I (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hg : G g = some s) (hy : G y = some t) (oC : OK G C) (k : ∀ x, G x = some s → Pr G Ax (C ⊃ᶠ (rat2 x y p ≡ᶠ Eqn K x g))) : Pr G Ax (C ⊃ᶠ Val K p g y) :=
  genC F0.rich Prd.pr oC (ty_Val K hp hg hy) fun x hx => by
    show Pr G Ax (C ⊃ᶠ (rat x (rat y p) ≡ᶠ Eqn K x g)); rw [open_swap]; exact k x hx
omit [Prd t] in
/-- The value is itself one: gRy. -/
theorem V_mem (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hg : G g = some s) (hy : G y = some t) : Pr G Ax (Val K p g y ⊃ᶠ rat2 g y p) := by5 F0.cc [V_at (Ax := Ax) K hp hg hy hg, Eqn_refl (Ax := Ax) K hg]
omit [Prd t] in
/-- From "there is a value" to C. -/
theorem EV_E (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hy : G y = some t) (oC : OK G C) (k : ∀ g, G g = some s → Pr G Ax (Val K p g y ⊃ᶠ C)) : Pr G Ax (rat y (EV K p) ⊃ᶠ C) := by
  rw [at_EV]; exact exE F0.rich Prd.pr oC (ty_the K (ty_at2 hp hy)) fun g hg => by rw [Val_eq]; exact k g hg
omit [Prd t] in
omit F0 in
theorem EV_I (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hy : G y = some t) (hg : G g = some s) : Pr G Ax (Val K p g y ⊃ᶠ rat y (EV K p)) := by
  have i := QTrace.exI (Ax := Ax) hg (ty_the K (ty_at2 hp hy)) Prd.pr
  rwa [Val_eq, ← at_EV] at i
omit [Prd t] in
/-- **∗14·15**, at the kinds: if R‘y is g, ψ(R‘y) is ψg. -/
theorem V_DV (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hψ : TY G (rpush s rnil) ψ) (e : Exl G Ax K ψ) (hy : G y = some t) (hg : G g = some s) : Pr G Ax (Val K p g y ⊃ᶠ (rat y (DV K p ψ) ≡ᶠ rat g ψ)) := by
  have o1 := ok_Val K hp hg hy; have o2 := qrat_ok hg hψ
  have ty0 : TY G (rpush s rnil) (the K (rat y p) ⋏ ψ) := ⟨ty_the K (ty_at2 hp hy), hψ⟩
  have i := QTrace.exI (Ax := Ax) hg ty0 Prd.pr
  change Pr G Ax (rat g (the K (rat y p)) ⋏ rat g ψ ⊃ᶠ _) at i
  rw [Val_eq] at i
  have j : Pr G Ax (.ex s (the K (rat y p) ⋏ ψ) ⊃ᶠ (Val K p g y ⊃ᶠ rat g ψ)) := exE F0.rich Prd.pr ⟨o1, o2⟩ ty0 fun h hh => by
    show Pr G Ax (rat h (the K (rat y p)) ⋏ rat h ψ ⊃ᶠ _); rw [Val_eq]
    exact by5 F0.cc [V_mem (Ax := Ax) K hp hh hy, V_at (Ax := Ax) K hp hg hy hh, e h g hh hg]
  rw [at_DV K hψ]
  exact by5 F0.cc [i, j]
omit [Prd t] in
theorem DV_E (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hψ : TY G (rpush s rnil) ψ) (hy : G y = some t) (oC : OK G C) (k : ∀ g, G g = some s → Pr G Ax (Val K p g y ⋏ rat g ψ ⊃ᶠ C)) : Pr G Ax (rat y (DV K p ψ) ⊃ᶠ C) := by
  rw [at_DV K hψ]; exact exE F0.rich Prd.pr oC (u := the K (rat y p) ⋏ ψ) ⟨ty_the K (ty_at2 hp hy), hψ⟩ fun g hg => by
    show Pr G Ax (rat g (the K (rat y p)) ⋏ rat g ψ ⊃ᶠ _); rw [Val_eq]; exact k g hg
omit [Prd t] in
/-- **∗14·21**: ψ(R‘y) .⊃. E!R‘y. -/
theorem k14_21 (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hψ : TY G (rpush s rnil) ψ) (hy : G y = some t) : Pr G Ax (rat y (DV K p ψ) ⊃ᶠ rat y (EV K p)) :=
  DV_E K hp hψ hy (qrat_ok hy (ty_EV hp K)) fun g hg => by
    have o := qrat_ok hg hψ; exact by5 F0.cc [EV_I (Ax := Ax) K hp hy hg]
omit [Prd s] in
theorem Exl_eqx (K : Kd s) (hx : G x = some s) : Exl G Ax K ((eqv K)⟪bound 0, free x⟫) ∧ TY G (rpush s rnil) ((eqv K)⟪bound 0, free x⟫) ∧ ∀ g, rat g ((eqv K)⟪bound 0, free x⟫) = Eqn K x g := by
  have e : ∀ g, rat g ((eqv K)⟪bound 0, free x⟫) = Eqn K x g := fun g => by
    show _ = rat2 g x (eqv K); rw [rat22 (G := G) (a := s) (b := s) (ty_eqv K rnil)]; exact put2_act (s := openA (free g)) fun _ => rfl
  refine ⟨fun g h hg hh => ?_, ty_put2 (a := s) (b := s) (ty_eqv K rnil) (.idx rfl) (.var hx), e⟩
  rw [e, e]; exact by5 F0.cc [Eqn_trans (Ax := Ax) K hx hg hh]
omit [Prd t] in
/-- If R‘y is g, "x = R‘y" is "x = g". -/
theorem V_eqV (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hx : G x = some s) (hy : G y = some t) (hg : G g = some s) : Pr G Ax (Val K p g y ⊃ᶠ (rat2 x y (eqV K p) ≡ᶠ Eqn K x g)) := by
  have E := Exl_eqx (Ax := Ax) K hx
  have k := V_DV K hp E.2.1 E.1 hy hg
  rw [at_DV K E.2.1, E.2.2] at k
  rw [at_eqV K hp]; exact k
omit [Prd t] in
/-- **∗30·4**: E!R‘y .⊃: x = R‘y .≡. xRy. -/
theorem k30_4 (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hx : G x = some s) (hy : G y = some t) : Pr G Ax (rat y (EV K p) ⊃ᶠ (rat2 x y (eqV K p) ≡ᶠ rat2 x y p)) := by
  have o1 := ok2 (ty_eqV hp K) hx hy; have o2 := ok2 hp hx hy
  exact EV_E K hp hy ⟨⟨o1, o2⟩, o2, o1⟩ fun g hg => by5 F0.cc [V_eqV (Ax := Ax) K hp hx hy hg, V_at (Ax := Ax) K hp hg hy hx]
omit [Prd s] [Prd t] in
theorem ty_30_33 (hp : TY G (pushN (A2 s t) rnil) p) (hψ : TY G (rpush s rnil) ψ) (hy : G y = some t) : TY G (rpush s rnil) (rat y p ⊃ᶠ ψ) ∧ TY G (rpush s rnil) (rat y p ⋏ ψ) := ⟨⟨ty_at2 hp hy, hψ⟩, ty_at2 hp hy, hψ⟩
omit [Prd t] in
/-- **∗30·33**: E!R‘y .⊃:. ψ(R‘y) .≡: xRy .⊃ₓ. ψx; -/
theorem k30_33 (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hψ : TY G (rpush s rnil) ψ) (e : Exl G Ax K ψ) (hy : G y = some t) : Pr G Ax (rat y (EV K p) ⊃ᶠ (rat y (DV K p ψ) ≡ᶠ .all s (rat y p ⊃ᶠ ψ))) := by
  have t1 := (ty_30_33 hp hψ hy).1
  have o1 := qrat_ok hy (ty_DV hp K hψ); have o2 : OK G (.all s (rat y p ⊃ᶠ ψ)) := ⟨Prd.pr, t1⟩
  refine EV_E K hp hy ⟨⟨o1, o2⟩, o2, o1⟩ fun g hg => ?_
  have og := qrat_ok hg hψ; have oV := ok_Val K hp hg hy
  have i : Pr G Ax (.all s (rat y p ⊃ᶠ ψ) ⊃ᶠ (rat g (rat y p) ⊃ᶠ rat g ψ)) := QTrace.inst (Ax := Ax) hg t1 Prd.pr
  rw [open_swap] at i
  have j : Pr G Ax (Val K p g y ⋏ rat g ψ ⊃ᶠ .all s (rat y p ⊃ᶠ ψ)) := genC F0.rich Prd.pr ⟨oV, og⟩ t1 fun x hx => by
    show Pr G Ax (_ ⊃ᶠ (rat x (rat y p) ⊃ᶠ rat x ψ)); rw [open_swap]
    exact by5 F0.cc [V_at (Ax := Ax) K hp hg hy hx, e g x hg hx, Eqn_symm (Ax := Ax) K hx hg]
  exact by5 F0.cc [V_DV K hp hψ e hy hg, V_mem (Ax := Ax) K hp hg hy, i, j]
omit [Prd t] in
/-- and … .≡. (∃x) . xRy . ψx. -/
theorem k30_33' (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hψ : TY G (rpush s rnil) ψ) (e : Exl G Ax K ψ) (hy : G y = some t) : Pr G Ax (rat y (EV K p) ⊃ᶠ (rat y (DV K p ψ) ≡ᶠ .ex s (rat y p ⋏ ψ))) := by
  have t1 := (ty_30_33 hp hψ hy).2
  have o1 := qrat_ok hy (ty_DV hp K hψ); have o2 : OK G (.ex s (rat y p ⋏ ψ)) := ⟨Prd.pr, t1⟩
  refine EV_E K hp hy ⟨⟨o1, o2⟩, o2, o1⟩ fun g hg => ?_
  have og := qrat_ok hg hψ; have oV := ok_Val K hp hg hy
  have i : Pr G Ax (rat g (rat y p) ⋏ rat g ψ ⊃ᶠ .ex s (rat y p ⋏ ψ)) := QTrace.exI (Ax := Ax) hg t1 Prd.pr
  rw [open_swap] at i
  have j : Pr G Ax (.ex s (rat y p ⋏ ψ) ⊃ᶠ (Val K p g y ⊃ᶠ rat g ψ)) := exE F0.rich Prd.pr ⟨oV, og⟩ t1 fun x hx => by
    show Pr G Ax (rat x (rat y p) ⋏ rat x ψ ⊃ᶠ _); rw [open_swap]
    exact by5 F0.cc [V_at (Ax := Ax) K hp hg hy hx, e x g hx hg]
  exact by5 F0.cc [V_DV K hp hψ e hy hg, V_mem (Ax := Ax) K hp hg hy, i, j]
omit [Prd t] in
/-- **∗30·21**: E!R‘y .⊃: xRy . x′Ry .⊃. x = x′. -/
theorem k30_21 (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hx : G x = some s) (hx' : G x' = some s) (hy : G y = some t) : Pr G Ax (rat y (EV K p) ⊃ᶠ (rat2 x y p ⋏ rat2 x' y p ⊃ᶠ Eqn K x x')) := by
  have o1 := ok2 hp hx hy; have o2 := ok2 hp hx' hy; have o3 := ok_Eqn K hx hx'
  exact EV_E K hp hy ⟨⟨o1, o2⟩, o3⟩ fun g hg => by5 F0.cc [V_at (Ax := Ax) K hp hg hy hx, V_at (Ax := Ax) K hp hg hy hx', Eqn_symm (Ax := Ax) K hx' hg, Eqn_trans (Ax := Ax) K hx hg hx']

omit [Prd t] in
/-- If R‘y is g, "R‘y = S‘y" is "S‘y is g". -/
theorem V_ext (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hg : G g = some s) (hh : G h = some s) (hy : G y = some t) : Pr G Ax (Eqn K g h ⊃ᶠ (Val K p g y ⊃ᶠ Val K p h y)) := by
  have o1 := ok_Eqn K hg hh; have o2 := ok_Val K hp hg hy
  have k : Pr G Ax (Eqn K g h ⋏ Val K p g y ⊃ᶠ Val K p h y) := V_I K hp hh hy ⟨o1, o2⟩ fun x hx => by5 F0.cc [V_at (Ax := Ax) K hp hg hy hx, Eqn_trans (Ax := Ax) K hx hg hh, Eqn_trans (Ax := Ax) K hx hh hg, Eqn_symm (Ax := Ax) K hg hh]
  exact by5 F0.cc [k]
omit [Prd t] in
theorem V_DDV (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hq : TY G (pushN (A2 s t) rnil) q) (hy : G y = some t) (hg : G g = some s) : Pr G Ax (Val K p g y ⊃ᶠ (rat y (DDV K p q) ≡ᶠ Val K q g y)) := by
  have o1 := ok_Val K hp hg hy; have o2 := ok_Val K hq hg hy
  have tb : ∀ {B}, TY G (rpush s (rpush s B)) ((eqv K)⟪bound 0, bound 1⟫) := ty_put2 (a := s) (b := s) (ty_eqv K rnil) (.idx rfl) (.idx rfl)
  have tq : TY G (rpush s (rpush s rnil)) (the K (rat y q) ⋏ (eqv K)⟪bound 0, bound 1⟫) := ⟨ty_the K (q_more (ty_at2 hq hy) _), tb⟩
  have ty1 : TY G (rpush s rnil) (the K (rat y p) ⋏ .ex s (the K (rat y q) ⋏ (eqv K)⟪bound 0, bound 1⟫)) := ⟨ty_the K (ty_at2 hp hy), Prd.pr, tq⟩
  have e1 : ∀ h k, rat k (rapply (under (openA (free h))) (the K (rat y q) ⋏ (eqv K)⟪bound 0, bound 1⟫)) = (Val K q k y ⋏ Eqn K h k) := fun h k => by
    show (rat k (rapply _ (the K (rat y q))) ⋏ rat k (rapply _ ((eqv K)⟪bound 0, bound 1⟫))) = _
    rw [act_the K (fun _ => rfl), fix1 (ty_at2 hq hy) (fun _ => rfl) rfl, Val_eq, put2_act (fun _ => rfl)]
    exact congrArg (RF.conj (Val K q k y)) ((put2_act (s := openA (free k)) fun _ => rfl).trans (rat22 (G := G) (a := s) (b := s) (ty_eqv K rnil) k h).symm)
  rw [at_DDV K hq]
  have i := QTrace.exI (Ax := Ax) hg ty1 Prd.pr
  change Pr G Ax (rat g (the K (rat y p)) ⋏ .ex s (rapply (under (openA (free g))) (the K (rat y q) ⋏ (eqv K)⟪bound 0, bound 1⟫)) ⊃ᶠ _) at i
  rw [Val_eq] at i
  have i' := QTrace.exI (Ax := Ax) hg (q_at (b := s) (a := s) (B := rnil) tq hg) Prd.pr
  rw [e1] at i'
  have j : Pr G Ax (.ex s (the K (rat y p) ⋏ .ex s (the K (rat y q) ⋏ (eqv K)⟪bound 0, bound 1⟫)) ⊃ᶠ (Val K p g y ⊃ᶠ Val K q g y)) := exE F0.rich Prd.pr ⟨o1, o2⟩ ty1 fun h hh => by
    show Pr G Ax (rat h (the K (rat y p)) ⋏ .ex s (rapply (under (openA (free h))) (the K (rat y q) ⋏ (eqv K)⟪bound 0, bound 1⟫)) ⊃ᶠ _)
    rw [Val_eq]
    have oh := ok_Val K hp hh hy
    have j' := exE (Ax := Ax) F0.rich Prd.pr (C := Val K p h y ⊃ᶠ (Val K p g y ⊃ᶠ Val K q g y)) ⟨oh, o1, o2⟩ (q_at (b := s) (a := s) (B := rnil) tq hh) fun k hk => by
      rw [e1]
      exact by5 F0.cc [V_mem (Ax := Ax) K hp hh hy, V_at (Ax := Ax) K hp hg hy hh, Eqn_symm (Ax := Ax) K hh hk, Eqn_trans (Ax := Ax) K hk hh hg, V_ext (Ax := Ax) K hq hk hg hy]
    exact by5 F0.cc [j']
  exact by5 F0.cc [i, i', j, Eqn_refl (Ax := Ax) K hg]
omit [Prd t] in
theorem DDV_E (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hq : TY G (pushN (A2 s t) rnil) q) (hy : G y = some t) (oC : OK G C) (k : ∀ g, G g = some s → Pr G Ax (Val K p g y ⋏ Val K q g y ⊃ᶠ C)) : Pr G Ax (rat y (DDV K p q) ⊃ᶠ C) := by
  have oD := qrat_ok hy (ty_DDV hp K hq)
  have k1 : Pr G Ax (rat y (DDV K p q) ⊃ᶠ rat y (EV K p)) := by
    have oE := qrat_ok hy (ty_EV hp K)
    have tb : TY G (rpush s (rpush s rnil)) ((eqv K)⟪bound 0, bound 1⟫) := ty_put2 (a := s) (b := s) (ty_eqv K rnil) (.idx rfl) (.idx rfl)
    have tx : TY G (rpush s rnil) (.ex s (the K (rat y q) ⋏ (eqv K)⟪bound 0, bound 1⟫)) := ⟨Prd.pr, ty_the K (q_more (ty_at2 hq hy) _), tb⟩
    rw [at_DDV K hq, ← at_DV K tx (p := p)]; exact k14_21 K hp tx hy
  have k2 := EV_E (Ax := Ax) K hp hy (C := rat y (DDV K p q) ⊃ᶠ C) ⟨oD, oC⟩ fun g hg => by5 F0.cc [V_DDV (Ax := Ax) K hp hq hy hg, k g hg]
  exact by5 F0.cc [k1, k2]
omit [Prd t] in
/-- **∗14·21** at R‘y = S‘y: E!R‘y and E!S‘y. -/
theorem k14_21d (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hq : TY G (pushN (A2 s t) rnil) q) (hy : G y = some t) : Pr G Ax (rat y (DDV K p q) ⊃ᶠ rat y (EV K p) ⋏ rat y (EV K q)) := by
  have o1 := qrat_ok hy (ty_EV hp K); have o2 := qrat_ok hy (ty_EV hq K)
  exact DDV_E K hp hq hy ⟨o1, o2⟩ fun g hg => by5 F0.cc [EV_I (Ax := Ax) K hp hy hg, EV_I (Ax := Ax) K hq hy hg]
omit [Prd t] in
/-- **∗14·142**: R‘y = S‘y .⊃: x = R‘y .≡. x = S‘y. -/
theorem k14_142 (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hq : TY G (pushN (A2 s t) rnil) q) (hx : G x = some s) (hy : G y = some t) : Pr G Ax (rat y (DDV K p q) ⊃ᶠ (rat2 x y (eqV K p) ≡ᶠ rat2 x y (eqV K q))) := by
  have o1 := ok2 (ty_eqV hp K) hx hy; have o2 := ok2 (ty_eqV hq K) hx hy
  exact DDV_E K hp hq hy ⟨⟨o1, o2⟩, o2, o1⟩ fun g hg => by5 F0.cc [V_eqV (Ax := Ax) K hp hx hy hg, V_eqV (Ax := Ax) K hq hx hy hg]
omit [Prd t] in
/-- **∗14·131**: R‘y = S‘y .⊃. S‘y = R‘y. -/
theorem k14_131 (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hq : TY G (pushN (A2 s t) rnil) q) (hy : G y = some t) : Pr G Ax (rat y (DDV K p q) ⊃ᶠ rat y (DDV K q p)) :=
  DDV_E K hp hq hy (qrat_ok hy (ty_DDV hq K hp)) fun g hg => by5 F0.cc [V_DDV (Ax := Ax) K hq hp hy hg]
omit [Prd t] in
/-- **∗14·144**: R‘y = S‘y . S‘y = T‘y .⊃. R‘y = T‘y. -/
theorem k14_144 (K : Kd s) (hp : TY G (pushN (A2 s t) rnil) p) (hq : TY G (pushN (A2 s t) rnil) q) (hr : TY G (pushN (A2 s t) rnil) r) (hy : G y = some t) : Pr G Ax (rat y (DDV K p q) ⋏ rat y (DDV K q r) ⊃ᶠ rat y (DDV K p r)) := by
  have o1 := qrat_ok hy (ty_DDV hq K hr); have o2 := qrat_ok hy (ty_DDV hp K hr)
  have k := DDV_E (Ax := Ax) K hp hq hy (C := rat y (DDV K q r) ⊃ᶠ rat y (DDV K p r)) ⟨o1, o2⟩ fun g hg => by5 F0.cc [V_DDV (Ax := Ax) K hq hr hy hg, V_DDV (Ax := Ax) K hp hr hy hg]
  exact by5 F0.cc [k]

/-! ## 2. ∗34·1 ·41 ·42 -/
omit [Prd s] [Prd u] in
theorem cmp_V (L : Kd t) (hp : TY G (pushN (A2 s t) rnil) p) (e : ∀ y y', G y = some t → G y' = some t → Pr G Ax (Eqn L y y' ⊃ᶠ (rat2 x y p ⊃ᶠ rat2 x y' p))) (hq : TY G (pushN (A2 t u) rnil) q) (hx : G x = some s) (hz : G z = some u) (hh : G h = some t) :
    Pr G Ax (Val L q h z ⊃ᶠ ((rat2 x z (cmp L p q) ≡ᶠ rat2 x h p) ⋏ (rat2 x z (prd t p q) ≡ᶠ rat2 x h p))) := by
  have k1 := V_DV (Ax := Ax) L hq (q_at hp hx) e hz hh
  rw [at_DV L (q_at hp hx), ← at_cmp L hp hq x z] at k1
  have ty1 : TY G (rpush t rnil) (atx x p ⋏ rat z q) := ⟨q_at hp hx, ty_at2 hq hz⟩
  have o1 := ok_Val L hq hh hz; have o2 := ok2 hp hx hh
  have i := QTrace.exI (Ax := Ax) hh ty1 Prd.pr
  change Pr G Ax (rat2 x h p ⋏ rat h (rat z q) ⊃ᶠ _) at i
  rw [open_swap] at i
  have j : Pr G Ax (.ex t (atx x p ⋏ rat z q) ⊃ᶠ (Val L q h z ⊃ᶠ rat2 x h p)) := exE F0.rich Prd.pr ⟨o1, o2⟩ ty1 fun y hy => by
    show Pr G Ax (rat2 x y p ⋏ rat y (rat z q) ⊃ᶠ _); rw [open_swap]
    exact by5 F0.cc [V_at (Ax := Ax) L hq hh hz hy, e y h hy hh]
  rw [at_prd hp hq]
  exact by5 F0.cc [k1, i, j, V_mem (Ax := Ax) L hq hh hz]
omit [Prd s] [Prd u] in
/-- x(R | Q)z and xR(Q‘z) come to the same if E!Q‘z. -/
theorem cmp_prd (L : Kd t) (hp : TY G (pushN (A2 s t) rnil) p) (e : ∀ y y', G y = some t → G y' = some t → Pr G Ax (Eqn L y y' ⊃ᶠ (rat2 x y p ⊃ᶠ rat2 x y' p))) (hq : TY G (pushN (A2 t u) rnil) q) (hx : G x = some s) (hz : G z = some u) :
    Pr G Ax (rat z (EV L q) ⊃ᶠ (rat2 x z (cmp L p q) ≡ᶠ rat2 x z (prd t p q))) := by
  have o1 := ok2 (ty_cmp hp L hq) hx hz; have o2 := ok2 (ty_prd hp hq) hx hz
  exact EV_E L hq hz ⟨⟨o1, o2⟩, o2, o1⟩ fun h hh => by5 F0.cc [cmp_V L hp e hq hx hz hh]
omit [Prd u] in
omit [Prd s] in
/-- **∗14·21** at E!P‘Q‘z: E!Q‘z. -/
theorem cmp_EV (L : Kd t) (hp : TY G (pushN (A2 s t) rnil) p) (hq : TY G (pushN (A2 t u) rnil) q) (hx : G x = some s) (hz : G z = some u) : Pr G Ax (rat2 x z (cmp L p q) ⊃ᶠ rat z (EV L q)) := by
  rw [at_cmp L hp hq, ← at_DV L (q_at hp hx) z]; exact k14_21 L hq (q_at hp hx) hz
omit [Prd u] in
/-- **∗34·41**: E!P‘Q‘z .⊃. P‘Q‘z = (P | Q)‘z. -/
theorem k34_41 (K : Kd s) (L : Kd t) (hp : TY G (pushN (A2 s t) rnil) p) (e : Exl2 G Ax K L p) (hq : TY G (pushN (A2 t u) rnil) q) (hz : G z = some u) : Pr G Ax (rat z (EV K (cmp L p q)) ⊃ᶠ rat z (DDV K (cmp L p q) (prd t p q))) := by
  have t1 := ty_cmp hp L hq; have t2 := ty_prd hp hq
  refine EV_E K t1 hz (qrat_ok hz (ty_DDV t1 K t2)) fun g hg => ?_
  have oV := ok_Val K t1 hg hz
  have k : Pr G Ax (Val K (cmp L p q) g z ⊃ᶠ Val K (prd t p q) g z) := V_I K t2 hg hz oV fun x hx =>
    by5 F0.cc [V_at (Ax := Ax) K t1 hg hz hx, V_mem (Ax := Ax) K t1 hg hz, cmp_EV (Ax := Ax) L hp hq hg hz, cmp_prd L hp (fun y y' hy hy' => e.2 x y y' hx hy hy') hq hx hz]
  exact by5 F0.cc [k, V_DDV (Ax := Ax) K t1 t2 hz hg]
omit [Prd u] in
/-- **∗34·42**: (z) . R‘z = P‘Q‘z .⊃. R = P | Q, at x and z. -/
theorem k34_42 (K : Kd s) (L : Kd t) (hp : TY G (pushN (A2 s t) rnil) p) (e : Exl2 G Ax K L p) (hq : TY G (pushN (A2 t u) rnil) q) (hr : TY G (pushN (A2 s u) rnil) r) (hx : G x = some s) (hz : G z = some u) :
    Pr G Ax (rat z (DDV K r (cmp L p q)) ⊃ᶠ (rat2 x z r ≡ᶠ rat2 x z (prd t p q))) := by
  have t1 := ty_cmp hp L hq; have t2 := ty_prd hp hq
  have o1 := ok2 hr hx hz; have o2 := ok2 t2 hx hz
  exact DDV_E K hr t1 hz ⟨⟨o1, o2⟩, o2, o1⟩ fun g hg =>
    by5 F0.cc [V_at (Ax := Ax) K hr hg hz hx, V_at (Ax := Ax) K t1 hg hz hx, V_mem (Ax := Ax) K t1 hg hz, cmp_EV (Ax := Ax) L hp hq hg hz, cmp_prd L hp (fun y y' hy hy' => e.2 x y y' hx hy hy') hq hx hz]
omit [Prd s] [Prd u] in
/-- x(P | Q)z does not depend on how x and z are given. -/
theorem prd_ext (K : Kd s) (L : Kd t) (M : Kd u) (hp : TY G (pushN (A2 s t) rnil) p) (e : Exl2 G Ax K L p) (hq : TY G (pushN (A2 t u) rnil) q) (f : Exl2 G Ax L M q) : Exl2 G Ax K M (prd t p q) := by
  have t2 := ty_prd hp hq
  have key : ∀ {x x' z z'}, G x = some s → G x' = some s → G z = some u → G z' = some u → ∀ {C : RF}, OK G C → (∀ y, G y = some t → Pr G Ax (C ⊃ᶠ (rat2 x y p ⋏ rat2 y z q ⊃ᶠ rat2 x' y p ⋏ rat2 y z' q))) → Pr G Ax (C ⊃ᶠ (rat2 x z (prd t p q) ⊃ᶠ rat2 x' z' (prd t p q))) := fun {x x' z z'} hx hx' hz hz' C oC k => by
    rw [at_prd hp hq, at_prd hp hq]
    exact ex_impC F0.rich F0.cc Prd.pr oC (u := atx x p ⋏ rat z q) (w := atx x' p ⋏ rat z' q) ⟨q_at hp hx, ty_at2 hq hz⟩ ⟨q_at hp hx', ty_at2 hq hz'⟩ fun y hy => by
      show Pr G Ax (C ⊃ᶠ (rat2 x y p ⋏ rat y (rat z q) ⊃ᶠ rat2 x' y p ⋏ rat y (rat z' q))); rw [open_swap, open_swap]; exact k y hy
  exact ⟨fun x x' z hx hx' hz => key hx hx' hz hz (ok_Eqn K hx hx') fun y hy => by have o := ok2 hq hy hz; exact by5 F0.cc [e.1 x x' y hx hx' hy],
    fun x z z' hx hz hz' => key hx hx hz hz' (ok_Eqn M hz hz') fun y hy => by have o := ok2 hp hx hy; exact by5 F0.cc [f.2 y z z' hy hz hz']⟩
end Laws
end M3

#print axioms M3.the
#print axioms M3.the_tm
#print axioms M3.the_cs
#print axioms M3.DV
#print axioms M3.EV
#print axioms M3.eqV
#print axioms M3.DDV
#print axioms M3.cmp
#print axioms M3.prd
#print axioms M3.Val
#print axioms M3.open_the
#print axioms M3.act_the
#print axioms M3.at_DV
#print axioms M3.at_EV
#print axioms M3.Val_eq
#print axioms M3.at_eqV
#print axioms M3.at_DDV
#print axioms M3.at_cmp
#print axioms M3.at_prd
#print axioms M3.ty_the
#print axioms M3.ty_ex2
#print axioms M3.ty_DV
#print axioms M3.ty_EV
#print axioms M3.ty_eqV
#print axioms M3.ty_DDV
#print axioms M3.ty_cmp
#print axioms M3.ty_prd
#print axioms M3.ty_at2
#print axioms M3.ty_eqg
#print axioms M3.ty_Val
#print axioms M3.ok_Val
#print axioms M3.V_at
#print axioms M3.V_I
#print axioms M3.V_mem
#print axioms M3.EV_E
#print axioms M3.EV_I
#print axioms M3.V_DV
#print axioms M3.DV_E
#print axioms M3.k14_21
#print axioms M3.Exl_eqx
#print axioms M3.V_eqV
#print axioms M3.k30_4
#print axioms M3.ty_30_33
#print axioms M3.k30_33
#print axioms M3.k30_33'
#print axioms M3.k30_21
#print axioms M3.V_ext
#print axioms M3.V_DDV
#print axioms M3.DDV_E
#print axioms M3.k14_21d
#print axioms M3.k14_142
#print axioms M3.k14_131
#print axioms M3.k14_144
#print axioms M3.cmp_V
#print axioms M3.cmp_prd
#print axioms M3.cmp_EV
#print axioms M3.k34_41
#print axioms M3.k34_42
#print axioms M3.prd_ext
