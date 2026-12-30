import Research.M3.Star37H
/-
∗37 · Tools: ∗21·3 for a relation of relations or classes to relations or classes, whatever the operators; D‘R, ᗡ‘R and Cnv‘R when the terms of R are classes.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

§1 is §6 of `Star32Kit.lean` with an operator `U` for the second argument too: there it was always the identity. The proofs are the same.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d s t u v : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. ∗21·3 with two operators -/
/-- [A] : [R] . p(A,R), by S for A and U for R. -/
def S2T (S U : RF → RF) (cs ds : Args) (p : RF) : RF := ClS S cs (lN cs (cv cs)) (ClS U ds (lN ds (cv ds)) (rapply keep2 p))
abbrev B2T (S U : RF → RF) (cs ds : Args) (ψ χ p : RF) : RF := ClS S cs ψ (ClS U ds (lN ds χ) p)
def MemKT (S U : RF → RF) (cs ds : Args) (p ψ χ : RF) : RF :=
  ClS (S2T S U cs ds) (A2 (cl cs) (cl ds)) p (ClS S cs (lN cs ψ) (ClS U ds (lN ds (lN ds χ)) (.atom (app (app (bound 2) (bound 1)) (bound 0)))))
theorem law_S2T {S U : RF → RF} {cs ds : Args} (L : Law S cs) (LU : Law U ds) (pc : PredicativeA cs) (pd : PredicativeA ds) : Law (S2T S U cs ds) (A2 (cl cs) (cl ds)) where
  sub s p := by
    show rapply (under (under s)) (ClS _ _ _ _) = _
    rw [apply_ClS L, apply_ClS LU, apply_lN, under_cv', apply_lN, under_cv', keep_under]; rfl
  ty h := q_ClS L pc (q_lN (cv_typed cs _) _) (q_ClS LU pd (q_lN (cv_typed ds _) _) (q_keep h _ _))
section One
variable {U : RF → RF} {ds : Args} [Pd : PrA ds] {χ f C : RF}
omit Pd in
theorem open_ClS2 (LU : Law U ds) (h : Nat) (χ f : RF) : rat h (ClS U ds (lN ds χ) f) = ClS U ds χ (rapply (under (openA (free h))) f) := by
  show rapply _ _ = _
  rw [apply_ClS LU, open_lN]
theorem clS_E [Ed : Cal G Ax ds] (L : Lawful G Ax U ds) (hC : OK G C) (hp : TY G (pushN ds rnil) χ) (hf : TY G (rpush (cl ds) rnil) f)
    (d : ∀ g, G g = some (cl ds) → Pr G Ax (.imp (.conj (CoS U ds (lett ds g) χ) (rat g f)) C)) : Pr G Ax (.imp (ClS U ds χ f) C) :=
  exE Ed.rich (cl_pred Pd.pa) hC (u := .conj (fitS U ds χ) f) ⟨q_fitS L.toLaw Pd.pa hp, hf⟩ fun g hg => by
    show Pr G Ax (.imp (.conj (rat g (fitS U ds χ)) (rat g f)) C)
    rw [open_fitS L.toLaw]; exact d g hg
theorem clS_I (L : Lawful G Ax U ds) (hp : TY G (pushN ds rnil) χ) (hf : TY G (rpush (cl ds) rnil) f) {g : Nat} (hg : G g = some (cl ds)) :
    Pr G Ax (.imp (.conj (CoS U ds (lett ds g) χ) (rat g f)) (ClS U ds χ f)) := by
  have k := QTrace.exI (Ax := Ax) hg (u := .conj (fitS U ds χ) f) ⟨q_fitS L.toLaw Pd.pa hp, hf⟩ (cl_pred Pd.pa)
  have k : Pr G Ax (.imp (.conj (rat g (fitS U ds χ)) (rat g f)) (ClS U ds χ f)) := k
  rw [open_fitS L.toLaw] at k; exact k
end One
section Both
variable {S U : RF → RF} {cs ds : Args} [Pc : PrA cs] [Pd : PrA ds] {p q ψ χ ψ' χ' : RF}
omit Pc Pd in
theorem open_S2T (L : Law S cs) (LU : Law U ds) (g h : Nat) (p : RF) : rat2 g h (S2T S U cs ds p) = B2T S U cs ds (lett cs g) (lett ds h) p := by
  show rapply (openA (free h)) (rapply (under (openA (free g))) (ClS _ _ _ _)) = _
  rw [apply_ClS L, apply_lN, open_cv, apply_ClS L, open_lN, apply_ClS LU, apply_lN, under_cv', apply_ClS LU, apply_lN, open_cv]
  refine congrArg (fun w => ClS S cs (lett cs g) (ClS U ds (lN ds (lett ds h)) w)) ?_
  rw [rapply_then (e := ⟨free, fun | 0 => bound 0 | 1 => bound 1 | i+2 => bound (i+3)⟩) (s := keep2) (d := under (under (under (openA (free g))))) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩]
  rw [rapply_then (e := ⟨free, bound⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩]
  exact rapply_same _ _ (fun _ => rfl) fun _ => rfl
section Ty
variable (L : Law S cs) (LU : Law U ds) (hψ : TY G (pushN cs rnil) ψ) (hχ : TY G (pushN ds rnil) χ) (hp : TY G (pushN (A2 (cl cs) (cl ds)) rnil) p)
include L LU hψ hχ hp
theorem ok_B2T : OK G (B2T S U cs ds ψ χ p) := q_ClS L Pc.pa hψ (q_ClS LU Pd.pa (q_lN hχ _) hp)
theorem ok_MemK2T : OK G (MemKT S U cs ds p ψ χ) :=
  q_ClS (law_S2T L LU Pc.pa Pd.pa) (pa2 (cl_pred Pc.pa) (cl_pred Pd.pa)) hp (q_ClS L Pc.pa (q_lN hψ _) (q_ClS LU Pd.pa (q_lN (q_lN hχ _) _) ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩))
end Ty
variable [Ec : Cal G Ax cs] [Ed : Cal G Ax ds] (L : Lawful G Ax S cs) (LT : Lawful G Ax U ds) (hψ : TY G (pushN cs rnil) ψ) (hψ' : TY G (pushN cs rnil) ψ') (hχ : TY G (pushN ds rnil) χ) (hχ' : TY G (pushN ds rnil) χ')
  (hp : TY G (pushN (A2 (cl cs) (cl ds)) rnil) p) (hq : TY G (pushN (A2 (cl cs) (cl ds)) rnil) q)
include L LT hψ hχ hp
include hψ' hχ' in
theorem B2_extT : Pr G Ax (.imp (.conj (CoS S cs ψ ψ') (CoS U ds χ χ')) (.iff (B2T S U cs ds ψ χ p) (B2T S U cs ds ψ' χ' p))) := by
  have rich := Ec.rich; have cc := Ec.cc
  have t1 : TY G (rpush (cl cs) rnil) (ClS U ds (lN ds χ) p) := q_ClS LT.toLaw Pd.pa (q_lN hχ _) hp
  have t2 : TY G (rpush (cl cs) rnil) (ClS U ds (lN ds χ') p) := q_ClS LT.toLaw Pd.pa (q_lN hχ' _) hp
  have oB := q_CoS (G := G) (B := rnil) LT.toLaw Pd.pa hχ hχ'
  have i1 := extS (Ax := Ax) L hψ hψ' t1
  have i2 : Pr G Ax (.imp (CoS U ds χ χ') (.iff (B2T S U cs ds ψ' χ p) (B2T S U cs ds ψ' χ' p))) :=
    ex_iffC rich cc (cl_pred Pc.pa) oB (u := .conj (fitS S cs ψ') (ClS U ds (lN ds χ) p)) (w := .conj (fitS S cs ψ') (ClS U ds (lN ds χ') p)) ⟨q_fitS L.toLaw Pc.pa hψ', t1⟩ ⟨q_fitS L.toLaw Pc.pa hψ', t2⟩ fun h hh => by
      show Pr G Ax (.imp _ (.iff (.conj (rat h (fitS S cs ψ')) (rat h (ClS U ds (lN ds χ) p))) (.conj (rat h (fitS S cs ψ')) (rat h (ClS U ds (lN ds χ') p)))))
      rw [open_ClS2 LT.toLaw, open_ClS2 LT.toLaw]
      have o := qrat_ok hh (q_fitS (G := G) (B := rnil) L.toLaw Pc.pa hψ')
      exact lin1 cc (extS (Ax := Ax) LT hχ hχ' (q_at hp hh)) fun _ => lin0 (by sig) (by prop)
  exact lin1 cc i1 fun _ => lin1 cc i2 fun _ => lin0 (by sig) (by prop)
omit Ed in
/-- [A] : [R] . p(A,R), if p holds of functions that determine A and R. -/
theorem B2_IT {g h : Nat} (hg : G g = some (cl cs)) (hh : G h = some (cl ds)) : Pr G Ax (.imp (.conj (CoS S cs (lett cs g) ψ) (.conj (CoS U ds (lett ds h) χ) (rat2 g h p))) (B2T S U cs ds ψ χ p)) := by
  have t1 : TY G (rpush (cl cs) rnil) (ClS U ds (lN ds χ) p) := q_ClS LT.toLaw Pd.pa (q_lN hχ _) hp
  have i := QTrace.exI (Ax := Ax) hg (u := .conj (fitS S cs ψ) (ClS U ds (lN ds χ) p)) ⟨q_fitS L.toLaw Pc.pa hψ, t1⟩ (cl_pred Pc.pa)
  have i : Pr G Ax (.imp (.conj (rat g (fitS S cs ψ)) (rat g (ClS U ds (lN ds χ) p))) (B2T S U cs ds ψ χ p)) := i
  rw [open_fitS L.toLaw, open_ClS2 LT.toLaw] at i
  have j := clS_I (Ax := Ax) LT hχ (q_at hp hg) hh
  exact lin1 Ec.cc i fun _ => lin1 Ec.cc j fun _ => lin0 (by sig) (by prop)
theorem B2_ET {C : RF} (oC : OK G C) (k : ∀ g h, G g = some (cl cs) → G h = some (cl ds) → Pr G Ax (.imp (.conj (CoS S cs (lett cs g) ψ) (.conj (CoS U ds (lett ds h) χ) (rat2 g h p))) C)) :
    Pr G Ax (.imp (B2T S U cs ds ψ χ p) C) := by
  have t1 : TY G (rpush (cl cs) rnil) (ClS U ds (lN ds χ) p) := q_ClS LT.toLaw Pd.pa (q_lN hχ _) hp
  refine exE Ec.rich (cl_pred Pc.pa) oC (u := .conj (fitS S cs ψ) (ClS U ds (lN ds χ) p)) ⟨q_fitS L.toLaw Pc.pa hψ, t1⟩ fun g hg => ?_
  show Pr G Ax (.imp (.conj (rat g (fitS S cs ψ)) (rat g (ClS U ds (lN ds χ) p))) _)
  rw [open_fitS L.toLaw, open_ClS2 LT.toLaw]
  have o := q_CoS (G := G) (B := rnil) L.toLaw Pc.pa (q_lett hg) hψ
  have j : Pr G Ax (.imp (ClS U ds χ (rapply (under (openA (free g))) p)) (.imp (CoS S cs (lett cs g) ψ) C)) := clS_E LT ⟨o, oC⟩ hχ (q_at hp hg) fun h hh => lin1 Ec.cc (k g h hg hh) fun _ => lin0 (by sig) (by prop)
  exact lin1 Ec.cc j fun _ => lin0 (by sig) (by prop)
omit hψ hχ in
include hq in
theorem cong_S2T' : Pr G Ax (.imp (allN (A2 (cl cs) (cl ds)) (.iff p q)) (CoS (S2T S U cs ds) (A2 (cl cs) (cl ds)) p q)) := by
  have rich := Ec.rich; have cc := Ec.cc
  have pc := cl_pred Pc.pa; have pd := cl_pred Pd.pa
  have L2 := law_S2T L.toLaw LT.toLaw Pc.pa Pd.pa
  have t : TY G (rpush (cl ds) (rpush (cl cs) rnil)) (.iff p q) := ⟨⟨hp, hq⟩, hq, hp⟩
  have oH : OK G (allN (A2 (cl cs) (cl ds)) (.iff p q)) := ⟨pc, pd, t⟩
  refine genC2 rich pc pd (u := .iff (S2T S U cs ds p) (S2T S U cs ds q)) ⟨⟨L2.ty hp, L2.ty hq⟩, L2.ty hq, L2.ty hp⟩ oH fun g h hg hh => ?_
  show Pr G Ax (.imp _ (.iff (rat2 g h (S2T S U cs ds p)) (rat2 g h (S2T S U cs ds q))))
  rw [open_S2T L.toLaw LT.toLaw, open_S2T L.toLaw LT.toLaw]
  have lg := q_lett (G := G) hg; have lh := q_lett (G := G) hh
  have one : ∀ {p q : RF}, TY G (pushN (A2 (cl cs) (cl ds)) rnil) p → TY G (pushN (A2 (cl cs) (cl ds)) rnil) q → (∀ k f, G k = some (cl cs) → G f = some (cl ds) → Pr G Ax (.imp (allN (A2 (cl cs) (cl ds)) (.iff p q)) (.imp (rat2 k f p) (rat2 k f q)))) →
      OK G (allN (A2 (cl cs) (cl ds)) (.iff p q)) → Pr G Ax (.imp (B2T S U cs ds (lett cs g) (lett ds h) p) (.imp (allN (A2 (cl cs) (cl ds)) (.iff p q)) (B2T S U cs ds (lett cs g) (lett ds h) q))) := fun hp hq m o =>
    B2_ET L LT lg lh hp ⟨o, ok_B2T L.toLaw LT.toLaw lg lh hq⟩ fun k f hk hf => lin1 cc (m k f hk hf) fun _ => lin1 cc (B2_IT L LT lg lh hq hk hf) fun _ => lin0 (by sig) (by prop)
  have m1 := one hp hq (fun k f hk hf => by
    have i := at_two (Ax := Ax) cc pc pd t hk hf
    have i : Pr G Ax (.imp (allN (A2 (cl cs) (cl ds)) (.iff p q)) (.iff (rat2 k f p) (rat2 k f q))) := i
    exact lin1 cc i fun _ => lin0 (by sig) (by prop)) oH
  have oB1 := ok_B2T L.toLaw LT.toLaw lg lh hp; have oB2 := ok_B2T L.toLaw LT.toLaw lg lh hq
  have m2 : Pr G Ax (.imp (B2T S U cs ds (lett cs g) (lett ds h) q) (.imp (allN (A2 (cl cs) (cl ds)) (.iff p q)) (B2T S U cs ds (lett cs g) (lett ds h) p))) :=
    B2_ET L LT lg lh hq ⟨oH, oB1⟩ fun k f hk hf => by
      have i := at_two (Ax := Ax) cc pc pd t hk hf
      have i : Pr G Ax (.imp (allN (A2 (cl cs) (cl ds)) (.iff p q)) (.iff (rat2 k f p) (rat2 k f q))) := i
      exact lin1 cc i fun _ => lin1 cc (B2_IT L LT lg lh hp hk hf) fun _ => lin0 (by sig) (by prop)
  exact lin1 cc m1 fun _ => lin1 cc m2 fun _ => lin0 (by sig) (by prop)
omit hψ hχ hp in
theorem cong_S2T : Lawful G Ax (S2T S U cs ds) (A2 (cl cs) (cl ds)) := ⟨law_S2T L.toLaw LT.toLaw Pc.pa Pd.pa, fun h k => cong_S2T' L LT h k⟩
include hq in
theorem coS2_atT : Pr G Ax (.imp (CoS (S2T S U cs ds) (A2 (cl cs) (cl ds)) p q) (.imp (B2T S U cs ds ψ χ p) (B2T S U cs ds ψ χ q))) := by
  have rich := Ec.rich; have cc := Ec.cc
  have pc := cl_pred Pc.pa; have pd := cl_pred Pd.pa
  have L2 := law_S2T L.toLaw LT.toLaw Pc.pa Pd.pa
  have oH := q_CoS (G := G) (B := rnil) L2 (pa2 pc pd) hp hq
  have o2 := ok_B2T L.toLaw LT.toLaw hψ hχ hq
  have k : Pr G Ax (.imp (B2T S U cs ds ψ χ p) (.imp (CoS (S2T S U cs ds) (A2 (cl cs) (cl ds)) p q) (B2T S U cs ds ψ χ q))) := B2_ET L LT hψ hχ hp ⟨oH, o2⟩ fun g h hg hh => by
    have lg := q_lett (G := G) hg; have lh := q_lett (G := G) hh
    have tt : TY G (rpush (cl ds) (rpush (cl cs) rnil)) (.iff (S2T S U cs ds p) (S2T S U cs ds q)) := ⟨⟨L2.ty hp, L2.ty hq⟩, L2.ty hq, L2.ty hp⟩
    have i := at_two (Ax := Ax) cc pc pd tt hg hh
    have i : Pr G Ax (.imp (CoS (S2T S U cs ds) (A2 (cl cs) (cl ds)) p q) (.iff (rat2 g h (S2T S U cs ds p)) (rat2 g h (S2T S U cs ds q)))) := i
    rw [open_S2T L.toLaw LT.toLaw, open_S2T L.toLaw LT.toLaw] at i
    have k0 : Pr G Ax (CoS U ds (lett ds h) (lett ds h)) := coS_refl LT lh
    exact lin1 cc i fun _ => lin1 cc (B2_IT L LT lg lh hp hg hh) fun _ => lin1 cc (coS_refl L lg) fun _ => lin1 cc k0 fun _ => lin1 cc (B2_extT L LT lg hψ lh hχ hq) fun _ => lin0 (by sig) (by prop)
  exact lin1 cc k fun _ => lin0 (by sig) (by prop)
/-- **∗21·3** for two relations: A K R .≡. p(A,R), A and R being taken with the scope of the whole. -/
theorem g21_3bT [P2 : PrA (A2 (cl cs) (cl ds))] [E2 : Cal G Ax (A2 (cl cs) (cl ds))] (d : RedAt G Ax (A2 (cl cs) (cl ds)) p) : Pr G Ax (.iff (MemKT S U cs ds p ψ χ) (B2T S U cs ds ψ χ p)) := by
  have L2 : Lawful G Ax (S2T S U cs ds) (A2 (cl cs) (cl ds)) := cong_S2T L LT
  refine scopeS L2 hp d (f := ClS S cs (lN cs ψ) (ClS U ds (lN ds (lN ds χ)) (.atom (app (app (bound 2) (bound 1)) (bound 0))))) (q_ClS L.toLaw Pc.pa (q_lN hψ _) (q_ClS LT.toLaw Pd.pa (q_lN (q_lN hχ _) _) ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩)) (ok_B2T L.toLaw LT.toLaw hψ hχ hp) fun F hF => ?_
  have l : TY G (pushN (A2 (cl cs) (cl ds)) rnil) (lett (A2 (cl cs) (cl ds)) F) := q_lett hF
  have e : rat F (ClS S cs (lN cs ψ) (ClS U ds (lN ds (lN ds χ)) (.atom (app (app (bound 2) (bound 1)) (bound 0))))) = B2T S U cs ds ψ χ (lett (A2 (cl cs) (cl ds)) F) := by
    show rapply _ _ = _
    rw [apply_ClS L.toLaw, open_lN, apply_ClS LT.toLaw, apply_lN, open_lN]; rfl
  rw [e]
  exact lin1 Ec.cc (coS2_atT L LT hψ hχ l hp) fun _ => lin1 Ec.cc (coS2_atT L LT hψ hχ hp l) fun _ => lin1 Ec.cc (coS_sym L2 l hp) fun _ => lin0 (by sig) (by prop)
end Both
end M3

#print axioms M3.S2T
#print axioms M3.B2T
#print axioms M3.MemKT
#print axioms M3.law_S2T
#print axioms M3.open_ClS2
#print axioms M3.clS_E
#print axioms M3.clS_I
#print axioms M3.open_S2T
#print axioms M3.ok_B2T
#print axioms M3.ok_MemK2T
#print axioms M3.B2_extT
#print axioms M3.B2_IT
#print axioms M3.B2_ET
#print axioms M3.cong_S2T'
#print axioms M3.cong_S2T
#print axioms M3.coS2_atT
#print axioms M3.g21_3bT
