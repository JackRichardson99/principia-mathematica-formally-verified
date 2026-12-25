import Research.M3.Star20PrintedE
/-
CC-127, CC-128 · Audit of the routes of PR #189 that were called exact: lines of the printed
demonstrations that were steps inside a proof there are stated here as theorems, and those that
were taken in another order are proved again in the printed order.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

 * ∗20·51: the line got by ∗10·11. ∗20·52: line (1).
 * ∗20·56: ∗14·21 for a description of a class, which was an unnamed step.
 * ∗20·701, ·702: "(1).∗20·111.⊃⊢.Prop" as in ∗20·112, with ∗12·11 as printed, f ≡ g!, where the
   earlier proof turned it round and back.
 * ∗20·703: the line after (1), and (2), with "≡_{φ,ψ}" where PM print it. The earlier proof had φ and ψ
   free there and generalized in line (3).

`handover/cc-126/` says which of these lines is as printed and which is emended.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. ∗20·51 and ∗20·52 -/

section Desc
variable {a : RTy} (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) {φ : RF} (hφ : TY G (rpush a rnil) φ)
include rich cc pa hφ
/-- ∗20·51, second line [∗10·11, with ∗10·271 not cited]: (ιx)(φx) ∈ α .≡_α. b ∈ α :≡: ψ!(ιx)(φx) .≡_ψ. ψ!b. -/
theorem p20_51b {b : Nat} (hb : G b = some a) :
    Pr G Ax (.iff (cel (sameClasses a φ (free b))) (.all (cl (A1 a)) (.iff (atThe a φ) (.atom (app (bound 0) (free b)))))) := by
  have pc := cl_pred (pa1 pa)
  have tS : TY G (rpush (cl (A1 a)) rnil) (cel (.iff (.scope a (.base (lift1 φ)) (.cls (A1 a) (.base (lN (A1 a) (cv (A1 a)))) (.base (.atom (app (bound 0) (bound 1)))))) (memV a (free b)))) := cel_typed (q_same (G := G) pa hφ (.var hb)).2
  have tR : TY G (rpush (cl (A1 a)) rnil) (.iff (atThe a φ) (.atom (app (bound 0) (free b)))) := by
    rw [cl_P1]; have hP := pred_one pa; typ2
  -- ∗10·11
  exact all_iff rich cc pc tS tR fun g hg => by
      rw [open_same51]
      have k := p20_51a (Ax := Ax) rich cc pa hφ hb hg
      have e : rat g (.iff (atThe a φ) (.atom (app (bound 0) (free b)))) = .iff (cel (.scope a (.base φ) (.base (lett (A1 a) g)))) (.atom (app (free g) (free b))) := by
        show RF.iff (.ex a (.conj (rapply (under (openA (free g))) (isThe a (lift1 φ))) _)) _ = _
        rw [← lift1_isThe, open_lift1]; rfl
      rw [e]; exact k
/-- ∗20·52, line (1) [∗20·51 . ∗10·11·281]: (∃b) . (ιx)(φx) = b .≡: (∃b) : (ιx)(φx) ∈ α .≡_α. b ∈ α. -/
theorem p20_52a (sy : HSymm G Ax a) (r12 : ∀ b, G b = some a → HTrace G Ax (comp a (order a + 1) (eqz a b))) :
    Pr G Ax (.iff (.ex a (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 0) (bound 1))))) (.ex a (cel (sameClasses a (lift1 φ) (bound 0))))) := by
  have t1 : TY G (rpush a rnil) (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 0) (bound 1)))) := by typ2
  have t2 : TY G (rpush a rnil) (cel (sameClasses a (lift1 φ) (bound 0))) := cel_typed (q_same pa (q_lift hφ _) (.idx rfl))
  exact ex_iff (Ax := Ax) rich cc pa t1 t2 fun b hb => by
    have k := p20_51 (Ax := Ax) rich cc pa hφ sy hb (r12 b hb)
    have e : rat b (cel (sameClasses a (lift1 φ) (bound 0))) = cel (sameClasses a φ (free b)) := by
      refine (cel_apply _ (openA (free b))).symm.trans ?_
      show RF.all _ (.iff (.ex a (.conj (isThe a (rapply (under (under (openA (free b)))) (lift1 (lift1 φ)))) _)) _) = _
      rw [lift1_under, open_lift1]; rfl
    have e' : rat b (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 0) (bound 1)))) = Ds a φ (identT a (bound 0) (free b)) := by
      show RF.ex a (.conj (rapply (under (openA (free b))) (isThe a (lift1 φ))) _) = _
      rw [← lift1_isThe, open_lift1]; rfl
    rw [e, e']; exact k
end Desc

/-! ## 2. ∗14·21 for classes, and ∗20·56 -/

section Exists
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {u h : RF}
include rich cc pa
/-- ∗14·21 for a description of a class: h(ια)(fα) .⊃. E!(ια)(fα). By ∗10·28 and ∗3·26. -/
theorem p14_21_class (hu : TY G (rpush (cl as) rnil) u) (hh : TY G (rpush (cl as) rnil) h) : Pr G Ax (.imp (Iota as u h) (.ex (cl as) (IsV as u))) := by
  have tV := q_IsV (G := G) pa hu
  refine ex_imp rich cc (cl_pred pa) ⟨tV, hh⟩ tV fun g hg => ?_
  have o1 := qrat_ok hg tV; have o2 := qrat_ok hg hh
  show Pr G Ax (.imp (.conj (rat g (IsV as u)) (rat g h)) (rat g (IsV as u)))
  generalize rat g (IsV as u) = A at *
  generalize rat g h = B at *
  exact line []
/-- **∗20·56, ∗21·56** [∗20·55 . ∗14·21], the two citations and nothing else. -/
theorem p20_56_cited {ψ : RF} (hψ : TY G (pushN as rnil) ψ) (sb : ∀ p, TY G (pushN as rnil) p → HSubs G Ax (cl as) (fitF as p)) (three : Has3 G Ax as) (r : RedAt G Ax as ψ) :
    Pr G Ax (.ex (cl as) (IsV as (memIs as ψ))) :=
  .mp (p20_55 (Ax := Ax) rich cc pa hψ sb three r)
    (p14_21_class (Ax := Ax) rich cc pa (q_co pa (in_typed pa (cv_typed as _)) (q_lN hψ _)) (q_eqV' (G := G) pa hψ))
end Exists

/-! ## 3. ∗20·701 and ∗20·702 -/

section One
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {b : RTy} (qb : Predicative b) {f : RF}
/-- "(∃g) : f{ẑ(φ!z), x} .≡_{φ,x}. g!{ẑ(φ!z), x}", as `g_701` states it. -/
abbrev Has701 (as : Args) (b : RTy) (f : RF) : CF :=
    (.ex (cl (A2 (cl as) b)) (.all (cl as) (.all b (.iff
      (.cls as (.base (lN as (cv as))) (.base (rapply ⟨free, fun i => match i with | 0 => bound 1 | 1 => bound 0 | i+2 => bound (i+4)⟩ f)))
      (.cls as (.base (lN as (cv as))) (.base (.atom (app (app (bound 3) (bound 0)) (bound 1)))))))))
/-- "(∃g) : f{x, ẑ(φ!z)} .≡_{φ,x}. g!{x, ẑ(φ!z)}", as `g_702` states it. -/
abbrev Has702 (as : Args) (b : RTy) (f : RF) : CF :=
    (.ex (cl (A2 b (cl as))) (.all (cl as) (.all b (.iff
      (.cls as (.base (lN as (cv as))) (.base (rapply ⟨free, fun i => match i with | 0 => bound 0 | 1 => bound 1 | i+2 => bound (i+4)⟩ f)))
      (.cls as (.base (lN as (cv as))) (.base (.atom (app (app (bound 3) (bound 1)) (bound 0)))))))))
include rich cc pa qb
/-- ∗20·701: "(1).∗20·111.⊃⊢.Prop", (1) being "(∃g) : f(φ!ẑ, x) .≡_{φ,x}. g!(φ!ẑ, x)", that is, ∗12·11 at f. -/
theorem p20_701b (hf : TY G (rpush b (rpush (cl as) rnil)) f) : Pr G Ax (.imp (compN (A2 (cl as) b) (maxOrder (A2 (cl as) b) + 1) f) (cel (Has701 as b f))) := by
  have qa := cl_pred pa
  have p2 := pa2 qa qb
  have a1 : TY G (pushN as (rpush b (rpush (cl as) (rpush (cl (A2 (cl as) b)) rnil)))) (lN as (cv as)) := q_lN (cv_typed as _) _
  have f1 : TY G (rpush (cl as) (rpush b (rpush (cl as) (rpush (cl (A2 (cl as) b)) rnil)))) (rapply ⟨free, fun i => match i with | 0 => bound 1 | 1 => bound 0 | i+2 => bound (i+4)⟩ f) :=
    qtyped_apply ⟨fun _ _ e => .var e, fun i c e => by match i with | 0 => exact .idx e | 1 => exact .idx e | i+2 => cases e⟩ hf
  let L : RF := cel (.cls as (.base (lN as (cv as))) (.base (rapply ⟨free, fun i => match i with | 0 => bound 1 | 1 => bound 0 | i+2 => bound (i+4)⟩ f)))
  let R : RF := cel (.cls as (.base (lN as (cv as))) (.base (.atom (app (app (bound 3) (bound 0)) (bound 1)))))
  have tL : TY G (rpush b (rpush (cl as) (rpush (cl (A2 (cl as) b)) rnil))) L := cel_typed (c := .cls as (.base _) (.base _)) ⟨pa, a1, f1⟩
  have tR : TY G (rpush b (rpush (cl as) (rpush (cl (A2 (cl as) b)) rnil))) R := cel_typed (c := .cls as (.base _) (.base _)) ⟨pa, a1, _, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩
  have t : TY G (rpush b (rpush (cl as) (rpush (cl (A2 (cl as) b)) rnil))) (.iff L R) := ⟨⟨tL, tR⟩, tR, tL⟩
  have tW : TY G (rpush (cl (A2 (cl as) b)) rnil) (.all (cl as) (.all b (.iff L R))) := ⟨qa, qb, t⟩
  have tC : TY G (rpush (cl (A2 (cl as) b)) rnil) (allN (A2 (cl as) b) (.iff (lN (A2 (cl as) b) f) (cv (A2 (cl as) b)))) :=
    allN_q p2 ⟨⟨q_lN (as := A2 (cl as) b) hf _, cv_typed _ _⟩, cv_typed _ _, q_lN (as := A2 (cl as) b) hf _⟩
  show Pr G Ax (.imp (.ex (cl (A2 (cl as) b)) (allN (A2 (cl as) b) (.iff (lN (A2 (cl as) b) f) (cv (A2 (cl as) b))))) (.ex (cl (A2 (cl as) b)) (.all (cl as) (.all b (.iff L R)))))
  -- ∗10·11·28
  refine ex_imp rich cc (cl_pred p2) tC tW fun F hF => ?_
  have e0 : rat F (allN (A2 (cl as) b) (.iff (lN (A2 (cl as) b) f) (cv (A2 (cl as) b)))) = RF.all (cl as) (.all b (.iff f (.atom (app (app (free F) (bound 1)) (bound 0))))) := by
    show rapply _ (allN _ _) = _
    rw [apply_allN]
    show allN (A2 (cl as) b) (.iff (rapply _ (lN (A2 (cl as) b) f)) (rapply _ (cv (A2 (cl as) b)))) = _
    rw [open_cv, open_lN]; rfl
  rw [e0]
  have tl := q_lett (as := A2 (cl as) b) hF
  have tH : TY G (rpush b (rpush (cl as) rnil)) (.iff f (.atom (app (app (free F) (bound 1)) (bound 0)))) := ⟨⟨hf, tl⟩, tl, hf⟩
  have oH : OK G (RF.all (cl as) (.all b (.iff f (.atom (app (app (free F) (bound 1)) (bound 0)))))) := ⟨qa, qb, tH⟩
  refine genC2 rich qa qb (u := rapply (under (under (openA (free F)))) (.iff L R)) (qtyped_apply (rmaps_under (rmaps_under (open_maps hF) _) _) t) oH fun h x hh hx => ?_
  have e1 : rat x (rapply (under (openA (free h))) (rapply (under (under (openA (free F)))) L)) = Cl0 as (lett as h) (rat x f) := by
    rw [open_three]
    show rapply _ (cel _) = _
    rw [apply_cls, second_cv as _ h rfl]
    exact congrArg (Cl0 as (lett as h)) (rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩)
  have e2 : rat x (rapply (under (openA (free h))) (rapply (under (under (openA (free F)))) R)) = Cl0 as (lett as h) (.atom (app (app (free F) (bound 0)) (free x))) := by
    rw [open_three]
    show rapply _ (cel _) = _
    rw [apply_cls, second_cv as _ h rfl]; rfl
  show Pr G Ax (.imp _ (.iff (rat x (rapply (under (openA (free h))) (rapply (under (under (openA (free F)))) L))) (rat x (rapply (under (openA (free h))) (rapply (under (under (openA (free F)))) R)))))
  rw [e1, e2]
  have tf : TY G (rpush (cl as) rnil) (rat x f) := qtyped_apply (open_maps hx) hf
  have tg : TY G (rpush (cl as) rnil) (.atom (app (app (free F) (bound 0)) (free x))) := ⟨_, .ap (.ap (.var hF) (.idx rfl)) (.var hx)⟩
  -- f(φ!ẑ, x) .≡_φ. g!(φ!ẑ, x), x being fixed
  have k1 : Pr G Ax (.imp (RF.all (cl as) (.all b (.iff f (.atom (app (app (free F) (bound 1)) (bound 0)))))) (.all (cl as) (.iff (rat x f) (.atom (app (app (free F) (bound 0)) (free x)))))) :=
    genC rich qa oH (u := .iff (rat x f) (.atom (app (app (free F) (bound 0)) (free x)))) ⟨⟨tf, tg⟩, tg, tf⟩ fun k hk => by
      have i := at_two (Ax := Ax) cc qa qb tH hk hx
      have e : rat k (rat x f) = rat2 k x f := by
        refine (rapply_then (e := ⟨free, fun | 0 => free x | 1 => free k | i+2 => bound i⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).trans (rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).symm
      show Pr G Ax (.imp _ (.iff (rat k (rat x f)) (.atom (app (app (free F) (free k)) (free x)))))
      rw [e]
      have i : Pr G Ax (.imp (RF.all (cl as) (.all b (.iff f (.atom (app (app (free F) (bound 1)) (bound 0)))))) (.iff (rat2 k x f) (.atom (app (app (free F) (free k)) (free x))))) := i
      have o1 := (pr_ok cc i).2.1.1; have o2 := (pr_ok cc i).2.1.2; have o3 := (pr_ok cc i).1
      generalize rat2 k x f = A at *
      generalize RF.all (cl as) (.all b (.iff f (.atom (app (app (free F) (bound 1)) (bound 0))))) = B at *
      generalize RF.atom (app (app (free F) (free k)) (free x)) = C at *
      exact line [i]
  -- ∗20·111
  have k2 := p20_111 (Ax := Ax) rich cc pa tf tg
  have t1 := cel_typed (t_clv (f := .base (rat x f)) pa tf); have t2 := cel_typed (t_clv (f := .base (.atom (app (app (free F) (bound 0)) (free x)))) pa tg)
  have k3 := QTrace.inst (Ax := Ax) hh (u := .iff _ _) ⟨⟨t1, t2⟩, t2, t1⟩ qa
  have k3 : Pr G Ax (.imp _ (.iff (rat h (cel (clv as (.base (rat x f))))) (rat h (cel (clv as (.base (.atom (app (app (free F) (bound 0)) (free x))))))))) := k3
  rw [open_clv, open_clv] at k3
  exact syll cc k1 (syll cc k2 k3)
/-- ∗20·702: the same with x first. -/
theorem p20_702b (hf : TY G (rpush (cl as) (rpush b rnil)) f) : Pr G Ax (.imp (compN (A2 b (cl as)) (maxOrder (A2 b (cl as)) + 1) f) (cel (Has702 as b f))) := by
  have qa := cl_pred pa
  have p2 := pa2 qb qa
  have a1 : TY G (pushN as (rpush b (rpush (cl as) (rpush (cl (A2 b (cl as))) rnil)))) (lN as (cv as)) := q_lN (cv_typed as _) _
  have f1 : TY G (rpush (cl as) (rpush b (rpush (cl as) (rpush (cl (A2 b (cl as))) rnil)))) (rapply ⟨free, fun i => match i with | 0 => bound 0 | 1 => bound 1 | i+2 => bound (i+4)⟩ f) :=
    qtyped_apply ⟨fun _ _ e => .var e, fun i c e => by match i with | 0 => exact .idx e | 1 => exact .idx e | i+2 => cases e⟩ hf
  let L : RF := cel (.cls as (.base (lN as (cv as))) (.base (rapply ⟨free, fun i => match i with | 0 => bound 0 | 1 => bound 1 | i+2 => bound (i+4)⟩ f)))
  let R : RF := cel (.cls as (.base (lN as (cv as))) (.base (.atom (app (app (bound 3) (bound 1)) (bound 0)))))
  have tL : TY G (rpush b (rpush (cl as) (rpush (cl (A2 b (cl as))) rnil))) L := cel_typed (c := .cls as (.base _) (.base _)) ⟨pa, a1, f1⟩
  have tR : TY G (rpush b (rpush (cl as) (rpush (cl (A2 b (cl as))) rnil))) R := cel_typed (c := .cls as (.base _) (.base _)) ⟨pa, a1, _, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩
  have t : TY G (rpush b (rpush (cl as) (rpush (cl (A2 b (cl as))) rnil))) (.iff L R) := ⟨⟨tL, tR⟩, tR, tL⟩
  have tW : TY G (rpush (cl (A2 b (cl as))) rnil) (.all (cl as) (.all b (.iff L R))) := ⟨qa, qb, t⟩
  have tC : TY G (rpush (cl (A2 b (cl as))) rnil) (allN (A2 b (cl as)) (.iff (lN (A2 b (cl as)) f) (cv (A2 b (cl as))))) :=
    allN_q p2 ⟨⟨q_lN (as := A2 b (cl as)) hf _, cv_typed _ _⟩, cv_typed _ _, q_lN (as := A2 b (cl as)) hf _⟩
  show Pr G Ax (.imp (.ex (cl (A2 b (cl as))) (allN (A2 b (cl as)) (.iff (lN (A2 b (cl as)) f) (cv (A2 b (cl as)))))) (.ex (cl (A2 b (cl as))) (.all (cl as) (.all b (.iff L R)))))
  -- ∗10·11·28
  refine ex_imp rich cc (cl_pred p2) tC tW fun F hF => ?_
  have e0 : rat F (allN (A2 b (cl as)) (.iff (lN (A2 b (cl as)) f) (cv (A2 b (cl as))))) = RF.all b (.all (cl as) (.iff f (.atom (app (app (free F) (bound 1)) (bound 0))))) := by
    show rapply _ (allN _ _) = _
    rw [apply_allN]
    show allN (A2 b (cl as)) (.iff (rapply _ (lN (A2 b (cl as)) f)) (rapply _ (cv (A2 b (cl as))))) = _
    rw [open_cv, open_lN]; rfl
  rw [e0]
  have tl := q_lett (as := A2 b (cl as)) hF
  have tH : TY G (rpush (cl as) (rpush b rnil)) (.iff f (.atom (app (app (free F) (bound 1)) (bound 0)))) := ⟨⟨hf, tl⟩, tl, hf⟩
  have oH : OK G (RF.all b (.all (cl as) (.iff f (.atom (app (app (free F) (bound 1)) (bound 0)))))) := ⟨qb, qa, tH⟩
  refine genC2 rich qa qb (u := rapply (under (under (openA (free F)))) (.iff L R)) (qtyped_apply (rmaps_under (rmaps_under (open_maps hF) _) _) t) oH fun h x hh hx => ?_
  have e1 : rat x (rapply (under (openA (free h))) (rapply (under (under (openA (free F)))) L)) = Cl0 as (lett as h) (rapply (under (openA (free x))) f) := by
    rw [open_three]
    show rapply _ (cel _) = _
    rw [apply_cls, second_cv as _ h rfl]
    exact congrArg (Cl0 as (lett as h)) ((rapply_then (e := ⟨free, fun | 0 => bound 0 | 1 => free x | i+2 => bound (i+1)⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).trans
      (congrArg (fun s => rapply s f) (by
        show Action.mk _ _ = Action.mk _ _
        rw [Action.mk.injEq]
        exact ⟨rfl, funext fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩)))
  have e2 : rat x (rapply (under (openA (free h))) (rapply (under (under (openA (free F)))) R)) = Cl0 as (lett as h) (.atom (app (app (free F) (free x)) (bound 0))) := by
    rw [open_three]
    show rapply _ (cel _) = _
    rw [apply_cls, second_cv as _ h rfl]; rfl
  show Pr G Ax (.imp _ (.iff (rat x (rapply (under (openA (free h))) (rapply (under (under (openA (free F)))) L))) (rat x (rapply (under (openA (free h))) (rapply (under (under (openA (free F)))) R)))))
  rw [e1, e2]
  have tf : TY G (rpush (cl as) rnil) (rapply (under (openA (free x))) f) := q_at hf hx
  have tg : TY G (rpush (cl as) rnil) (.atom (app (app (free F) (free x)) (bound 0))) := ⟨_, .ap (.ap (.var hF) (.var hx)) (.idx rfl)⟩
  have k1 : Pr G Ax (.imp (RF.all b (.all (cl as) (.iff f (.atom (app (app (free F) (bound 1)) (bound 0)))))) (.all (cl as) (.iff (rapply (under (openA (free x))) f) (.atom (app (app (free F) (free x)) (bound 0)))))) :=
    genC rich qa oH (u := .iff (rapply (under (openA (free x))) f) (.atom (app (app (free F) (free x)) (bound 0)))) ⟨⟨tf, tg⟩, tg, tf⟩ fun k hk => by
      have i := at_two (Ax := Ax) cc qb qa tH hx hk
      show Pr G Ax (.imp _ (.iff (rat2 x k f) (.atom (app (app (free F) (free x)) (free k)))))
      have i : Pr G Ax (.imp (RF.all b (.all (cl as) (.iff f (.atom (app (app (free F) (bound 1)) (bound 0)))))) (.iff (rat2 x k f) (.atom (app (app (free F) (free x)) (free k))))) := i
      have o1 := (pr_ok cc i).2.1.1; have o2 := (pr_ok cc i).2.1.2; have o3 := (pr_ok cc i).1
      generalize rat2 x k f = A at *
      generalize RF.all b (.all (cl as) (.iff f (.atom (app (app (free F) (bound 1)) (bound 0))))) = B at *
      generalize RF.atom (app (app (free F) (free x)) (free k)) = C at *
      exact line [i]
  -- ∗20·111
  have k2 := p20_111 (Ax := Ax) rich cc pa tf tg
  have t1 := cel_typed (t_clv (f := .base (rapply (under (openA (free x))) f)) pa tf); have t2 := cel_typed (t_clv (f := .base (.atom (app (app (free F) (free x)) (bound 0)))) pa tg)
  have k3 := QTrace.inst (Ax := Ax) hh (u := .iff _ _) ⟨⟨t1, t2⟩, t2, t1⟩ qa
  have k3 : Pr G Ax (.imp _ (.iff (rat h (cel (clv as (.base (rapply (under (openA (free x))) f))))) (rat h (cel (clv as (.base (.atom (app (app (free F) (free x)) (bound 0))))))))) := k3
  rw [open_clv, open_clv] at k3
  exact syll cc k1 (syll cc k2 k3)
/-- **∗20·701, ∗21·701** [∗12·11 : (1) . ∗20·111]. -/
theorem p20_701_lines (hf : TY G (rpush b (rpush (cl as) rnil)) f) (r : RedAt G Ax (A2 (cl as) b) f) : Pr G Ax (cel (Has701 as b f)) :=
  .mp (qtrace_predicative.mpr r) (p20_701b (Ax := Ax) rich cc pa qb hf)
/-- **∗20·702, ∗21·702** [as ∗20·701]. -/
theorem p20_702_lines (hf : TY G (rpush (cl as) (rpush b rnil)) f) (r : RedAt G Ax (A2 b (cl as)) f) : Pr G Ax (cel (Has702 as b f)) :=
  .mp (qtrace_predicative.mpr r) (p20_702b (Ax := Ax) rich cc pa qb hf)
end One

/-! ## 4. ∗20·703, with φ and ψ bound where PM bind them -/

/-- χ!x, for the variable i places out. -/
abbrev lettB (as : Args) (i : Nat) : RF := .atom (sp (lenA as) (bound (lenA as + i)))
/-- "χ!x ≡ₓ φ!x", χ and φ being variables i and j places out. This is the order of ∗20·01; the lines of
    ∗20·703 print "φ!x ≡ₓ χ!x". -/
abbrev FitV (as : Args) (i j : Nat) : RF := allN as (.iff (lettB as i) (lettB as j))
/-- f, with k variables between its own two and the rest. -/
abbrev far (k : Nat) (f : RF) : RF := rapply (under (under ⟨free, fun i => bound (i+k)⟩)) f
/-- "(∃χ,θ) . χ!x ≡ₓ φ!x . θ!x ≡ₓ ψ!x . f(χ!ẑ, θ!ẑ)", φ and ψ loose. -/
abbrev BothV (as bs : Args) (f : RF) : RF := .ex (cl as) (.ex (cl bs) (.conj (.conj (FitV as 1 3) (FitV bs 0 2)) (far 2 f)))
/-- "f{ẑ(φ!z), ẑ(ψ!z)}", φ and ψ loose. -/
abbrev ClsV (as bs : Args) (f : RF) : RF := cel (.cls as (.base (lN as (cv as))) (.cls bs (.base (lN bs (cv bs))) (.base (far 2 f))))
theorem lettB_bound (as : Args) (s : Action) {i j : Nat} (h : s.idx i = bound j) : rapply (undN (lenA as) s) (lettB as i) = lettB as j := by
  show RF.atom (act _ _) = _
  rw [act_sp _ _ _ fun _ h => undN_lt _ h]
  exact congrArg (fun t => RF.atom (sp _ t)) (undN_bound (lenA as) s i j h)
theorem lettB_free (as : Args) (s : Action) {i y : Nat} (h : s.idx i = free y) : rapply (undN (lenA as) s) (lettB as i) = lett as y := by
  show RF.atom (act _ _) = _
  rw [act_sp _ _ _ fun _ h => undN_lt _ h]
  exact congrArg (fun t => RF.atom (sp _ t)) (undN_free (lenA as) s i y h)
theorem lN_cv (as : Args) : lN as (cv as) = lettB as 1 := lettB_bound as weak (i := 0) rfl
theorem lettB_typed {as : Args} {B : RCtx} {i : Nat} (h : B i = some (cl as)) : TY G (pushN as B) (lettB as i) := ⟨_, sp_has as (.idx (by
  rw [pushN_at]; exact h))⟩
/-- φ and ψ become the names p and q, two variables lying inside. -/
def four (p q : Nat) : Action := ⟨free, fun | 0 => bound 0 | 1 => bound 1 | 2 => free q | 3 => free p | i+4 => bound (i+2)⟩
theorem open_BothV (as bs : Args) (p q : Nat) (f : RF) : rat2 p q (BothV as bs f) = .ex (cl as) (.ex (cl bs) (Both as bs p q f)) := by
  have h0 : ∀ X, rat2 p q (.ex (cl as) (.ex (cl bs) X)) = .ex (cl as) (.ex (cl bs) (rapply (four p q) X)) := fun X =>
    congrArg (fun X => RF.ex (cl as) (.ex (cl bs) X)) (rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _+4 => rfl⟩)
  have h1 : rapply (four p q) (FitV as 1 3) = rshift (fitF as (lett as p)) := by
    show rapply _ (allN as _) = rapply weak (allN as _)
    rw [apply_allN, apply_allN]
    show allN as (.iff (rapply _ (lettB as 1)) (rapply _ (lettB as 3))) = allN as (.iff (rapply _ (lettB as 0)) (rapply _ (rapply _ (lett as p))))
    rw [lettB_bound as _ (j := 1) rfl, lettB_free as _ (y := p) rfl, lettB_bound as weak (j := 1) rfl, lett_fixed as weak (fun _ => rfl), lett_fixed as weak (fun _ => rfl)]
  have h2 : rapply (four p q) (FitV bs 0 2) = lift1 (fitF bs (lett bs q)) := by
    show rapply _ (allN bs _) = rapply (under weak) (allN bs _)
    rw [apply_allN, apply_allN]
    show allN bs (.iff (rapply _ (lettB bs 0)) (rapply _ (lettB bs 2))) = allN bs (.iff (rapply _ (lettB bs 0)) (rapply _ (rapply _ (lett bs q))))
    rw [lettB_bound bs _ (j := 0) rfl, lettB_free bs _ (y := q) rfl, lettB_bound bs (under weak) (j := 0) rfl, lett_fixed bs weak (fun _ => rfl), lett_fixed bs (under weak) (fun _ => rfl)]
  have h3 : rapply (four p q) (far 2 f) = f :=
    (rapply_then (e := ⟨free, bound⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).trans (rapply_same f _ (fun _ => rfl) fun _ => rfl)
  rw [h0]
  show RF.ex (cl as) (.ex (cl bs) (.conj (.conj (rapply _ (FitV as 1 3)) (rapply _ (FitV bs 0 2))) (rapply _ (far 2 f)))) = _
  rw [h1, h2, h3]
theorem open_ClsV (as bs : Args) (p q : Nat) (f : RF) : rat2 p q (ClsV as bs f) = TwoN as bs p q f := by
  let s : Action := ⟨free, fun | 0 => free q | 1 => free p | i+2 => bound i⟩
  have h : rat2 p q (ClsV as bs f) = rapply s (ClsV as bs f) := rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩
  rw [h]
  show rapply s (cel (.cls as (.base (lN as (cv as))) (.cls bs (.base (lN bs (cv bs))) (.base (far 2 f))))) = _
  rw [cel_inside]
  show rapply _ (cel (.cls as (.base (lN as (cv as))) (.base (cel (.cls bs (.base (lN bs (cv bs))) (.base (far 2 f))))))) = _
  rw [apply_cls, second_cv as _ p rfl, apply_cls, second_cv bs _ q rfl]
  exact congrArg (fun w => Cl0 as (lett as p) (Cl0 bs (lett bs q) w))
    ((rapply_then (e := ⟨free, bound⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).trans (rapply_same f _ (fun _ => rfl) fun _ => rfl))
section Pair
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as bs : Args} (pa : PredicativeA as) (pb : PredicativeA bs) {f g : RF}
theorem far_typed (k : Nat) {a b : RTy} {D : RCtx} (hf : TY G (rpush b (rpush a rnil)) f) : TY G (rpush b (rpush a D)) (far k f) :=
  qtyped_apply (rmaps_under (rmaps_under (⟨fun _ _ e => .var e, fun _ _ e => by cases e⟩ : RMaps ⟨free, fun i => bound (i+k)⟩ G rnil D) a) b) hf
include pa pb
theorem BothV_typed (hf : TY G (rpush (cl bs) (rpush (cl as) rnil)) f) : TY G (rpush (cl bs) (rpush (cl as) rnil)) (BothV as bs f) :=
  have h : ∀ {as : Args} {B : RCtx} {i j : Nat}, PredicativeA as → B i = some (cl as) → B j = some (cl as) → TY G B (FitV as i j) := fun pa hi hj =>
    allN_q pa ⟨⟨lettB_typed hi, lettB_typed hj⟩, lettB_typed hj, lettB_typed hi⟩
  ⟨cl_pred pa, cl_pred pb, ⟨h pa rfl rfl, h pb rfl rfl⟩, far_typed 2 hf⟩
theorem ClsV_typed (hf : TY G (rpush (cl bs) (rpush (cl as) rnil)) f) : TY G (rpush (cl bs) (rpush (cl as) rnil)) (ClsV as bs f) :=
  cel_typed (c := .cls as (.base _) (.cls bs (.base _) (.base _))) ⟨pa, q_lN (cv_typed as _) _, pb, q_lN (as := bs) (cv_typed bs _) _, far_typed 2 hf⟩
include rich cc
variable (hf : TY G (rpush (cl bs) (rpush (cl as) rnil)) f) (hg : TY G (rpush (cl bs) (rpush (cl as) rnil)) g)
include hf hg
/-- ∗20·703, the line after (1), [(1) . ∗11·11·3·341]: Hp (1) .⊃: (∃χ,θ) . χ!x ≡ₓ φ!x . θ!x ≡ₓ ψ!x . f(χ!ẑ, θ!ẑ) .≡_{φ,ψ}.
    (∃χ,θ) . χ!x ≡ₓ φ!x . θ!x ≡ₓ ψ!x . g!(χ!ẑ, θ!ẑ). As printed but for the order of the first two equivalences.
    ∗11·11·3 are what binds φ and ψ. -/
theorem p20_703_1b : Pr G Ax (.imp (.all (cl as) (.all (cl bs) (.iff f g))) (.all (cl as) (.all (cl bs) (.iff (BothV as bs f) (BothV as bs g))))) := by
  have qa := cl_pred pa; have qb := cl_pred pb
  have tf := BothV_typed (G := G) pa pb hf; have tg := BothV_typed (G := G) pa pb hg
  refine genC2 rich qa qb (u := .iff (BothV as bs f) (BothV as bs g)) ⟨⟨tf, tg⟩, tg, tf⟩ ⟨qa, qb, ⟨hf, hg⟩, hg, hf⟩ fun p q hp hq => ?_
  show Pr G Ax (.imp _ (.iff (rat2 p q (BothV as bs f)) (rat2 p q (BothV as bs g))))
  rw [open_BothV, open_BothV]
  exact p20_703a (Ax := Ax) rich cc pa pb hf hg hp hq
/-- From that line to (2) [∗20·1 . ∗10·35]. -/
theorem p20_703_1c : Pr G Ax (.imp (.all (cl as) (.all (cl bs) (.iff (BothV as bs f) (BothV as bs g)))) (.all (cl as) (.all (cl bs) (.iff (ClsV as bs f) (ClsV as bs g))))) := by
  have qa := cl_pred pa; have qb := cl_pred pb
  have tf := BothV_typed (G := G) pa pb hf; have tg := BothV_typed (G := G) pa pb hg
  have cf := ClsV_typed (G := G) pa pb hf; have cg := ClsV_typed (G := G) pa pb hg
  have t : TY G (rpush (cl bs) (rpush (cl as) rnil)) (.iff (BothV as bs f) (BothV as bs g)) := ⟨⟨tf, tg⟩, tg, tf⟩
  have oH : OK G (.all (cl as) (.all (cl bs) (.iff (BothV as bs f) (BothV as bs g)))) := ⟨qa, qb, t⟩
  refine genC2 rich qa qb (u := .iff (ClsV as bs f) (ClsV as bs g)) ⟨⟨cf, cg⟩, cg, cf⟩ oH fun p q hp hq => ?_
  have k1 := at_two (Ax := Ax) cc qa qb t hp hq
  have k1 : Pr G Ax (.imp _ (.iff (rat2 p q (BothV as bs f)) (rat2 p q (BothV as bs g)))) := k1
  show Pr G Ax (.imp _ (.iff (rat2 p q (ClsV as bs f)) (rat2 p q (ClsV as bs g))))
  rw [open_BothV, open_BothV] at k1
  rw [open_ClsV, open_ClsV]
  have k2 := p20_703b (Ax := Ax) rich cc pa pb hf hp hq
  have k3 := p20_703b (Ax := Ax) rich cc pa pb hg hp hq
  have u2 := (pr_ok cc k2).1.1; have u3 := (pr_ok cc k2).1.2; have u4 := (pr_ok cc k3).1.1; have u5 := (pr_ok cc k3).1.2
  generalize RF.all (cl as) (.all (cl bs) (.iff (BothV as bs f) (BothV as bs g))) = A at *
  generalize RF.ex (cl as) (.ex (cl bs) (Both as bs p q f)) = B at *
  generalize RF.ex (cl as) (.ex (cl bs) (Both as bs p q g)) = C at *
  generalize TwoN as bs p q f = D at *
  generalize TwoN as bs p q g = E at *
  exact line [k1, k2, k3]
/-- ∗20·703, line (2), **emended**: Hp (1) .⊃: f{ẑ(φ!z), ẑ(ψ!z)} .≡_{φ,ψ}. g!{ẑ(φ!z), ẑ(ψ!z)}. PM print "g!{φ!ẑ, ψ!ẑ}". -/
theorem p20_703_2 : Pr G Ax (.imp (.all (cl as) (.all (cl bs) (.iff f g))) (.all (cl as) (.all (cl bs) (.iff (ClsV as bs f) (ClsV as bs g))))) :=
  syll cc (p20_703_1b (Ax := Ax) rich cc pa pb hf hg) (p20_703_1c (Ax := Ax) rich cc pa pb hf hg)
end Pair
section Pair
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as bs : Args} (pa : PredicativeA as) (pb : PredicativeA bs) {f : RF} (hf : TY G (rpush (cl bs) (rpush (cl as) rnil)) f)
include rich cc pa pb hf
/-- ∗20·703, line (3) [(2) . ∗10·11, and ∗10·28 where PM print ∗10·281]. -/
theorem p20_703_3b : Pr G Ax (.imp (compN (A2 (cl as) (cl bs)) (maxOrder (A2 (cl as) (cl bs)) + 1) f) (cel (Has703 as bs f))) := by
  have qa := cl_pred pa; have qb := cl_pred pb
  have p2 := pa2 qa qb
  have a1 : TY G (pushN as (rpush (cl bs) (rpush (cl as) (rpush (cl (A2 (cl as) (cl bs))) rnil)))) (lN as (cv as)) := q_lN (cv_typed as _) _
  have b1 : TY G (pushN bs (rpush (cl as) (rpush (cl bs) (rpush (cl as) (rpush (cl (A2 (cl as) (cl bs))) rnil))))) (lN bs (cv bs)) := q_lN (as := bs) (cv_typed bs _) _
  let L : RF := cel (.cls as (.base (lN as (cv as))) (.cls bs (.base (lN bs (cv bs))) (.base (far 3 f))))
  let R : RF := cel (.cls as (.base (lN as (cv as))) (.cls bs (.base (lN bs (cv bs))) (.base (.atom (app (app (bound 4) (bound 1)) (bound 0))))))
  have tL : TY G (rpush (cl bs) (rpush (cl as) (rpush (cl (A2 (cl as) (cl bs))) rnil))) L := cel_typed (c := .cls as (.base _) (.cls bs (.base _) (.base _))) ⟨pa, a1, pb, b1, far_typed 3 hf⟩
  have tR : TY G (rpush (cl bs) (rpush (cl as) (rpush (cl (A2 (cl as) (cl bs))) rnil))) R := cel_typed (c := .cls as (.base _) (.cls bs (.base _) (.base _))) ⟨pa, a1, pb, b1, _, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩
  have tW : TY G (rpush (cl (A2 (cl as) (cl bs))) rnil) (.all (cl as) (.all (cl bs) (.iff L R))) := ⟨qa, qb, ⟨tL, tR⟩, tR, tL⟩
  have tC : TY G (rpush (cl (A2 (cl as) (cl bs))) rnil) (allN (A2 (cl as) (cl bs)) (.iff (lN (A2 (cl as) (cl bs)) f) (cv (A2 (cl as) (cl bs))))) :=
    allN_q p2 ⟨⟨q_lN (as := A2 (cl as) (cl bs)) hf _, cv_typed _ _⟩, cv_typed _ _, q_lN (as := A2 (cl as) (cl bs)) hf _⟩
  show Pr G Ax (.imp (.ex (cl (A2 (cl as) (cl bs))) (allN (A2 (cl as) (cl bs)) (.iff (lN (A2 (cl as) (cl bs)) f) (cv (A2 (cl as) (cl bs)))))) (.ex (cl (A2 (cl as) (cl bs))) (.all (cl as) (.all (cl bs) (.iff L R)))))
  refine ex_imp rich cc (cl_pred p2) tC tW fun F hF => ?_
  have e0 : rat F (allN (A2 (cl as) (cl bs)) (.iff (lN (A2 (cl as) (cl bs)) f) (cv (A2 (cl as) (cl bs))))) = .all (cl as) (.all (cl bs) (.iff f (.atom (app (app (free F) (bound 1)) (bound 0))))) := by
    show rapply _ (allN _ _) = _
    rw [apply_allN]
    show allN (A2 (cl as) (cl bs)) (.iff (rapply _ (lN (A2 (cl as) (cl bs)) f)) (rapply _ (cv (A2 (cl as) (cl bs))))) = _
    rw [open_cv, open_lN]; rfl
  have inner : ∀ w : RF, rapply (under (under (openA (free F)))) (cel (.cls as (.base (lN as (cv as))) (.cls bs (.base (lN bs (cv bs))) (.base w)))) =
      cel (.cls as (.base (lN as (cv as))) (.cls bs (.base (lN bs (cv bs))) (.base (rapply (under (under (under (under (openA (free F)))))) w)))) := fun w => by
    rw [← cel_apply]
    show cel (.cls as (.base (rapply _ (lN as (cv as)))) (.cls bs (.base (rapply _ (lN bs (cv bs)))) (.base _))) = _
    rw [lN_cv, lN_cv, lettB_bound as _ (j := 1) rfl, lettB_bound bs _ (j := 1) rfl]
  have e1 : rapply (under (under (openA (free F)))) L = ClsV as bs f := by
    refine (inner _).trans (congrArg (fun w => cel (.cls as (.base (lN as (cv as))) (.cls bs (.base (lN bs (cv bs))) (.base w)))) ?_)
    refine (rapply_then (e := under (under ⟨free, fun i => bound (i+2)⟩)) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩)
  have e2 : rapply (under (under (openA (free F)))) R = ClsV as bs (.atom (app (app (free F) (bound 1)) (bound 0))) := inner _
  rw [e0]
  show Pr G Ax (.imp _ (.all (cl as) (.all (cl bs) (.iff (rapply (under (under (openA (free F)))) L) (rapply (under (under (openA (free F)))) R)))))
  rw [e1, e2]
  exact p20_703_2 (Ax := Ax) rich cc pa pb hf (q_lett (as := A2 (cl as) (cl bs)) hF)
/-- **∗20·703, ∗21·703 ·704 ·705** [(3) . ∗12·11], by the lines in the printed order. -/
theorem p20_703_lines (r : RedAt G Ax (A2 (cl as) (cl bs)) f) : Pr G Ax (cel (Has703 as bs f)) :=
  .mp (qtrace_predicative.mpr r) (p20_703_3b (Ax := Ax) rich cc pa pb hf)
end Pair

/-! ## 5. The formulas are those of the earlier theorems -/

section Same
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {b : RTy} (qb : Predicative b) {f : RF}
example (hf : TY G (rpush b (rpush (cl as) rnil)) f) (r : RedAt G Ax (A2 (cl as) b) f) : OneFormula (g_701 rich cc pa qb hf r) (p20_701_lines rich cc pa qb hf r) := rfl
example (hf : TY G (rpush (cl as) (rpush b rnil)) f) (r : RedAt G Ax (A2 b (cl as)) f) : OneFormula (g_702 rich cc pa qb hf r) (p20_702_lines rich cc pa qb hf r) := rfl
end Same
end M3

#print axioms M3.p20_51b
#print axioms M3.p20_52a
#print axioms M3.p14_21_class
#print axioms M3.p20_56_cited
#print axioms M3.p20_701b
#print axioms M3.p20_702b
#print axioms M3.p20_701_lines
#print axioms M3.p20_702_lines
#print axioms M3.lettB_bound
#print axioms M3.lettB_free
#print axioms M3.lN_cv
#print axioms M3.lettB_typed
#print axioms M3.open_BothV
#print axioms M3.open_ClsV
#print axioms M3.far_typed
#print axioms M3.BothV_typed
#print axioms M3.ClsV_typed
#print axioms M3.p20_703_1b
#print axioms M3.p20_703_1c
#print axioms M3.p20_703_2
#print axioms M3.p20_703_3b
#print axioms M3.p20_703_lines
