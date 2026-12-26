import Research.M3.Star20Printed
/-
CC-112, CC-116 · Further printed demonstrations of ∗20 and ∗21: ·112 ·191 ·35 ·53 ·54 ·63 ·7, and ·5 ·8 ·81.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

As in `Star20Printed`. ∗20·112 is the one place in ∗21 where the relations need ∗12·1 and not
∗12·11 (p. 214): the function reduced has one argument, the relation. In ∗20·53 "∗10·1" is
again ∗20·17. ∗20·62 is proved in `ClassTheorems` (`g_62`) as printed, by ∗10·11.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

section
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {ψ χ : RF} {f : RF}
  (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (pushN as rnil) χ) (hf : TY G (rpush (cl as) rnil) f)
/-- "f(φ!ẑ)" with one more variable outside, and that variable given the name F. -/
theorem open_under_clv (as : Args) (F : Nat) (f : RF) : rapply (under (openA (free F))) (cel (clv as (.base (lift1 f)))) = cel (clv as (.base f)) := by
  show rapply _ (cel (.cls as (.base (cv as)) (.base (lift1 (lift1 f))))) = cel (.cls as (.base (cv as)) (.base (lift1 f)))
  rw [p20_1, p20_1, apply_Cl0, lift1_under, open_lift1]
  refine congrArg (fun p => Cl0 as p (lift1 f)) ?_
  show RF.atom (act _ _) = _
  rw [act_sp _ _ _ fun _ h => undN_lt _ h]
  exact congrArg (fun t => RF.atom (sp _ t)) (undN_bound (lenA as) (under (openA (free F))) 0 0 rfl)
theorem open_under_app (as : Args) (F : Nat) : rapply (under (openA (free F))) (cel (.cls as (.base (cv as)) (.base (.atom (app (bound 2) (bound 0)))))) = cel (clv as (.base (.atom (app (free F) (bound 0))))) := by
  show _ = cel (.cls as (.base (cv as)) (.base (.atom (app (free F) (bound 0)))))
  rw [p20_1, p20_1, apply_Cl0]
  refine congrArg (fun p => Cl0 as p (.atom (app (free F) (bound 0)))) ?_
  show RF.atom (act _ _) = _
  rw [act_sp _ _ _ fun _ h => undN_lt _ h]
  exact congrArg (fun t => RF.atom (sp _ t)) (undN_bound (lenA as) (under (openA (free F))) 0 0 rfl)
include rich cc pa
include hf in
/-- **∗20·112, ∗20·7** [∗12·1 . ∗20·111]; for ∗21·112 also it is ∗12·1. -/
theorem p20_112 (r : RedAt G Ax (A1 (cl as)) f) :
    Pr G Ax (.ex (cl (A1 (cl as))) (.all (cl as) (.iff (cel (clv as (.base (lift1 f)))) (cel (.cls as (.base (cv as)) (.base (.atom (app (bound 2) (bound 0))))))))) := by
  have pc := cl_pred pa
  have pP := cl_pred (pa1 pc)
  have t1 : TY G (rpush (cl as) (rpush (cl (A1 (cl as))) rnil)) (cel (clv as (.base (lift1 f)))) := cel_typed (t_clv (f := .base (lift1 f)) pa (q_lift hf _))
  have t2 : TY G (rpush (cl as) (rpush (cl (A1 (cl as))) rnil)) (cel (.cls as (.base (cv as)) (.base (.atom (app (bound 2) (bound 0)))))) := cel_typed (c := .cls as (.base _) (.base _)) ⟨pa, cv_typed as _, _, .ap (.idx rfl) (.idx rfl)⟩
  have t : TY G (rpush (cl (A1 (cl as))) rnil) (.all (cl as) (.iff (cel (clv as (.base (lift1 f)))) (cel (.cls as (.base (cv as)) (.base (.atom (app (bound 2) (bound 0)))))))) := ⟨pc, ⟨t1, t2⟩, t2, t1⟩
  refine red_some rich cc (as := A1 (cl as)) (pa1 pc) hf r ⟨pP, t⟩ fun F hF => ?_
  have tF : TY G (rpush (cl as) rnil) (.atom (app (free F) (bound 0))) := ⟨_, .ap (.var hF) (.idx rfl)⟩
  have k := QTrace.exI (Ax := Ax) hF t pP
  have e : rat F (.all (cl as) (.iff (cel (clv as (.base (lift1 f)))) (cel (.cls as (.base (cv as)) (.base (.atom (app (bound 2) (bound 0)))))))) = .all (cl as) (.iff (cel (clv as (.base f))) (cel (clv as (.base (.atom (app (free F) (bound 0))))))) := by
    show RF.all _ (.iff (rapply (under _) _) (rapply (under _) _)) = _
    rw [open_under_clv, open_under_app]
  rw [e] at k
  have one := p20_111 (Ax := Ax) rich cc pa hf tF
  have oA : OK G (.all (cl as) (.iff f (.atom (app (free F) (bound 0))))) := ⟨pc, ⟨hf, tF⟩, tF, hf⟩
  have oB : OK G (Coex (A1 (cl as)) (lett (A1 (cl as)) F) f) := ⟨pc, ⟨tF, hf⟩, hf, tF⟩
  have o1 : TY G (rpush (cl as) rnil) (cel (clv as (.base f))) := cel_typed (t_clv (f := .base f) pa hf)
  have o2 : TY G (rpush (cl as) rnil) (cel (clv as (.base (.atom (app (free F) (bound 0)))))) := cel_typed (t_clv (f := .base (.atom (app (free F) (bound 0)))) pa tF)
  have oC : OK G (.all (cl as) (.iff (cel (clv as (.base f))) (cel (clv as (.base (.atom (app (free F) (bound 0)))))))) := ⟨pc, ⟨o1, o2⟩, o2, o1⟩
  have oD : OK G (.ex (cl (A1 (cl as))) (.all (cl as) (.iff (cel (clv as (.base (lift1 f)))) (cel (.cls as (.base (cv as)) (.base (.atom (app (bound 2) (bound 0))))))))) := ⟨pP, t⟩
  have s : Pr G Ax (.imp (Coex (A1 (cl as)) (lett (A1 (cl as)) F) f) (.all (cl as) (.iff f (.atom (app (free F) (bound 0)))))) := sm_symm (Ax := Ax) rich cc (as := A1 (cl as)) (pa1 pc) tF hf
  exact line [s, one, k]
omit rich cc in
include hf in
/-- **∗20·63** [(∗20·07) . ∗10·12]. -/
theorem p20_63 {p : RF} (hp : OK G p) : Pr G Ax (.imp (.all (cl as) (.disj (rshift p) (cel (clv as (.base f))))) (.disj p (.all (cl as) (cel (clv as (.base f)))))) :=
  .dist (cl_pred pa) hp (cel_typed (t_clv (f := .base f) pa hf))
include hψ
/-- **∗20·191** [∗20·18·19 . ∗10·22]. -/
theorem p20_191 (hχ : TY G (pushN as rnil) χ) (r : RedAt G Ax as ψ) (sb : HSubs G Ax (cl as) (fitF as ψ)) (red2 : ∀ g, G g = some (cl as) → RedAt G Ax (A1 (cl as)) (fitF as (lett as g))) :
    Pr G Ax (.iff (Eq0 as ψ χ) (.all (cl (A1 (cl as))) (.iff (atF as ψ) (atF as χ)))) := by
  have pP := cl_pred (pa1 (cl_pred pa))
  have a1 : ∀ {p}, TY G (pushN as rnil) p → TY G (rpush (cl (A1 (cl as))) rnil) (atF as p) := fun h => q_Cl0 pa (q_lN h _) ⟨_, .ap (.idx rfl) (.idx rfl)⟩
  have t : TY G (rpush (cl (A1 (cl as))) rnil) (.iff (atF as ψ) (atF as χ)) := ⟨⟨a1 hψ, a1 hχ⟩, a1 hχ, a1 hψ⟩
  have t' : TY G (rpush (cl (A1 (cl as))) rnil) (.imp (atF as ψ) (atF as χ)) := ⟨a1 hψ, a1 hχ⟩
  have oE := ok_Eq0 pa hψ hχ
  have oA : OK G (.all (cl (A1 (cl as))) (.iff (atF as ψ) (atF as χ))) := ⟨pP, t⟩
  have oB : OK G (.all (cl (A1 (cl as))) (.imp (atF as ψ) (atF as χ))) := ⟨pP, t'⟩
  have one : Pr G Ax (.imp (Eq0 as ψ χ) (.all (cl (A1 (cl as))) (.iff (atF as ψ) (atF as χ)))) := genC rich pP oE t fun F hF => by
    show Pr G Ax (.imp _ (.iff (rat F (atF as ψ)) (rat F (atF as χ))))
    rw [open_atF, open_atF]
    exact p20_18 (Ax := Ax) rich cc pa hψ hχ sb ⟨_, .ap (.var hF) (.idx rfl)⟩
  have two : Pr G Ax (.imp (.all (cl (A1 (cl as))) (.iff (atF as ψ) (atF as χ))) (.all (cl (A1 (cl as))) (.imp (atF as ψ) (atF as χ)))) := genC rich pP oA t' fun F hF => by
    have k := QTrace.inst (Ax := Ax) hF t pP
    have k : Pr G Ax (.imp _ (.iff (rat F (atF as ψ)) (rat F (atF as χ)))) := k
    have o1 := qrat_ok hF (a1 hψ); have o2 := qrat_ok hF (a1 hχ)
    show Pr G Ax (.imp _ (.imp (rat F (atF as ψ)) (rat F (atF as χ))))
    exact line [k]
  exact line [one, two, p20_19 (Ax := Ax) rich cc pa hψ hχ r sb red2]
include hf
/-- **∗20·53** [∗10·1 . ∗20·2 : ∗20·18·21 . Comm . ∗10·11·21]. -/
theorem p20_53 (r : RedAt G Ax as ψ) (sb : ∀ g, G g = some (cl as) → HSubs G Ax (cl as) (fitF as (lett as g))) :
    Pr G Ax (.iff (.all (cl as) (.imp (cel (eqC as (cv as) (lN as ψ))) (cel (clv as (.base f))))) (Cl0 as ψ f)) := by
  have pc := cl_pred pa
  have t1 : TY G (rpush (cl as) rnil) (cel (eqC as (cv as) (lN as ψ))) := cel_typed (t_eqC pa (cv_typed as _) (q_lN hψ _))
  have t2 : TY G (rpush (cl as) rnil) (cel (clv as (.base f))) := cel_typed (t_clv (f := .base f) pa hf)
  have t : TY G (rpush (cl as) rnil) (.imp (cel (eqC as (cv as) (lN as ψ))) (cel (clv as (.base f)))) := ⟨t1, t2⟩
  have oA : OK G (.all (cl as) (.imp (cel (eqC as (cv as) (lN as ψ))) (cel (clv as (.base f))))) := ⟨pc, t⟩
  have oC : OK G (Cl0 as ψ f) := q_Cl0 pa hψ hf
  have one : Pr G Ax (.imp (.all (cl as) (.imp (cel (eqC as (cv as) (lN as ψ))) (cel (clv as (.base f))))) (Cl0 as ψ f)) := red_some rich cc pa hψ r ⟨oA, oC⟩ fun g hg => by
    have k := QTrace.inst (Ax := Ax) hg t pc
    have k : Pr G Ax (.imp _ (.imp (rat g (cel (eqC as (cv as) (lN as ψ)))) (rat g (cel (clv as (.base f)))))) := k
    rw [open_eqV, open_clv] at k
    have l := q_lett hg
    have o1 := ok_same pa l hψ; have o2 := ok_Eq0 pa l hψ
    have o3 : OK G (Cl0 as (lett as g) f) := q_Cl0 pa l hf
    exact line [k, p20_13 (Ax := Ax) rich cc pa l hψ (red_predicative pa rich cc hg), p20_11 (Ax := Ax) rich cc pa l hψ hf]
  have two : Pr G Ax (.imp (Cl0 as ψ f) (.all (cl as) (.imp (cel (eqC as (cv as) (lN as ψ))) (cel (clv as (.base f)))))) := genC rich pc oC t fun g hg => by
    show Pr G Ax (.imp _ (.imp (rat g (cel (eqC as (cv as) (lN as ψ)))) (rat g (cel (clv as (.base f))))))
    rw [open_eqV, open_clv]
    have l := q_lett hg
    have o2 := ok_Eq0 pa l hψ
    have o3 : OK G (Cl0 as (lett as g) f) := q_Cl0 pa l hf
    exact line [p20_18 (Ax := Ax) rich cc pa l hψ (sb g hg) hf]
  exact line [one, two]
/-- **∗20·54** [∗20·18 . ∗10·11·23 : ∗20·2 . ∗3·2 . ∗10·24]. -/
theorem p20_54 (r : RedAt G Ax as ψ) (sb : ∀ g, G g = some (cl as) → HSubs G Ax (cl as) (fitF as (lett as g))) :
    Pr G Ax (.iff (.ex (cl as) (.conj (cel (eqC as (cv as) (lN as ψ))) (cel (clv as (.base f))))) (Cl0 as ψ f)) := by
  have pc := cl_pred pa
  have t1 : TY G (rpush (cl as) rnil) (cel (eqC as (cv as) (lN as ψ))) := cel_typed (t_eqC pa (cv_typed as _) (q_lN hψ _))
  have t2 : TY G (rpush (cl as) rnil) (cel (clv as (.base f))) := cel_typed (t_clv (f := .base f) pa hf)
  have t : TY G (rpush (cl as) rnil) (.conj (cel (eqC as (cv as) (lN as ψ))) (cel (clv as (.base f)))) := ⟨t1, t2⟩
  have oA : OK G (.ex (cl as) (.conj (cel (eqC as (cv as) (lN as ψ))) (cel (clv as (.base f))))) := ⟨pc, t⟩
  have oC : OK G (Cl0 as ψ f) := q_Cl0 pa hψ hf
  have one : Pr G Ax (.imp (.ex (cl as) (.conj (cel (eqC as (cv as) (lN as ψ))) (cel (clv as (.base f))))) (Cl0 as ψ f)) := exE rich pc oC t fun g hg => by
    show Pr G Ax (.imp (.conj (rat g (cel (eqC as (cv as) (lN as ψ)))) (rat g (cel (clv as (.base f))))) _)
    rw [open_eqV, open_clv]
    have l := q_lett hg
    have o2 := ok_Eq0 pa l hψ
    have o3 : OK G (Cl0 as (lett as g) f) := q_Cl0 pa l hf
    exact line [p20_18 (Ax := Ax) rich cc pa l hψ (sb g hg) hf]
  have two : Pr G Ax (.imp (Cl0 as ψ f) (.ex (cl as) (.conj (cel (eqC as (cv as) (lN as ψ))) (cel (clv as (.base f)))))) := red_some rich cc pa hψ r ⟨oC, oA⟩ fun g hg => by
    have k := QTrace.exI (Ax := Ax) hg t pc
    have k : Pr G Ax (.imp (.conj (rat g (cel (eqC as (cv as) (lN as ψ)))) (rat g (cel (clv as (.base f))))) _) := k
    rw [open_eqV, open_clv] at k
    have l := q_lett hg
    have o1 := ok_same pa l hψ; have o2 := ok_Eq0 pa l hψ
    have o3 : OK G (Cl0 as (lett as g) f) := q_Cl0 pa l hf
    exact line [k, p20_13 (Ax := Ax) rich cc pa l hψ (red_predicative pa rich cc hg), p20_11 (Ax := Ax) rich cc pa l hψ hf]
  exact line [one, two]
end

/-- **∗20·35** [∗20·3 . ∗13·11]; ∗13·11 is where ∗13·16 is wanted. -/
theorem p20_35 {a : RTy} (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) (sy : HSymm G Ax a) {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    Pr G Ax (.iff (ident' a x y) (.all (cl (A1 a)) (.iff (cel (memV a (free x))) (cel (memV a (free y)))))) := by
  have pc := cl_pred (pa1 pa)
  have t1 : ∀ {z}, G z = some a → TY G (rpush (cl (A1 a)) rnil) (cel (memV a (free z))) := fun hz => cel_typed (memV_typed (.var hz) pa)
  have tI : ∀ {z w}, G z = some a → G w = some a → TY G (rpush (cl (A1 a)) rnil) (.imp (cel (memV a (free z))) (cel (memV a (free w)))) := fun h k => ⟨t1 h, t1 k⟩
  have oI : ∀ {z w}, G z = some a → G w = some a → OK G (.all (cl (A1 a)) (.imp (cel (memV a (free z))) (cel (memV a (free w))))) := fun h k => ⟨pc, tI h k⟩
  have o1 := oI hx hy; have o2 := oI hy hx
  have o3 : OK G (ident' a x y) := q_ident pa (.var hx) (.var hy)
  have o4 : OK G (ident' a y x) := q_ident pa (.var hy) (.var hx)
  have h1 := t1 hx; have h2 := t1 hy
  have o5 : OK G (.all (cl (A1 a)) (.iff (cel (memV a (free x))) (cel (memV a (free y))))) := ⟨pc, tI hx hy, tI hy hx⟩
  exact line [p20_34 (Ax := Ax) rich cc pa hx hy, p20_34 (Ax := Ax) rich cc pa hy hx, qtrace_predicative.mpr (sy hx hy), all_conj (Ax := Ax) rich cc pc (tI hx hy) (tI hy hx)]
section Rest
variable {a : RTy} (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) {φ ψ : RF} (hφ : TY G (rpush a rnil) φ) (hψ : TY G (rpush a rnil) ψ)
include rich cc pa hφ
include hψ in
/-- **∗20·5** [∗14·1 . ∗20·3 . ∗14·1]. -/
theorem p20_5 (r : RedAt G Ax (A1 a) ψ) : Pr G Ax (.iff (cel (.scope a (.base φ) (mem1 a (lN (A1 a) ψ) (bound 0)))) (cel (.scope a (.base φ) (.base ψ)))) := by
  have tT : TY G (rpush a rnil) (isThe a φ) := q_isThe pa hφ
  have tM : TY G (rpush a rnil) (cel (mem1 a (lN (A1 a) ψ) (bound 0))) := cel_typed (mem1_typed (q_lN (as := A1 a) hψ a) (.idx rfl) pa)
  show Pr G Ax (.iff (.ex a (.conj (isThe a φ) (cel (mem1 a (lN (A1 a) ψ) (bound 0))))) (.ex a (.conj (isThe a φ) ψ)))
  refine ex_iff rich cc pa ⟨tT, tM⟩ ⟨tT, hψ⟩ fun y hy => ?_
  have k := qtrace_predicative.mpr (p20_3 rich cc pa hψ hy r).five
  have e : rat y (cel (mem1 a (lN (A1 a) ψ) (bound 0))) = Cl0 (A1 a) ψ (.atom (app (bound 0) (free y))) := by
    show rapply _ _ = _
    rw [show cel (mem1 a (lN (A1 a) ψ) (bound 0)) = Cl0 (A1 a) (lN (A1 a) ψ) (.atom (app (bound 0) (bound 1))) from p20_1 _ _ _, apply_Cl0, open_lN]; rfl
  show Pr G Ax (.iff (.conj (rat y (isThe a φ)) (rat y (cel (mem1 a (lN (A1 a) ψ) (bound 0))))) (.conj (rat y (isThe a φ)) (rat y ψ)))
  rw [e]
  have o1 := qrat_ok hy tT; have o2 := qrat_ok hy hψ
  have o3 : OK G (Cl0 (A1 a) ψ (.atom (app (bound 0) (free y)))) := q_Cl0 (as := A1 a) (pa1 pa) hψ ⟨_, .ap (.idx rfl) (.var hy)⟩
  have k : Pr G Ax (.iff (Cl0 (A1 a) ψ (.atom (app (bound 0) (free y)))) (rat y ψ)) := k
  exact line [k]
/-- **∗20·8** [∗13·3 . ∗10·11·21 . ∗20·15]. -/
theorem p20_8 {x : Nat} (hx : G x = some a) (r : RedAt G Ax (A1 a) (.disj φ (.neg φ))) :
    Pr G Ax (.imp (rat x (.disj φ (.neg φ))) (Eq0 (A1 a) (.disj φ (.neg φ)) (.disj (eqz a x) (.neg (eqz a x))))) := by
  have tz : TY G (rpush a rnil) (eqz a x) := q_ident pa (.idx rfl) (.var hx)
  have t1 : TY G (rpush a rnil) (.disj φ (.neg φ)) := ⟨hφ, hφ⟩
  have t2 : TY G (rpush a rnil) (.disj (eqz a x) (.neg (eqz a x))) := ⟨tz, tz⟩
  have t : TY G (rpush a rnil) (.iff (.disj φ (.neg φ)) (.disj (eqz a x) (.neg (eqz a x)))) := ⟨⟨t1, t2⟩, t2, t1⟩
  have oH : OK G (rat x (.disj φ (.neg φ))) := qrat_ok hx t1
  have one : Pr G Ax (.imp (rat x (.disj φ (.neg φ))) (Coex (A1 a) (.disj φ (.neg φ)) (.disj (eqz a x) (.neg (eqz a x))))) := genC rich pa oH t fun y hy => by
    have o1 := qrat_ok hy hφ; have o2 := qrat_ok hy tz; have o3 := qrat_ok hx hφ
    show Pr G Ax (.imp (.disj (rat x φ) (.neg (rat x φ))) (.iff (.disj (rat y φ) (.neg (rat y φ))) (.disj (rat y (eqz a x)) (.neg (rat y (eqz a x))))))
    exact line []
  have o4 := ok_same (as := A1 a) (pa1 pa) t1 t2; have o5 := ok_Eq0 (as := A1 a) (pa1 pa) t1 t2
  exact line [one, p20_13 (Ax := Ax) rich cc (as := A1 a) (pa1 pa) t1 t2 r]
include hψ
/-- **∗20·81** [∗20·8 twice . ∗10·13·121 . ∗20·24]. The route wants ∗12·1 at the third function also,
    "x = a .∨. x ≠ a"; `star20_81` wants it at the first alone. -/
theorem p20_81 (mm : Leib G Ax (A1 a)) {x : Nat} (hx : G x = some a) (r : RedAt G Ax (A1 a) (.disj φ (.neg φ))) (r' : RedAt G Ax (A1 a) (.disj ψ (.neg ψ))) (r'' : RedAt G Ax (A1 a) (.disj (eqz a x) (.neg (eqz a x)))) :
    Pr G Ax (.imp (.conj (rat x (.disj φ (.neg φ))) (rat x (.disj ψ (.neg ψ)))) (Eq0 (A1 a) (.disj φ (.neg φ)) (.disj ψ (.neg ψ)))) := by
  have tz : TY G (rpush a rnil) (eqz a x) := q_ident pa (.idx rfl) (.var hx)
  have t1 : TY G (rpush a rnil) (.disj φ (.neg φ)) := ⟨hφ, hφ⟩
  have t2 : TY G (rpush a rnil) (.disj ψ (.neg ψ)) := ⟨hψ, hψ⟩
  have t3 : TY G (rpush a rnil) (.disj (eqz a x) (.neg (eqz a x))) := ⟨tz, tz⟩
  have p1 := pa1 pa
  have o1 : OK G (rat x (.disj φ (.neg φ))) := qrat_ok hx t1
  have o2 : OK G (rat x (.disj ψ (.neg ψ))) := qrat_ok hx t2
  have e1 := ok_Eq0 (as := A1 a) p1 t1 t3; have e2 := ok_Eq0 (as := A1 a) p1 t2 t3; have e3 := ok_Eq0 (as := A1 a) p1 t1 t2
  have L : ∀ p, TY G (rpush a rnil) p → HSubs G Ax (cl (A1 a)) (fitF (A1 a) p) := fun p h => leib_subs rich cc (as := A1 a) p1 h mm
  exact line [p20_8 (Ax := Ax) rich cc pa hφ hx r, p20_8 (Ax := Ax) rich cc pa hψ hx r', p20_24 (Ax := Ax) rich cc (as := A1 a) p1 (φ := .disj (eqz a x) (.neg (eqz a x))) t1 t2 t3 r'' r r' (L _ t3) (L _ t1) (L _ t2)]
end Rest
end M3

#print axioms M3.open_under_clv
#print axioms M3.open_under_app
#print axioms M3.p20_112
#print axioms M3.p20_63
#print axioms M3.p20_191
#print axioms M3.p20_53
#print axioms M3.p20_54
#print axioms M3.p20_35
#print axioms M3.p20_5
#print axioms M3.p20_8
#print axioms M3.p20_81
