import Research.M3.Star20PrintedD
import Research.M3.Star14PrintedPairs
/-
CC-112, CC-116 · The printed demonstrations of ∗20·633 ·701 ·702 ·703 and of ∗21·633 ·701 to
·705: two variables, one or both of them classes.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

∗20·701 and ·702 are "as in ∗20·112, using ∗12·11 instead of ∗12·1": ∗12·11 gives
g with f(φ!ẑ, x) ≡ g!(φ!ẑ, x) for all φ and x, and ∗20·111 then puts ẑ(φ!z) for φ!ẑ, x being
fixed. ∗20·703 has a demonstration of its own, and its lines are given separately: (1)
`p20_703_1`, the line after it `p20_703a`, ∗20·1 with ∗10·35 `p20_703b`, (2) `p20_703c`, (3)
`p20_703_3`. Since the two lists `as` and `bs` are any,
that one proof is also the omitted one of ∗21·703 ·704 ·705.

∗20·633 "follows at once from ∗11·07". In PM that is a primitive proposition. Here it is a rule
derived from ∗10·1 and ∗10·11·21 (`cite11_07`).
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. Three names put for three variables -/

/-- x for the first variable, h for the second, F for the third. -/
def three3 (F h x : Nat) : Action := ⟨free, fun | 0 => free x | 1 => free h | 2 => free F | i+3 => bound i⟩
theorem open_three (F h x : Nat) (p : RF) : rat x (rapply (under (openA (free h))) (rapply (under (under (openA (free F)))) p)) = rapply (three3 F h x) p := by
  let e : Action := ⟨free, fun | 0 => bound 0 | 1 => free h | 2 => free F | i+3 => bound (i+1)⟩
  have h1 : rapply (under (openA (free h))) (rapply (under (under (openA (free F)))) p) = rapply e p :=
    rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | 2 => rfl | _+3 => rfl⟩
  rw [h1]
  exact rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | 2 => rfl | _+3 => rfl⟩
theorem apply_cls (as : Args) (s : Action) (p f : RF) : rapply s (cel (.cls as (.base p) (.base f))) = Cl0 as (rapply (undN (lenA as) s) p) (rapply (under s) f) := by
  rw [p20_1, apply_Cl0]
/-- The variable φ, one other being between, becomes the name h. -/
theorem second_cv (as : Args) (s : Action) (h : Nat) (e : s.idx 1 = free h) : rapply (undN (lenA as) s) (lN as (cv as)) = lett as h := by
  show RF.atom (act _ (act _ _)) = _
  rw [act_sp _ _ _ fun _ h => undN_lt _ h, act_sp _ _ _ fun _ h => undN_lt _ h]
  refine congrArg (fun t => RF.atom (sp _ t)) ?_
  show act _ ((undN (lenA as) weak).idx (lenA as + 0)) = _
  rw [undN_bound (lenA as) weak 0 1 rfl]
  exact undN_free (lenA as) s 1 h e
theorem lett_fixed (as : Args) (s : Action) (n : ∀ z, s.name z = free z) (h : Nat) : rapply (undN (lenA as) s) (lett as h) = lett as h := by
  show RF.atom (act _ _) = _
  rw [act_sp _ _ _ fun _ h => undN_lt _ h]
  exact congrArg (fun t => RF.atom (sp _ t)) (undN_name (lenA as) s n h)

/-! ## 2. ∗20·633 -/

section Exchange
variable {a b : RTy} (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) (pb : Predicative b) {p : RF} (hp : TY G (rpush b (rpush a rnil)) p)
include rich cc pa pb hp
/-- ∗11·07 as an implication [∗11·1 . ∗11·11·3]. -/
theorem cite11_07 : Pr G Ax (.imp (.all a (.all b p)) (.all b (.all a (exch p)))) :=
  genC2 rich pb pa (q_swap hp) ⟨pa, pb, hp⟩ fun y x hy hx => by
    have k := at_two (Ax := Ax) cc pa pb hp hx hy
    show Pr G Ax (.imp _ (rat x (rapply (under (openA (free y))) (exch p))))
    rw [← open_exch]; exact k
end Exchange
/-- f(α, β), α and β being the loose variables. -/
abbrev TwoV (as bs : Args) (f : RF) : RF := cel (.cls as (.base (lN as (cv as))) (.cls bs (.base (lN bs (cv bs))) (.base (lift2 (lift2 f)))))
theorem TwoV_typed {as bs : Args} (pa : PredicativeA as) (pb : PredicativeA bs) {f : RF} (hf : TY G (rpush (cl bs) (rpush (cl as) rnil)) f) : TY G (rpush (cl bs) (rpush (cl as) rnil)) (TwoV as bs f) :=
  cel_typed (c := .cls as (.base _) (.cls bs (.base _) (.base _))) ⟨pa, q_lN (cv_typed as _) _, pb, q_lN (as := bs) (cv_typed bs _) _, q_lift2 (q_lift2 hf _) _⟩
section Exchange
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as bs : Args} (pa : PredicativeA as) (pb : PredicativeA bs) {p f : RF}
include rich cc pa pb
/-- **∗20·633, ∗21·633** [∗11·07], in both directions, for any function of two functions. -/
theorem p20_633 (hp : TY G (rpush (cl bs) (rpush (cl as) rnil)) p) : HTrace G Ax (.all (cl as) (.all (cl bs) p)) ↔ HTrace G Ax (.all (cl bs) (.all (cl as) (exch p))) := by
  have qa := cl_pred pa; have qb := cl_pred pb
  have e : exch (exch p) = p := (rapply_then (e := ⟨free, bound⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).trans (rapply_same p _ (fun _ => rfl) fun _ => rfl)
  constructor <;> intro d
  · exact qtrace_predicative.mp (.mp (qtrace_predicative.mpr d) (cite11_07 rich cc qa qb hp))
  · have k := cite11_07 (Ax := Ax) rich cc qb qa (q_swap hp)
    have k : Pr G Ax (.imp (.all (cl bs) (.all (cl as) (exch p))) (.all (cl as) (.all (cl bs) (exch (exch p))))) := k
    rw [e] at k
    exact qtrace_predicative.mp (.mp (qtrace_predicative.mpr d) k)
/-- The same at f(α, β), "because f(α, β) is a function of the defining functions of α and β". -/
theorem p20_633c (hf : TY G (rpush (cl bs) (rpush (cl as) rnil)) f) : HTrace G Ax (.all (cl as) (.all (cl bs) (TwoV as bs f))) ↔ HTrace G Ax (.all (cl bs) (.all (cl as) (exch (TwoV as bs f)))) :=
  p20_633 rich cc pa pb (TwoV_typed pa pb hf)
end Exchange

/-! ## 3. ∗20·701 and ·702 -/

section One
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {b : RTy} (qb : Predicative b) {f : RF}
include rich cc pa qb
/-- **∗20·701, ∗21·701** [∗12·11 . ∗20·111], as in ∗20·112. -/
theorem p20_701 (hf : TY G (rpush b (rpush (cl as) rnil)) f) (r : RedAt G Ax (A2 (cl as) b) f) :
    Pr G Ax (cel (.ex (cl (A2 (cl as) b)) (.all (cl as) (.all b (.iff
      (.cls as (.base (lN as (cv as))) (.base (rapply ⟨free, fun i => match i with | 0 => bound 1 | 1 => bound 0 | i+2 => bound (i+4)⟩ f)))
      (.cls as (.base (lN as (cv as))) (.base (.atom (app (app (bound 3) (bound 0)) (bound 1)))))))))) := by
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
  show Pr G Ax (.ex (cl (A2 (cl as) b)) (.all (cl as) (.all b (.iff L R))))
  -- ∗12·11
  refine red_some rich cc (as := A2 (cl as) b) p2 hf r ⟨cl_pred p2, tW⟩ fun F hF => ?_
  have tl : TY G (rpush b (rpush (cl as) rnil)) (lett (A2 (cl as) b) F) := q_lett (as := A2 (cl as) b) hF
  have tH : TY G (rpush b (rpush (cl as) rnil)) (.iff (lett (A2 (cl as) b) F) f) := ⟨⟨tl, hf⟩, hf, tl⟩
  have oH : OK G (Coex (A2 (cl as) b) (lett (A2 (cl as) b) F) f) := ⟨qa, qb, tH⟩
  refine syll cc ?_ (QTrace.exI (Ax := Ax) hF tW (cl_pred p2))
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
  have k1 : Pr G Ax (.imp (Coex (A2 (cl as) b) (lett (A2 (cl as) b) F) f) (.all (cl as) (.iff (rat x f) (.atom (app (app (free F) (bound 0)) (free x)))))) :=
    genC rich qa oH (u := .iff (rat x f) (.atom (app (app (free F) (bound 0)) (free x)))) ⟨⟨tf, tg⟩, tg, tf⟩ fun k hk => by
      have i := at_two (Ax := Ax) cc qa qb tH hk hx
      have e : rat k (rat x f) = rat2 k x f := by
        refine (rapply_then (e := ⟨free, fun | 0 => free x | 1 => free k | i+2 => bound i⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).trans (rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).symm
      show Pr G Ax (.imp _ (.iff (rat k (rat x f)) (.atom (app (app (free F) (free k)) (free x)))))
      rw [e]
      have i : Pr G Ax (.imp (Coex (A2 (cl as) b) (lett (A2 (cl as) b) F) f) (.iff (.atom (app (app (free F) (free k)) (free x))) (rat2 k x f))) := i
      have o1 := (pr_ok cc i).2.1.1; have o2 := (pr_ok cc i).2.1.2
      generalize rat2 k x f = A at *
      generalize Coex (A2 (cl as) b) (lett (A2 (cl as) b) F) f = B at *
      generalize RF.atom (app (app (free F) (free k)) (free x)) = C at *
      exact line [i]
  -- ∗20·111
  have k2 := p20_111 (Ax := Ax) rich cc pa tf tg
  have t1 := cel_typed (t_clv (f := .base (rat x f)) pa tf); have t2 := cel_typed (t_clv (f := .base (.atom (app (app (free F) (bound 0)) (free x)))) pa tg)
  have k3 := QTrace.inst (Ax := Ax) hh (u := .iff _ _) ⟨⟨t1, t2⟩, t2, t1⟩ qa
  have k3 : Pr G Ax (.imp _ (.iff (rat h (cel (clv as (.base (rat x f))))) (rat h (cel (clv as (.base (.atom (app (app (free F) (bound 0)) (free x))))))))) := k3
  rw [open_clv, open_clv] at k3
  exact syll cc k1 (syll cc k2 k3)
/-- **∗20·702, ∗21·702** ["Proof as in ∗20·701"]. -/
theorem p20_702 (hf : TY G (rpush (cl as) (rpush b rnil)) f) (r : RedAt G Ax (A2 b (cl as)) f) :
    Pr G Ax (cel (.ex (cl (A2 b (cl as))) (.all (cl as) (.all b (.iff
      (.cls as (.base (lN as (cv as))) (.base (rapply ⟨free, fun i => match i with | 0 => bound 0 | 1 => bound 1 | i+2 => bound (i+4)⟩ f)))
      (.cls as (.base (lN as (cv as))) (.base (.atom (app (app (bound 3) (bound 1)) (bound 0)))))))))) := by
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
  show Pr G Ax (.ex (cl (A2 b (cl as))) (.all (cl as) (.all b (.iff L R))))
  -- ∗12·11
  refine red_some rich cc (as := A2 b (cl as)) p2 hf r ⟨cl_pred p2, tW⟩ fun F hF => ?_
  have tl : TY G (rpush (cl as) (rpush b rnil)) (lett (A2 b (cl as)) F) := q_lett (as := A2 b (cl as)) hF
  have tH : TY G (rpush (cl as) (rpush b rnil)) (.iff (lett (A2 b (cl as)) F) f) := ⟨⟨tl, hf⟩, hf, tl⟩
  have oH : OK G (Coex (A2 b (cl as)) (lett (A2 b (cl as)) F) f) := ⟨qb, qa, tH⟩
  refine syll cc ?_ (QTrace.exI (Ax := Ax) hF tW (cl_pred p2))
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
  have k1 : Pr G Ax (.imp (Coex (A2 b (cl as)) (lett (A2 b (cl as)) F) f) (.all (cl as) (.iff (rapply (under (openA (free x))) f) (.atom (app (app (free F) (free x)) (bound 0)))))) :=
    genC rich qa oH (u := .iff (rapply (under (openA (free x))) f) (.atom (app (app (free F) (free x)) (bound 0)))) ⟨⟨tf, tg⟩, tg, tf⟩ fun k hk => by
      have i := at_two (Ax := Ax) cc qb qa tH hx hk
      show Pr G Ax (.imp _ (.iff (rat2 x k f) (.atom (app (app (free F) (free x)) (free k)))))
      have i : Pr G Ax (.imp (Coex (A2 b (cl as)) (lett (A2 b (cl as)) F) f) (.iff (.atom (app (app (free F) (free x)) (free k))) (rat2 x k f))) := i
      have o1 := (pr_ok cc i).2.1.1; have o2 := (pr_ok cc i).2.1.2
      generalize rat2 x k f = A at *
      generalize Coex (A2 b (cl as)) (lett (A2 b (cl as)) F) f = B at *
      generalize RF.atom (app (app (free F) (free x)) (free k)) = C at *
      exact line [i]
  -- ∗20·111
  have k2 := p20_111 (Ax := Ax) rich cc pa tf tg
  have t1 := cel_typed (t_clv (f := .base (rapply (under (openA (free x))) f)) pa tf); have t2 := cel_typed (t_clv (f := .base (.atom (app (app (free F) (free x)) (bound 0)))) pa tg)
  have k3 := QTrace.inst (Ax := Ax) hh (u := .iff _ _) ⟨⟨t1, t2⟩, t2, t1⟩ qa
  have k3 : Pr G Ax (.imp _ (.iff (rat h (cel (clv as (.base (rapply (under (openA (free x))) f))))) (rat h (cel (clv as (.base (.atom (app (app (free F) (free x)) (bound 0))))))))) := k3
  rw [open_clv, open_clv] at k3
  exact syll cc k1 (syll cc k2 k3)
end One

/-! ## 4. ∗20·703 -/

/-- "φ!x ≡ₓ χ!x . ψ!x ≡ₓ θ!x . f(χ!ẑ, θ!ẑ)", χ and θ the loose variables, φ and ψ names. -/
abbrev Both (as bs : Args) (p q : Nat) (f : RF) : RF := .conj (.conj (rshift (fitF as (lett as p))) (lift1 (fitF bs (lett bs q)))) f
/-- f{ẑ(φ!z), ẑ(ψ!z)}, φ and ψ names. -/
abbrev TwoN (as bs : Args) (p q : Nat) (f : RF) : RF := Cl0 as (lett as p) (Cl0 bs (lett bs q) f)
theorem open_Both (as bs : Args) (p q h k : Nat) (f : RF) : rat2 h k (Both as bs p q f) = .conj (.conj (Coex as (lett as h) (lett as p)) (Coex bs (lett bs k) (lett bs q))) (rat2 h k f) := by
  show RF.conj (.conj (rat k (rapply (under (openA (free h))) (rshift (fitF as (lett as p))))) (rat k (rapply (under (openA (free h))) (lift1 (fitF bs (lett bs q)))))) (rat2 h k f) = _
  rw [under_shift, ratShift, open_lift1, open_fit]
  exact congrArg (fun A => RF.conj (.conj A _) _) (open_fit as h (lett as p))
theorem open_TwoN (bs : Args) (q h : Nat) (f : RF) : rat h (Cl0 bs (lett bs q) f) = Cl0 bs (lett bs q) (rapply (under (openA (free h))) f) := by
  show rapply _ _ = _
  rw [open_Cl0, lett_fixed bs _ (fun _ => rfl)]
/-- ∗11·341 [∗11·1·3 . ∗10·281, twice]. -/
theorem cite11_341 (rich : Rich G) (cc : Closed Predicative G Ax) {a b : RTy} (pa : Predicative a) (pb : Predicative b) {u w : RF}
    (hu : TY G (rpush b (rpush a rnil)) u) (hw : TY G (rpush b (rpush a rnil)) w) : Pr G Ax (.imp (.all a (.all b (.iff u w))) (.iff (.ex a (.ex b u)) (.ex a (.ex b w)))) := by
  have t : TY G (rpush b (rpush a rnil)) (.iff u w) := ⟨⟨hu, hw⟩, hw, hu⟩
  have o : OK G (.all a (.all b (.iff u w))) := ⟨pa, pb, t⟩
  exact ex_iffC rich cc pa o ⟨pb, hu⟩ ⟨pb, hw⟩ fun h hh => ex_iffC rich cc pb o (q_at hu hh) (q_at hw hh) fun k hk => at_two (Ax := Ax) cc pa pb t hh hk
section Pair
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as bs : Args} (pa : PredicativeA as) (pb : PredicativeA bs) {f g : RF}
  (hf : TY G (rpush (cl bs) (rpush (cl as) rnil)) f) (hg : TY G (rpush (cl bs) (rpush (cl as) rnil)) g)
  {p q : Nat} (hp : G p = some (cl as)) (hq : G q = some (cl bs))
include rich cc pa pb hf hp hq
omit rich cc in
theorem q_Both : TY G (rpush (cl bs) (rpush (cl as) rnil)) (Both as bs p q f) := ⟨⟨q_shift (q_fit pa (q_lett hp)) _, q_lift (q_fit pb (q_lett hq)) _⟩, hf⟩
/-- [∗20·1 . ∗10·35]: f{ẑ(φ!z), ẑ(ψ!z)} .≡ : (∃χ,θ) . φ!x ≡ₓ χ!x . ψ!x ≡ₓ θ!x . f(χ!ẑ, θ!ẑ). -/
theorem p20_703b : Pr G Ax (.iff (.ex (cl as) (.ex (cl bs) (Both as bs p q f))) (TwoN as bs p q f)) := by
  have qa := cl_pred pa; have qb := cl_pred pb
  have tB := q_Both (G := G) pa pb hf hp hq
  have tI : TY G (rpush (cl as) rnil) (Cl0 bs (lett bs q) f) := q_Cl0 pb (⟨_, sp_has bs (.var hq)⟩) hf
  have o1 : OK G (.ex (cl as) (.ex (cl bs) (Both as bs p q f))) := ⟨qa, qb, tB⟩
  have o2 : OK G (TwoN as bs p q f) := q_Cl0 pa (q_lett hp) tI
  have k1 : Pr G Ax (.imp (.ex (cl as) (.ex (cl bs) (Both as bs p q f))) (TwoN as bs p q f)) := exE2 rich qa qb tB o2 fun h k hh hk => by
    rw [open_Both]
    have i := cl_I (Ax := Ax) pa (q_lett hp) tI hh
    rw [open_TwoN] at i
    have i : Pr G Ax (.imp (.conj (Coex as (lett as h) (lett as p)) (Cl0 bs (lett bs q) (rapply (under (openA (free h))) f))) (TwoN as bs p q f)) := i
    have j := cl_I (Ax := Ax) pb (q_lett hq) (q_at hf hh) hk
    have j : Pr G Ax (.imp (.conj (Coex bs (lett bs k) (lett bs q)) (rat2 h k f)) (Cl0 bs (lett bs q) (rapply (under (openA (free h))) f))) := j
    have u1 := (pr_ok cc i).1.1; have u2 := (pr_ok cc i).1.2; have u3 := (pr_ok cc j).1.1; have u4 := (pr_ok cc j).1.2
    generalize Coex as (lett as h) (lett as p) = A at *
    generalize Coex bs (lett bs k) (lett bs q) = B at *
    generalize rat2 h k f = C at *
    generalize Cl0 bs (lett bs q) (rapply (under (openA (free h))) f) = D at *
    generalize TwoN as bs p q f = E at *
    exact line [i, j]
  have k2 : Pr G Ax (.imp (TwoN as bs p q f) (.ex (cl as) (.ex (cl bs) (Both as bs p q f)))) := cl_E rich pa o1 (q_lett hp) tI fun h hh => by
    rw [open_TwoN]
    have u1 := ok_same pa (q_lett hh) (q_lett hp)
    refine exp_uncurry cc (cl_E rich pb ⟨u1, o1⟩ (q_lett hq) (q_at hf hh) fun k hk => ?_)
    show Pr G Ax (.imp (.conj (Coex bs (lett bs k) (lett bs q)) (rat2 h k f)) _)
    have i := ex_two (Ax := Ax) cc qa qb tB hh hk
    rw [open_Both] at i
    have u3 := (pr_ok cc i).1.1.2; have u4 := (pr_ok cc i).1.2
    generalize Coex as (lett as h) (lett as p) = A at *
    generalize Coex bs (lett bs k) (lett bs q) = B at *
    generalize rat2 h k f = C at *
    generalize RF.ex (cl as) (.ex (cl bs) (Both as bs p q f)) = E at *
    exact line [i]
  exact iff_intro cc k1 k2
include hg
/-- Line (1) [∗10·311]: f(χ!ẑ, θ!ẑ) .≡_{χ,θ}. g!(χ!ẑ, θ!ẑ) :⊃: φ!x ≡ₓ χ!x . ψ!x ≡ₓ θ!x . f(χ!ẑ, θ!ẑ) .≡_{χ,θ}.
    φ!x ≡ₓ χ!x . ψ!x ≡ₓ θ!x . g!(χ!ẑ, θ!ẑ). -/
theorem p20_703_1 : Pr G Ax (.imp (.all (cl as) (.all (cl bs) (.iff f g))) (.all (cl as) (.all (cl bs) (.iff (Both as bs p q f) (Both as bs p q g))))) := by
  have qa := cl_pred pa; have qb := cl_pred pb
  have tH : TY G (rpush (cl bs) (rpush (cl as) rnil)) (.iff f g) := ⟨⟨hf, hg⟩, hg, hf⟩
  have oH : OK G (.all (cl as) (.all (cl bs) (.iff f g))) := ⟨qa, qb, tH⟩
  have tf := q_Both (G := G) pa pb hf hp hq
  have tg := q_Both (G := G) pa pb hg hp hq
  refine genC2 rich qa qb (u := .iff (Both as bs p q f) (Both as bs p q g)) ⟨⟨tf, tg⟩, tg, tf⟩ oH fun h k hh hk => ?_
  have i := at_two (Ax := Ax) cc qa qb tH hh hk
  have i : Pr G Ax (.imp (.all (cl as) (.all (cl bs) (.iff f g))) (.iff (rat2 h k f) (rat2 h k g))) := i
  show Pr G Ax (.imp _ (.iff (rat2 h k (Both as bs p q f)) (rat2 h k (Both as bs p q g))))
  rw [open_Both, open_Both]
  have u1 := ok_same pa (q_lett hh) (q_lett hp); have u2 := ok_same pb (q_lett hk) (q_lett hq)
  have u3 := ok_at2 hf hh hk; have u4 := ok_at2 hg hh hk
  generalize Coex as (lett as h) (lett as p) = A at *
  generalize Coex bs (lett bs k) (lett bs q) = B at *
  generalize rat2 h k f = C at *
  generalize rat2 h k g = D at *
  generalize RF.all (cl as) (.all (cl bs) (.iff f g)) = E at *
  exact line [i]
/-- The line after it [(1) . ∗11·11·3·341]: Hp (1) .⊃: (∃χ,θ) … f(χ!ẑ, θ!ẑ) .≡. (∃χ,θ) … g!(χ!ẑ, θ!ẑ). -/
theorem p20_703a : Pr G Ax (.imp (.all (cl as) (.all (cl bs) (.iff f g))) (.iff (.ex (cl as) (.ex (cl bs) (Both as bs p q f))) (.ex (cl as) (.ex (cl bs) (Both as bs p q g))))) :=
  syll cc (p20_703_1 (Ax := Ax) rich cc pa pb hf hg hp hq)
    (cite11_341 (Ax := Ax) rich cc (cl_pred pa) (cl_pred pb) (q_Both (G := G) pa pb hf hp hq) (q_Both (G := G) pa pb hg hp hq))
/-- Line (2) [… ∗20·1 . ∗10·35], at the names φ, ψ. -/
theorem p20_703c : Pr G Ax (.imp (.all (cl as) (.all (cl bs) (.iff f g))) (.iff (TwoN as bs p q f) (TwoN as bs p q g))) := by
  have k1 := p20_703a (Ax := Ax) rich cc pa pb hf hg hp hq
  have k2 := p20_703b (Ax := Ax) rich cc pa pb hf hp hq
  have k3 := p20_703b (Ax := Ax) rich cc pa pb hg hp hq
  have u1 := (pr_ok cc k1).1; have u2 := (pr_ok cc k2).1.1; have u3 := (pr_ok cc k2).1.2; have u4 := (pr_ok cc k3).1.1; have u5 := (pr_ok cc k3).1.2
  generalize RF.all (cl as) (.all (cl bs) (.iff f g)) = A at *
  generalize RF.ex (cl as) (.ex (cl bs) (Both as bs p q f)) = B at *
  generalize RF.ex (cl as) (.ex (cl bs) (Both as bs p q g)) = C at *
  generalize TwoN as bs p q f = D at *
  generalize TwoN as bs p q g = E at *
  exact line [k1, k2, k3]
end Pair
section Pair
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as bs : Args} (pa : PredicativeA as) (pb : PredicativeA bs) {f : RF}
  (hf : TY G (rpush (cl bs) (rpush (cl as) rnil)) f)
include rich cc pa pb hf
/-- "(∃g) : f{ẑ(φ!z), ẑ(ψ!z)} .≡_{φ,ψ}. g!{ẑ(φ!z), ẑ(ψ!z)}", as `g_703` states it. -/
abbrev Has703 (as bs : Args) (f : RF) : CF :=
    (.ex (cl (A2 (cl as) (cl bs))) (.all (cl as) (.all (cl bs) (.iff
      (.cls as (.base (lN as (cv as))) (.cls bs (.base (rapply (undN (lenA bs) weak) (cv bs))) (.base (rapply (under (under ⟨free, fun i => bound (i+3)⟩)) f))))
      (.cls as (.base (lN as (cv as))) (.cls bs (.base (rapply (undN (lenA bs) weak) (cv bs))) (.base (.atom (app (app (bound 4) (bound 1)) (bound 0))))))))))
/-- Line (3) [(2) . ∗10·11·281]: (∃g) : f(χ!ẑ, θ!ẑ) .≡_{χ,θ}. g!(χ!ẑ, θ!ẑ) :⊃: (∃g) : f{ẑ(φ!z), ẑ(ψ!z)} .≡_{φ,ψ}.
    g!{ẑ(φ!z), ẑ(ψ!z)}. The hypothesis is ∗12·11 at f. -/
theorem p20_703_3 : Pr G Ax (.imp (compN (A2 (cl as) (cl bs)) (maxOrder (A2 (cl as) (cl bs)) + 1) f) (cel (Has703 as bs f))) := by
  have qa := cl_pred pa; have qb := cl_pred pb
  have p2 := pa2 qa qb
  have a1 : TY G (pushN as (rpush (cl bs) (rpush (cl as) (rpush (cl (A2 (cl as) (cl bs))) rnil)))) (lN as (cv as)) := q_lN (cv_typed as _) _
  have b1 : TY G (pushN bs (rpush (cl as) (rpush (cl bs) (rpush (cl as) (rpush (cl (A2 (cl as) (cl bs))) rnil))))) (lN bs (cv bs)) := q_lN (as := bs) (cv_typed bs _) _
  have m0 : RMaps ⟨free, fun i => bound (i+3)⟩ G rnil (rpush (cl bs) (rpush (cl as) (rpush (cl (A2 (cl as) (cl bs))) rnil))) := ⟨fun _ _ e => .var e, fun _ _ e => by cases e⟩
  have f1 := qtyped_apply (rmaps_under (rmaps_under m0 (cl as)) (cl bs)) hf
  let L : RF := cel (.cls as (.base (lN as (cv as))) (.cls bs (.base (lN bs (cv bs))) (.base (rapply (under (under ⟨free, fun i => bound (i+3)⟩)) f))))
  let R : RF := cel (.cls as (.base (lN as (cv as))) (.cls bs (.base (lN bs (cv bs))) (.base (.atom (app (app (bound 4) (bound 1)) (bound 0))))))
  have tL : TY G (rpush (cl bs) (rpush (cl as) (rpush (cl (A2 (cl as) (cl bs))) rnil))) L := cel_typed (c := .cls as (.base _) (.cls bs (.base _) (.base _))) ⟨pa, a1, pb, b1, f1⟩
  have tR : TY G (rpush (cl bs) (rpush (cl as) (rpush (cl (A2 (cl as) (cl bs))) rnil))) R := cel_typed (c := .cls as (.base _) (.cls bs (.base _) (.base _))) ⟨pa, a1, pb, b1, _, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩
  have t : TY G (rpush (cl bs) (rpush (cl as) (rpush (cl (A2 (cl as) (cl bs))) rnil))) (.iff L R) := ⟨⟨tL, tR⟩, tR, tL⟩
  have tW : TY G (rpush (cl (A2 (cl as) (cl bs))) rnil) (.all (cl as) (.all (cl bs) (.iff L R))) := ⟨qa, qb, t⟩
  have tC : TY G (rpush (cl (A2 (cl as) (cl bs))) rnil) (allN (A2 (cl as) (cl bs)) (.iff (lN (A2 (cl as) (cl bs)) f) (cv (A2 (cl as) (cl bs))))) :=
    allN_q p2 ⟨⟨q_lN (as := A2 (cl as) (cl bs)) hf _, cv_typed _ _⟩, cv_typed _ _, q_lN (as := A2 (cl as) (cl bs)) hf _⟩
  show Pr G Ax (.imp (.ex (cl (A2 (cl as) (cl bs))) (allN (A2 (cl as) (cl bs)) (.iff (lN (A2 (cl as) (cl bs)) f) (cv (A2 (cl as) (cl bs)))))) (.ex (cl (A2 (cl as) (cl bs))) (.all (cl as) (.all (cl bs) (.iff L R)))))
  refine ex_imp rich cc (cl_pred p2) tC tW fun F hF => ?_
  have e0 : rat F (allN (A2 (cl as) (cl bs)) (.iff (lN (A2 (cl as) (cl bs)) f) (cv (A2 (cl as) (cl bs))))) = .all (cl as) (.all (cl bs) (.iff f (.atom (app (app (free F) (bound 1)) (bound 0))))) := by
    show rapply _ (allN _ _) = _
    rw [apply_allN]
    show allN (A2 (cl as) (cl bs)) (.iff (rapply _ (lN (A2 (cl as) (cl bs)) f)) (rapply _ (cv (A2 (cl as) (cl bs))))) = _
    rw [open_cv, open_lN]; rfl
  rw [e0]
  have tl : TY G (rpush (cl bs) (rpush (cl as) rnil)) (.atom (app (app (free F) (bound 1)) (bound 0))) := q_lett (as := A2 (cl as) (cl bs)) hF
  have oH : OK G (.all (cl as) (.all (cl bs) (.iff f (.atom (app (app (free F) (bound 1)) (bound 0)))))) := ⟨qa, qb, ⟨hf, tl⟩, tl, hf⟩
  refine genC2 rich qa qb (u := rapply (under (under (openA (free F)))) (.iff L R)) (qtyped_apply (rmaps_under (rmaps_under (open_maps hF) _) _) t) oH fun h k hh hk => ?_
  have inner : ∀ w : RF, rapply (three3 F h k) (cel (.cls as (.base (lN as (cv as))) (.cls bs (.base (lN bs (cv bs))) (.base w)))) = Cl0 as (lett as h) (Cl0 bs (lett bs k) (rapply (under (under (three3 F h k))) w)) := fun w => by
    rw [cel_inside]
    show rapply _ (cel (.cls as (.base (lN as (cv as))) (.base (cel (.cls bs (.base (lN bs (cv bs))) (.base w)))))) = _
    rw [apply_cls, second_cv as _ h rfl, apply_cls, second_cv bs _ k rfl]
  have e1 : rat k (rapply (under (openA (free h))) (rapply (under (under (openA (free F)))) L)) = TwoN as bs h k f := by
    rw [open_three]
    refine (inner _).trans (congrArg (fun w => Cl0 as (lett as h) (Cl0 bs (lett bs k) w)) ?_)
    refine (rapply_then (e := under (under ⟨free, bound⟩)) (then_under (then_under ⟨fun _ => rfl, fun _ => rfl⟩))).trans ?_
    have s := same_undN 2 ⟨free, bound⟩ (fun _ => rfl) fun _ => rfl
    exact rapply_same f _ s.1 s.2
  have e2 : rat k (rapply (under (openA (free h))) (rapply (under (under (openA (free F)))) R)) = TwoN as bs h k (.atom (app (app (free F) (bound 1)) (bound 0))) := by
    rw [open_three]
    exact inner _
  show Pr G Ax (.imp _ (.iff (rat k (rapply (under (openA (free h))) (rapply (under (under (openA (free F)))) L))) (rat k (rapply (under (openA (free h))) (rapply (under (under (openA (free F)))) R)))))
  rw [e1, e2]
  exact p20_703c (Ax := Ax) rich cc pa pb hf tl hh hk
/-- **∗20·703, ∗21·703 ·704 ·705** [(3) . ∗12·11]. -/
theorem p20_703 (r : RedAt G Ax (A2 (cl as) (cl bs)) f) : Pr G Ax (cel (Has703 as bs f)) :=
  .mp (qtrace_predicative.mpr r) (p20_703_3 (Ax := Ax) rich cc pa pb hf)
end Pair

/-! ## 5. The statements are those proved before

Each line below is accepted only if the formula derived along PM's route is the formula of the
theorem named. For ∗20 the list of arguments has one member, for ∗21 two. -/

/-- The two derivations have one and the same formula. -/
abbrev OneFormula {p q : RF} (_ : HTrace G Ax p) (_ : Pr G Ax q) : Prop := p = q
section Same
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as bs : Args} (pa : PredicativeA as) (pb : PredicativeA bs) {ψ f g : RF}
  (hψ : TY G (pushN as rnil) ψ) (hf : TY G (rpush (cl as) rnil) f) (hg : TY G (rpush (cl as) rnil) g)
  (sb : ∀ p, TY G (pushN as rnil) p → HSubs G Ax (cl as) (fitF as p)) (mm : Leib G Ax as) (sy : HSymm G Ax (cl as))
example (r : RedAt G Ax (A1 (cl as)) (isCls as)) : OneFormula (g_4 rich cc pa hψ r) (p20_4 rich cc pa hψ r) := rfl
example (r : RedAt G Ax as ψ) (s : RedAt G Ax (A1 (cl as)) (isCls as)) : OneFormula (m_41 rich cc pa hψ r s) (p20_41 rich cc pa hψ r s) := rfl
example (r : RedAt G Ax as ψ) : OneFormula (m_55 rich cc pa hψ r mm) (p20_55' rich cc pa hψ sb r) := rfl
example (r : RedAt G Ax as ψ) : OneFormula (m_56 rich cc pa hψ r mm) (p20_56' rich cc pa hψ sb r) := rfl
example (r : RedAt G Ax as ψ) : OneFormula (g_57 rich cc pa hψ hf hg mm) (p20_57 rich cc pa hψ hf hg sb r) := rfl
example (r : RedAt G Ax as ψ) : OneFormula (g_58 rich cc pa hψ r) (p20_58 rich cc pa hψ sb r) := rfl
example : OneFormula (g_59 rich cc pa hψ hf mm) (p20_59 rich cc pa hψ hf sy) := rfl
example {b : RTy} (qb : Predicative b) {f : RF} (hf : TY G (rpush b (rpush (cl as) rnil)) f) (r : RedAt G Ax (A2 (cl as) b) f) :
    OneFormula (g_701 rich cc pa qb hf r) (p20_701 rich cc pa qb hf r) := rfl
example {b : RTy} (qb : Predicative b) {f : RF} (hf : TY G (rpush (cl as) (rpush b rnil)) f) (r : RedAt G Ax (A2 b (cl as)) f) :
    OneFormula (g_702 rich cc pa qb hf r) (p20_702 rich cc pa qb hf r) := rfl
example {f : RF} (hf : TY G (rpush (cl bs) (rpush (cl as) rnil)) f) (r : RedAt G Ax (A2 (cl as) (cl bs)) f) :
    OneFormula (g_703 rich cc pa hf pb r) (p20_703 rich cc pa pb hf r) := rfl
end Same
section Same
variable {a : RTy} (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) {φ : RF} (hφ : TY G (rpush a rnil) φ) (sy : HSymm G Ax a)
example {b : Nat} (hb : G b = some a) (e : HTrace G Ax (someP a b)) (r : HTrace G Ax (comp a (order a + 1) (eqz a b))) :
    OneFormula (star20_51 rich cc pa hφ sy hb e) (p20_51 rich cc pa hφ sy hb r) := rfl
example (e : ∀ b, G b = some a → HTrace G Ax (someP a b)) (r : ∀ b, G b = some a → HTrace G Ax (comp a (order a + 1) (eqz a b))) :
    OneFormula (star20_52 rich cc pa hφ sy e) (p20_52 rich cc pa hφ sy r) := rfl
end Same

/-! The propositions of ∗21, for two arguments of any predicative types a, b. ∗21·703 has two
relations; ·704 a relation and a class; ·705 a class and a relation. -/
section Star21
variable (rich : Rich G) (cc : Closed Predicative G Ax) {a b c d : RTy} (pa : Predicative a) (pb : Predicative b) (pc : Predicative c) (pd : Predicative d) {ψ f : RF}
example (hψ : TY G (pushN (A2 a b) rnil) ψ) (sb : ∀ p, TY G (pushN (A2 a b) rnil) p → HSubs G Ax (cl (A2 a b)) (fitF (A2 a b) p)) (r : RedAt G Ax (A2 a b) ψ) :
    Pr G Ax (Iota (A2 a b) (memIs (A2 a b) ψ) (cel (eqC (A2 a b) (lN (A2 a b) ψ) (cv (A2 a b))))) :=
  p20_55 rich cc (pa2 pa pb) hψ sb (has3_2 rich cc pa pb) r
example (hf : TY G (rpush (cl (A2 c d)) (rpush (cl (A2 a b)) rnil)) f) (r : RedAt G Ax (A2 (cl (A2 a b)) (cl (A2 c d))) f) : Pr G Ax (cel (Has703 (A2 a b) (A2 c d) f)) :=
  p20_703 rich cc (pa2 pa pb) (pa2 pc pd) hf r
example (hf : TY G (rpush (cl (A1 c)) (rpush (cl (A2 a b)) rnil)) f) (r : RedAt G Ax (A2 (cl (A2 a b)) (cl (A1 c))) f) : Pr G Ax (cel (Has703 (A2 a b) (A1 c) f)) :=
  p20_703 rich cc (pa2 pa pb) (pa1 pc) hf r
example (hf : TY G (rpush (cl (A2 a b)) (rpush (cl (A1 c)) rnil)) f) (r : RedAt G Ax (A2 (cl (A1 c)) (cl (A2 a b))) f) : Pr G Ax (cel (Has703 (A1 c) (A2 a b) f)) :=
  p20_703 rich cc (pa1 pc) (pa2 pa pb) hf r
end Star21
end M3

#print axioms M3.open_three
#print axioms M3.apply_cls
#print axioms M3.second_cv
#print axioms M3.lett_fixed
#print axioms M3.cite11_07
#print axioms M3.TwoV_typed
#print axioms M3.p20_633
#print axioms M3.p20_633c
#print axioms M3.p20_701
#print axioms M3.p20_702
#print axioms M3.open_Both
#print axioms M3.open_TwoN
#print axioms M3.cite11_341
#print axioms M3.q_Both
#print axioms M3.p20_703b
#print axioms M3.p20_703_1
#print axioms M3.p20_703a
#print axioms M3.p20_703c
#print axioms M3.p20_703_3
#print axioms M3.p20_703
