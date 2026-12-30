import Research.M3.Star30
import Research.M3.Star20PrintedE
/-
∗31, converses of relations (pp. 251–254), in printed order.
Experimental, AI-drafted, provisional. Codex's review of 30 December 2026 read this file and the records of ∗31, without running Lean; nothing here is independently verified.

PM print demonstrations at ·101 ·12 ·14 ·16 ·21 ·23 ·32 ·33 ·34 ·51, "Similar proof" at ·15 ·22 ·24, and references only at the other 12. Each
`p31_N` follows its own printed evidence. What the print leaves out is marked "uncited".

  `P.cnv`      **∗31·02**: P̆ = x̂ŷ(yPx)                            `P.cv`   yPx as a function of x and y
  `CnvR G a b` **∗31·01**: Cnv = Q̂P̂{xQy .≡ₓ,ᵧ. yPx}               `Q Cnvᵣ P`   Q Cnv P, by ∗21·08, F being a relation of relations
  `CnvD P h`   [CnvʻP] . h(CnvʻP), by ∗30·01 and ∗21·072: a description of a relation. There is no term "CnvʻP", only propositions with their scope
  `CnvE P`     E! CnvʻP                                          `cnvM P`   x(CnvʻP)y as a function of x and y, the scope being the smallest
  `Cnv2D P h`  [CnvʻCnvʻP] . h, by ∗30·02
  `isRel as R` "α = R",  `relIs as R` "R = α", α the loose variable
  `RelFn`      a function f of relations with the values fR and fP̆, for ∗31·51 ·52

§2 is ∗14 and ∗30 for descriptions of relations. `iota_put` is ∗21·57, or ∗14·18 with the change of scope: what turns a proposition about P̆
into one about CnvʻP. PM do not cite it in ∗31.

Premisses, where a route asks for them: `Cal G Ax as` is what ∗22 to ∗25 rest on; `Cnv11 G Ax a b` is ∗12·11 at the two functions that the
definitions put; `RdC Ax P` is ∗12·11 at the letter P.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 0. Tools -/

theorem exch_under (s : Action) (p : RF) : rapply (under (under s)) (exch p) = exch (rapply (under (under s)) p) := by
  let e : Action := ⟨fun z => liftT (liftT (s.name z)), fun | 0 => bound 1 | 1 => bound 0 | i+2 => liftT (liftT (s.idx i))⟩
  have h1 : rapply (under (under s)) (exch p) = rapply e p :=
    rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩
  have k : ∀ t : T, act swapA (liftT (liftT t)) = liftT (liftT t) := fun t => by
    have w : ∀ t : T, liftT (liftT t) = act ⟨free, fun i => bound (i+2)⟩ t := fun t => by
      rw [← act_weak' t, ← act_weak' (act weak t)]; exact act_then ⟨fun _ => rfl, fun _ => rfl⟩
    rw [w]; exact act_then ⟨fun _ => rfl, fun _ => rfl⟩
  have h2 : exch (rapply (under (under s)) p) = rapply e p :=
    rapply_then ⟨fun _ => k _, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => exact k _⟩
  rw [h1, h2]

/-- What is significant without loose variables from the k-th on is unchanged by what touches those only. -/
theorem has_fix {B : RCtx} {s : Action} (n : ∀ z, s.name z = free z) (i : ∀ j c, B j = some c → s.idx j = bound j) : ∀ {t : T} {c : RTy}, RHas G B t c → act s t = t := by
  intro t c h
  induction h with
  | var _ => exact n _
  | idx e => exact i _ _ e
  | ap _ _ ih jh => exact congrArg₂ app ih jh
theorem q_fix : ∀ {p : RF} {B : RCtx} {s : Action}, (∀ z, s.name z = free z) → (∀ j c, B j = some c → s.idx j = bound j) → TY G B p → rapply s p = p := by
  intro p
  induction p with
  | atom t => exact fun n i h => let ⟨_, h⟩ := h; congrArg RF.atom (has_fix n i h)
  | neg _ ih => exact fun n i h => congrArg RF.neg (ih n i h)
  | disj _ _ ih jh => exact fun n i h => by show RF.disj _ _ = _; rw [ih n i h.1, jh n i h.2]
  | bind q c _ ih => exact fun {B s} n i h => congrArg (RF.bind q c) (ih (fun z => by show liftT (s.name z) = _; rw [n]; rfl) (fun j d e => by
      cases j with
      | zero => rfl
      | succ j => show liftT (s.idx j) = _; rw [i j d e]; rfl) h.2)

/-! ## 1. Definitions -/

/-- **∗31·02**: P̆ = x̂ŷ(yPx). -/
def Kls.cnv [PrA (A2 a b)] (P : Rl G a b) : Rl G b a := ⟨P.cv, q_swap (tyM P)⟩

/-- "xQy .≡ₓ,ᵧ. yPx", Q and P being the loose variables. -/
def CnvF (a b : RTy) : RF := .all b (.all a (.iff (inC (A2 b a) (lN (A2 b a) (cv (A2 b a)))) (exch (inC (A2 a b) (cv (A2 a b))))))
section CnvF
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)]
theorem ty_CnvF : TY G (rpush (cl (A2 a b)) (rpush (cl (A2 b a)) rnil)) (CnvF a b) := by
  have t1 : TY G (rpush a (rpush b (rpush (cl (A2 a b)) (rpush (cl (A2 b a)) rnil)))) (inC (A2 b a) (lN (A2 b a) (cv (A2 b a)))) :=
    in_typed (as := A2 b a) P1.pa (q_lN (as := A2 b a) (cv_typed (A2 b a) (rnil)) _)
  have t2 : TY G (rpush b (rpush a (rpush (cl (A2 a b)) (rpush (cl (A2 b a)) rnil)))) (inC (A2 a b) (cv (A2 a b))) :=
    in_typed (as := A2 a b) P0.pa (cv_typed (A2 a b) _)
  have t3 : TY G (rpush a (rpush b (rpush (cl (A2 a b)) (rpush (cl (A2 b a)) rnil)))) (exch (inC (A2 a b) (cv (A2 a b)))) :=
    qtyped_apply ⟨fun _ _ e => .var e, fun i _ e => by match i, e with | 0, e => exact .idx e | 1, e => exact .idx e | i+2, e => exact .idx e⟩ t2
  exact ⟨P0.pa.2.1, P0.pa.1, ⟨t1, t3⟩, t3, t1⟩
omit P0 P1 in
theorem open_CnvF (q : Nat) : rapply (under (openA (free q))) (CnvF a b) = .all b (.all a (.iff (inC (A2 b a) (lett (A2 b a) q)) (exch (inC (A2 a b) (cv (A2 a b)))))) := by
  show RF.all b (.all a (.iff (rapply (undN (lenA (A2 b a)) (under (openA (free q)))) _) (rapply (under (under (under (openA (free q))))) (exch _)))) = _
  rw [apply_inC, apply_lN, open_cv, exch_under]
  have e : rapply (under (under (under (openA (free q))))) (inC (A2 a b) (cv (A2 a b))) = inC (A2 a b) (cv (A2 a b)) := by
    show rapply (undN (lenA (A2 a b)) (under (openA (free q)))) _ = _
    rw [apply_inC, under_cv]
  rw [e]; rfl
omit P0 P1 in
theorem open_CnvF2 (q p : Nat) (hq : G q = some (cl (A2 b a))) (hp : G p = some (cl (A2 a b))) :
    rat2 q p (CnvF a b) = allN (A2 b a) (∊(Kls.var (A2 b a) q hq) ≡ᶠ (Kls.var (A2 a b) p hp).cv) := by
  show rat p (rapply (under (openA (free q))) (CnvF a b)) = _
  rw [open_CnvF]
  show RF.all b (.all a (.iff (rapply (undN (lenA (A2 b a)) (openA (free p))) (inC (A2 b a) (lett (A2 b a) q))) (rapply (under (under (openA (free p)))) (exch _)))) = _
  rw [apply_inC, lett_fixed _ _ (fun _ => rfl), exch_under]
  have e : rapply (under (under (openA (free p)))) (inC (A2 a b) (cv (A2 a b))) = inC (A2 a b) (lett (A2 a b) p) := by
    show rapply (undN (lenA (A2 a b)) (openA (free p))) _ = _
    rw [apply_inC, open_cv]
  rw [e]; rfl
/-- **∗31·01**: Cnv = Q̂P̂{xQy .≡ₓ,ᵧ. yPx}, a relation of relations to relations. -/
def CnvR (G : RCtx) (a b : RTy) [PrA (A2 a b)] [PrA (A2 b a)] : Rl G (cl (A2 b a)) (cl (A2 a b)) := ⟨CnvF a b, ty_CnvF⟩
/-- **∗31·01 ·02** as definitions: the function that determines Cnv, and the one that determines P̆. -/
theorem star31_01 : (CnvR G a b).f = .all b (.all a (.iff (inC (A2 b a) (lN (A2 b a) (cv (A2 b a)))) (exch (inC (A2 a b) (cv (A2 a b)))))) := rfl
omit P1 in
theorem star31_02 (P : Rl G a b) : P.cnv.f = exch ∊P := rfl
end CnvF

/-- f(χ!ẑ, θ!ẑ) at x̂ŷψ and x̂ŷχ: the first with the larger scope. -/
abbrev Cl2 (as bs : Args) (ψ χ f : RF) : RF := Cl0 as ψ (Cl0 bs (lN bs χ) f)
/-- f at the two loose variables next beyond, both being relations. -/
abbrev twoV (as bs : Args) (w : RF) : RF := cel (.cls as (.base (lN as (cv as))) (.cls bs (.base (rapply (undN (lenA bs) weak) (cv bs))) (.base w)))
/-- "xQy .≡ₓ,ᵧ. yPx :≡_{Q,P}. F!(Q,P)", F being the loose variable: what ∗21·08 (∗21·082) says of a relation Q̂P̂{…}. -/
def CoT (a b : RTy) : RF := .all (cl (A2 b a)) (.all (cl (A2 a b)) (.iff (twoV (A2 b a) (A2 a b) (rapply (under (under ⟨free, fun i => bound (i+3)⟩)) (CnvF a b))) (twoV (A2 b a) (A2 a b) (.atom (app (app (bound 4) (bound 1)) (bound 0))))))
theorem CoT_703 (a b : RTy) : cel (Has703 (A2 b a) (A2 a b) (CnvF a b)) = .ex (cl (A2 (cl (A2 b a)) (cl (A2 a b)))) (CoT a b) := rfl
/-- "Q Cnv P", by ∗21·08: (∃F) : xQy .≡ₓ,ᵧ. yPx :≡_{Q,P}. F!(Q,P) : F!(Q,P). -/
def cnvC (a b : RTy) (ψ χ : RF) : RF := .ex (cl (A2 (cl (A2 b a)) (cl (A2 a b)))) (.conj (CoT a b) (Cl2 (A2 b a) (A2 a b) (lN (A2 b a) ψ) (lN (A2 a b) χ) (.atom (app (app (bound 2) (bound 1)) (bound 0)))))
def Kls.isCnv (Q : Rl G b a) (P : Rl G a b) : RF := cnvC a b Q.f P.f
/-- Q Cnv P. -/
scoped infix:50 " Cnvᵣ " => Kls.isCnv

section Two
variable {as bs : Args} (rich : Rich G) (cc : Closed Predicative G Ax) (pa : PredicativeA as) (pb : PredicativeA bs)
theorem open_Cl2 (h : Nat) (χ f : RF) : rat h (Cl0 bs (lN bs χ) f) = Cl0 bs χ (rapply (under (openA (free h))) f) := by
  show rapply _ _ = _
  rw [open_Cl0, open_lN]
variable {ψ ψ' χ χ' f : RF} (h1 : TY G (pushN as rnil) ψ) (h2 : TY G (pushN as rnil) ψ') (k1 : TY G (pushN bs rnil) χ) (k2 : TY G (pushN bs rnil) χ')
  (hf : TY G (rpush (cl bs) (rpush (cl as) rnil)) f)
include pa pb h1 k1 hf
omit pa h1 in
theorem ty_Cl2i : TY G (rpush (cl as) rnil) (Cl0 bs (lN bs χ) f) := q_Cl0 pb (q_lN k1 _) hf
theorem ok_Cl2 : OK G (Cl2 as bs ψ χ f) := q_Cl0 pa h1 (ty_Cl2i pb k1 hf)
include rich cc h2 k2
/-- ∗20·11, for the one and for the other: ψ ≡ ψ′ . χ ≡ χ′ .⊃: f{ẑψ, ẑχ} .≡. f{ẑψ′, ẑχ′}. -/
theorem two_ext : Pr G Ax (.imp (.conj (Coex as ψ ψ') (Coex bs χ χ')) (.iff (Cl2 as bs ψ χ f) (Cl2 as bs ψ' χ' f))) := by
  have oB := ok_same pb k1 k2
  have t1 := ty_Cl2i (as := as) pb k1 hf; have t2 := ty_Cl2i (as := as) pb k2 hf
  have i1 := p20_11 (Ax := Ax) rich cc pa h1 h2 t1
  have i2 : Pr G Ax (.imp (Coex bs χ χ') (.iff (Cl2 as bs ψ' χ f) (Cl2 as bs ψ' χ' f))) :=
    ex_iffC rich cc (cl_pred pa) oB (u := .conj (fitF as ψ') (Cl0 bs (lN bs χ) f)) (w := .conj (fitF as ψ') (Cl0 bs (lN bs χ') f)) ⟨q_fit pa h2, t1⟩ ⟨q_fit pa h2, t2⟩ fun h hh => by
      show Pr G Ax (.imp _ (.iff (.conj (rat h (fitF as ψ')) (rat h (Cl0 bs (lN bs χ) f))) (.conj (rat h (fitF as ψ')) (rat h (Cl0 bs (lN bs χ') f)))))
      rw [open_Cl2, open_Cl2]
      have o := qrat_ok hh (q_fit (G := G) (B := rnil) pa h2)
      have j := p20_11 (Ax := Ax) rich cc pb k1 k2 (q_at hf hh)
      exact lin1 cc j fun _ => lin0 (by sig) (by prop)
  exact lin1 cc i1 fun _ => lin1 cc i2 fun _ => lin0 (by sig) (by prop)
end Two

section Mem
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)]
abbrev tyT (a b : RTy) : RTy := cl (A2 (cl (A2 b a)) (cl (A2 a b)))
omit P0 P1 in
theorem pr_T [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] : PredicativeA (A2 (cl (A2 b a)) (cl (A2 a b))) := pa2 (cl_pred P1.pa) (cl_pred P0.pa)
/-- F!(χ!ẑ, θ!ẑ), F a name. -/
abbrev FF (F : Nat) : RF := .atom (app (app (free F) (bound 1)) (bound 0))
omit P0 P1 in
theorem ty_FF {F : Nat} (hF : G F = some (tyT a b)) : TY G (rpush (cl (A2 a b)) (rpush (cl (A2 b a)) rnil)) (FF F) := ⟨_, .ap (.ap (.var hF) (.idx rfl)) (.idx rfl)⟩
theorem ty_CoT : TY G (rpush (tyT a b) rnil) (CoT a b) := by
  have qa := cl_pred P1.pa; have qb := cl_pred P0.pa
  have a1 : TY G (pushN (A2 b a) (rpush (cl (A2 a b)) (rpush (cl (A2 b a)) (rpush (tyT a b) rnil)))) (lN (A2 b a) (cv (A2 b a))) := q_lN (cv_typed (A2 b a) _) _
  have b1 : TY G (pushN (A2 a b) (rpush (cl (A2 b a)) (rpush (cl (A2 a b)) (rpush (cl (A2 b a)) (rpush (tyT a b) rnil))))) (lN (A2 a b) (cv (A2 a b))) := q_lN (as := A2 a b) (cv_typed (A2 a b) _) _
  have m0 : RMaps ⟨free, fun i => bound (i+3)⟩ G rnil (rpush (cl (A2 a b)) (rpush (cl (A2 b a)) (rpush (tyT a b) rnil))) := ⟨fun _ _ e => .var e, fun _ _ e => by cases e⟩
  have f1 := qtyped_apply (rmaps_under (rmaps_under m0 (cl (A2 b a))) (cl (A2 a b))) (ty_CnvF (G := G) (a := a) (b := b))
  have tL : TY G _ (twoV (A2 b a) (A2 a b) _) := cel_typed (c := .cls (A2 b a) (.base _) (.cls (A2 a b) (.base _) (.base _))) ⟨P1.pa, a1, P0.pa, b1, f1⟩
  have tR : TY G _ (twoV (A2 b a) (A2 a b) (.atom (app (app (bound 4) (bound 1)) (bound 0)))) := cel_typed (c := .cls (A2 b a) (.base _) (.cls (A2 a b) (.base _) (.base _))) ⟨P1.pa, a1, P0.pa, b1, _, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩
  exact ⟨qa, qb, ⟨tL, tR⟩, tR, tL⟩
variable (rich : Rich G) (cc : Closed Predicative G Ax)
include cc
/-- The case of two names, by ∗11·1. -/
theorem CoT_at {F q p : Nat} (hF : G F = some (tyT a b)) (hq : G q = some (cl (A2 b a))) (hp : G p = some (cl (A2 a b))) :
    Pr G Ax (.imp (rat F (CoT a b)) (.iff (Cl2 (A2 b a) (A2 a b) (lett (A2 b a) q) (lett (A2 a b) p) (CnvF a b)) (Cl2 (A2 b a) (A2 a b) (lett (A2 b a) q) (lett (A2 a b) p) (FF F)))) := by
  have qa := cl_pred P1.pa; have qb := cl_pred P0.pa
  have t := qtyped_apply (rmaps_under (rmaps_under (open_maps hF) _) _) (ty_CoT (G := G) (a := a) (b := b)).2.2
  have i := at_two (Ax := Ax) cc qa qb t hq hp
  have inner : ∀ w : RF, rapply (three3 F q p) (twoV (A2 b a) (A2 a b) w) = Cl0 (A2 b a) (lett (A2 b a) q) (Cl0 (A2 a b) (lett (A2 a b) p) (rapply (under (under (three3 F q p))) w)) := fun w => by
    show rapply _ (cel (.cls (A2 b a) (.base (lN (A2 b a) (cv (A2 b a)))) (.cls (A2 a b) (.base (lN (A2 a b) (cv (A2 a b)))) (.base w)))) = _
    rw [cel_inside]
    show rapply _ (cel (.cls (A2 b a) (.base (lN (A2 b a) (cv (A2 b a)))) (.base (cel (.cls (A2 a b) (.base (lN (A2 a b) (cv (A2 a b)))) (.base w)))))) = _
    rw [apply_cls, second_cv (A2 b a) _ q rfl, apply_cls, second_cv (A2 a b) _ p rfl]
  have e1 : rat p (rapply (under (openA (free q))) (rapply (under (under (openA (free F)))) (twoV (A2 b a) (A2 a b) (rapply (under (under ⟨free, fun i => bound (i+3)⟩)) (CnvF a b))))) = Cl0 (A2 b a) (lett (A2 b a) q) (Cl0 (A2 a b) (lett (A2 a b) p) (CnvF a b)) := by
    rw [open_three]
    refine (inner _).trans (congrArg (fun w => Cl0 (A2 b a) (lett (A2 b a) q) (Cl0 (A2 a b) (lett (A2 a b) p) w)) ?_)
    refine (rapply_then (e := under (under ⟨free, bound⟩)) (then_under (then_under ⟨fun _ => rfl, fun _ => rfl⟩))).trans ?_
    have s := same_undN 2 ⟨free, bound⟩ (fun _ => rfl) fun _ => rfl
    exact rapply_same _ _ s.1 s.2
  have e2 : rat p (rapply (under (openA (free q))) (rapply (under (under (openA (free F)))) (twoV (A2 b a) (A2 a b) (.atom (app (app (bound 4) (bound 1)) (bound 0)))))) = Cl0 (A2 b a) (lett (A2 b a) q) (Cl0 (A2 a b) (lett (A2 a b) p) (FF F)) := by
    rw [open_three]; exact inner _
  have i : Pr G Ax (.imp (rat F (CoT a b)) (.iff (rat p (rapply (under (openA (free q))) (rapply (under (under (openA (free F)))) (twoV (A2 b a) (A2 a b) (rapply (under (under ⟨free, fun i => bound (i+3)⟩)) (CnvF a b)))))) (rat p (rapply (under (openA (free q))) (rapply (under (under (openA (free F)))) (twoV (A2 b a) (A2 a b) (.atom (app (app (bound 4) (bound 1)) (bound 0))))))))) := i
  rw [e1, e2] at i
  have l1 : lN (A2 a b) (lett (A2 a b) p) = lett (A2 a b) p := lett_fixed _ _ (fun _ => rfl) _
  show Pr G Ax (.imp _ (.iff (Cl0 _ _ (Cl0 _ (lN (A2 a b) (lett (A2 a b) p)) _)) (Cl0 _ _ (Cl0 _ (lN (A2 a b) (lett (A2 a b) p)) _))))
  rw [l1]; exact i
end Mem

/-- ∗12·11 where the definition ∗31·02 puts a function: at "yPx". It is no assumption beyond ∗12·11, and `Star31Premisses` has it from strict comprehension. -/
class Conv11 (G : RCtx) (Ax : RF → Prop) (a b : RTy) : Prop where
  conv : ∀ P : Rl G a b, RedAt G Ax (A2 b a) P.cv
/-- And where ∗31·01 does too: at "xQy .≡ₓ,ᵧ. yPx", as a function of Q and P. It has apparent variables, so it is not a case of strict comprehension. -/
class Cnv11 (G : RCtx) (Ax : RF → Prop) (a b : RTy) : Prop extends Conv11 G Ax a b where
  rel : RedAt G Ax (A2 (cl (A2 b a)) (cl (A2 a b))) (CnvF a b)
instance [PrA (A2 a b)] [C : Conv11 G Ax a b] (P : Rl G a b) : RdC Ax P.cnv := ⟨C.conv P⟩

section One
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)]
variable (Q Q' R : Rl G b a) (P P' : Rl G a b)
omit P1 E1 in
/-- ∗11·2, for "xPy .≡. xP′y": from (y,x) to (x,y). -/
theorem conv_all : Pr G Ax (allN (A2 a b) (∊P ≡ᶠ ∊P') ≡ᶠ allN (A2 b a) (P.cv ≡ᶠ P'.cv)) := by
  have pa : Predicative a := P0.pa.1; have pb : Predicative b := P0.pa.2.1
  have t1 : TY G (rpush b (rpush a rnil)) (∊P ≡ᶠ ∊P') := by oks
  have k1 := cite11_07 (Ax := Ax) E0.rich E0.cc pa pb t1
  have k2 := cite11_07 (Ax := Ax) E0.rich E0.cc pb pa (q_swap t1)
  have e : exch (exch (∊P ≡ᶠ ∊P')) = (∊P ≡ᶠ ∊P') := (rapply_then (e := ⟨free, bound⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).trans (rapply_same _ _ (fun _ => rfl) fun _ => rfl)
  rw [e] at k2
  exact iff_intro E0.cc k1 k2
omit P1 in
theorem ty_cvP : TY G (pushN (A2 b a) rnil) P.cv := q_swap (tyM P)
/-- The scope of Q and P in "xQy .≡ₓ,ᵧ. yPx": f{Q, P} is xQy .≡ₓ,ᵧ. yPx with each in the place where it stands. By ∗12·11 at Q and at P. -/
theorem cnv_scope [r : RdC Ax Q] [r' : RdC Ax P] : Pr G Ax (Cl2 (A2 b a) (A2 a b) Q.f P.f (CnvF a b) ≡ᶠ allN (A2 b a) (∊Q ≡ᶠ P.cv)) := by
  have rich := E0.rich; have cc := E0.cc
  have tC := ty_CnvF (G := G) (a := a) (b := b)
  have oW : ∀ (Q : Rl G b a) (P : Rl G a b), OK G (allN (A2 b a) (∊Q ≡ᶠ P.cv)) := fun Q P => ok_same P1.pa (tyM Q) (ty_cvP P)
  have L : ∀ q (hq : G q = some (cl (A2 b a))), Pr G Ax (Cl0 (A2 a b) P.f (rapply (under (openA (free q))) (CnvF a b)) ≡ᶠ allN (A2 b a) (∊(Kls.var (A2 b a) q hq) ≡ᶠ P.cv)) := fun q hq =>
    qtrace_predicative.mpr (lines3 (Ax := Ax) rich cc P0.pa P.ty (q_at tC hq) (oW _ _) (fun p hp => by
      have e : rat p (rapply (under (openA (free q))) (CnvF a b)) = _ := open_CnvF2 q p hq hp
      rw [e]
      have rp := rdVar (Ax := Ax) P0 E0 hp
      have k1 : Pr G Ax (Coex (A2 a b) (lett (A2 a b) p) P.f ≡ᶠ Kls.var (A2 a b) p hp ≐ P) := k20_15 (Kls.var (A2 a b) p hp) P
      have k2 := k20_43 (Ax := Ax) (Kls.var (A2 a b) p hp) P
      have k3 := conv_all (Ax := Ax) (Kls.var (A2 a b) p hp) P
      have k4 := lines_two (Ax := Ax) rich cc P1.pa f0 (p := (Kls.var (A2 a b) p hp).cv ≡ᶠ P.cv) (q := ∊(Kls.var (A2 b a) q hq) ≡ᶠ (Kls.var (A2 a b) p hp).cv) (r := ∊(Kls.var (A2 b a) q hq) ≡ᶠ P.cv)
        ⟨⟨ty_cvP _, ty_cvP _⟩, ty_cvP _, ty_cvP _⟩ ⟨⟨tyM _, ty_cvP _⟩, ty_cvP _, tyM _⟩ ⟨⟨tyM _, ty_cvP _⟩, ty_cvP _, tyM _⟩ (by tauto5)
      have k5 := lines_two (Ax := Ax) rich cc P1.pa f0 (p := (Kls.var (A2 a b) p hp).cv ≡ᶠ P.cv) (q := ∊(Kls.var (A2 b a) q hq) ≡ᶠ P.cv) (r := ∊(Kls.var (A2 b a) q hq) ≡ᶠ (Kls.var (A2 a b) p hp).cv)
        ⟨⟨ty_cvP _, ty_cvP _⟩, ty_cvP _, ty_cvP _⟩ ⟨⟨tyM _, ty_cvP _⟩, ty_cvP _, tyM _⟩ ⟨⟨tyM _, ty_cvP _⟩, ty_cvP _, tyM _⟩ (by tauto5)
      exact lin1 cc k1 fun _ => lin1 cc k2 fun _ => lin1 cc k3 fun _ => lin1 cc k4 fun _ => lin1 cc k5 fun _ => lin0 (by sig) (by prop)) r'.red).five
  refine qtrace_predicative.mpr (lines3 (Ax := Ax) rich cc P1.pa Q.ty (ty_Cl2i (as := A2 b a) P0.pa P.ty tC) (oW _ _) (fun q hq => ?_) r.red).five
  rw [open_Cl2]
  have rq := rdVar (Ax := Ax) P1 E1 hq
  have k1 : Pr G Ax (Coex (A2 b a) (lett (A2 b a) q) Q.f ≡ᶠ Kls.var (A2 b a) q hq ≐ Q) := k20_15 (Kls.var (A2 b a) q hq) Q
  have k2 := k20_43 (Ax := Ax) (Kls.var (A2 b a) q hq) Q
  have k4 := lines_two (Ax := Ax) rich cc P1.pa f0 (p := ∊(Kls.var (A2 b a) q hq) ≡ᶠ ∊Q) (q := ∊(Kls.var (A2 b a) q hq) ≡ᶠ P.cv) (r := ∊Q ≡ᶠ P.cv)
    (by oks) ⟨⟨tyM _, ty_cvP _⟩, ty_cvP _, tyM _⟩ ⟨⟨tyM _, ty_cvP _⟩, ty_cvP _, tyM _⟩ (by tauto5)
  have k5 := lines_two (Ax := Ax) rich cc P1.pa f0 (p := ∊(Kls.var (A2 b a) q hq) ≡ᶠ ∊Q) (q := ∊Q ≡ᶠ P.cv) (r := ∊(Kls.var (A2 b a) q hq) ≡ᶠ P.cv)
    (by oks) ⟨⟨tyM _, ty_cvP _⟩, ty_cvP _, tyM _⟩ ⟨⟨tyM _, ty_cvP _⟩, ty_cvP _, tyM _⟩ (by tauto5)
  exact lin1 cc k1 fun _ => lin1 cc k2 fun _ => lin1 cc (L q hq) fun _ => lin1 cc k4 fun _ => lin1 cc k5 fun _ => lin0 (by sig) (by prop)
omit E0 E1 in
theorem ok_isCnv : OK G (Q Cnvᵣ P) :=
  ⟨cl_pred pr_T, ty_CoT, q_Cl0 P1.pa (q_lN Q.ty _) (q_Cl0 P0.pa (q_lN (q_lN P.ty _) _) ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩)⟩
omit P0 P1 E0 E1 in
/-- F!(Q, P), F a name. -/
theorem open_cnv (F : Nat) : rat F (Cl2 (A2 b a) (A2 a b) (lN (A2 b a) Q.f) (lN (A2 a b) P.f) (.atom (app (app (bound 2) (bound 1)) (bound 0)))) = Cl2 (A2 b a) (A2 a b) Q.f P.f (FF F) := by
  show rapply _ (Cl0 _ _ _) = _
  rw [open_Cl0, open_lN, apply_Cl0, apply_lN, open_lN]; rfl
omit E1 in
/-- xQy .≡ₓ,ᵧ. yPx :≡_{Q,P}. F!(Q,P) :⊃: f{Q,P} .≡. F!(Q,P), for relations given by any functions. -/
theorem cnv_F [r : RdC Ax Q] [r' : RdC Ax P] {F : Nat} (hF : G F = some (tyT a b)) :
    Pr G Ax (rat F (CoT a b) ⊃ᶠ (Cl2 (A2 b a) (A2 a b) Q.f P.f (CnvF a b) ≡ᶠ Cl2 (A2 b a) (A2 a b) Q.f P.f (FF F))) := by
  have rich := E0.rich; have cc := E0.cc
  have tC := ty_CnvF (G := G) (a := a) (b := b)
  have tF := ty_FF (G := G) (a := a) (b := b) hF
  have oC := qrat_ok hF (ty_CoT (G := G) (a := a) (b := b))
  have o1 := ok_Cl2 P1.pa P0.pa Q.ty P.ty tC; have o2 := ok_Cl2 P1.pa P0.pa Q.ty P.ty tF
  refine red_some rich cc P1.pa Q.ty r.red ⟨oC, ⟨o1, o2⟩, o2, o1⟩ fun q hq => ?_
  have oq := ok_same (G := G) P1.pa (q_lett hq) Q.ty
  refine red_some rich cc P0.pa P.ty r'.red ⟨oq, oC, ⟨o1, o2⟩, o2, o1⟩ fun p hp => ?_
  have i := CoT_at (Ax := Ax) (a := a) (b := b) cc hF hq hp
  have e1 := two_ext (Ax := Ax) rich cc P1.pa P0.pa (q_lett hq) Q.ty (q_lett hp) P.ty tC
  have e2 := two_ext (Ax := Ax) rich cc P1.pa P0.pa (q_lett hq) Q.ty (q_lett hp) P.ty tF
  exact lin1 cc i fun _ => lin1 cc e1 fun _ => lin1 cc e2 fun _ => lin0 (by sig) (by prop)
omit E1 in
omit E0 in
/-- ∗20·18 (∗21·18) at "Q Cnv P": Q = R .⊃: Q Cnv P .≡. R Cnv P. No ∗12·11 is used. -/
theorem cnv_ext [E1 : Cal G Ax (A2 b a)] : Pr G Ax (Q ≐ Q' ⊃ᶠ (Q Cnvᵣ P ≡ᶠ Q' Cnvᵣ P)) := by
  have rich := E1.rich; have cc := E1.cc
  have tK : TY G (rpush (tyT a b) rnil) (CoT a b) := ty_CoT
  refine ex_iffC rich cc (cl_pred pr_T) (okE Q Q') (ok_isCnv Q P).2 (ok_isCnv Q' P).2 fun F hF => ?_
  show Pr G Ax (.imp _ (.iff (.conj (rat F (CoT a b)) (rat F _)) (.conj (rat F (CoT a b)) (rat F _))))
  have o1 := qrat_ok hF tK
  rw [open_cnv, open_cnv]
  have k := p20_18 (Ax := Ax) rich cc P1.pa Q.ty Q'.ty (leib_subs rich cc P1.pa Q.ty E1.mm) (ty_Cl2i (as := A2 b a) P0.pa P.ty (ty_FF (a := a) (b := b) hF))
  have k : Pr G Ax (Q ≐ Q' ⊃ᶠ (Cl2 (A2 b a) (A2 a b) Q.f P.f (FF F) ≡ᶠ Cl2 (A2 b a) (A2 a b) Q'.f P.f (FF F))) := k
  exact lin1 cc k fun _ => lin0 (by sig) (by prop)
/-- **∗31·1**: Q Cnv P .≡: xQy .≡ₓ,ᵧ. yPx [∗21·3 . (∗31·01)], ∗21·3 being that for relations of relations; uncited: the change of scope, `cnv_scope`. -/
theorem p31_1 [C : Cnv11 G Ax a b] [r : RdC Ax Q] [r' : RdC Ax P] : Pr G Ax (Q Cnvᵣ P ≡ᶠ allN (A2 b a) (∊Q ≡ᶠ P.cv)) := by
  have rich := E0.rich; have cc := E0.cc
  have tC := ty_CnvF (G := G) (a := a) (b := b)
  have pT := cl_pred (pr_T (a := a) (b := b))
  have o0 := ok_isCnv Q P
  have oW := ok_Cl2 P1.pa P0.pa Q.ty P.ty tC
  have tK : TY G (rpush (tyT a b) rnil) (CoT a b) := ty_CoT
  have some : Pr G Ax (.ex (tyT a b) (CoT a b)) := p20_703 (Ax := Ax) rich cc P1.pa P0.pa tC C.rel -- ∗21·703
  have l1 : Pr G Ax (Q Cnvᵣ P ⊃ᶠ Cl2 (A2 b a) (A2 a b) Q.f P.f (CnvF a b)) := exE rich pT oW o0.2 fun F hF => by
    show Pr G Ax (.imp (.conj (rat F (CoT a b)) (rat F _)) _)
    rw [open_cnv]
    exact lin1 cc (cnv_F Q P hF) fun _ => lin0 (by sig) (by prop)
  have l2 : Pr G Ax (.ex (tyT a b) (CoT a b) ⊃ᶠ (Cl2 (A2 b a) (A2 a b) Q.f P.f (CnvF a b) ⊃ᶠ Q Cnvᵣ P)) := exE rich pT ⟨oW, o0⟩ tK fun F hF => by
    have i := QTrace.exI (Ax := Ax) hF o0.2 pT
    have i : Pr G Ax (.imp (.conj (rat F (CoT a b)) (rat F _)) (Q Cnvᵣ P)) := i
    rw [open_cnv] at i
    exact lin1 cc (cnv_F Q P hF) fun _ => lin1 cc i fun _ => lin0 (by sig) (by prop)
  exact lin1 cc some fun _ => lin1 cc l1 fun _ => lin1 cc l2 fun _ => lin1 cc (cnv_scope Q P) fun _ => lin0 (by sig) (by prop)
end One

/-! ## 2. Descriptions of relations: ∗14 and ∗30 one type up

"(ιR)(fR)" is by ∗21·072, here `Iota as u h`, u being "fR" and h being "…R…". PM quote ∗14 for classes and relations by the numbers for individuals (p. 206). -/

section Desc
variable {as : Args} [P : PrA as] [E : Cal G Ax as] {u : RF} (hu : TY G (rpush (cl as) rnil) u)
/-- (ιR)(fR), read "[(ιR)(fR)] . h". -/
theorem allSubs : ∀ p, TY G (pushN as rnil) p → HSubs G Ax (cl as) (fitF as p) := fun _ hp => leib_subs E.rich E.cc P.pa hp E.mm
/-- "α = R", α the loose variable, and "R = α". -/
abbrev isRel (as : Args) (R : Kls G as) : RF := cel (eqC as (cv as) (lN as R.f))
abbrev relIs (as : Args) (R : Kls G as) : RF := cel (eqC as (lN as R.f) (cv as))
omit E in
theorem ty_isRel (R : Kls G as) : TY G (rpush (cl as) rnil) (isRel as R) := q_eqV P.pa (B := rnil) (q_lN R.ty _)
omit E in
theorem ty_relIs (R : Kls G as) : TY G (rpush (cl as) rnil) (relIs as R) := q_eqV' P.pa R.ty
omit P E in
theorem open_isRel (R : Kls G as) {g : Nat} (hg : G g = some (cl as)) : rat g (isRel as R) = (Kls.var as g hg ≐ R) := open_eqV as g _
omit P E in
theorem open_relIs (R : Kls G as) {g : Nat} (hg : G g = some (cl as)) : rat g (relIs as R) = (R ≐ Kls.var as g hg) := open_someEq as g _
include hu
omit E in
theorem IsC_at (R : Kls G as) {g : Nat} (hg : G g = some (cl as)) : Pr G Ax (IsC as u R.f ⊃ᶠ (rat g u ≡ᶠ Kls.var as g hg ≐ R)) := by
  have t := ty_isRel R
  have i := QTrace.inst (Ax := Ax) hg (u := .iff u (isRel as R)) ⟨⟨hu, t⟩, t, hu⟩ (cl_pred P.pa)
  have i : Pr G Ax (.imp _ (.iff (rat g u) (rat g (isRel as R)))) := i
  rwa [open_isRel R hg] at i
/-- **∗21·57**, for any f and any h that is the same of equal relations: fα .≡_α. α = R :⊃: h(ια)(fα) .≡. hR. `hR` is "hR", and `ext` says so. -/
theorem iota_put (R : Kls G as) [r : RdC Ax R] {h hR : RF} (hh : TY G (rpush (cl as) rnil) h) (oR : OK G hR)
    (ext : ∀ g (hg : G g = some (cl as)), Pr G Ax (Kls.var as g hg ≐ R ⊃ᶠ (rat g h ≡ᶠ hR))) : Pr G Ax (IsC as u R.f ⊃ᶠ (Iota as u h ≡ᶠ hR)) := by
  have rich := E.rich; have cc := E.cc
  have pc := cl_pred P.pa
  have tV := q_IsV (G := G) P.pa hu
  have oC := ok_IsC P.pa hu R.ty
  have oI := ok_Iota (G := G) P.pa hu hh
  have k1 : Pr G Ax (Iota as u h ⊃ᶠ (IsC as u R.f ⊃ᶠ hR)) := exE rich pc ⟨oC, oR⟩ (u := .conj (IsV as u) h) ⟨tV, hh⟩ fun g hg => by
    show Pr G Ax (.imp (.conj (rat g (IsV as u)) (rat g h)) _)
    rw [open_IsV]
    have rg := rdVar (Ax := Ax) P E hg
    have i0 : Pr G Ax (IsC as u (lett as g) ⊃ᶠ (rat g u ≡ᶠ Kls.var as g hg ≐ Kls.var as g hg)) := IsC_at hu (Kls.var as g hg) hg
    exact lin1 cc i0 fun _ => lin1 cc (IsC_at hu R hg) fun _ => lin1 cc (k20_2 (Ax := Ax) (Kls.var as g hg)) fun _ => lin1 cc (ext g hg) fun _ => lin0 (by sig) (by prop)
  have k2 : Pr G Ax (IsC as u R.f ⊃ᶠ (hR ⊃ᶠ Iota as u h)) := red_some rich cc P.pa R.ty r.red ⟨oC, oR, oI⟩ fun g hg => by
    have i := QTrace.exI (Ax := Ax) hg (u := .conj (IsV as u) h) ⟨tV, hh⟩ pc
    have i : Pr G Ax (.imp (.conj (rat g (IsV as u)) (rat g h)) (Iota as u h)) := i
    rw [open_IsV] at i
    have rg := rdVar (Ax := Ax) P E hg
    have e : Pr G Ax (Coex as (lett as g) R.f ≡ᶠ Kls.var as g hg ≐ R) := k20_15 (Kls.var as g hg) R
    exact lin1 cc i fun _ => lin1 cc e fun _ => lin1 cc (IsC_ext (Ax := Ax) rich cc P.pa R.ty hu allSubs hg) fun _ => lin1 cc (ext g hg) fun _ => lin0 (by sig) (by prop)
  exact lin1 cc k1 fun _ => lin1 cc k2 fun _ => lin0 (by sig) (by prop)
/-- ∗30·3 (∗14·202): R = (ια)(fα) .≡: fα .≡_α. α = R. -/
theorem r30_3 (R : Kls G as) [r : RdC Ax R] : Pr G Ax (Iota as u (relIs as R) ≡ᶠ IsC as u R.f) := iota_line E.rich E.cc P.pa R.ty hu allSubs r.red
section At
variable (R : Kls G as) [r : RdC Ax R] {uR : RF} (oR : OK G uR) (ext : ∀ g (hg : G g = some (cl as)), Pr G Ax (Kls.var as g hg ≐ R ⊃ᶠ (rat g u ≡ᶠ uR)))
include oR ext
/-- ∗14·122: fα .≡_α. α = R :≡: fR : fα .⊃_α. α = R. -/
theorem r14_122 : Pr G Ax (IsC as u R.f ≡ᶠ uR ⋏ .all (cl as) (u ⊃ᶠ isRel as R)) := by
  have rich := E.rich; have cc := E.cc
  have pc := cl_pred P.pa
  have oC := ok_IsC P.pa hu R.ty
  have t := ty_isRel R
  have oA : OK G (.all (cl as) (u ⊃ᶠ isRel as R)) := ⟨pc, hu, t⟩
  have k1 : Pr G Ax (IsC as u R.f ⊃ᶠ uR) := red_some rich cc P.pa R.ty r.red ⟨oC, oR⟩ fun g hg => by
    have rg := rdVar (Ax := Ax) P E hg
    have e : Pr G Ax (Coex as (lett as g) R.f ≡ᶠ Kls.var as g hg ≐ R) := k20_15 (Kls.var as g hg) R
    exact lin1 cc e fun _ => lin1 cc (IsC_at hu R hg) fun _ => lin1 cc (ext g hg) fun _ => lin0 (by sig) (by prop)
  have k2 : Pr G Ax (IsC as u R.f ⊃ᶠ .all (cl as) (u ⊃ᶠ isRel as R)) := genC rich pc oC (u := u ⊃ᶠ isRel as R) ⟨hu, t⟩ fun g hg => by
    show Pr G Ax (.imp _ (.imp (rat g u) (rat g (isRel as R))))
    rw [open_isRel R hg]
    exact lin1 cc (IsC_at hu R hg) fun _ => lin0 (by sig) (by prop)
  have k3 : Pr G Ax (uR ⋏ .all (cl as) (u ⊃ᶠ isRel as R) ⊃ᶠ IsC as u R.f) := genC rich pc ⟨oR, oA⟩ (u := .iff u (isRel as R)) ⟨⟨hu, t⟩, t, hu⟩ fun g hg => by
    show Pr G Ax (.imp _ (.iff (rat g u) (rat g (isRel as R))))
    have i := QTrace.inst (Ax := Ax) hg (u := u ⊃ᶠ isRel as R) ⟨hu, t⟩ pc
    have i : Pr G Ax (.imp _ (.imp (rat g u) (rat g (isRel as R)))) := i
    rw [open_isRel R hg] at i ⊢
    exact lin1 cc i fun _ => lin1 cc (ext g hg) fun _ => lin0 (by sig) (by prop)
  exact lin1 cc k1 fun _ => lin1 cc k2 fun _ => lin1 cc k3 fun _ => lin0 (by sig) (by prop)
/-- ∗30·31 [∗14·122 . ∗30·3]: R = (ια)(fα) .≡: fR : fα .⊃_α. α = R. -/
theorem r30_31 : Pr G Ax (Iota as u (relIs as R) ≡ᶠ uR ⋏ .all (cl as) (u ⊃ᶠ isRel as R)) := iff_syll E.cc (r30_3 hu R) (r14_122 hu R oR ext)
/-- ∗30·4 (∗14·241, ∗10·1): E!(ια)(fα) .⊃: R = (ια)(fα) .≡. fR. -/
theorem r30_4 : Pr G Ax (.ex (cl as) (IsV as u) ⊃ᶠ (Iota as u (relIs as R) ≡ᶠ uR)) := by
  have rich := E.rich; have cc := E.cc
  have oI := ok_Iota (G := G) P.pa hu (ty_relIs R)
  have oC := ok_IsC P.pa hu R.ty
  have oA : OK G (.all (cl as) (u ⊃ᶠ isRel as R)) := ⟨cl_pred P.pa, hu, ty_isRel R⟩
  refine exE rich (cl_pred P.pa) ⟨⟨oI, oR⟩, oR, oI⟩ (q_IsV P.pa hu) fun g hg => ?_
  rw [open_IsV]
  have rg := rdVar (Ax := Ax) P E hg
  have og := ok_IsC P.pa hu (q_lett (G := G) hg)
  have k : Pr G Ax (IsC as u (lett as g) ⊃ᶠ (uR ⊃ᶠ IsC as u R.f)) := red_some rich cc P.pa R.ty r.red ⟨og, oR, oC⟩ fun h hh => by
    have rh := rdVar (Ax := Ax) P E hh
    have e1 : Pr G Ax (Coex as (lett as h) R.f ≡ᶠ Kls.var as h hh ≐ R) := k20_15 (Kls.var as h hh) R
    have e2 : Pr G Ax (Coex as (lett as g) R.f ≡ᶠ Kls.var as g hg ≐ R) := k20_15 (Kls.var as g hg) R
    have i0 : Pr G Ax (IsC as u (lett as g) ⊃ᶠ (rat h u ≡ᶠ Kls.var as h hh ≐ Kls.var as g hg)) := IsC_at hu (Kls.var as g hg) hh
    exact lin1 cc e1 fun _ => lin1 cc e2 fun _ => lin1 cc (ext h hh) fun _ => lin1 cc i0 fun _ => lin1 cc (cEq1 (Ax := Ax) (Kls.var as h hh) R (Kls.var as g hg)) fun _ =>
      lin1 cc (eqTurn (Ax := Ax) R (Kls.var as g hg)) fun _ => lin1 cc (IsC_ext (Ax := Ax) rich cc P.pa R.ty hu allSubs hg) fun _ => lin0 (by sig) (by prop)
  exact lin1 cc k fun _ => lin1 cc (r30_3 hu R) fun _ => lin1 cc (r14_122 hu R oR ext) fun _ => lin0 (by sig) (by prop)
end At
/-- ∗14·21: h(ια)(fα) .⊃. E!(ια)(fα). -/
theorem r14_21 {h : RF} (hh : TY G (rpush (cl as) rnil) h) : Pr G Ax (Iota as u h ⊃ᶠ .ex (cl as) (IsV as u)) := by
  have tV := q_IsV (G := G) P.pa hu
  refine ex_imp E.rich E.cc (cl_pred P.pa) (u := .conj (IsV as u) h) ⟨tV, hh⟩ tV fun g hg => ?_
  have o1 := qrat_ok hg tV; have o2 := qrat_ok hg hh
  show Pr G Ax (.imp (.conj (rat g (IsV as u)) (rat g h)) (rat g (IsV as u)))
  exact lin0 (by sig) (by prop)
variable {R : Kls G as} [r : RdC Ax R] (d : Pr G Ax (IsC as u R.f))
include d
/-- (ια)(fα) = K .≡. R = K, and K = (ια)(fα) .≡. K = R, if (ια)(fα) is R. -/
theorem put_eq (K : Kls G as) [RdC Ax K] : Pr G Ax (Iota as u (isRel as K) ≡ᶠ R ≐ K) :=
  .mp d (iota_put hu R (ty_isRel K) (okE R K) fun g hg => by
    rw [open_isRel K hg]; have rg := rdVar (Ax := Ax) P E hg; exact cEq1 (Kls.var as g hg) R K)
theorem put_eq' (K : Kls G as) [RdC Ax K] : Pr G Ax (Iota as u (relIs as K) ≡ᶠ K ≐ R) :=
  .mp d (iota_put hu R (ty_relIs K) (okE K R) fun g hg => by
    rw [open_relIs K hg]; have rg := rdVar (Ax := Ax) P E hg; exact cEq2 (Kls.var as g hg) R K)
end Desc

/-! ### "x(ιR)(fR)y" -/

section At2
variable {c d : RTy} [P : PrA (A2 c d)] {u : RF} (hu : TY G (rpush (cl (A2 c d)) rnil) u)
/-- xRy, x and y being names, R the loose variable. -/
abbrev relAt (c d : RTy) (x y : Nat) : RF := rat2 x y (inC (A2 c d) (cv (A2 c d)))
omit P in
theorem open_relAt {g : Nat} (hg : G g = some (cl (A2 c d))) (x y : Nat) : rat g (relAt c d x y) = rat2 x y ∊(Kls.var (A2 c d) g hg) := by
  have e : rat g (relAt c d x y) = rat2 x y (rapply (undN (lenA (A2 c d)) (openA (free g))) (inC (A2 c d) (cv (A2 c d)))) := by
    let z : Action := ⟨free, fun | 0 => free y | 1 => free x | 2 => free g | i+3 => bound i⟩
    have h1 : relAt c d x y = rapply ⟨free, fun | 0 => free y | 1 => free x | i+2 => bound i⟩ (inC (A2 c d) (cv (A2 c d))) :=
      rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩
    have h2 : rat g (relAt c d x y) = rapply z (inC (A2 c d) (cv (A2 c d))) := by
      rw [h1]; exact rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | 2 => rfl | _+3 => rfl⟩
    have h3 : rat2 x y (rapply (undN (lenA (A2 c d)) (openA (free g))) (inC (A2 c d) (cv (A2 c d)))) = rapply z (inC (A2 c d) (cv (A2 c d))) := by
      show rat y (rapply (under (openA (free x))) (rapply (under (under (openA (free g)))) _)) = _
      rw [rapply_then (e := ⟨free, fun | 0 => bound 0 | 1 => free x | 2 => free g | i+3 => bound (i+1)⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | 2 => rfl | _+3 => rfl⟩]
      exact rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | 2 => rfl | _+3 => rfl⟩
    rw [h2, h3]
  rw [e, apply_inC, open_cv]; rfl
theorem ty_relAt {x y : Nat} (hx : G x = some c) (hy : G y = some d) : TY G (rpush (cl (A2 c d)) rnil) (relAt c d x y) :=
  qtyped_apply (open_maps hy) (q_at (B := rpush (cl (A2 c d)) rnil) (in_typed (as := A2 c d) P.pa (cv_typed (A2 c d) rnil)) hx)
/-- The variables x, y, R put in the order R, x, y → x, y, R. -/
def rot3 : Action := ⟨free, fun | 0 => bound 1 | 1 => bound 2 | 2 => bound 0 | i+3 => bound (i+3)⟩
/-- "x(ιR)(fR)y", a function of x and y, the scope being the smallest. -/
def xDy (c d : RTy) (u : RF) : RF := .ex (cl (A2 c d)) (.conj (IsV (A2 c d) u) (rapply rot3 (inC (A2 c d) (cv (A2 c d)))))
/-- A formula without other loose variables is significant beyond any others. -/
theorem q_more {a : RTy} {p : RF} (h : TY G (rpush a rnil) p) (B : RCtx) : TY G (rpush a B) p := by
  have k := qtyped_apply (s := ⟨free, bound⟩) (D := rpush a B) ⟨fun _ _ e => .var e, fun i c e => by cases i with | zero => exact .idx e | succ _ => cases e⟩ h
  rwa [rapply_same p _ (fun _ => rfl) fun _ => rfl] at k
include hu
theorem ty_xDy : TY G (pushN (A2 c d) rnil) (xDy c d u) := by
  have pc := cl_pred P.pa
  refine ⟨pc, q_more (q_IsV P.pa hu) _, ?_⟩
  exact qtyped_apply (B := pushN (A2 c d) (rpush (cl (A2 c d)) rnil)) ⟨fun _ _ e => .var e, fun i c e => by match i, e with | 0, e => exact .idx e | 1, e => exact .idx e | 2, e => exact .idx e | i+3, e => cases e⟩ (in_typed (as := A2 c d) P.pa (cv_typed (A2 c d) rnil))
theorem open_xDy (x y : Nat) : rat2 x y (xDy c d u) = Iota (A2 c d) u (relAt c d x y) := by
  have t := q_IsV (G := G) P.pa hu
  have f : ∀ s : Action, (∀ z, s.name z = free z) → rapply (under s) (IsV (A2 c d) u) = IsV (A2 c d) u := fun s n =>
    q_fix (fun z => by show liftT (s.name z) = _; rw [n]; rfl) (fun j c e => by cases j with | zero => rfl | succ _ => cases e) t
  show RF.ex _ (.conj (rapply (under (openA (free y))) (rapply (under (under (openA (free x)))) (IsV (A2 c d) u))) (rapply (under (openA (free y))) (rapply (under (under (openA (free x)))) (rapply rot3 _)))) = _
  rw [f (under (openA (free x))) (fun _ => rfl), f _ (fun _ => rfl)]
  refine congrArg (fun w => RF.ex (cl (A2 c d)) (.conj (IsV (A2 c d) u) w)) ?_
  rw [rapply_then (s := rot3) (d := under (under (openA (free x)))) (e := ⟨free, fun | 0 => bound 1 | 1 => free x | 2 => bound 0 | i+3 => bound (i+2)⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | 2 => rfl | _+3 => rfl⟩]
  refine (rapply_then (e := ⟨free, fun | 0 => free y | 1 => free x | i+2 => bound i⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | 2 => rfl | _+3 => rfl⟩).trans ?_
  exact (rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).symm
variable [E : Cal G Ax (A2 c d)] {R : Rl G c d} [r : RdC Ax R] (k : Pr G Ax (IsC (A2 c d) u R.f))
include k
/-- x(ιR)(fR)y .≡. xRy, if (ιR)(fR) is R. -/
theorem put_at {x y : Nat} (hx : G x = some c) (hy : G y = some d) : Pr G Ax (Iota (A2 c d) u (relAt c d x y) ≡ᶠ rat2 x y ∊R) :=
  .mp k (iota_put hu R (ty_relAt hx hy) (ok_at2 (tyM R) hx hy) fun g hg => by
    rw [open_relAt hg]
    have rg := rdVar (Ax := Ax) P E hg
    have i := at_two (Ax := Ax) E.cc P.pa.1 P.pa.2.1 (u := ∊(Kls.var (A2 c d) g hg) ≡ᶠ ∊R) (by oks) hx hy
    have i : Pr G Ax (allN (A2 c d) (∊(Kls.var (A2 c d) g hg) ≡ᶠ ∊R) ⊃ᶠ (rat2 x y ∊(Kls.var (A2 c d) g hg) ≡ᶠ rat2 x y ∊R)) := i
    exact lin1 E.cc (k20_43 (Ax := Ax) (Kls.var (A2 c d) g hg) R) fun _ => lin1 E.cc i fun _ => lin0 (by sig) (by prop))
theorem put_all : TY G (pushN (A2 c d) rnil) (xDy c d u ≡ᶠ ∊R) ∧ Pr G Ax (allN (A2 c d) (xDy c d u ≡ᶠ ∊R)) := by
  have t := ty_xDy (P := P) hu; have t' := tyM R
  have t2 : TY G (rpush d (rpush c rnil)) (xDy c d u ≡ᶠ ∊R) := ⟨⟨t, t'⟩, t', t⟩
  refine ⟨t2, gen0 E.rich P.pa.1 (u := .all d (xDy c d u ≡ᶠ ∊R)) fun x hx => gen0 E.rich P.pa.2.1 (u := rapply (under (openA (free x))) (xDy c d u ≡ᶠ ∊R)) fun y hy => ?_⟩
  show Pr G Ax (rat2 x y (xDy c d u) ≡ᶠ rat2 x y ∊R)
  rw [open_xDy (G := G) hu]
  exact put_at hu k hx hy
/-- ∗21·43 with (ιR)(fR) for its second letter: K = (ιR)(fR) .≡: xKy .≡ₓ,ᵧ. x(ιR)(fR)y. -/
theorem put_43' (K : Rl G c d) [RdC Ax K] : Pr G Ax (Iota (A2 c d) u (relIs (A2 c d) K) ≡ᶠ allN (A2 c d) (∊K ≡ᶠ xDy c d u)) := by
  have t := ty_xDy (P := P) hu
  have oI := ok_Iota (G := G) P.pa hu (ty_relIs K)
  exact kl [put_eq' hu k K, k20_43 K R, lnE (fc (put_all hu k) f0) (p := ∊K ≡ᶠ xDy c d u) (q := ∊K ≡ᶠ ∊R) (by oks) (by oks) (by tauto5)]
end At2
/-- ∗12·11 for a function goes with equivalence. -/
theorem red_ext {as : Args} [P : PrA as] [E : Cal G Ax as] {ψ χ : RF} (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (pushN as rnil) χ) (r : RedAt G Ax as ψ) (e : Pr G Ax (allN as (ψ ≡ᶠ χ))) : RedAt G Ax as χ := by
  have t : TY G (rpush (cl as) rnil) (allN as (.iff (lN as χ) (cv as))) := q_co P.pa (q_lN hχ _) (cv_typed as _)
  refine qtrace_predicative.mp (red_some E.rich E.cc P.pa hψ r (C := .ex (cl as) (allN as (.iff (lN as χ) (cv as)))) ⟨cl_pred P.pa, t⟩ fun g hg => ?_)
  have i := QTrace.exI (Ax := Ax) hg t (cl_pred P.pa)
  have e0 : rat g (allN as (.iff (lN as χ) (cv as))) = Coex as χ (lett as g) := by
    show rapply _ (allN _ _) = _
    rw [apply_allN]
    show allN as (.iff (rapply _ (lN as χ)) (rapply _ (cv as))) = _
    rw [open_cv, open_lN]
  rw [e0] at i
  have l := q_lett (G := G) hg
  have j := lines_two (Ax := Ax) E.rich E.cc P.pa f0 (p := .iff ψ χ) (q := .iff (lett as g) ψ) (r := .iff χ (lett as g)) ⟨⟨hψ, hχ⟩, hχ, hψ⟩ ⟨⟨l, hψ⟩, hψ, l⟩ ⟨⟨hχ, l⟩, l, hχ⟩ (by tauto5)
  exact lin1 E.cc e fun _ => lin1 E.cc i fun _ => lin1 E.cc j fun _ => lin0 (by sig) (by prop)

/-! ## 3. ∗31·101 to ·132 (p. 252) -/

/-- "α Cnv P", α the loose variable. -/
def cnvV (P : Rl G a b) : RF := cnvC a b (cv (A2 b a)) (lN (A2 a b) P.f)
/-- [CnvʻP] . h: **∗30·01** with ∗14·01 (∗21·072), for the relation Cnv. -/
def CnvD (P : Rl G a b) (h : RF) : RF := Iota (A2 b a) (cnvV P) h
/-- E! CnvʻP. -/
def CnvE (P : Rl G a b) : RF := .ex (cl (A2 b a)) (IsV (A2 b a) (cnvV P))
/-- "x(CnvʻP)y", x and y names, and as a function of x and y. -/
def cnvAt (P : Rl G a b) (x y : Nat) : RF := CnvD P (relAt b a x y)
def cnvM (P : Rl G a b) : RF := xDy b a (cnvV P)

section Ty
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] (P : Rl G a b)
theorem ty_cnvC {B : RCtx} {ψ χ : RF} (h : TY G (pushN (A2 b a) B) ψ) (k : TY G (pushN (A2 a b) B) χ) : TY G B (cnvC a b ψ χ) :=
  have t : TY G (rpush (tyT a b) B) (CoT a b) := q_more ty_CoT B
  ⟨cl_pred pr_T, t, q_Cl0 P1.pa (q_lN h _) (q_Cl0 P0.pa (q_lN (q_lN k _) _) ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩)⟩
theorem ty_cnvV : TY G (rpush (cl (A2 b a)) rnil) (cnvV P) := ty_cnvC (cv_typed _ _) (q_lN P.ty _)
theorem apply_cnvC (G : RCtx) (s : Action) (n : ∀ z, s.name z = free z) (ψ χ : RF) : rapply s (cnvC a b ψ χ) = cnvC a b (rapply (undN (lenA (A2 b a)) s) ψ) (rapply (undN (lenA (A2 a b)) s) χ) := by
  show RF.ex _ (.conj (rapply (under s) (CoT a b)) (rapply (under s) (Cl0 _ _ (Cl0 _ _ _)))) = _
  rw [q_fix (G := G) (fun z => by show liftT (s.name z) = _; rw [n]; rfl) (fun j c e => by cases j with | zero => rfl | succ _ => cases e) (ty_CoT (a := a) (b := b)), apply_Cl0, apply_lN, apply_Cl0, apply_lN, apply_lN]; rfl
theorem open_cnvV {g : Nat} (hg : G g = some (cl (A2 b a))) : rat g (cnvV P) = (Kls.var (A2 b a) g hg Cnvᵣ P) := by
  show rapply _ (cnvC a b _ _) = _
  rw [apply_cnvC G _ (fun _ => rfl), open_cv, open_lN]; rfl
end Ty

section Props
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [C : Cnv11 G Ax a b]
variable (Q R : Rl G b a) (P : Rl G a b)
/-- **∗31·101**: Q Cnv P . R Cnv P .⊃. Q = R [∗31·1 . ∗11·371 . ∗21·43]. -/
theorem p31_101 [RdC Ax Q] [RdC Ax R] [RdC Ax P] : Pr G Ax (Q Cnvᵣ P ⋏ R Cnvᵣ P ⊃ᶠ Q ≐ R) := by
  have t := ty_cvP P
  have o1 := ok_isCnv Q P; have o2 := ok_isCnv R P
  have l2 : Pr G Ax (allN (A2 b a) (∊Q ≡ᶠ P.cv) ⋏ allN (A2 b a) (∊R ≡ᶠ P.cv) ⊃ᶠ allN (A2 b a) (∊Q ≡ᶠ ∊R)) := lines_two E1.rich E1.cc P1.pa f0 (by oks) (by oks) (by oks) (by tauto5) -- ∗11·371
  exact kl [p31_1 Q P, p31_1 R P, l2, k20_43 Q R]
omit E0 C in
/-- **∗31·11**: xP̆y .≡. yPx [∗21·3 . (∗31·02)]. -/
theorem f31_11 [Conv11 G Ax a b] : TY G (pushN (A2 b a) rnil) (∊P.cnv ≡ᶠ P.cv) ∧ Pr G Ax (allN (A2 b a) (∊P.cnv ≡ᶠ P.cv)) :=
  ⟨⟨⟨tyM P.cnv, ty_cvP P⟩, ty_cvP P, tyM P.cnv⟩, k20_3 P.cnv⟩
omit E0 E1 C P1 in
omit P0 in
theorem cv_at (x y : Nat) : rat2 x y P.cv = rat2 y x ∊P := (open_exch y x ∊P).symm
omit E0 C in
theorem p31_11 [Conv11 G Ax a b] {x y : Nat} (hx : G x = some b) (hy : G y = some a) : Pr G Ax (rat2 x y ∊P.cnv ≡ᶠ rat2 y x ∊P) := by
  have i := at_two (Ax := Ax) E1.cc P1.pa.1 P1.pa.2.1 (u := ∊P.cnv ≡ᶠ P.cv) (f31_11 (Ax := Ax) P).1 hx hy
  rw [← cv_at P x y]; exact .mp (f31_11 P).2 i
/-- **∗31·111**: P̆ Cnv P [∗31·1·11]. -/
theorem p31_111 [RdC Ax P] : Pr G Ax (P.cnv Cnvᵣ P) := iff_mp' E1.cc (f31_11 P).2 (p31_1 P.cnv P)
/-- **∗31·12**: P̆ = CnvʻP, p. 252, line by line; uncited: a change of scope by ∗12·11, in ∗30·31 for relations. -/
theorem p31_12 [RdC Ax P] : Pr G Ax (CnvD P (relIs (A2 b a) P.cnv)) := by
  have cc := E1.cc
  have tu := ty_cnvV P
  have o0 := ok_isCnv P.cnv P
  have l1 : Pr G Ax (.all (cl (A2 b a)) (cnvV P ⊃ᶠ isRel (A2 b a) P.cnv)) := gen0 E1.rich (cl_pred P1.pa) (u := cnvV P ⊃ᶠ isRel (A2 b a) P.cnv) fun g hg => by -- (1) . ∗10·11
    show Pr G Ax (.imp (rat g (cnvV P)) (rat g (isRel (A2 b a) P.cnv)))
    rw [open_cnvV P hg, open_isRel _ hg]
    have rg := rdVar (Ax := Ax) P1 E1 hg
    have k1 := p31_101 (Ax := Ax) (Kls.var (A2 b a) g hg) P.cnv P -- ∗31·101
    have k2 := p31_111 (Ax := Ax) P -- ∗31·111
    exact lin1 cc k1 fun _ => lin1 cc k2 fun _ => lin0 (by sig) (by prop) -- (1)
  have ext : ∀ g (hg : G g = some (cl (A2 b a))), Pr G Ax (Kls.var (A2 b a) g hg ≐ P.cnv ⊃ᶠ (rat g (cnvV P) ≡ᶠ P.cnv Cnvᵣ P)) := fun g hg => by
    rw [open_cnvV P hg]
    exact cnv_ext _ _ P
  have l2 := r30_31 (Ax := Ax) tu P.cnv o0 ext -- ∗30·31, for relations
  unfold CnvD
  exact lin1 cc l2 fun _ => lin1 cc l1 fun _ => lin1 cc (p31_111 (Ax := Ax) P) fun _ => lin0 (by sig) (by prop)
/-- **∗31·13**: E! CnvʻP [∗14·21 . ∗31·12]. -/
theorem p31_13 [RdC Ax P] : Pr G Ax (CnvE P) := .mp (p31_12 P) (r14_21 (ty_cnvV P) (ty_relIs P.cnv))
/-- α Cnv P .≡_α. α = P̆: ∗31·12 by ∗30·3 (∗14·202). What "CnvʻP" may be put for, by ∗21·57. -/
theorem isCnv [RdC Ax P] : Pr G Ax (IsC (A2 b a) (cnvV P) P.cnv.f) := iff_mp' E1.cc (p31_12 P) (iff_comm' E1.cc (r30_3 (ty_cnvV P) P.cnv))
/-- **∗31·131**: x(CnvʻP)y .≡. yPx [∗31·11·12 . ∗21·43]; uncited: ∗21·57. -/
theorem f31_131 [RdC Ax P] : TY G (pushN (A2 b a) rnil) (cnvM P ≡ᶠ P.cv) ∧ Pr G Ax (allN (A2 b a) (cnvM P ≡ᶠ P.cv)) := by
  have t : TY G (pushN (A2 b a) rnil) (cnvM P) := ty_xDy (P := P1) (ty_cnvV P)
  have t' := ty_cvP P
  have k : Pr G Ax (CnvD P (relIs (A2 b a) P.cnv) ≡ᶠ allN (A2 b a) (∊P.cnv ≡ᶠ cnvM P)) := put_43' (ty_cnvV P) (isCnv P) P.cnv -- ∗21·43, by ∗21·57
  have l1 : Pr G Ax (allN (A2 b a) (∊P.cnv ≡ᶠ cnvM P)) := iff_mp' E1.cc (p31_12 P) (iff_comm' E1.cc k) -- ∗31·12
  have l1' : TY G (pushN (A2 b a) rnil) (∊P.cnv ≡ᶠ cnvM P) := ⟨⟨tyM _, t⟩, t, tyM _⟩
  exact ⟨⟨⟨t, t'⟩, t', t⟩, lnA (fc ⟨l1', l1⟩ (fc (f31_11 P) f0)) ⟨⟨t, t'⟩, t', t⟩ (by tauto5)⟩ -- ∗31·11
theorem p31_131 [RdC Ax P] {x y : Nat} (hx : G x = some b) (hy : G y = some a) : Pr G Ax (cnvAt P x y ≡ᶠ rat2 y x ∊P) := by
  have i := at_two (Ax := Ax) E1.cc P1.pa.1 P1.pa.2.1 (u := cnvM P ≡ᶠ P.cv) (f31_131 (Ax := Ax) P).1 hx hy
  have i : Pr G Ax (allN (A2 b a) (cnvM P ≡ᶠ P.cv) ⊃ᶠ (rat2 x y (cnvM P) ≡ᶠ rat2 x y P.cv)) := i
  rw [show rat2 x y (cnvM P) = cnvAt P x y from open_xDy (G := G) (ty_cnvV P) x y, cv_at P x y] at i
  exact .mp (f31_131 P).2 i
/-- **∗31·132**: Q Cnv P .≡. Q = CnvʻP .≡. Q = P̆ [∗30·4 . ∗31·13·12]; uncited: ∗21·57, and a change of scope by ∗12·11. -/
theorem p31_132 [RdC Ax P] [RdC Ax Q] : Pr G Ax ((Q Cnvᵣ P ≡ᶠ CnvD P (relIs (A2 b a) Q)) ⋏ (CnvD P (relIs (A2 b a) Q) ≡ᶠ Q ≐ P.cnv)) := by
  have cc := E1.cc
  have k1 := r30_4 (Ax := Ax) (ty_cnvV P) Q (ok_isCnv Q P) fun g hg => by rw [open_cnvV P hg]; exact cnv_ext _ _ P
  have k2 := p31_13 (Ax := Ax) P
  have k3 := put_eq' (Ax := Ax) (ty_cnvV P) (isCnv P) Q
  unfold CnvE at k2; unfold CnvD
  exact lin1 cc k1 fun _ => lin1 cc k2 fun _ => lin1 cc k3 fun _ => lin0 (by sig) (by prop)
end Props

/-! ## 4. ∗31·14 to ·24 -/

section Flip
variable [P0 : PrA (A2 a b)] [E0 : Cal G Ax (A2 a b)] {p : RF}
theorem exch2 (p : RF) : exch (exch p) = p :=
  (rapply_then (e := ⟨free, bound⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).trans (rapply_same _ _ (fun _ => rfl) fun _ => rfl)
/-- ∗11·2: (x,y) . φ(x,y) .≡. (y,x) . φ(x,y). -/
theorem c11_2 (t : TY G (pushN (A2 a b) rnil) p) : Pr G Ax (allN (A2 a b) p ≡ᶠ allN (A2 b a) (exch p)) := by
  have k1 := cite11_07 (Ax := Ax) E0.rich E0.cc P0.pa.1 P0.pa.2.1 t
  have k2 := cite11_07 (Ax := Ax) E0.rich E0.cc P0.pa.2.1 P0.pa.1 (q_swap t)
  rw [exch2] at k2
  exact iff_intro E0.cc k1 k2
/-- An asserted φ(x,y), with the letters y, x for x, y. -/
theorem swapped (h : TY G (pushN (A2 a b) rnil) p ∧ Pr G Ax (allN (A2 a b) p)) : TY G (pushN (A2 b a) rnil) (exch p) ∧ Pr G Ax (allN (A2 b a) (exch p)) := by
  have t := q_swap h.1
  refine ⟨t, gen0 E0.rich P0.pa.2.1 (u := .all a (exch p)) fun y hy => gen0 E0.rich P0.pa.1 (u := rapply (under (openA (free y))) (exch p)) fun x hx => ?_⟩
  rw [← open_exch x y p]
  exact .mp h.2 (at_two (Ax := Ax) E0.cc P0.pa.1 P0.pa.2.1 h.1 hx hy)
end Flip

section Put
variable {c d : RTy} [P : PrA (A2 c d)] [E : Cal G Ax (A2 c d)] {u : RF} (hu : TY G (rpush (cl (A2 c d)) rnil) u) {R : Rl G c d} [r : RdC Ax R] (k : Pr G Ax (IsC (A2 c d) u R.f))
include hu k
/-- **The step that ∗31 leaves out**: ∗21·43 with (ιR)(fR) for a relation, by ∗21·57: x(ιR)(fR)y .≡ₓ,ᵧ. xKy :≡: (ιR)(fR) = K. -/
theorem put_43 (K : Rl G c d) [RdC Ax K] : Pr G Ax (allN (A2 c d) (xDy c d u ≡ᶠ ∊K) ≡ᶠ Iota (A2 c d) u (isRel (A2 c d) K)) := by
  have t := ty_xDy (P := P) hu
  have oI := ok_Iota (G := G) P.pa hu (ty_isRel K)
  exact kl [put_eq hu k K, k20_43 R K, lnE (fc (put_all hu k) f0) (p := xDy c d u ≡ᶠ ∊K) (q := ∊R ≡ᶠ ∊K) (by oks) (by oks) (by tauto5)]
/-- The same at ∗25·15 and ∗25·14: (x,y) . ∼{x(ιR)(fR)y} .≡. (ιR)(fR) = Λ̇, … -/
theorem put_15 : Pr G Ax (allN (A2 c d) ∼ᶠ(xDy c d u) ≡ᶠ Iota (A2 c d) u (isRel (A2 c d) (𝚲 : Rl G c d))) := by
  have t := ty_xDy (P := P) hu
  have oI := ok_Iota (G := G) P.pa hu (ty_isRel (𝚲 : Rl G c d))
  have k1 : Pr G Ax (allN (A2 c d) ∼ᶠ∊R ≡ᶠ R ≐ 𝚲) := p25_15 R
  exact kl [put_eq hu k 𝚲, k1, lnE (fc (put_all hu k) f0) (p := ∼ᶠ(xDy c d u)) (q := ∼ᶠ∊R) (by oks) (by oks) (by tauto5)]
theorem put_14 : Pr G Ax (allN (A2 c d) (xDy c d u) ≡ᶠ Iota (A2 c d) u (isRel (A2 c d) (𝐕 : Rl G c d))) := by
  have t := ty_xDy (P := P) hu
  have oI := ok_Iota (G := G) P.pa hu (ty_isRel (𝐕 : Rl G c d))
  have k1 : Pr G Ax (allN (A2 c d) ∊R ≡ᶠ R ≐ 𝐕) := p25_14 R
  exact kl [put_eq hu k 𝐕, k1, lnE (fc (put_all hu k) f0) (p := xDy c d u) (q := ∊R) (by oks) (by oks) (by tauto5)]
end Put

section Props
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] (P Q : Rl G a b)
theorem ty_cnvM : TY G (pushN (A2 b a) rnil) (cnvM P) := ty_xDy (P := P1) (ty_cnvV P)
/-- CnvʻP ∩̇ CnvʻQ, CnvʻP ⊍ CnvʻQ, ∸(CnvʻP): ∗23·02·03·04 at "x(CnvʻP)y". -/
def capD : Rl G b a := ⟨.conj (cnvM P) (cnvM Q), ty_cnvM P, ty_cnvM Q⟩
def cupD : Rl G b a := ⟨.disj (cnvM P) (cnvM Q), ty_cnvM P, ty_cnvM Q⟩
def negD : Rl G b a := ⟨.neg (cnvM P), ty_cnvM P⟩
variable [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [C : Cnv11 G Ax a b]
theorem rd_capD [RdC Ax P] [RdC Ax Q] : RdC Ax (capD P Q) := ⟨by
  have t1 := ty_cnvM P; have t2 := ty_cnvM Q
  exact red_ext (P.cnv ∩ᶜ Q.cnv).ty (capD P Q).ty (E1.cap P.cnv Q.cnv) (lnA (fc (put_all (ty_cnvV P) (isCnv P)) (fc (put_all (ty_cnvV Q) (isCnv Q)) f0)) (q := ∊P.cnv ⋏ ∊Q.cnv ≡ᶠ cnvM P ⋏ cnvM Q) (by oks) (by unfold cnvM; tauto5))⟩
theorem rd_cupD [RdC Ax P] [RdC Ax Q] : RdC Ax (cupD P Q) := ⟨by
  have t1 := ty_cnvM P; have t2 := ty_cnvM Q
  exact red_ext (P.cnv ∪ᶜ Q.cnv).ty (cupD P Q).ty (E1.cup P.cnv Q.cnv) (lnA (fc (put_all (ty_cnvV P) (isCnv P)) (fc (put_all (ty_cnvV Q) (isCnv Q)) f0)) (q := ∊P.cnv ⋎ ∊Q.cnv ≡ᶠ cnvM P ⋎ cnvM Q) (by oks) (by unfold cnvM; tauto5))⟩
theorem rd_negD [RdC Ax P] : RdC Ax (negD P) := ⟨by
  have t1 := ty_cnvM P
  exact red_ext (−ᶜP.cnv).ty (negD P).ty (E1.neg P.cnv) (lnA (fc (put_all (ty_cnvV P) (isCnv P)) f0) (q := ∼ᶠ∊P.cnv ≡ᶠ ∼ᶠ(cnvM P)) (by oks) (by unfold cnvM; tauto5))⟩
omit P1 E1 C in
/-- **∗21·33** at a relation K that a definition puts for an x̂ŷφ, as PM cite it in ∗31·14: K = x̂ŷφ .≡: xKy .≡ₓ,ᵧ. φ. The first half is K = K, by ∗21·2, which is not cited. -/
theorem by_21_33 (K : Rl G a b) [r : RdC Ax K] : TY G (pushN (A2 a b) rnil) (∊K ≡ᶠ K.f) ∧ Pr G Ax (allN (A2 a b) (∊K ≡ᶠ K.f)) :=
  ⟨⟨⟨tyM K, K.ty⟩, K.ty, tyM K⟩, iff_mp' E0.cc (k20_2 K) (iff_comm' E0.cc (p20_33 (Ax := Ax) E0.rich E0.cc P0.pa K.ty K.ty (k20_3 K) r.red (leib_subs E0.rich E0.cc P0.pa K.ty E0.mm)))⟩
omit P1 E1 C in
/-- "y(P ∩̇ Q)x .≡. yPx . yQx", and the like, for all x and y. -/
theorem f14 : TY G (pushN (A2 b a) rnil) ((P ∩ᶜ Q).cv ≡ᶠ P.cv ⋏ Q.cv) ∧ Pr G Ax (allN (A2 b a) ((P ∩ᶜ Q).cv ≡ᶠ P.cv ⋏ Q.cv)) := haveI : RdC Ax (P ∩ᶜ Q) := ⟨E0.cap P Q⟩; swapped (by_21_33 (P ∩ᶜ Q))
omit P1 E1 C in
theorem f15 : TY G (pushN (A2 b a) rnil) ((P ∪ᶜ Q).cv ≡ᶠ P.cv ⋎ Q.cv) ∧ Pr G Ax (allN (A2 b a) ((P ∪ᶜ Q).cv ≡ᶠ P.cv ⋎ Q.cv)) := haveI : RdC Ax (P ∪ᶜ Q) := ⟨E0.cup P Q⟩; swapped (by_21_33 (P ∪ᶜ Q))
omit P1 E1 C in
theorem f16 : TY G (pushN (A2 b a) rnil) ((−ᶜP).cv ≡ᶠ ∼ᶠP.cv) ∧ Pr G Ax (allN (A2 b a) ((−ᶜP).cv ≡ᶠ ∼ᶠP.cv)) := swapped (fneg P)
omit P0 E0 C in
theorem f_K (K : Rl G b a) [RdC Ax K] : TY G (pushN (A2 b a) rnil) (∊K ≡ᶠ K.f) ∧ Pr G Ax (allN (A2 b a) (∊K ≡ᶠ K.f)) := ⟨⟨⟨tyM K, K.ty⟩, K.ty, tyM K⟩, k20_3 K⟩
/-- **∗31·14**: Cnvʻ(P ∩̇ Q) = CnvʻP ∩̇ CnvʻQ, p. 252, line by line; uncited: ∗21·57, ∗21·2. -/
theorem p31_14 [RdC Ax P] [RdC Ax Q] : Pr G Ax (CnvD (P ∩ᶜ Q) (isRel (A2 b a) (capD P Q))) := by
  haveI := rd_capD (Ax := Ax) P Q
  have t := ty_cnvM (P ∩ᶜ Q)
  have l1 := f31_131 (Ax := Ax) (P ∩ᶜ Q) -- ∗31·131
  have l2 := f14 (Ax := Ax) P Q -- ∗21·33 at P ∩̇ Q, by (∗23·02)
  have l3 := f31_131 (Ax := Ax) P; have l3' := f31_131 (Ax := Ax) Q -- ∗31·131
  have l4 := by_21_33 (Ax := Ax) (P0 := P1) (capD P Q) -- ∗21·33 at CnvʻP ∩̇ CnvʻQ, by (∗23·02)
  have l5 : Pr G Ax (allN (A2 b a) (cnvM (P ∩ᶜ Q) ≡ᶠ ∊(capD P Q))) := lnA (fc l1 (fc l2 (fc l3 (fc l3' (fc l4 f0))))) (by oks) (by unfold capD; tauto5) -- (1) . ∗11·11
  exact iff_mp' E1.cc l5 (iff_comm' E1.cc (put_43 (ty_cnvV _) (isCnv _) (capD P Q))) -- ∗21·43
/-- **∗31·15**: Cnvʻ(P ⊍ Q) = CnvʻP ⊍ CnvʻQ ["Similar proof"]. -/
theorem p31_15 [RdC Ax P] [RdC Ax Q] : Pr G Ax (CnvD (P ∪ᶜ Q) (isRel (A2 b a) (cupD P Q))) := by
  haveI := rd_cupD (Ax := Ax) P Q
  have t := ty_cnvM (P ∪ᶜ Q)
  have l1 := f31_131 (Ax := Ax) (P ∪ᶜ Q)
  have l2 := f15 (Ax := Ax) P Q -- ∗21·33 at P ⊍ Q, by (∗23·03)
  have l3 := f31_131 (Ax := Ax) P; have l3' := f31_131 (Ax := Ax) Q
  have l4 := by_21_33 (Ax := Ax) (P0 := P1) (cupD P Q) -- ∗21·33, by (∗23·03)
  have l5 : Pr G Ax (allN (A2 b a) (cnvM (P ∪ᶜ Q) ≡ᶠ ∊(cupD P Q))) := lnA (fc l1 (fc l2 (fc l3 (fc l3' (fc l4 f0))))) (by oks) (by unfold cupD; tauto5)
  exact iff_mp' E1.cc l5 (iff_comm' E1.cc (put_43 (ty_cnvV _) (isCnv _) (cupD P Q)))
/-- **∗31·16**: Cnvʻ∸P = ∸(CnvʻP), p. 253, line by line. "∗21·35" is ∗23·35, corrected by PM in 1912; uncited: ∗21·57. -/
theorem p31_16 [RdC Ax P] : Pr G Ax (CnvD (−ᶜP) (isRel (A2 b a) (negD P))) := by
  haveI := rd_negD (Ax := Ax) P
  have t := ty_cnvM (−ᶜP)
  have l1 := f31_131 (Ax := Ax) (−ᶜP) -- ∗31·131
  have l2 := f16 (Ax := Ax) P -- ∗23·35
  have l3 := f31_131 (Ax := Ax) P -- ∗31·131
  have l4 := f_K (Ax := Ax) (negD P) -- ∗23·35
  have l5 : Pr G Ax (allN (A2 b a) (cnvM (−ᶜP) ≡ᶠ ∊(negD P))) := lnA (fc l1 (fc l2 (fc l3 (fc l4 f0)))) (by oks) (by unfold negD; tauto5) -- (1) . ∗11·11
  exact iff_mp' E1.cc l5 (iff_comm' E1.cc (put_43 (ty_cnvV _) (isCnv _) (negD P))) -- ∗21·43
/-- **∗31·21**: CnvʻΛ̇ = Λ̇, p. 253, line by line; uncited: ∗21·57. -/
theorem p31_21 : Pr G Ax (CnvD (𝚲 : Rl G a b) (isRel (A2 b a) (𝚲 : Rl G b a))) := by
  have t := ty_cnvM (𝚲 : Rl G a b)
  have l1 := f31_131 (Ax := Ax) (𝚲 : Rl G a b) -- ∗31·131
  have l2 : TY G (pushN (A2 b a) rnil) (∼ᶠ(𝚲 : Rl G a b).cv) ∧ Pr G Ax (allN (A2 b a) (∼ᶠ(𝚲 : Rl G a b).cv)) := swapped (p := ∼ᶠ∊(𝚲 : Rl G a b)) ⟨tyM (𝚲 : Rl G a b), p25_105⟩ -- ∗25·105
  have l3 : Pr G Ax (allN (A2 b a) ∼ᶠ(cnvM (𝚲 : Rl G a b))) := lnA (fc l1 (fc l2 f0)) (by oks) (by tauto5) -- (1) . ∗11·11
  exact iff_mp' E1.cc l3 (iff_comm' E1.cc (put_15 (ty_cnvV _) (isCnv _))) -- ∗25·15
/-- **∗31·22**: CnvʻV̇ = V̇ ["Similar proof"]. -/
theorem p31_22 : Pr G Ax (CnvD (𝐕 : Rl G a b) (isRel (A2 b a) (𝐕 : Rl G b a))) := by
  have t := ty_cnvM (𝐕 : Rl G a b)
  have l1 := f31_131 (Ax := Ax) (𝐕 : Rl G a b)
  have l2 : TY G (pushN (A2 b a) rnil) (𝐕 : Rl G a b).cv ∧ Pr G Ax (allN (A2 b a) (𝐕 : Rl G a b).cv) := swapped (p := ∊(𝐕 : Rl G a b)) ⟨tyM (𝐕 : Rl G a b), p25_104⟩ -- ∗25·104
  have l3 : Pr G Ax (allN (A2 b a) (cnvM (𝐕 : Rl G a b))) := lnA (fc l1 (fc l2 f0)) (by oks) (by tauto5)
  exact iff_mp' E1.cc l3 (iff_comm' E1.cc (put_14 (ty_cnvV _) (isCnv _))) -- ∗25·14
omit C in
/-- **∗31·23**: P̆ = V̇ .≡. P = V̇, p. 253, line by line. -/
theorem p31_23 [Conv11 G Ax a b] [RdC Ax P] : Pr G Ax (P.cnv ≐ 𝐕 ≡ᶠ P ≐ 𝐕) := by
  have t := ty_cvP P
  have l1 : Pr G Ax (allN (A2 b a) ∊P.cnv ≡ᶠ P.cnv ≐ 𝐕) := p25_14 P.cnv -- ∗25·14
  have l2 : Pr G Ax (allN (A2 b a) ∊P.cnv ≡ᶠ allN (A2 b a) P.cv) := lnE (fc (f31_11 P) f0) (by oks) (by oks) (by tauto5) -- ∗31·11 . ∗11·33
  have l3 : Pr G Ax (allN (A2 a b) ∊P ≡ᶠ allN (A2 b a) P.cv) := c11_2 (tyM P) -- ∗11·2
  have l4 : Pr G Ax (allN (A2 a b) ∊P ≡ᶠ P ≐ 𝐕) := p25_14 P -- ∗25·14
  exact kl [l1, l2, l3, l4]
omit C in
/-- **∗31·24**: P̆ = Λ̇ .≡. P = Λ̇ ["Similar proof"]. -/
theorem p31_24 [Conv11 G Ax a b] [RdC Ax P] : Pr G Ax (P.cnv ≐ 𝚲 ≡ᶠ P ≐ 𝚲) := by
  have t := ty_cvP P
  have l1 : Pr G Ax (allN (A2 b a) ∼ᶠ∊P.cnv ≡ᶠ P.cnv ≐ 𝚲) := p25_15 P.cnv -- ∗25·15
  have l2 : Pr G Ax (allN (A2 b a) ∼ᶠ∊P.cnv ≡ᶠ allN (A2 b a) ∼ᶠP.cv) := lnE (fc (f31_11 P) f0) (by oks) (by oks) (by tauto5) -- ∗31·11 . ∗11·33
  have l3 : Pr G Ax (allN (A2 a b) ∼ᶠ∊P ≡ᶠ allN (A2 b a) ∼ᶠP.cv) := c11_2 (p := ∼ᶠ∊P) (tyM P) -- ∗11·2
  have l4 : Pr G Ax (allN (A2 a b) ∼ᶠ∊P ≡ᶠ P ≐ 𝚲) := p25_15 P -- ∗25·15
  exact kl [l1, l2, l3, l4]
end Props

/-! ### ∗31·17 ·18 -/

section Fn
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [C : Cnv11 G Ax a b] (P : Rl G a b) {x : Nat} (hx : G x = some a)
include hx
omit E0 C in
/-- ∗31·11 for every z: zP̆x .≡. xPz. -/
theorem at_z [Conv11 G Ax a b] {z : Nat} (hz : G z = some b) : Pr G Ax (rat z (P.cnv.yat x) ≡ᶠ rat z (P.xat x)) := by
  rw [yat_xy, xat_yx, yat_xy]; exact p31_11 P hz hx
omit E0 C in
theorem isN_z [Conv11 G Ax a b] {y : Nat} (hy : G y = some b) : Pr G Ax (isN b (P.cnv.yat x) y ≡ᶠ isN b (P.xat x) y) := by
  have t := ty_yat P.cnv hx; have t' := ty_xat P hx
  have pb : Predicative b := P1.pa.1
  have ti : TY G (rpush b rnil) (identT b (bound 0) (free y)) := q_ident pb (.idx rfl) (.var hy)
  refine all_iff E1.rich E1.cc pb (u := .iff (P.cnv.yat x) (identT b (bound 0) (free y))) (w := .iff (P.xat x) (identT b (bound 0) (free y))) ⟨⟨t, ti⟩, ti, t⟩ ⟨⟨t', ti⟩, ti, t'⟩ fun z hz => ?_
  have o := qrat_ok hz ti
  show Pr G Ax (.iff (.iff (rat z (P.cnv.yat x)) (rat z _)) (.iff (rat z (P.xat x)) (rat z _)))
  exact lin1 E1.cc (at_z P hx hz) fun _ => lin0 (by sig) (by prop)
omit E0 C in
/-- **∗31·17**: y = P̆ʻx .≡: xPz .≡_z. z = y [∗30·3 . ∗31·11]. -/
theorem p31_17 [Conv11 G Ax a b] (sy : HSymm G Ax b) {y : Nat} (hy : G y = some b) : Pr G Ax (elim (.iff (eqR y P.cnv x) (.base (isN b (P.xat x) y)))) := by
  have l1 := p30_3 E1.rich E1.cc P.cnv hx sy hy
  exact iff_syll E1.cc l1 (isN_z P hx hy)
omit E0 C in
/-- **∗31·18**: E! P̆ʻx .≡: (∃y) : xPz .≡_z. z = y [∗30·2 . ∗31·11]. -/
theorem p31_18 [Conv11 G Ax a b] : Pr G Ax (elim (.iff (EDs P.cnv x) (.base (.ex b (isThe b (P.xat x)))))) := by
  have pb : Predicative b := P1.pa.1
  have t := q_isThe pb (ty_yat P.cnv hx); have t' := q_isThe pb (ty_xat P hx)
  have l1 := p30_2 (Ax := Ax) P.cnv hx
  refine iff_syll E1.cc l1 (ex_iff E1.rich E1.cc pb t t' fun y hy => ?_)
  have e : ∀ φ : RF, rat y (isThe b φ) = isN b φ y := fun φ => by opx; rfl
  rw [e, e]; exact isN_z P hx hy
end Fn

/-! ## 5. ∗31·32 to ·5 -/

section Props
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [C : Cnv11 G Ax a b] (P Q : Rl G a b)
omit E0 C in
/-- ∗31·11 with y, x for x, y: yP̆x .≡. xPy. -/
theorem f31_11' [Conv11 G Ax a b] : TY G (pushN (A2 a b) rnil) (P.cnv.cv ≡ᶠ ∊P) ∧ Pr G Ax (allN (A2 a b) (P.cnv.cv ≡ᶠ ∊P)) := by
  have k := swapped (Ax := Ax) (f31_11 (Ax := Ax) P)
  have e : exch (∊P.cnv ≡ᶠ P.cv) = (P.cnv.cv ≡ᶠ ∊P) := by
    show RF.iff (exch ∊P.cnv) (exch (exch ∊P)) = _
    rw [exch2]; rfl
  rwa [e] at k
omit P0 E0 C in
/-- ∗11·2 at "yP̆x … yQ̆x". -/
theorem c11_2' {p : RF} (t : TY G (pushN (A2 b a) rnil) p) : Pr G Ax (allN (A2 a b) (exch p) ≡ᶠ allN (A2 b a) p) := iff_comm' E1.cc (c11_2 t)
omit C in
/-- **∗31·32**: P = Q .≡. P̆ = Q̆, p. 253, line by line. -/
theorem p31_32 [Conv11 G Ax a b] [RdC Ax P] [RdC Ax Q] : Pr G Ax (P ≐ Q ≡ᶠ P.cnv ≐ Q.cnv) := by
  have t1 := ty_cvP (P0 := P1) P.cnv; have t2 := ty_cvP (P0 := P1) Q.cnv
  have l1 := k20_43 (Ax := Ax) P Q -- ∗21·43
  have l2 : Pr G Ax (allN (A2 a b) (∊P ≡ᶠ ∊Q) ≡ᶠ allN (A2 a b) (P.cnv.cv ≡ᶠ Q.cnv.cv)) := lnE (fc (f31_11' P) (fc (f31_11' Q) f0)) (by oks) (by oks) (by tauto5) -- ∗4·86·21 . ∗31·11
  have l3 : Pr G Ax (allN (A2 a b) (P.cnv.cv ≡ᶠ Q.cnv.cv) ≡ᶠ allN (A2 b a) (∊P.cnv ≡ᶠ ∊Q.cnv)) := c11_2' (p := ∊P.cnv ≡ᶠ ∊Q.cnv) (by oks) -- ∗11·2
  have l4 := k20_43 (Ax := Ax) P.cnv Q.cnv -- ∗21·43
  exact kl [l1, l2, l3, l4]
omit C in
/-- **∗31·4**: P ⋐ Q .≡. P̆ ⋐ Q̆ [∗31·11 . ∗11·33]; uncited: ∗11·2. -/
theorem p31_4 [Conv11 G Ax a b] : Pr G Ax (P ⋐ Q ≡ᶠ P.cnv ⋐ Q.cnv) := by
  have t1 := ty_cvP (P0 := P1) P.cnv; have t2 := ty_cvP (P0 := P1) Q.cnv
  have l1 : Pr G Ax (allN (A2 a b) (∊P ⊃ᶠ ∊Q) ≡ᶠ allN (A2 a b) (P.cnv.cv ⊃ᶠ Q.cnv.cv)) := lnE (fc (f31_11' P) (fc (f31_11' Q) f0)) (by oks) (by oks) (by tauto5) -- ∗31·11 . ∗11·33
  have l2 : Pr G Ax (allN (A2 a b) (P.cnv.cv ⊃ᶠ Q.cnv.cv) ≡ᶠ allN (A2 b a) (∊P.cnv ⊃ᶠ ∊Q.cnv)) := c11_2' (p := ∊P.cnv ⊃ᶠ ∊Q.cnv) (by oks) -- uncited: ∗11·2
  have o1 := okS P Q; have o2 := okS P.cnv Q.cnv
  exact iff_syll E0.cc l1 l2
omit C in
/-- **∗31·5**: ∃̇!P .≡. ∃̇!P̆ [∗31·24 . Transp . ∗25·54]. -/
theorem p31_5 [Conv11 G Ax a b] [RdC Ax P] : Pr G Ax (∃!ᶜ P ≡ᶠ ∃!ᶜ P.cnv) := kl [p31_24 P, p25_54 P, p25_54 P.cnv]
/-- Q Cnv P with an equal relation for P. -/
theorem cnv_ext' (R : Rl G b a) [RdC Ax R] [RdC Ax P] [RdC Ax Q] : Pr G Ax (P ≐ Q ⊃ᶠ (R Cnvᵣ P ≡ᶠ R Cnvᵣ Q)) := by
  have t1 := ty_cvP P; have t2 := ty_cvP Q
  have o1 := ok_isCnv R P; have o2 := ok_isCnv R Q
  have k1 := lines_two (Ax := Ax) E1.rich E1.cc P1.pa f0 (p := P.cv ≡ᶠ Q.cv) (q := ∊R ≡ᶠ P.cv) (r := ∊R ≡ᶠ Q.cv) (by oks) (by oks) (by oks) (by tauto5)
  have k2 := lines_two (Ax := Ax) E1.rich E1.cc P1.pa f0 (p := P.cv ≡ᶠ Q.cv) (q := ∊R ≡ᶠ Q.cv) (r := ∊R ≡ᶠ P.cv) (by oks) (by oks) (by oks) (by tauto5)
  exact kl [k20_43 P Q, conv_all P Q, p31_1 R P, p31_1 R Q, k1, k2]
end Props

section Twice
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)]
/-- "α Cnv CnvʻP", α the loose variable: [CnvʻP] . α Cnv (CnvʻP), the scope being the smallest. The variable next within is that of CnvʻP. -/
def cnv2V (P : Rl G a b) : RF := .ex (cl (A2 b a)) (.conj (IsV (A2 b a) (cnvV P)) (cnvC b a (lN (A2 a b) (cv (A2 a b))) (cv (A2 b a))))
/-- [CnvʻCnvʻP] . h, by **∗30·02**: Cnvʻ(CnvʻP) is eliminated first, and CnvʻP after it. -/
def Cnv2D (P : Rl G a b) (h : RF) : RF := Iota (A2 a b) (cnv2V P) h
/-- "x(CnvʻCnvʻP)y". -/
def cnv2M (P : Rl G a b) : RF := xDy a b (cnv2V P)
theorem ty_cnv2V (P : Rl G a b) : TY G (rpush (cl (A2 a b)) rnil) (cnv2V P) :=
  ⟨cl_pred P1.pa, q_more (q_IsV P1.pa (ty_cnvV P)) _, ty_cnvC (P0 := P1) (P1 := P0) (q_lN (as := A2 a b) (cv_typed (A2 a b) rnil) _) (cv_typed (A2 b a) _)⟩
theorem open_cnv2V (P : Rl G a b) {g : Nat} (_ : G g = some (cl (A2 a b))) : rat g (cnv2V P) = CnvD P (cnvC b a (lett (A2 a b) g) (cv (A2 b a))) := by
  have t := q_IsV (G := G) P1.pa (ty_cnvV P)
  show RF.ex _ (.conj (rapply (under (openA (free g))) (IsV (A2 b a) (cnvV P))) (rapply (under (openA (free g))) (cnvC b a _ _))) = _
  rw [q_fix (fun _ => rfl) (fun j c e => by cases j with | zero => rfl | succ _ => cases e) t, apply_cnvC (P0 := P1) (P1 := P0) G _ (fun _ => rfl), apply_lN, open_cv, under_cv, show lN (A2 a b) (lett (A2 a b) g) = lett (A2 a b) g from lett_fixed _ _ (fun _ => rfl) _]
  rfl
variable [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [C : Cnv11 G Ax a b] [C' : Cnv11 G Ax b a] (P Q : Rl G a b)
/-- α Cnv CnvʻP .≡_α. α = (P̆)˘: ∗31·132 with CnvʻP for P, by ∗21·57. -/
theorem isCnv2 [RdC Ax P] : Pr G Ax (IsC (A2 a b) (cnv2V P) P.cnv.cnv.f) := by
  have cc := E0.cc
  have tu := ty_cnv2V P
  have t := ty_isRel P.cnv.cnv
  refine gen0 E0.rich (cl_pred P0.pa) (u := .iff (cnv2V P) (isRel (A2 a b) P.cnv.cnv)) fun g hg => ?_
  show Pr G Ax (.iff (rat g (cnv2V P)) (rat g (isRel (A2 a b) P.cnv.cnv)))
  rw [open_cnv2V P hg, open_isRel _ hg]
  have rg := rdVar (Ax := Ax) P0 E0 hg
  have k1 : Pr G Ax (CnvD P (cnvC b a (lett (A2 a b) g) (cv (A2 b a))) ≡ᶠ Kls.var (A2 a b) g hg Cnvᵣ P.cnv) :=
    .mp (isCnv P) (iota_put (ty_cnvV P) P.cnv (ty_cnvC (P0 := P1) (P1 := P0) (q_lett (as := A2 a b) hg |> fun h => by
        have k := q_lN (as := A2 a b) h (cl (A2 b a)); rwa [show lN (A2 a b) (lett (A2 a b) g) = lett (A2 a b) g from lett_fixed _ _ (fun _ => rfl) _] at k) (cv_typed (A2 b a) _)) (ok_isCnv (P0 := P1) (P1 := P0) _ _) fun h hh => by
      have e : rat h (cnvC b a (lett (A2 a b) g) (cv (A2 b a))) = (Kls.var (A2 a b) g hg Cnvᵣ Kls.var (A2 b a) h hh) := by
        show rapply _ (cnvC b a _ _) = _
        rw [apply_cnvC (P0 := P1) (P1 := P0) G _ (fun _ => rfl), open_cv, lett_fixed _ _ (fun _ => rfl)]; rfl
      rw [e]
      have rh := rdVar (Ax := Ax) P1 E1 hh
      exact cnv_ext' _ _ _)
  have k2 := IsC_at (Ax := Ax) (ty_cnvV P.cnv) P.cnv.cnv hg
  rw [open_cnvV P.cnv hg] at k2
  exact iff_syll cc k1 (.mp (isCnv P.cnv) k2)
/-- **∗31·33**: CnvʻCnvʻP = P, p. 253, line by line; uncited: ∗21·57. -/
theorem p31_33 [RdC Ax P] : Pr G Ax (Cnv2D P (isRel (A2 a b) P)) := by
  have t := ty_cnvM P; have t2 : TY G (pushN (A2 a b) rnil) (cnv2M P) := ty_xDy (P := P0) (ty_cnv2V P)
  have t3 : TY G (pushN (A2 a b) rnil) (exch (cnvM P)) := q_swap t
  have k0 : TY G (pushN (A2 a b) rnil) (exch (cnvM P) ≡ᶠ P.cnv.cv) ∧ Pr G Ax (allN (A2 a b) (exch (cnvM P) ≡ᶠ P.cnv.cv)) := swapped (P0 := P1) (E0 := E1) (put_all (ty_cnvV P) (isCnv (Ax := Ax) P))
  have k1 : TY G (pushN (A2 a b) rnil) (∊P.cnv.cnv ≡ᶠ P.cnv.cv) ∧ Pr G Ax (allN (A2 a b) (∊P.cnv.cnv ≡ᶠ P.cnv.cv)) := f31_11 (P0 := P1) (P1 := P0) P.cnv
  have l1 : TY G (pushN (A2 a b) rnil) (cnv2M P ≡ᶠ exch (cnvM P)) ∧ Pr G Ax (allN (A2 a b) (cnv2M P ≡ᶠ exch (cnvM P))) := -- ∗31·131, CnvʻP for P
    have q : TY G (pushN (A2 a b) rnil) (cnv2M P ≡ᶠ exch (cnvM P)) := ⟨⟨t2, t3⟩, t3, t2⟩
    ⟨q, lnA (fc (put_all (ty_cnv2V P) (isCnv2 P)) (fc k1 (fc k0 f0))) q (by unfold cnv2M; tauto5)⟩
  have l2 : TY G (pushN (A2 a b) rnil) (exch (cnvM P) ≡ᶠ ∊P) ∧ Pr G Ax (allN (A2 a b) (exch (cnvM P) ≡ᶠ ∊P)) := by -- ∗31·131
    have k := swapped (P0 := P1) (E0 := E1) (f31_131 (Ax := Ax) P)
    have e : exch (cnvM P ≡ᶠ P.cv) = (exch (cnvM P) ≡ᶠ ∊P) := by
      show RF.iff (exch (cnvM P)) (exch (exch ∊P)) = _
      rw [exch2]
    rwa [e] at k
  have l3 : Pr G Ax (allN (A2 a b) (cnv2M P ≡ᶠ ∊P)) := lnA (fc l1 (fc l2 f0)) (by oks) (by tauto5) -- (1) . ∗11·11
  exact iff_mp' E0.cc l3 (iff_comm' E0.cc (put_43 (ty_cnv2V P) (isCnv2 P) P)) -- ∗21·43
/-- (P̆)˘ = P: ∗31·33 by ∗31·12 and ∗21·57. -/
theorem r31_33 [RdC Ax P] : Pr G Ax (P.cnv.cnv ≐ P) := iff_mp' E0.cc (p31_33 (Ax := Ax) P) (iff_comm' E0.cc (put_eq (ty_cnv2V P) (isCnv2 (Ax := Ax) P) P))
end Twice

section Last
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [C : Cnv11 G Ax a b] [C' : Cnv11 G Ax b a] (P : Rl G a b) (Q : Rl G b a)
/-- **∗31·34**: P = Q̆ .≡. Q = P̆, p. 254, line by line; uncited: ∗21·57, ∗21·21, ∗21·22 (`cEq2`, or ∗21·18). -/
theorem p31_34 [RdC Ax P] [RdC Ax Q] : Pr G Ax (P ≐ Q.cnv ≡ᶠ Q ≐ P.cnv) := by
  have cc := E1.cc
  have k1 := p31_32 (Ax := Ax) P Q.cnv
  have k2 := put_eq' (Ax := Ax) (ty_cnvV Q.cnv) (isCnv Q.cnv) P.cnv
  have l1 : Pr G Ax (P ≐ Q.cnv ≡ᶠ CnvD Q.cnv (relIs (A2 b a) P.cnv)) := iff_syll cc k1 (iff_comm' cc k2) -- ∗31·32: P̆ = CnvʻQ̆
  have k3 := put_eq' (Ax := Ax) (P := P1) (ty_cnv2V (P0 := P1) (P1 := P0) Q) (isCnv2 (P0 := P1) (P1 := P0) Q) P.cnv
  have l2 : Pr G Ax (CnvD Q.cnv (relIs (A2 b a) P.cnv) ≡ᶠ Cnv2D Q (relIs (A2 b a) P.cnv)) := iff_syll cc k2 (iff_comm' cc k3) -- ∗31·12·32: = CnvʻCnvʻQ
  have k4 : Pr G Ax (P.cnv ≐ Q.cnv.cnv ≡ᶠ P.cnv ≐ Q) := .mp (r31_33 (P0 := P1) (P1 := P0) Q) (cEq2 (Ax := Ax) Q.cnv.cnv Q P.cnv)
  have l3 : Pr G Ax (Cnv2D Q (relIs (A2 b a) P.cnv) ≡ᶠ P.cnv ≐ Q) := iff_syll cc k3 k4 -- ∗31·33: = Q
  exact iff_syll cc l1 (iff_syll cc l2 (iff_syll cc l3 (eqTurn P.cnv Q))) -- uncited: ∗21·21
/-- **∗31·41**: P ⋐ Q̆ .≡. P̆ ⋐ Q [∗31·4·33·12]; uncited: ∗21·57, ∗21·18. -/
theorem p31_41 [RdC Ax P] [RdC Ax Q] : Pr G Ax (P ⋐ Q.cnv ≡ᶠ P.cnv ⋐ Q) :=
  iff_syll E1.cc (p31_4 P Q.cnv) (.mp (r31_33 (P0 := P1) (P1 := P0) Q) (cSub2 (Ax := Ax) Q.cnv.cnv Q P.cnv))
end Last

/-! ## 6. ∗31·51 and ·52 -/

/-- "fR", R a relation, in any of the scopes that "fR" may have. `v` is fR and `w` is fP̆, R and P being the loose variables, and `app R` is
    fR for a relation R given by any function. All that is asked of f is that it is about the relation and not about the function that determines it. -/
structure RelFn (G : RCtx) (Ax : RF → Prop) (a b : RTy) [PrA (A2 a b)] [PrA (A2 b a)] where
  v : RF
  w : RF
  app : Rl G a b → RF
  tv : QTyped Predicative G (rpush (cl (A2 a b)) rnil) v
  tw : QTyped Predicative G (rpush (cl (A2 b a)) rnil) w
  ok : ∀ R, QOk Predicative G (app R)
  open_v : ∀ {g : Nat} (hg : G g = some (cl (A2 a b))), rat g v = app (Kls.var (A2 a b) g hg)
  open_w : ∀ {g : Nat} (hg : G g = some (cl (A2 b a))), rat g w = app (Kls.var (A2 b a) g hg).cnv
  /-- ∗20·18 (∗21·18) -/
  ext : ∀ R S : Rl G a b, QTrace Predicative G Ax (R ≐ S ⊃ᶠ (app R ≡ᶠ app S))
section Fn
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)]
/-- f{R} for any function f of predicative functions, by ∗21·01. -/
def ofF [E0 : Cal G Ax (A2 a b)] {f : RF} (hf : TY G (rpush (cl (A2 a b)) rnil) f) : RelFn G Ax a b where
  v := cel (clv (A2 a b) (.base f))
  w := Cl0 (A2 a b) (exch (inC (A2 b a) (cv (A2 b a)))) (lift1 f)
  app R := Cl0 (A2 a b) R.f f
  tv := cel_typed (t_clv (f := .base f) P0.pa hf)
  tw := q_Cl0 P0.pa (qtyped_apply (B := pushN (A2 b a) (rpush (cl (A2 b a)) rnil)) ⟨fun _ _ e => .var e, fun i _ e => by match i, e with | 0, e => exact .idx e | 1, e => exact .idx e | i+2, e => exact .idx e⟩ (in_typed (as := A2 b a) P1.pa (cv_typed (A2 b a) rnil))) (q_lift hf _)
  ok R := q_Cl0 P0.pa R.ty hf
  open_v _ := open_clv _ _ _
  open_w {g} hg := by
    show rapply _ (Cl0 _ _ _) = _
    rw [open_Cl0, open_lift1]
    show Cl0 (A2 a b) (rapply (under (under (openA (free g)))) (exch _)) f = _
    rw [exch_under]
    have e : rapply (under (under (openA (free g)))) (inC (A2 b a) (cv (A2 b a))) = inC (A2 b a) (lett (A2 b a) g) := by
      show rapply (undN (lenA (A2 b a)) (openA (free g))) _ = _
      rw [apply_inC, open_cv]
    rw [e]; rfl
  ext R S := p20_18 E0.rich E0.cc P0.pa R.ty S.ty (leib_subs E0.rich E0.cc P0.pa R.ty E0.mm) hf
/-- ∼fR. -/
def RelFn.not [E0 : Cal G Ax (A2 a b)] (f : RelFn G Ax a b) : RelFn G Ax a b where
  v := .neg f.v
  w := .neg f.w
  app R := .neg (f.app R)
  tv := f.tv
  tw := f.tw
  ok := f.ok
  open_v hg := congrArg RF.neg (f.open_v hg)
  open_w hg := congrArg RF.neg (f.open_w hg)
  ext R S := lin1 E0.cc (f.ext R S) fun _ => lin0 (by have := f.ok R; have := f.ok S; have := okE R S; sig) (by prop)
variable [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [C : Cnv11 G Ax a b] [C' : Cnv11 G Ax b a] (f : RelFn G Ax a b)
omit E1 C C' in
/-- ∗10·1 with a relation given by any function (∗21·17): (R) . fR .⊃. fS; and (P) . fP̆ .⊃. fQ̆. -/
theorem all_v (S : Rl G a b) [r : RdC Ax S] : Pr G Ax (.all (cl (A2 a b)) f.v ⊃ᶠ f.app S) := by
  have pc := cl_pred P0.pa
  have o1 : OK G (.all (cl (A2 a b)) f.v) := ⟨pc, f.tv⟩
  have o2 := f.ok S
  refine red_some E0.rich E0.cc P0.pa S.ty r.red ⟨o1, o2⟩ fun g hg => ?_
  have rg := rdVar (Ax := Ax) P0 E0 hg
  have i := QTrace.inst (Ax := Ax) hg f.tv pc
  rw [f.open_v hg] at i
  have e : Pr G Ax (Coex (A2 a b) (lett (A2 a b) g) S.f ≡ᶠ Kls.var (A2 a b) g hg ≐ S) := k20_15 (Kls.var (A2 a b) g hg) S
  exact lin1 E0.cc e fun _ => lin1 E0.cc i fun _ => lin1 E0.cc (f.ext (Kls.var (A2 a b) g hg) S) fun _ => lin0 (by sig) (by prop)
omit C C' in
theorem all_w [Conv11 G Ax b a] (Q : Rl G b a) [r : RdC Ax Q] : Pr G Ax (.all (cl (A2 b a)) f.w ⊃ᶠ f.app Q.cnv) := by
  have pc := cl_pred P1.pa
  have o1 : OK G (.all (cl (A2 b a)) f.w) := ⟨pc, f.tw⟩
  have o2 := f.ok Q.cnv
  refine red_some E1.rich E1.cc P1.pa Q.ty r.red ⟨o1, o2⟩ fun g hg => ?_
  have rg := rdVar (Ax := Ax) P1 E1 hg
  have i := QTrace.inst (Ax := Ax) hg f.tw pc
  rw [f.open_w hg] at i
  have e : Pr G Ax (Coex (A2 b a) (lett (A2 b a) g) Q.f ≡ᶠ Kls.var (A2 b a) g hg ≐ Q) := k20_15 (Kls.var (A2 b a) g hg) Q
  exact lin1 E1.cc e fun _ => lin1 E1.cc i fun _ => lin1 E1.cc (p31_32 (P0 := P1) (P1 := P0) (Kls.var (A2 b a) g hg) Q) fun _ => lin1 E1.cc (f.ext (Kls.var (A2 b a) g hg).cnv Q.cnv) fun _ => lin0 (by sig) (by prop)
/-- **∗31·51**: (P) . fP̆ .≡. (P) . fP, p. 254, line by line; uncited: ∗21·57, ∗21·18, ∗21·17. -/
theorem p31_51 : Pr G Ax (.all (cl (A2 b a)) f.w ≡ᶠ .all (cl (A2 a b)) f.v) := by
  have cc := E0.cc
  have o1 : OK G (.all (cl (A2 a b)) f.v) := ⟨cl_pred P0.pa, f.tv⟩
  have o2 : OK G (.all (cl (A2 b a)) f.w) := ⟨cl_pred P1.pa, f.tw⟩
  have l1 : Pr G Ax (.all (cl (A2 a b)) f.v ⊃ᶠ .all (cl (A2 b a)) f.w) := genC E1.rich (cl_pred P1.pa) o1 f.tw fun p hp => by -- (1): ∗10·11·21
    rw [f.open_w hp]
    have rp := rdVar (Ax := Ax) P1 E1 hp
    exact all_v f (Kls.var (A2 b a) p hp).cnv -- ∗10·1
  have l2 : Pr G Ax (.all (cl (A2 b a)) f.w ⊃ᶠ .all (cl (A2 a b)) f.v) := genC E0.rich (cl_pred P0.pa) o2 f.tv fun p hp => by -- (2): ∗10·11·21
    rw [f.open_v hp]
    have rp := rdVar (Ax := Ax) P0 E0 hp
    have k1 := all_w (Ax := Ax) f (Kls.var (A2 a b) p hp).cnv -- ∗10·1
    have k2 : Pr G Ax (CnvD (Kls.var (A2 a b) p hp).cnv f.v ≡ᶠ f.app (Kls.var (A2 a b) p hp).cnv.cnv) := -- ∗31·12, by ∗21·57
      .mp (isCnv (P0 := P1) (P1 := P0) _) (iota_put (ty_cnvV (P0 := P1) (P1 := P0) _) _ f.tv (f.ok _) fun g hg => by rw [f.open_v hg]; exact f.ext _ _)
    have k3 : Pr G Ax (.all (cl (A2 b a)) f.w ⊃ᶠ CnvD (Kls.var (A2 a b) p hp).cnv f.v) := by -- (P) . fP̆ .⊃. f(CnvʻP̆)
      have o3 := (pr_ok cc k2).1.1; have o4 := (pr_ok cc k2).1.2
      exact lin1 cc k1 fun _ => lin1 cc k2 fun _ => lin0 (by sig) (by prop)
    have k4 := QTrace.mp (r31_33 (Ax := Ax) (Kls.var (A2 a b) p hp)) (f.ext _ _) -- ∗31·33·12
    exact lin1 cc k3 fun _ => lin1 cc k2 fun _ => lin1 cc k4 fun _ => lin0 (by sig) (by prop)
  exact iff_intro cc l2 l1
/-- ∗10·01, (∃P) being primitive here. -/
theorem ex_not {c : RTy} (rich : Rich G) (cc : Closed Predicative G Ax) (pc : Predicative c) {u : RF} (hu : TY G (rpush c rnil) u) : Pr G Ax (.iff (.ex c u) (.neg (.all c (.neg u)))) := by
  have o1 : OK G (.ex c u) := ⟨pc, hu⟩
  have o2 : OK G (.all c (.neg u)) := ⟨pc, hu⟩
  have k : Pr G Ax (.imp (.neg (.ex c u)) (.all c (.neg u))) := genC rich pc o1 (u := .neg u) hu fun y hy => by
    have o := qrat_ok hy hu
    show Pr G Ax (.imp _ (.neg (rat y u)))
    exact lin1 cc (.exI hy hu pc) fun _ => lin0 (by sig) (by prop)
  exact lin1 cc k fun _ => lin1 cc (.exDef pc hu) fun _ => lin0 (by sig) (by prop)
/-- **∗31·52**: (∃P) . fP̆ .≡. (∃P) . fP [∗31·51 . Transp], ∼f being put for f, with ∗10·01. -/
theorem p31_52 : Pr G Ax (.ex (cl (A2 b a)) f.w ≡ᶠ .ex (cl (A2 a b)) f.v) := by
  have cc := E0.cc
  have k1 := ex_not (Ax := Ax) E0.rich cc (cl_pred P1.pa) f.tw
  have k2 := ex_not (Ax := Ax) E0.rich cc (cl_pred P0.pa) f.tv
  have k3 : Pr G Ax (.all (cl (A2 b a)) (.neg f.w) ≡ᶠ .all (cl (A2 a b)) (.neg f.v)) := p31_51 f.not
  exact lin1 cc k1 fun _ => lin1 cc k2 fun _ => lin1 cc k3 fun _ => lin0 (by sig) (by prop)
end Fn
end M3

#print axioms M3.exch_under
#print axioms M3.has_fix
#print axioms M3.q_fix
#print axioms M3.ty_CnvF
#print axioms M3.open_CnvF
#print axioms M3.open_CnvF2
#print axioms M3.star31_01
#print axioms M3.star31_02
#print axioms M3.CoT_703
#print axioms M3.open_Cl2
#print axioms M3.ty_Cl2i
#print axioms M3.ok_Cl2
#print axioms M3.two_ext
#print axioms M3.pr_T
#print axioms M3.ty_FF
#print axioms M3.ty_CoT
#print axioms M3.CoT_at
#print axioms M3.conv_all
#print axioms M3.ty_cvP
#print axioms M3.cnv_scope
#print axioms M3.ok_isCnv
#print axioms M3.open_cnv
#print axioms M3.cnv_F
#print axioms M3.cnv_ext
#print axioms M3.p31_1
#print axioms M3.allSubs
#print axioms M3.ty_isRel
#print axioms M3.ty_relIs
#print axioms M3.open_isRel
#print axioms M3.open_relIs
#print axioms M3.IsC_at
#print axioms M3.iota_put
#print axioms M3.r30_3
#print axioms M3.r14_122
#print axioms M3.r30_31
#print axioms M3.r30_4
#print axioms M3.r14_21
#print axioms M3.put_eq
#print axioms M3.put_eq'
#print axioms M3.open_relAt
#print axioms M3.ty_relAt
#print axioms M3.q_more
#print axioms M3.ty_xDy
#print axioms M3.open_xDy
#print axioms M3.put_at
#print axioms M3.put_all
#print axioms M3.put_43'
#print axioms M3.red_ext
#print axioms M3.ty_cnvC
#print axioms M3.ty_cnvV
#print axioms M3.apply_cnvC
#print axioms M3.open_cnvV
#print axioms M3.p31_101
#print axioms M3.f31_11
#print axioms M3.cv_at
#print axioms M3.p31_11
#print axioms M3.p31_111
#print axioms M3.p31_12
#print axioms M3.p31_13
#print axioms M3.isCnv
#print axioms M3.f31_131
#print axioms M3.p31_131
#print axioms M3.p31_132
#print axioms M3.exch2
#print axioms M3.c11_2
#print axioms M3.swapped
#print axioms M3.put_43
#print axioms M3.put_15
#print axioms M3.put_14
#print axioms M3.ty_cnvM
#print axioms M3.rd_capD
#print axioms M3.rd_cupD
#print axioms M3.rd_negD
#print axioms M3.by_21_33
#print axioms M3.f14
#print axioms M3.f15
#print axioms M3.f16
#print axioms M3.f_K
#print axioms M3.p31_14
#print axioms M3.p31_15
#print axioms M3.p31_16
#print axioms M3.p31_21
#print axioms M3.p31_22
#print axioms M3.p31_23
#print axioms M3.p31_24
#print axioms M3.at_z
#print axioms M3.isN_z
#print axioms M3.p31_17
#print axioms M3.p31_18
#print axioms M3.f31_11'
#print axioms M3.c11_2'
#print axioms M3.p31_32
#print axioms M3.p31_4
#print axioms M3.p31_5
#print axioms M3.cnv_ext'
#print axioms M3.ty_cnv2V
#print axioms M3.open_cnv2V
#print axioms M3.isCnv2
#print axioms M3.p31_33
#print axioms M3.r31_33
#print axioms M3.p31_34
#print axioms M3.p31_41
#print axioms M3.all_v
#print axioms M3.all_w
#print axioms M3.p31_51
#print axioms M3.ex_not
#print axioms M3.p31_52
