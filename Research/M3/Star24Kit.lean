import Research.M3.Star22Audit
/-
Assignment "∗24" · Tools for ∗24: classes with their types, the premisses, and ∗22 in the form that ∗24 cites.
Experimental, AI-drafted, provisional. Codex's reviews of December 2026 read part of this round's records and Lean text, without running Lean; nothing here is independently verified.

  `Kls G as`     α, β, γ, κ …: a significant function of the arguments `as`, for the class ẑ(φz) it determines (p. 217).
               α ∩ β, α ∪ β, − α, α − β are ∗22·02·03·04·05 at these functions
  `α ⋐ β`      α ⊂ β, ∗22·01             `α ≐ β`   α = β, by ∗20·01 with ∗13·01
  `∊ α`        x ∈ α, x bound            `∀ₓ p`    (x) . p             `⊢ₐ p`  "⊢ . p"
  `Cal`        what the calculus is taken to give, field by field (below)
  `RdC Ax α`    ∗12·1 at the function of α. It is written where the route asks for it at a *letter*

PM take ∗12·1 everywhere. `Cal` has it at products, sums, negations, "x = x" and "x ∈ α" only, which strict comprehension
gives without it; so each `[RdC Ax α]` in a theorem shows where more is asked. Both ways are in `Star24Premisses`.

As in `Star22`, `as` is any list of arguments, so that all this is also about relations and ∗25.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {as : Args}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. Classes -/

/-- The arguments are predicative. -/
class PrA (as : Args) : Prop where
  pa : PredicativeA as
/-- A class, by a function that determines it. -/
structure Kls (G : RCtx) (as : Args) where
  f : RF
  ty : QTyped Predicative G (pushN as rnil) f

/-- The function of ∗24·01: x = x. For relations x = x . y = y, as in ∗25·01. No other list of arguments is used;
    a true formula stands there. -/
def idM : Args → RF
  | .cons a .nil => identT a (bound 0) (bound 0)
  | .cons a (.cons b .nil) => .conj (identT a (bound 1) (bound 1)) (identT b (bound 0) (bound 0))
  | _ => .all .ind (identT .ind (bound 0) (bound 0))
theorem ty_idM : ∀ {as : Args}, PredicativeA as → TY G (pushN as rnil) (idM as)
  | .nil, _ => ⟨(trivial : Predicative .ind), q_ident (a := .ind) (trivial : Predicative .ind) (.idx rfl) (.idx rfl)⟩
  | .cons _ .nil, p => q_ident p.1 (.idx rfl) (.idx rfl)
  | .cons _ (.cons _ .nil), p => ⟨q_ident p.1 (.idx rfl) (.idx rfl), q_ident p.2.1 (.idx rfl) (.idx rfl)⟩
  | .cons _ (.cons _ (.cons _ _)), _ => ⟨(trivial : Predicative .ind), q_ident (a := .ind) (trivial : Predicative .ind) (.idx rfl) (.idx rfl)⟩

section Ops
variable [P : PrA as]
/-- ∗22·02: α ∩ β. -/
def Kls.cap (α β : Kls G as) : Kls G as := ⟨capM as α.f β.f, ty_cap P.pa α.ty β.ty⟩
/-- ∗22·03: α ∪ β. -/
def Kls.cup (α β : Kls G as) : Kls G as := ⟨cupM as α.f β.f, ty_cup P.pa α.ty β.ty⟩
/-- ∗22·04: − α. -/
def Kls.neg (α : Kls G as) : Kls G as := ⟨negM as α.f, ty_neg P.pa α.ty⟩
/-- **∗24·01**: V = x̂(x = x). -/
def Vc : Kls G as := ⟨idM as, ty_idM P.pa⟩
/-- **∗24·02**: Λ = − V. -/
def Lc : Kls G as := Kls.neg Vc
/-- ẑ(∼φz). -/
def Kls.notF (α : Kls G as) : Kls G as := ⟨.neg α.f, α.ty⟩
/-- x̂(x ∈ α). -/
def Kls.hat (α : Kls G as) : Kls G as := ⟨inC as α.f, in_typed P.pa α.ty⟩
/-- ẑ(φ!z), φ a name. -/
def Kls.var (as : Args) (g : Nat) (h : G g = some (cl as)) : Kls G as := ⟨lett as g, q_lett h⟩
end Ops
/-- x ∈ α. -/
def Kls.mem (α : Kls G as) : RF := inC as α.f
/-- ∗22·01. -/
def Kls.sub (α β : Kls G as) : RF := allN as (.imp α.mem β.mem)
/-- α = β. -/
def Kls.eq (α β : Kls G as) : RF := Eq0 as α.f β.f
/-- **∗24·03**: ∃!α .=. (∃x) . x ∈ α. -/
def Kls.ex (α : Kls G as) : RF := exN as α.mem

@[inherit_doc] scoped infixl:75 " ∩ᶜ " => Kls.cap
@[inherit_doc] scoped infixl:70 " ∪ᶜ " => Kls.cup
@[inherit_doc] scoped prefix:max "−ᶜ" => Kls.neg
/-- ∗22·05. -/
scoped notation:75 α:75 " −ᶜ " β:76 => Kls.cap α (Kls.neg β)
@[inherit_doc] scoped infix:50 " ⋐ " => Kls.sub
@[inherit_doc] scoped infix:50 " ≐ " => Kls.eq
@[inherit_doc] scoped prefix:max "∊ " => Kls.mem
@[inherit_doc] scoped prefix:max "∃!ᶜ " => Kls.ex
scoped notation "𝐕" => Vc
scoped notation "𝚲" => Lc
scoped prefix:max "∼ᶠ" => RF.neg
scoped infixr:30 " ⊃ᶠ " => RF.imp
scoped infix:25 " ≡ᶠ " => RF.iff
scoped infixr:40 " ⋏ " => RF.conj
scoped infixr:35 " ⋎ " => RF.disj

/-- ∗12·1 at the function of α. -/
class RdC (Ax : RF → Prop) (α : Kls G as) : Prop where
  red : RedAt G Ax as α.f
/-- The premisses. -/
class Cal (G : RCtx) (Ax : RF → Prop) (as : Args) [PrA as] : Prop where
  /-- there are real variables enough of each type -/
  rich : Rich G
  cc : Closed Predicative G Ax
  /-- ∗20·3 for these arguments -/
  three : Three G Ax as
  /-- ∗13·101 for classes, through membership -/
  mm : Leib G Ax as
  /-- ∗13·15: (x) . x = x -/
  id15 : QTrace Predicative G Ax (allN as (idM as))
  /-- ∗12·1 at x ∈ α . x ∈ β, at x ∈ α .∨. x ∈ β, at x ∼∈ α, at x = x and at x ∈ α, … -/
  cap : ∀ α β : Kls G as, RedAt G Ax as (α ∩ᶜ β).f
  cup : ∀ α β : Kls G as, RedAt G Ax as (α ∪ᶜ β).f
  neg : ∀ α : Kls G as, RedAt G Ax as (Kls.neg α).f
  uni : RedAt G Ax as (Vc (G := G) (as := as)).f
  hat : ∀ α : Kls G as, RedAt G Ax as α.hat.f
  /-- … and at ∼φ where φ has it -/
  notF : ∀ α : Kls G as, RedAt G Ax as α.f → RedAt G Ax as α.notF.f

section
variable [P : PrA as] [E : Cal G Ax as]
instance (α β : Kls G as) : RdC Ax (α ∩ᶜ β) := ⟨E.cap α β⟩
instance (α β : Kls G as) : RdC Ax (α ∪ᶜ β) := ⟨E.cup α β⟩
instance (α : Kls G as) : RdC Ax (Kls.neg α) := ⟨E.neg α⟩
instance : RdC Ax (Vc (G := G) (as := as)) := ⟨E.uni⟩
instance : RdC Ax (Lc (G := G) (as := as)) := ⟨E.neg _⟩
instance (α : Kls G as) : RdC Ax α.hat := ⟨E.hat α⟩
instance (α : Kls G as) [r : RdC Ax α] : RdC Ax α.notF := ⟨E.notF α r.red⟩
omit P in
theorem rdVar (P : PrA as) (E : Cal G Ax as) {g : Nat} (h : G g = some (cl as)) : RdC Ax (Kls.var as g h) := ⟨red_predicative P.pa E.rich E.cc h⟩
end

/-! ## 2. Significance, and lines -/

section
variable [P : PrA as]
theorem tyM (α : Kls G as) : TY G (pushN as rnil) α.mem := in_typed P.pa α.ty
theorem okS (α β : Kls G as) : OK G (α ⋐ β) := allN_q P.pa (p := .imp _ _) ⟨tyM α, tyM β⟩
theorem okE (α β : Kls G as) : OK G (α ≐ β) := ok_Eq0 P.pa α.ty β.ty
theorem okX (α : Kls G as) : OK G (∃!ᶜ α) := exN_typed P.pa (tyM α)
theorem okA {p : RF} (h : TY G (pushN as rnil) p) : OK G (allN as p) := allN_q P.pa h
theorem okXN {p : RF} (h : TY G (pushN as rnil) p) : OK G (exN as p) := exN_typed P.pa h
end
end M3
/-- Significance of what is made of classes. -/
macro "oks" : tactic => `(tactic| repeat' first
  | assumption | exact M3.okS _ _ | exact M3.okE _ _ | exact M3.okX _ | exact M3.tyM _ | exact M3.Kls.ty _
  | refine M3.okA ?_ | refine M3.okXN ?_ | (show M3.QTyped _ _ _ (M2.F.neg _); show M3.QTyped _ _ _ _) | refine And.intro ?_ ?_)
/-- By ∗1 to ∗5 from the lines named. -/
syntax "kl" "[" term,* "]" : term
macro_rules
  | `(kl []) => `(M3.lin0 (by oks) (by prop))
  | `(kl [$d]) => `(M3.lin1 (by exact (‹M3.Cal _ _ _›).cc) $d fun _ => kl [])
  | `(kl [$d, $ds,*]) => `(M3.lin1 (by exact (‹M3.Cal _ _ _›).cc) $d fun _ => kl [$ds,*])

namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {as : Args}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 3. ∗10·252, ·28, ·42, ·5 for lists of arguments -/

theorem apply_exN : ∀ (as : Args) (s : Action) (p : RF), rapply s (exN as p) = exN as (rapply (undN (lenA as) s) p)
  | .nil, _, _ => rfl
  | .cons a r, s, p => congrArg (RF.ex a) (apply_exN r (under s) p)
/-- ∗10·252: ∼{(∃x) . φx} .≡. (x) . ∼φx. -/
theorem n10_252 (rich : Rich G) (cc : Closed Predicative G Ax) : ∀ {as : Args} {p : RF}, PredicativeA as → TY G (pushN as rnil) p → Pr G Ax (.iff (.neg (exN as p)) (allN as (.neg p)))
  | .nil, p, _, h => by
      have h : OK G p := h
      show Pr G Ax (.iff (.neg p) (.neg p))
      exact line []
  | .cons a r, p, pa, h => by
      have p1 := pa.1
      have t1 : TY G (rpush a rnil) (allN r (.neg p)) := allN_q (p := .neg p) pa.2 h
      have t2 : TY G (rpush a rnil) (exN r p) := exN_typed pa.2 h
      have o1 : OK G (.all a (allN r (.neg p))) := ⟨p1, t1⟩
      have o2 : OK G (.ex a (exN r p)) := ⟨p1, t2⟩
      have ih : ∀ y, G y = some a → Pr G Ax (.iff (.neg (rat y (exN r p))) (rat y (allN r (.neg p)))) := fun y hy => by
        have i := n10_252 (as := r) (p := rapply (undN (lenA r) (openA (free y))) p) rich cc pa.2 (qtyped_apply (maps_undN r (open_maps hy)) h)
        show Pr G Ax (.iff (.neg (rapply _ _)) (rapply _ _))
        rw [apply_allN, apply_exN]; exact i
      have k1 : Pr G Ax (.imp (.neg (.ex a (exN r p))) (.all a (allN r (.neg p)))) := genC rich p1 o2 t1 fun y hy => by
        have o3 := qrat_ok hy t1; have o4 := qrat_ok hy t2
        exact line [ih y hy, QTrace.exI (Ax := Ax) hy t2 p1]
      have k2 : Pr G Ax (.imp (.ex a (exN r p)) (.neg (.all a (allN r (.neg p))))) := exE rich p1 o1 t2 fun y hy => by
        have o3 := qrat_ok hy t1; have o4 := qrat_ok hy t2
        exact line [ih y hy, QTrace.inst (Ax := Ax) hy t1 p1]
      show Pr G Ax (.iff (.neg (.ex a (exN r p))) (.all a (allN r (.neg p))))
      exact line [k1, k2]
section
variable (rich : Rich G) (cc : Closed Predicative G Ax) (pa : PredicativeA as) {p q : RF} (hp : TY G (pushN as rnil) p) (hq : TY G (pushN as rnil) q)
include rich cc pa hp hq
/-- ∗10·28: φx .⊃ₓ. ψx :⊃: (∃x) . φx .⊃. (∃x) . ψx. PM prove it so, by ∗2·16, ∗10·27 and ∗10·252 (∗10·01). -/
theorem n10_28 : Pr G Ax (.imp (allN as (.imp p q)) (.imp (exN as p) (exN as q))) := by
  have o1 := exN_typed (G := G) pa hp; have o2 := exN_typed (G := G) pa hq
  have o3 : OK G (allN as (.imp p q)) := allN_q pa (p := .imp p q) ⟨hp, hq⟩
  have k := under2 (Ax := Ax) rich cc pa (p := .imp p q) (q := .neg q) (r := .neg p) ⟨hp, hq⟩ hq hp fun v => by rw [pv_imp, pv_neg, pv_neg]; exact fun h k x => k (h x)
  exact line [k, n10_252 (Ax := Ax) rich cc pa hp, n10_252 (Ax := Ax) rich cc pa hq]
/-- ∗10·281, detached. -/
theorem n10_281 (d : Pr G Ax (Coex as p q)) : Pr G Ax (.iff (exN as p) (exN as q)) := by
  have o1 := exN_typed (G := G) pa hp; have o2 := exN_typed (G := G) pa hq
  have k1 := under1 (Ax := Ax) rich cc pa (p := .iff p q) (q := .imp p q) ⟨⟨hp, hq⟩, hq, hp⟩ ⟨hp, hq⟩ fun v => by rw [pv_iff, pv_imp]; exact Iff.mp
  have k2 := under1 (Ax := Ax) rich cc pa (p := .iff p q) (q := .imp q p) ⟨⟨hp, hq⟩, hq, hp⟩ ⟨hq, hp⟩ fun v => by rw [pv_iff, pv_imp]; exact Iff.mpr
  exact line [d, k1, k2, n10_28 (Ax := Ax) rich cc pa hp hq, n10_28 (Ax := Ax) rich cc pa hq hp]
/-- ∗10·42: (∃x) . φx .∨. (∃x) . ψx :≡: (∃x) . φx ∨ ψx. -/
theorem n10_42 : Pr G Ax (.iff (.disj (exN as p) (exN as q)) (exN as (.disj p q))) := by
  have t : TY G (pushN as rnil) (.disj p q) := ⟨hp, hq⟩
  have o1 := exN_typed (G := G) pa hp; have o2 := exN_typed (G := G) pa hq; have o3 := exN_typed (G := G) pa t
  have k1 := under2 (Ax := Ax) rich cc pa (p := .neg p) (q := .neg q) (r := .neg (.disj p q)) hp hq t fun v => by rw [pv_neg, pv_neg, pv_neg, pv_disj]; exact fun h k x => x.elim h k
  have k2 := under1 (Ax := Ax) rich cc pa (p := .neg (.disj p q)) (q := .neg p) t hp fun v => by rw [pv_neg, pv_neg, pv_disj]; exact fun h x => h (.inl x)
  have k3 := under1 (Ax := Ax) rich cc pa (p := .neg (.disj p q)) (q := .neg q) t hq fun v => by rw [pv_neg, pv_neg, pv_disj]; exact fun h x => h (.inr x)
  exact line [k1, k2, k3, n10_252 (Ax := Ax) rich cc pa hp, n10_252 (Ax := Ax) rich cc pa hq, n10_252 (Ax := Ax) rich cc pa t]
/-- ∗10·5: (∃x) . φx . ψx .⊃: (∃x) . φx : (∃x) . ψx. -/
theorem n10_5 : Pr G Ax (.imp (exN as (.conj p q)) (.conj (exN as p) (exN as q))) := by
  have t : TY G (pushN as rnil) (.conj p q) := ⟨hp, hq⟩
  have o1 := exN_typed (G := G) pa hp; have o2 := exN_typed (G := G) pa hq; have o3 := exN_typed (G := G) pa t
  have k2 := necN (Ax := Ax) rich pa (p := .imp (.conj p q) p) ⟨t, hp⟩ fun v => by rw [pv_imp, pv_conj]; exact And.left
  have k3 := necN (Ax := Ax) rich pa (p := .imp (.conj p q) q) ⟨t, hq⟩ fun v => by rw [pv_imp, pv_conj]; exact And.right
  exact line [k2, k3, n10_28 (Ax := Ax) rich cc pa t hp, n10_28 (Ax := Ax) rich cc pa t hq]
end

/-! ## 4. ∗20 and ∗22 at classes -/

section Cite
variable [P : PrA as] [E : Cal G Ax as]
/-- ∗22·33, ·34, ·35 for any x, each with its significance. -/
theorem fcap (α β : Kls G as) : TY G (pushN as rnil) (∊(α ∩ᶜ β) ≡ᶠ ∊α ⋏ ∊β) ∧ Pr G Ax (allN as (∊(α ∩ᶜ β) ≡ᶠ ∊α ⋏ ∊β)) := f_cap P.pa E.three α.ty β.ty (E.cap α β)
theorem fcup (α β : Kls G as) : TY G (pushN as rnil) (∊(α ∪ᶜ β) ≡ᶠ ∊α ⋎ ∊β) ∧ Pr G Ax (allN as (∊(α ∪ᶜ β) ≡ᶠ ∊α ⋎ ∊β)) := f_cup P.pa E.three α.ty β.ty (E.cup α β)
theorem fneg (α : Kls G as) : TY G (pushN as rnil) (∊(−ᶜα) ≡ᶠ ∼ᶠ∊α) ∧ Pr G Ax (allN as (∊(−ᶜα) ≡ᶠ ∼ᶠ∊α)) := f_neg P.pa E.three α.ty (E.neg α)
/-- By ∗1 to ∗5 for each x, then ∗10·11 (and ∗10·27, ∗10·271 at a hypothesis). -/
theorem lnA {ps : List RF} {q : RF} (h : Facts G Ax as ps) (hq : TY G (pushN as rnil) q) (k : ∀ v, (∀ p ∈ ps, pv v p) → pv v q) : Pr G Ax (allN as q) := lines E.rich E.cc P.pa h hq k
theorem lnI {ps : List RF} {p q : RF} (h : Facts G Ax as ps) (hp : TY G (pushN as rnil) p) (hq : TY G (pushN as rnil) q) (k : ∀ v, (∀ p ∈ ps, pv v p) → pv v p → pv v q) : Pr G Ax (allN as p ⊃ᶠ allN as q) := lines_imp E.rich E.cc P.pa h hp hq k
theorem lnE {ps : List RF} {p q : RF} (h : Facts G Ax as ps) (hp : TY G (pushN as rnil) p) (hq : TY G (pushN as rnil) q) (k : ∀ v, (∀ p ∈ ps, pv v p) → (pv v p ↔ pv v q)) : Pr G Ax (allN as p ≡ᶠ allN as q) := lines_iff E.rich E.cc P.pa h hp hq k

variable (α β γ δ : Kls G as)
/-- ∗20·43. -/
theorem k20_43 [r : RdC Ax α] [s : RdC Ax β] : Pr G Ax (α ≐ β ≡ᶠ allN as (∊α ≡ᶠ ∊β)) := c20_43 E.rich E.cc P.pa E.three E.mm α.ty β.ty r.red s.red
/-- ∗20·15: φz .≡_z. ψz :≡. ẑ(φz) = ẑ(ψz). -/
theorem k20_15 [r : RdC Ax α] : Pr G Ax (allN as (α.f ≡ᶠ β.f) ≡ᶠ α ≐ β) := p20_15 E.rich E.cc P.pa α.ty β.ty r.red (leib_subs E.rich E.cc P.pa α.ty E.mm)
/-- ∗20·3 for any x. -/
theorem k20_3 [r : RdC Ax α] : Pr G Ax (allN as (∊α ≡ᶠ α.f)) := E.three α.ty r.red
/-- ∗20·32: x̂(x ∈ α) = α. -/
theorem k20_32 [r : RdC Ax α] : Pr G Ax (α.hat ≐ α) := p20_32 E.rich E.cc P.pa α.ty (E.three α.ty r.red) (E.hat α)
/-- ∗20·2. -/
theorem k20_2 [r : RdC Ax α] : Pr G Ax (α ≐ α) := c20_2 E.rich E.cc P.pa E.mm α.ty r.red
/-- ∗20·23: α = β . α = γ .⊃. β = γ. -/
theorem k20_23 [r : RdC Ax α] [s : RdC Ax β] : Pr G Ax (α ≐ β ⋏ α ≐ γ ⊃ᶠ β ≐ γ) := p20_23 E.rich E.cc P.pa β.ty γ.ty α.ty r.red s.red (leib_subs E.rich E.cc P.pa α.ty E.mm) (leib_subs E.rich E.cc P.pa β.ty E.mm)
theorem k22_351 [r : RdC Ax α] : Pr G Ax (∼ᶠ(−ᶜα ≐ α)) := qtrace_predicative.mpr (p22_351 E.rich E.cc P.pa E.three E.mm α.ty r.red (E.neg α)).prop
theorem k22_392 [r : RdC Ax α] : Pr G Ax (−ᶜα ≐ α.notF) := qtrace_predicative.mpr (p22_392 E.rich E.cc P.pa E.three E.mm α.ty r.red (E.neg α)).prop
theorem k22_41 [r : RdC Ax α] [s : RdC Ax β] : Pr G Ax (α ⋐ β ⋏ β ⋐ α ≡ᶠ α ≐ β) := p22_41 E.rich E.cc P.pa E.three E.mm α.ty β.ty r.red s.red
theorem k22_42 : Pr G Ax (α ⋐ α) := p22_42 E.rich P.pa α.ty
theorem k22_44 : Pr G Ax (α ⋐ β ⋏ β ⋐ γ ⊃ᶠ α ⋐ γ) := p22_44 E.rich E.cc P.pa α.ty β.ty γ.ty
theorem k22_45 : Pr G Ax (α ⋐ β ⋏ α ⋐ γ ≡ᶠ α ⋐ β ∩ᶜ γ) := qtrace_predicative.mpr (p22_45 E.rich E.cc P.pa E.three α.ty β.ty γ.ty (E.cap β γ)).prop
theorem k22_48 : Pr G Ax (α ⋐ β ⊃ᶠ α ∩ᶜ γ ⋐ β ∩ᶜ γ) := p22_48 E.rich E.cc P.pa E.three α.ty β.ty γ.ty (E.cap α γ) (E.cap β γ)
theorem k22_481 [r : RdC Ax α] [s : RdC Ax β] : Pr G Ax (α ≐ β ⊃ᶠ α ∩ᶜ γ ≐ β ∩ᶜ γ) := qtrace_predicative.mpr (p22_481 E.rich E.cc P.pa E.three E.mm α.ty β.ty γ.ty r.red s.red (E.cap α γ) (E.cap β γ)).prop
/-- α ⊂ β . γ ⊂ δ .⊃. α ∩ γ ⊂ β ∩ δ. -/
theorem k22_49 : Pr G Ax (α ⋐ β ⋏ γ ⋐ δ ⊃ᶠ α ∩ᶜ γ ⋐ β ∩ᶜ δ) := p22_49 E.rich E.cc P.pa E.three α.ty β.ty γ.ty δ.ty (E.cap α γ) (E.cap β δ)
theorem k22_5 [r : RdC Ax α] : Pr G Ax (α ∩ᶜ α ≐ α) := p22_5 E.rich E.cc P.pa E.three E.mm α.ty r.red (E.cap α α)
theorem k22_51 : Pr G Ax (α ∩ᶜ β ≐ β ∩ᶜ α) := p22_51 E.rich E.cc P.pa E.three E.mm α.ty β.ty (E.cap α β) (E.cap β α)
theorem k22_52 : Pr G Ax ((α ∩ᶜ β) ∩ᶜ γ ≐ α ∩ᶜ (β ∩ᶜ γ)) := p22_52 E.rich E.cc P.pa E.three E.mm α.ty β.ty γ.ty (E.cap α β) (E.cap β γ) (E.cap (α ∩ᶜ β) γ) (E.cap α (β ∩ᶜ γ))
/-- α = β .⊃: γ ⊂ α .≡. γ ⊂ β. -/
theorem k22_55 [r : RdC Ax α] [s : RdC Ax β] : Pr G Ax (α ≐ β ⊃ᶠ (γ ⋐ α ≡ᶠ γ ⋐ β)) := p22_55 E.rich E.cc P.pa E.three E.mm α.ty β.ty γ.ty r.red s.red
theorem k22_551 [r : RdC Ax α] [s : RdC Ax β] : Pr G Ax (α ≐ β ⊃ᶠ α ∪ᶜ γ ≐ β ∪ᶜ γ) := p22_551 E.rich E.cc P.pa E.three E.mm α.ty β.ty γ.ty r.red s.red (E.cup α γ) (E.cup β γ)
theorem k22_57 : Pr G Ax (α ∪ᶜ β ≐ β ∪ᶜ α) := p22_57 E.rich E.cc P.pa E.three E.mm α.ty β.ty (E.cup α β) (E.cup β α)
theorem k22_59 : Pr G Ax (α ⋐ γ ⋏ β ⋐ γ ≡ᶠ α ∪ᶜ β ⋐ γ) := qtrace_predicative.mpr (p22_59 E.rich E.cc P.pa E.three α.ty β.ty γ.ty (E.cup α β)).prop
theorem k22_62 [s : RdC Ax β] : Pr G Ax (α ⋐ β ≡ᶠ α ∪ᶜ β ≐ β) := qtrace_predicative.mpr (p22_62 E.rich E.cc P.pa E.three E.mm α.ty β.ty s.red (E.cup α β)).prop
theorem k22_621 [s : RdC Ax α] : Pr G Ax (α ⋐ β ≡ᶠ α ∩ᶜ β ≐ α) := qtrace_predicative.mpr (p22_621 E.rich E.cc P.pa E.three E.mm α.ty β.ty s.red (E.cap α β)).prop
theorem k22_63 [s : RdC Ax α] : Pr G Ax (α ∪ᶜ (α ∩ᶜ β) ≐ α) := p22_63 E.rich E.cc P.pa E.three E.mm α.ty β.ty s.red (E.cap α β) (E.cup α (α ∩ᶜ β))
theorem k22_633 [s : RdC Ax α] : Pr G Ax (α ⋐ β ⊃ᶠ α ∪ᶜ γ ≐ (α ∩ᶜ β) ∪ᶜ γ) := p22_633 E.rich E.cc P.pa E.three E.mm α.ty β.ty γ.ty s.red (E.cap α β) (E.cup α γ) (E.cup (α ∩ᶜ β) γ)
theorem k22_7 : Pr G Ax ((α ∪ᶜ β) ∪ᶜ γ ≐ α ∪ᶜ (β ∪ᶜ γ)) := p22_7 E.rich E.cc P.pa E.three E.mm α.ty β.ty γ.ty (E.cup α β) (E.cup β γ) (E.cup (α ∪ᶜ β) γ) (E.cup α (β ∪ᶜ γ))
/-- α = γ . β = δ .⊃. α ∪ β = γ ∪ δ. -/
theorem k22_73 [r1 : RdC Ax α] [r2 : RdC Ax β] [r3 : RdC Ax γ] [r4 : RdC Ax δ] : Pr G Ax (α ≐ γ ⋏ β ≐ δ ⊃ᶠ α ∪ᶜ β ≐ γ ∪ᶜ δ) :=
  p22_73 E.rich E.cc P.pa E.three E.mm α.ty β.ty γ.ty δ.ty r1.red r2.red r3.red r4.red (E.cup α β) (E.cup γ δ)
theorem k22_8 [r : RdC Ax α] : Pr G Ax (−ᶜ(−ᶜα) ≐ α) := p22_8 E.rich E.cc P.pa E.three E.mm α.ty r.red (E.neg α) (E.neg (−ᶜα))
theorem k22_811 [r : RdC Ax β] : Pr G Ax (α ⋐ −ᶜβ ≡ᶠ β ⋐ −ᶜα) := p22_811 E.rich E.cc P.pa E.three E.mm α.ty β.ty r.red (E.neg α) (E.neg β) (E.neg (−ᶜβ))
theorem k22_83 [r : RdC Ax α] [s : RdC Ax β] : Pr G Ax (α ≐ β ≡ᶠ −ᶜα ≐ −ᶜβ) := p22_83 E.rich E.cc P.pa E.three E.mm α.ty β.ty r.red s.red (E.neg α) (E.neg β)
theorem k22_831 [r : RdC Ax α] [s : RdC Ax β] : Pr G Ax (α ≐ −ᶜβ ≡ᶠ β ≐ −ᶜα) := p22_831 E.rich E.cc P.pa E.three E.mm α.ty β.ty r.red s.red (E.neg α) (E.neg β)
/-- With ∪ for the ∨ that is printed on p. 224. -/
theorem k22_84 : Pr G Ax (−ᶜ(α ∩ᶜ β) ≐ −ᶜα ∪ᶜ −ᶜβ) := p22_84 E.rich E.cc P.pa E.three E.mm α.ty β.ty (E.cap α β) (E.neg α) (E.neg β) (E.neg (α ∩ᶜ β)) (E.cup (−ᶜα) (−ᶜβ))
theorem k22_86 : Pr G Ax (−ᶜ(−ᶜα ∩ᶜ −ᶜβ) ≐ α ∪ᶜ β) := p22_86 E.rich E.cc P.pa E.three E.mm α.ty β.ty (E.cup α β) (E.neg α) (E.neg β) (E.cap (−ᶜα) (−ᶜβ)) (E.neg (−ᶜα ∩ᶜ −ᶜβ))
theorem k22_87 : Pr G Ax (−ᶜα ∩ᶜ −ᶜβ ≐ −ᶜ(α ∪ᶜ β)) := p22_87 E.rich E.cc P.pa E.three E.mm α.ty β.ty (E.cup α β) (E.neg α) (E.neg β) (E.cap (−ᶜα) (−ᶜβ)) (E.neg (−ᶜα ∩ᶜ −ᶜβ)) (E.neg (α ∪ᶜ β))
theorem k22_88 : Pr G Ax (allN as (∊(α ∪ᶜ −ᶜα))) := p22_88 E.rich E.cc P.pa E.three α.ty (E.neg α) (E.cup α (−ᶜα))
theorem k22_89 : Pr G Ax (allN as (∼ᶠ∊(α −ᶜ α))) := p22_89 E.rich E.cc P.pa E.three α.ty (E.neg α) (E.cap α (−ᶜα))
theorem k22_9 : Pr G Ax ((α ∪ᶜ β) −ᶜ β ≐ α −ᶜ β) := p22_9 E.rich E.cc P.pa E.three E.mm α.ty β.ty (E.neg β) (E.cup α β) (E.cap (α ∪ᶜ β) (−ᶜβ)) (E.cap α (−ᶜβ))
theorem k22_68 : Pr G Ax ((α ∩ᶜ β) ∪ᶜ (α ∩ᶜ γ) ≐ α ∩ᶜ (β ∪ᶜ γ)) := qtrace_predicative.mpr (p22_68 E.rich E.cc P.pa E.three E.mm α.ty β.ty γ.ty (E.cap α β) (E.cap α γ) (E.cup β γ) (E.cup (α ∩ᶜ β) (α ∩ᶜ γ)) (E.cap α (β ∪ᶜ γ))).prop

/-! ## 5. What PM leave to ∗20·43 when they put one class for an equal one

T4.1 of the standard: an equation is turned round, joined to another or carried into another expression, by ∗20·43 before and after, ∗22·33·34·35 for
the expression, and from ∗10 only what list T3-1.0 has. Whether T4.1 reaches ∗24 is open. No theorem here cites ∗20·21·22, ∗22·54·55·83·481 or ·551. -/

theorem eqTurn [r : RdC Ax α] [s : RdC Ax β] : Pr G Ax (α ≐ β ≡ᶠ β ≐ α) :=
  kl [k20_43 (Ax := Ax) α β, k20_43 (Ax := Ax) β α, lnE (Ax := Ax) f0 (p := ∊α ≡ᶠ ∊β) (q := ∊β ≡ᶠ ∊α) (by oks) (by oks) (by tauto5)]
theorem eqJoin [r : RdC Ax α] [s : RdC Ax β] [t : RdC Ax γ] : Pr G Ax (α ≐ β ⊃ᶠ β ≐ γ ⊃ᶠ α ≐ γ) := by
  have k := lines_two (Ax := Ax) E.rich E.cc P.pa f0 (p := ∊α ≡ᶠ ∊β) (q := ∊β ≡ᶠ ∊γ) (r := ∊α ≡ᶠ ∊γ) (by oks) (by oks) (by oks) (by tauto5)
  exact kl [k20_43 (Ax := Ax) α β, k20_43 (Ax := Ax) β γ, k20_43 (Ax := Ax) α γ, k]
/-- From α = β to γ = δ, when it follows for each x by ∗1 to ∗5 from the lines `ps`. -/
theorem carry [r : RdC Ax α] [s : RdC Ax β] [r' : RdC Ax γ] [s' : RdC Ax δ] {ps : List RF} (h : Facts G Ax as ps) (k : ∀ v, (∀ p ∈ ps, pv v p) → pv v (∊α ≡ᶠ ∊β) → pv v (∊γ ≡ᶠ ∊δ)) : Pr G Ax (α ≐ β ⊃ᶠ γ ≐ δ) :=
  kl [k20_43 (Ax := Ax) α β, k20_43 (Ax := Ax) γ δ, lnI (Ax := Ax) h (p := ∊α ≡ᶠ ∊β) (q := ∊γ ≡ᶠ ∊δ) (by oks) (by oks) k]
/-- Before and after ∩, before and after ∪, after −, … -/
theorem cCap1 [r : RdC Ax α] [s : RdC Ax β] : Pr G Ax (α ≐ β ⊃ᶠ α ∩ᶜ γ ≐ β ∩ᶜ γ) := carry α β _ _ (fc (fcap α γ) (fc (fcap β γ) f0)) (by tauto5)
theorem cCap2 [r : RdC Ax α] [s : RdC Ax β] : Pr G Ax (α ≐ β ⊃ᶠ γ ∩ᶜ α ≐ γ ∩ᶜ β) := carry α β _ _ (fc (fcap γ α) (fc (fcap γ β) f0)) (by tauto5)
theorem cCup1 [r : RdC Ax α] [s : RdC Ax β] : Pr G Ax (α ≐ β ⊃ᶠ α ∪ᶜ γ ≐ β ∪ᶜ γ) := carry α β _ _ (fc (fcup α γ) (fc (fcup β γ) f0)) (by tauto5)
theorem cCup2 [r : RdC Ax α] [s : RdC Ax β] : Pr G Ax (α ≐ β ⊃ᶠ γ ∪ᶜ α ≐ γ ∪ᶜ β) := carry α β _ _ (fc (fcup γ α) (fc (fcup γ β) f0)) (by tauto5)
theorem cNeg [r : RdC Ax α] [s : RdC Ax β] : Pr G Ax (α ≐ β ⊃ᶠ −ᶜα ≐ −ᶜβ) := carry α β _ _ (fc (fneg α) (fc (fneg β) f0)) (by tauto5)
/-- … beside ⊂, and beside =. -/
theorem cSub1 [r : RdC Ax α] [s : RdC Ax β] : Pr G Ax (α ≐ β ⊃ᶠ (α ⋐ γ ≡ᶠ β ⋐ γ)) := by
  have k1 := lines_two (Ax := Ax) E.rich E.cc P.pa f0 (p := ∊α ≡ᶠ ∊β) (q := ∊α ⊃ᶠ ∊γ) (r := ∊β ⊃ᶠ ∊γ) (by oks) (by oks) (by oks) (by tauto5)
  have k2 := lines_two (Ax := Ax) E.rich E.cc P.pa f0 (p := ∊α ≡ᶠ ∊β) (q := ∊β ⊃ᶠ ∊γ) (r := ∊α ⊃ᶠ ∊γ) (by oks) (by oks) (by oks) (by tauto5)
  have k1 : Pr G Ax (allN as (∊α ≡ᶠ ∊β) ⋏ α ⋐ γ ⊃ᶠ β ⋐ γ) := k1
  have k2 : Pr G Ax (allN as (∊α ≡ᶠ ∊β) ⋏ β ⋐ γ ⊃ᶠ α ⋐ γ) := k2
  exact kl [k20_43 (Ax := Ax) α β, k1, k2]
theorem cSub2 [r : RdC Ax α] [s : RdC Ax β] : Pr G Ax (α ≐ β ⊃ᶠ (γ ⋐ α ≡ᶠ γ ⋐ β)) := by
  have k1 := lines_two (Ax := Ax) E.rich E.cc P.pa f0 (p := ∊α ≡ᶠ ∊β) (q := ∊γ ⊃ᶠ ∊α) (r := ∊γ ⊃ᶠ ∊β) (by oks) (by oks) (by oks) (by tauto5)
  have k2 := lines_two (Ax := Ax) E.rich E.cc P.pa f0 (p := ∊α ≡ᶠ ∊β) (q := ∊γ ⊃ᶠ ∊β) (r := ∊γ ⊃ᶠ ∊α) (by oks) (by oks) (by oks) (by tauto5)
  have k1 : Pr G Ax (allN as (∊α ≡ᶠ ∊β) ⋏ γ ⋐ α ⊃ᶠ γ ⋐ β) := k1
  have k2 : Pr G Ax (allN as (∊α ≡ᶠ ∊β) ⋏ γ ⋐ β ⊃ᶠ γ ⋐ α) := k2
  exact kl [k20_43 (Ax := Ax) α β, k1, k2]
theorem cEq1 [r : RdC Ax α] [s : RdC Ax β] [t : RdC Ax γ] : Pr G Ax (α ≐ β ⊃ᶠ (α ≐ γ ≡ᶠ β ≐ γ)) := kl [eqTurn (Ax := Ax) α β, eqJoin (Ax := Ax) α β γ, eqJoin (Ax := Ax) β α γ]
theorem cEq2 [r : RdC Ax α] [s : RdC Ax β] [t : RdC Ax γ] : Pr G Ax (α ≐ β ⊃ᶠ (γ ≐ α ≡ᶠ γ ≐ β)) := kl [eqTurn (Ax := Ax) α β, eqJoin (Ax := Ax) γ α β, eqJoin (Ax := Ax) γ β α]
end Cite
end M3

#print axioms M3.ty_idM
#print axioms M3.rdVar
#print axioms M3.tyM
#print axioms M3.okS
#print axioms M3.okE
#print axioms M3.okX
#print axioms M3.okA
#print axioms M3.okXN
#print axioms M3.apply_exN
#print axioms M3.n10_252
#print axioms M3.n10_28
#print axioms M3.n10_281
#print axioms M3.n10_42
#print axioms M3.n10_5
#print axioms M3.fcap
#print axioms M3.fcup
#print axioms M3.fneg
#print axioms M3.lnA
#print axioms M3.lnI
#print axioms M3.lnE
#print axioms M3.k20_43
#print axioms M3.k20_15
#print axioms M3.k20_3
#print axioms M3.k20_32
#print axioms M3.k20_2
#print axioms M3.k20_23
#print axioms M3.k22_351
#print axioms M3.k22_392
#print axioms M3.k22_41
#print axioms M3.k22_42
#print axioms M3.k22_44
#print axioms M3.k22_45
#print axioms M3.k22_48
#print axioms M3.k22_481
#print axioms M3.k22_49
#print axioms M3.k22_5
#print axioms M3.k22_51
#print axioms M3.k22_52
#print axioms M3.k22_55
#print axioms M3.k22_551
#print axioms M3.k22_57
#print axioms M3.k22_59
#print axioms M3.k22_62
#print axioms M3.k22_621
#print axioms M3.k22_63
#print axioms M3.k22_633
#print axioms M3.k22_7
#print axioms M3.k22_73
#print axioms M3.k22_8
#print axioms M3.k22_811
#print axioms M3.k22_83
#print axioms M3.k22_831
#print axioms M3.k22_84
#print axioms M3.k22_86
#print axioms M3.k22_87
#print axioms M3.k22_88
#print axioms M3.k22_89
#print axioms M3.k22_9
#print axioms M3.k22_68
#print axioms M3.eqTurn
#print axioms M3.eqJoin
#print axioms M3.carry
#print axioms M3.cCap1
#print axioms M3.cCap2
#print axioms M3.cCup1
#print axioms M3.cCup2
#print axioms M3.cNeg
#print axioms M3.cSub1
#print axioms M3.cSub2
#print axioms M3.cEq1
#print axioms M3.cEq2
