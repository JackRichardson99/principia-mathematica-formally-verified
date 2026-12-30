import Research.M3.Star37Lim
import Research.M3.Star34Premisses
/-
∗37 · Tools: putting arguments into a function, and the premisses of the part about classes.
Experimental, AI-drafted, provisional. What Codex reviewed, and what it did not: `handover/star37/ROUTES.md` §9. No existing file is changed.

  `p ⟪t⟫`      pt, for p a function of one argument        `p ⟪t, u⟫`  p(t,u), for p a function of two
  `Red12 G Ax`  ∗12·1 and ∗12·11 at every function, with what they give of ∗13 and ∗20. PM assume no less; which of its cases a proposition needs is not examined here
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. Substitution at functions of one and of two arguments -/

theorem has_congr {B : RCtx} {s s' : Action} (n : ∀ z, s.name z = s'.name z) (i : ∀ j c, B j = some c → s.idx j = s'.idx j) {t : T} {c : RTy} (h : RHas G B t c) : act s t = act s' t := by
  induction h with
  | var _ => exact n _
  | idx e => exact i _ _ e
  | ap _ _ ih jh => exact congrArg₂ app ih jh
/-- What a substitution does to a function depends only on what it does to its arguments. -/
theorem q_congr : ∀ {p : RF} {B : RCtx} {s s' : Action}, (∀ z, s.name z = s'.name z) → (∀ j c, B j = some c → s.idx j = s'.idx j) → TY G B p → rapply s p = rapply s' p := by
  intro p
  induction p with
  | atom t => exact fun n i h => let ⟨_, h⟩ := h; congrArg RF.atom (has_congr n i h)
  | neg _ ih => exact fun n i h => congrArg RF.neg (ih n i h)
  | disj _ _ ih jh => exact fun n i h => by show RF.disj _ _ = RF.disj _ _; rw [ih n i h.1, jh n i h.2]
  | bind q c _ ih => exact fun {B s s'} n i h => congrArg (RF.bind q c) (ih (fun z => by show liftT (s.name z) = liftT (s'.name z); rw [n]) (fun j d e => by
      cases j with
      | zero => rfl
      | succ j => show liftT (s.idx j) = liftT (s'.idx j); rw [i j d e]) h.2)
def put1 (t : T) (p : RF) : RF := rapply ⟨free, fun _ => t⟩ p
def put2 (t u : T) (p : RF) : RF := rapply ⟨free, fun | 0 => u | _ => t⟩ p
scoped notation:max p:max "⟪" t "⟫" => put1 t p
scoped notation:max p:max "⟪" t ", " u "⟫" => put2 t u p
theorem put1_act {p : RF} {t : T} {s : Action} (n : ∀ z, s.name z = free z) : rapply s (p⟪t⟫) = p⟪act s t⟫ := rapply_then ⟨n, fun _ => rfl⟩
theorem put2_act {p : RF} {t u : T} {s : Action} (n : ∀ z, s.name z = free z) : rapply s (p⟪t, u⟫) = p⟪act s t, act s u⟫ := rapply_then ⟨n, fun i => by cases i <;> rfl⟩
section
variable {p : RF}
theorem act1 (h : TY G (rpush a rnil) p) {s : Action} (n : ∀ z, s.name z = free z) : rapply s p = p⟪s.idx 0⟫ := q_congr n (fun j c e => by match j, e with | 0, _ => rfl | _+1, e => cases e) h
theorem act2 (h : TY G (pushN (A2 a b) rnil) p) {s : Action} (n : ∀ z, s.name z = free z) : rapply s p = p⟪s.idx 1, s.idx 0⟫ := q_congr n (fun j c e => by match j, e with | 0, _ => rfl | 1, _ => rfl | _+2, e => cases e) h
theorem put1_id (h : TY G (rpush a rnil) p) : p⟪bound 0⟫ = p := q_fix (fun _ => rfl) (fun j c e => by match j, e with | 0, _ => rfl | _+1, e => cases e) h
theorem put2_id (h : TY G (pushN (A2 a b) rnil) p) : p⟪bound 1, bound 0⟫ = p := q_fix (fun _ => rfl) (fun j c e => by match j, e with | 0, _ => rfl | 1, _ => rfl | _+2, e => cases e) h
theorem rat1 (h : TY G (rpush a rnil) p) (x : Nat) : rat x p = p⟪free x⟫ := act1 h fun _ => rfl
theorem atx2 (h : TY G (pushN (A2 a b) rnil) p) (x : Nat) : atx x p = p⟪free x, bound 0⟫ := act2 h fun _ => rfl
theorem rat22 (h : TY G (pushN (A2 a b) rnil) p) (x y : Nat) : rat2 x y p = p⟪free x, free y⟫ := by rw [show rat2 x y p = rat y (atx x p) from rfl, atx2 h]; exact put2_act (s := openA (free y)) fun _ => rfl
theorem exch_put (h : TY G (pushN (A2 a b) rnil) p) : exch p = p⟪bound 0, bound 1⟫ := act2 h fun _ => rfl
theorem ty_put1 (h : TY G (rpush a rnil) p) {B : RCtx} {t : T} (ht : RHas G B t a) : TY G B (p⟪t⟫) :=
  qtyped_apply ⟨fun _ _ e => .var e, fun i _ e => by match i, e with | 0, e => cases e; exact ht | _+1, e => cases e⟩ h
theorem ty_put2 (h : TY G (pushN (A2 a b) rnil) p) {B : RCtx} {t u : T} (ht : RHas G B t a) (hu : RHas G B u b) : TY G B (p⟪t, u⟫) :=
  qtyped_apply ⟨fun _ _ e => .var e, fun i _ e => by match i, e with | 0, e => cases e; exact hu | 1, e => cases e; exact ht | _+2, e => cases e⟩ h
end

/-! ## 2. The premisses -/

class Red12 (G : RCtx) (Ax : RF → Prop) : Prop where
  rich : Rich G
  cc : Closed Predicative G Ax
  /-- **∗12·1, ∗12·11**, for functions of one or two arguments, as PM have them -/
  red : ∀ {as : Args} {p : RF}, PredicativeA as → TY G (pushN as rnil) p → (_k : lenA as = 1 ∨ lenA as = 2 := by first | exact .inl rfl | exact .inr rfl) → RedAt G Ax as p
  cal1 : ∀ {a : RTy} (p : Predicative a), @Cal G Ax (A1 a) (prA1 p)
  cal2 : ∀ {a b : RTy} (p : Predicative a) (q : Predicative b), @Cal G Ax (A2 a b) (prA2 p q)
  /-- ∗13·16 and ∗13·101, which rest on ∗12·1 -/
  symm : ∀ {a : RTy}, Predicative a → HSymm G Ax a
  subs : ∀ {a : RTy} {p : RF}, Predicative a → TY G (rpush a rnil) p → HSubs G Ax a p
section Inst
variable [F0 : Red12 G Ax]
instance [p : Prd a] : Cal G Ax (A1 a) := F0.cal1 p.pr
instance [p : Prd a] [q : Prd b] : Cal G Ax (A2 a b) := F0.cal2 p.pr q.pr
instance [p : Prd a] (α : Kls G (A1 a)) : RdC Ax α := ⟨F0.red (pa1 p.pr) α.ty⟩
instance [p : Prd a] [q : Prd b] (R : Rl G a b) : RdC Ax R := ⟨F0.red (pa2 p.pr q.pr) R.ty⟩
instance [Prd a] [Prd b] : Img11 G Ax a b := ⟨fun R β _ => F0.red PrA.pa (R “ β).ty⟩
instance [Prd a] [Prd b] : Conv11 G Ax a b := ⟨fun P => F0.red (PrA.pa (as := A2 b a)) (P.cnv).ty⟩
instance [Prd a] [Prd b] : Arr11 G Ax a b := ⟨fun P _ y hy => ⟨F0.red PrA.pa (P.sec y hy).ty⟩, fun P _ => ⟨F0.red PrA.pa (sect P).ty⟩⟩
instance [Prd a] [Prd b] [Prd c] : Prod11 G Ax a b c := ⟨fun R S _ _ => F0.red (PrA.pa (as := A2 a c)) (R.prod S).ty⟩
instance [Prd a] [Prd b] [Prd c] [Prd d] (W : Mk G Ax a b c d) : D1 W := ⟨fun R _ => ⟨F0.red PrA.pa (W.K R).ty⟩⟩
instance [Prd a] [Prd b] [Prd c] [Prd d] (W : Mk G Ax a b c d) : D11 W := ⟨F0.red PrA.pa (ty_domF W)⟩
end Inst
end M3

#print axioms M3.has_congr
#print axioms M3.q_congr
#print axioms M3.put1_act
#print axioms M3.put2_act
#print axioms M3.act1
#print axioms M3.act2
#print axioms M3.put1_id
#print axioms M3.put2_id
#print axioms M3.rat1
#print axioms M3.atx2
#print axioms M3.rat22
#print axioms M3.exch_put
#print axioms M3.ty_put1
#print axioms M3.ty_put2
