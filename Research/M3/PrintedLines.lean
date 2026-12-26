import Research.M3.HistoricalRoutes
/-
CC-099 · Tools for writing a printed demonstration line by line.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

`Star14Routes` spelt out every tautology by a table. Here a line of a proof is
`line [d, e, …]`: it follows from the lines d, e, … by the propositional calculus,
that is, by ∗1–∗5. `lin0` builds the derivation from the truth-table theorem `BT.taut`;
completeness for quantifiers is *not* used anywhere, so a quantifier step can only be
made by one of the rules below, each named after what PM cites:

  `gen0`, `genC`     ∗10·11, ∗10·11·21     `exE`      ∗10·11·23
  `inst`, `exI`      ∗10·1, ∗10·24         `all_iff`  ∗10·11·27·271
  `ex_iff`           ∗10·11·281            `ex_imp`   ∗10·11·28

each also under a hypothesis C ("Hp .⊃ : …").
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative

/-! ## 1. Propositional steps -/

/-- Truth of a formula, its atoms and quantified parts having any values. -/
def pv (v : RF → Prop) : RF → Prop
  | .neg p => ¬ pv v p
  | .disj p r => pv v p ∨ pv v r
  | .atom t => v (.atom t)
  | .bind q a p => v (.bind q a p)
theorem pv_neg (v : RF → Prop) (p : RF) : pv v (.neg p) ↔ ¬ pv v p := .rfl
theorem pv_disj (v : RF → Prop) (p r : RF) : pv v (.disj p r) ↔ (pv v p ∨ pv v r) := .rfl
theorem pv_imp (v : RF → Prop) (p r : RF) : pv v (.imp p r) ↔ (pv v p → pv v r) := by
  show (¬ pv v p ∨ pv v r) ↔ _
  by_cases h : pv v p <;> simp [h]
theorem pv_conj (v : RF → Prop) (p r : RF) : pv v (.conj p r) ↔ (pv v p ∧ pv v r) := by
  show ¬ (¬ pv v p ∨ ¬ pv v r) ↔ _
  by_cases h : pv v p <;> by_cases k : pv v r <;> simp [h, k]
theorem pv_iff (v : RF → Prop) (p r : RF) : pv v (.iff p r) ↔ (pv v p ↔ pv v r) := by
  refine (pv_conj v _ _).trans ((and_congr (pv_imp v p r) (pv_imp v r p)).trans ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩)

def leaves : RF → List RF
  | .neg p => leaves p
  | .disj p r => leaves p ++ leaves r
  | p => [p]
open Classical in
noncomputable def skel (l : List RF) : RF → PF
  | .neg p => .n (skel l p)
  | .disj p r => .d (skel l p) (skel l r)
  | p => .v (l.idxOf p)
theorem leaves_ok : ∀ {p : RF}, OK G p → ∀ q ∈ leaves p, OK G q
  | .neg p, h, q, m => leaves_ok (p := p) h q m
  | .disj p r, h, q, m => (List.mem_append.mp m).elim (leaves_ok (p := p) h.1 q) (leaves_ok (p := r) h.2 q)
  | .atom t, h, q, m => by cases List.mem_singleton.mp m; exact h
  | .bind k a p, h, q, m => by cases List.mem_singleton.mp m; exact h
open Classical in
theorem pick_at (z : RF) : ∀ (l : List RF) (q : RF), q ∈ l → pick z l (l.idxOf q) = q
  | r :: l, q, m => by
    by_cases e : r = q
    · subst e; rw [List.idxOf_cons_self]; rfl
    · rw [show (r :: l).idxOf q = l.idxOf q + 1 by simp [List.idxOf_cons, e]]
      exact pick_at z l q ((List.mem_cons.mp m).elim (fun k => (e k.symm).elim) id)
theorem skel_sub (z : RF) (l : List RF) : ∀ p : RF, (∀ q ∈ leaves p, q ∈ l) → (skel l p).sub (pick z l) = p
  | .neg p, h => congrArg RF.neg (skel_sub z l p h)
  | .disj p r, h => by
    show RF.disj _ _ = _
    rw [skel_sub z l p fun q m => h q (List.mem_append_left _ m), skel_sub z l r fun q m => h q (List.mem_append_right _ m)]
  | .atom t, h => pick_at z l _ (h _ (.head _))
  | .bind _ _ _, h => pick_at z l _ (h _ (.head _))
open Classical in
theorem skel_val (l : List RF) (b : Nat → Bool) : ∀ p : RF, (skel l p).val b = true ↔ pv (fun q => b (l.idxOf q) = true) p
  | .neg p => by
    show (!(skel l p).val b) = true ↔ ¬ _
    rw [← skel_val l b p]; simp
  | .disj p r => by
    show ((skel l p).val b || (skel l r).val b) = true ↔ _ ∨ _
    rw [← skel_val l b p, ← skel_val l b r]; simp
  | .atom _ => .rfl
  | .bind _ _ _ => .rfl
/-- A line by ∗1–∗5. -/
theorem lin0 {p : RF} (o : OK G p) (h : ∀ v : RF → Prop, pv v p) : Pr G Ax p := by
  have t := BT.tautL (Ax := Ax) (leaves p) (skel (leaves p) p) (leaves_ok o) o fun b => (skel_val _ b p).mpr (h _)
  rwa [skel_sub p (leaves p) p fun _ m => m] at t
theorem pr_ok (cl : Closed Predicative G Ax) {p : RF} (d : Pr G Ax p) : OK G p := by
  induction d with
  | taut h => exact ⟨⟨h, h⟩, h⟩
  | add h k => exact ⟨k, h, k⟩
  | perm h k => exact ⟨⟨h, k⟩, k, h⟩
  | assoc h k l => exact ⟨⟨h, k, l⟩, k, h, l⟩
  | sum h k l => exact ⟨⟨k, l⟩, ⟨h, k⟩, h, l⟩
  | mp _ _ _ ih => exact ih.2
  | inst e t w => exact ⟨⟨w, t⟩, qrat_ok e t⟩
  | exI e t w => exact ⟨qrat_ok e t, w, t⟩
  | dist w h t => exact ⟨⟨w, qtyped_apply (weak_rmaps _ _) h, t⟩, h, w, t⟩
  | exDef w t => exact ⟨⟨w, t⟩, w, t⟩
  | gen e w _ ih => exact ⟨w, qtyped_apply (close_maps e rnil) ih⟩
  | ax h => exact cl.ok _ h

/-- `line [d₁, …]`: from the lines d₁, … by the propositional calculus. -/
theorem lin1 (cl : Closed Predicative G Ax) {p q : RF} (d : Pr G Ax p) (r : OK G p → Pr G Ax (.imp p q)) : Pr G Ax q := .mp d (r (pr_ok cl d))

/-! ## 2. Opening a quantified formula at a name -/

theorem r_neg (s : Action) (p : RF) : rapply s (.neg p) = .neg (rapply s p) := rfl
theorem r_disj (s : Action) (p r : RF) : rapply s (.disj p r) = .disj (rapply s p) (rapply s r) := rfl
theorem r_bind (t : T) (q : Q) (a : RTy) (p : RF) : rapply (openA t) (.bind q a p) = .bind q a (rapply (under (openA t)) p) := rfl
theorem r_bind' (t : T) (q : Q) (a : RTy) (p : RF) : rapply (under (openA t)) (.bind q a p) = .bind q a (rapply (under (under (openA t))) p) := rfl
theorem r_ident (s : Action) (a : RTy) (t u : T) : rapply s (identT a t u) = identT a (act s t) (act s u) := by
  have e : ∀ t : T, act (under s) (liftT t) = liftT (act s t) := fun t => by
    rw [← act_weak', ← act_weak']
    exact (act_then (e := ⟨fun z => liftT (s.name z), fun i => liftT (s.idx i)⟩) ⟨fun _ => rfl, fun _ => rfl⟩).trans (act_then ⟨fun _ => act_weak' _, fun _ => act_weak' _⟩).symm
  show RF.all _ (.imp (.atom (app (bound 0) (act (under s) (liftT t)))) (.atom (app (bound 0) (act (under s) (liftT u))))) = _
  rw [e, e]
theorem a_free (s : T) (y : Nat) : act (openA s) (free y) = free y := rfl
theorem a_free' (s : T) (y : Nat) : act (under (openA s)) (free y) = free y := rfl
theorem a_0 (s : T) : act (openA s) (bound 0) = s := rfl
theorem a_1 (s : T) : act (openA s) (bound 1) = bound 0 := rfl
theorem a_0' (s : T) : act (under (openA s)) (bound 0) = bound 0 := rfl
theorem a_1' (y : Nat) : act (under (openA (free y))) (bound 1) = free y := rfl
theorem a_2' (y : Nat) : act (under (openA (free y))) (bound 2) = bound 1 := rfl
theorem a_0'' (s : T) : act (under (under (openA s))) (bound 0) = bound 0 := rfl
theorem a_1'' (s : T) : act (under (under (openA s))) (bound 1) = bound 1 := rfl
theorem a_2'' (y : Nat) : act (under (under (openA (free y)))) (bound 2) = free y := rfl
theorem a_f'' (s : T) (y : Nat) : act (under (under (openA s))) (free y) = free y := rfl
theorem lift1_under (s : Action) (p : RF) : rapply (under (under s)) (lift1 p) = lift1 (rapply (under s) p) :=
  (rapply_then (then_under (e := ⟨fun z => liftT (s.name z), fun i => liftT (s.idx i)⟩) ⟨fun _ => rfl, fun _ => rfl⟩)).trans
    (rapply_then (then_under ⟨fun _ => act_weak' _, fun _ => act_weak' _⟩)).symm
theorem w_0 : act (under weak) (bound 0) = bound 0 := rfl
theorem w_1 : act (under weak) (bound 1) = bound 2 := rfl
theorem w_f (y : Nat) : act (under weak) (free y) = free y := rfl
theorem w0_0 : act weak (bound 0) = bound 1 := rfl
theorem w0_f (y : Nat) : act weak (free y) = free y := rfl
theorem a_app (s : Action) (t u : T) : act s (app t u) = app (act s t) (act s u) := rfl
theorem r_atom (s : Action) (t : T) : rapply s (.atom t) = .atom (act s t) := rfl
theorem a_3' (s : T) : act (under (openA s)) (bound 3) = bound 2 := rfl
theorem a_3'' (s : T) : act (under (under (openA s))) (bound 3) = bound 2 := rfl
theorem a3_0 (s : T) : act (under (under (under (openA s)))) (bound 0) = bound 0 := rfl
theorem a3_1 (s : T) : act (under (under (under (openA s)))) (bound 1) = bound 1 := rfl
theorem a3_2 (s : T) : act (under (under (under (openA s)))) (bound 2) = bound 2 := rfl
theorem a3_3 (y : Nat) : act (under (under (under (openA (free y))))) (bound 3) = free y := rfl
theorem r_bind'' (t : T) (q : Q) (a : RTy) (p : RF) : rapply (under (under (openA t))) (.bind q a p) = .bind q a (rapply (under (under (under (openA t)))) p) := rfl
/-- A new variable below the first two. -/
abbrev lift2 (p : RF) : RF := rapply (under (under weak)) p
theorem open_lift2 (y : Nat) (p : RF) : rapply (under (under (openA (free y)))) (lift2 p) = p := by
  have h : ∀ q : RF, rapply (under (under (openA (free y)))) (lift2 q) = rapply (under (under ⟨free, bound⟩)) q := fun q =>
    rapply_then (then_under (then_under ⟨fun _ => rfl, fun _ => rfl⟩))
  have k : ∀ (q : RF) (s : Action), (∀ z, s.name z = free z) → (∀ i, s.idx i = bound i) → rapply s q = q := by
    have at' : ∀ (t : T) (s : Action), (∀ z, s.name z = free z) → (∀ i, s.idx i = bound i) → act s t = t := by
      intro t
      induction t with
      | free z => exact fun s h _ => h z
      | bound i => exact fun s _ k => k i
      | app f u ih jh => intro s h k; show app _ _ = _; rw [ih s h k, jh s h k]
      | all b t ih => exact fun s h k => congrArg (T.all b) (ih _ (fun z => by show liftT (s.name z) = _; rw [h z]; rfl) fun i => by
          cases i with | zero => rfl | succ j => show liftT (s.idx j) = _; rw [k j]; rfl)
    intro q
    induction q with
    | atom t => exact fun s h k => congrArg RF.atom (at' t s h k)
    | neg _ ih => exact fun s h k => congrArg RF.neg (ih s h k)
    | disj _ _ ih jh => intro s h k; show RF.disj _ _ = _; rw [ih s h k, jh s h k]
    | bind q a p ih => exact fun s h k => congrArg (RF.bind q a) (ih _ (fun z => by show liftT (s.name z) = _; rw [h z]; rfl) fun i => by
        cases i with | zero => rfl | succ j => show liftT (s.idx j) = _; rw [k j]; rfl)
  rw [h]
  refine k p _ (fun _ => rfl) fun i => ?_
  match i with | 0 => rfl | 1 => rfl | _+2 => rfl
theorem lift2_under (s : Action) (p : RF) : rapply (under (under (under s))) (lift2 p) = lift2 (rapply (under (under s)) p) :=
  (rapply_then (then_under (then_under (e := ⟨fun z => liftT (s.name z), fun i => liftT (s.idx i)⟩) ⟨fun _ => rfl, fun _ => rfl⟩))).trans
    (rapply_then (then_under (then_under ⟨fun _ => act_weak' _, fun _ => act_weak' _⟩))).symm
theorem lift1_isThe (a : RTy) (p : RF) : lift1 (isThe a p) = isThe a (lift1 p) := by
  show RF.all a (.iff (rapply (under (under weak)) (lift1 p)) (rapply (under (under weak)) (identT a (bound 0) (bound 1)))) = _
  rw [lift1_under, r_ident]; rfl
theorem r_iff (s : Action) (p r : RF) : rapply s (.iff p r) = .iff (rapply s p) (rapply s r) := rfl
theorem r_imp (s : Action) (p r : RF) : rapply s (.imp p r) = .imp (rapply s p) (rapply s r) := rfl
theorem r_conj (s : Action) (p r : RF) : rapply s (.conj p r) = .conj (rapply s p) (rapply s r) := rfl
theorem q_lift2 {B : RCtx} {p : RF} (h : QTyped Predicative G (rpush b (rpush a B)) p) (c : RTy) : QTyped Predicative G (rpush b (rpush a (rpush c B))) (lift2 p) :=
  qtyped_apply (rmaps_under (rmaps_under (weak_rmaps c B) a) b) h
theorem q_at {B : RCtx} {p : RF} (h : QTyped Predicative G (rpush b (rpush a B)) p) {x : Nat} (hx : G x = some a) : QTyped Predicative G (rpush b B) (rapply (under (openA (free x))) p) :=
  qtyped_apply (rmaps_under ⟨fun _ _ e => .var e, fun i c e => by cases i with | zero => cases e; exact .var hx | succ i => exact .idx e⟩ b) h
end M3
/-- Significance. -/
macro "typ2" : tactic => `(tactic| repeat' first
  | assumption | exact rfl | exact trivial
  | exact M3.q_ident (by assumption) (by first | exact .var (by assumption) | exact .idx rfl) (by first | exact .var (by assumption) | exact .idx rfl)
  | exact M3.q_lift (by assumption) _ | exact M3.q_lift (M3.q_lift (by assumption) _) _
  | exact M3.q_shift (by assumption) _ | exact M3.q_shift (M3.q_shift (by assumption) _) _
  | exact M3.qrat_ok (by assumption) (by assumption) | exact M3.q_shift (M3.qrat_ok (by assumption) (by assumption)) _
  | exact M3.q_shift (M3.q_shift (M3.qrat_ok (by assumption) (by assumption)) _) _
  | exact M3.q_swap (by assumption)
  | exact M3.q_lift2 (by assumption) _ | exact M3.q_lift2 (M3.q_lift2 (by assumption) _) _
  | exact M3.q_at (by assumption) (by assumption)
  | exact M3.q_shift (M3.q_at (by assumption) (by assumption)) _
  | exact M3.qrat_ok (by assumption) (M3.q_at (by assumption) (by assumption))
  | exact M3.q_shift (M3.qrat_ok (by assumption) (M3.q_at (by assumption) (by assumption))) _
  | exact M3.q_shift (M3.q_shift (M3.qrat_ok (by assumption) (M3.q_at (by assumption) (by assumption))) _) _
  | exact ⟨_, .ap (.var (by assumption)) (.idx rfl)⟩ | exact ⟨_, .ap (.idx rfl) (.idx rfl)⟩ | exact ⟨_, .ap (.idx rfl) (.var (by assumption))⟩ | exact ⟨_, .ap (.var (by assumption)) (.var (by assumption))⟩
  | refine And.intro ?_ ?_)
/-- Compute the substitution of a name. -/
macro "opn" : tactic => `(tactic| simp only [M3.r_ident, M3.ratShift, M3.open_lift1, M3.lift1_under, M3.under_shift, M3.r_neg, M3.r_disj, M3.r_bind, M3.r_bind', M3.a_free, M3.a_free', M3.a_0, M3.a_1, M3.a_0', M3.a_1', M3.a_2', M3.a_0'', M3.a_1'', M3.a_2'', M3.a_f'', M3.w_0, M3.w_1, M3.w_f, M3.w0_0, M3.w0_f, M3.a_app, M3.r_atom, M3.a_3', M3.a_3'', M3.a3_0, M3.a3_1, M3.a3_2, M3.a3_3, M3.r_bind'', M3.open_lift2, M3.lift2_under])
/-- The propositional check of a line. -/
macro "prop" : tactic => `(tactic| (intro v; (try opn); simp only [↓M3.pv_iff, ↓M3.pv_imp, ↓M3.pv_conj, M3.pv_neg, M3.pv_disj]; (try opn); grind))
syntax "line" "[" term,* "]" : term
macro_rules
  | `(line []) => `(M3.lin0 (by typ2) (by prop))
  | `(line [$d]) => `(M3.lin1 (by assumption) $d fun _ => line [])
  | `(line [$d, $ds,*]) => `(M3.lin1 (by assumption) $d fun _ => line [$ds,*])
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q
variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative

/-! ## 3. Quantifier steps -/

section Steps
variable (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) {C u w : RF}
  (hC : OK G C) (hu : QTyped Predicative G (rpush a rnil) u) (hw : QTyped Predicative G (rpush a rnil) w)
include rich pa

/-- ∗10·11. -/
theorem gen0 (d : ∀ y, G y = some a → Pr G Ax (rat y u)) : Pr G Ax (.all a u) := by
  obtain ⟨y, y1, hy⟩ := rich a (predicative_wf _ pa) (top u)
  exact BT.gen_all hy pa (top_fresh (by omega)) (d y hy)
include hC hu in
/-- ∗10·11·21. -/
theorem genC (d : ∀ y, G y = some a → Pr G Ax (.imp C (rat y u))) : Pr G Ax (.imp C (.all a u)) := by
  obtain ⟨y, y1, hy⟩ := rich a (predicative_wf _ pa) (top C + top u)
  exact BT.gen_imp hy pa hC hu (top_fresh (by omega)) (top_fresh (by omega)) (d y hy)
include hC hu in
/-- ∗10·11·23. -/
theorem exE (d : ∀ y, G y = some a → Pr G Ax (.imp (rat y u) C)) : Pr G Ax (.imp (.ex a u) C) := by
  obtain ⟨y, y1, hy⟩ := rich a (predicative_wf _ pa) (top C + top u)
  exact BT.ex_elim hy pa hC hu (top_fresh (by omega)) (top_fresh (by omega)) (d y hy)
include cl hu hw hC
/-- ∗10·11·27·271 under a hypothesis. -/
theorem all_iffC (d : ∀ y, G y = some a → Pr G Ax (.imp C (.iff (rat y u) (rat y w)))) : Pr G Ax (.imp C (.iff (.all a u) (.all a w))) := by
  have k1 : Pr G Ax (.imp (.conj C (.all a u)) (.all a w)) := genC rich pa ⟨hC, pa, hu⟩ hw fun y hy =>
    line [d y hy, .inst hy hu pa]
  have k2 : Pr G Ax (.imp (.conj C (.all a w)) (.all a u)) := genC rich pa ⟨hC, pa, hw⟩ hu fun y hy =>
    line [d y hy, .inst hy hw pa]
  exact line [k1, k2]
/-- ∗10·11·281 under a hypothesis. -/
theorem ex_iffC (d : ∀ y, G y = some a → Pr G Ax (.imp C (.iff (rat y u) (rat y w)))) : Pr G Ax (.imp C (.iff (.ex a u) (.ex a w))) := by
  have k1 : Pr G Ax (.imp (.ex a u) (.imp C (.ex a w))) := exE rich pa ⟨hC, pa, hw⟩ hu fun y hy =>
    line [d y hy, .exI hy hw pa]
  have k2 : Pr G Ax (.imp (.ex a w) (.imp C (.ex a u))) := exE rich pa ⟨hC, pa, hu⟩ hw fun y hy =>
    line [d y hy, .exI hy hu pa]
  exact line [k1, k2]
/-- ∗10·11·28 under a hypothesis. -/
theorem ex_impC (d : ∀ y, G y = some a → Pr G Ax (.imp C (.imp (rat y u) (rat y w)))) : Pr G Ax (.imp C (.imp (.ex a u) (.ex a w))) := by
  have k1 : Pr G Ax (.imp (.ex a u) (.imp C (.ex a w))) := exE rich pa ⟨hC, pa, hw⟩ hu fun y hy =>
    line [d y hy, .exI hy hw pa]
  exact line [k1]
omit hC
/-- ∗10·11·271. -/
theorem all_iff (d : ∀ y, G y = some a → Pr G Ax (.iff (rat y u) (rat y w))) : Pr G Ax (.iff (.all a u) (.all a w)) := by
  have k1 : Pr G Ax (.imp (.all a u) (.all a w)) := genC rich pa ⟨pa, hu⟩ hw fun y hy => line [d y hy, .inst hy hu pa]
  have k2 : Pr G Ax (.imp (.all a w) (.all a u)) := genC rich pa ⟨pa, hw⟩ hu fun y hy => line [d y hy, .inst hy hw pa]
  exact line [k1, k2]
/-- ∗10·11·281. -/
theorem ex_iff (d : ∀ y, G y = some a → Pr G Ax (.iff (rat y u) (rat y w))) : Pr G Ax (.iff (.ex a u) (.ex a w)) := by
  have k1 : Pr G Ax (.imp (.ex a u) (.ex a w)) := exE rich pa ⟨pa, hw⟩ hu fun y hy => line [d y hy, .exI hy hw pa]
  have k2 : Pr G Ax (.imp (.ex a w) (.ex a u)) := exE rich pa ⟨pa, hu⟩ hw fun y hy => line [d y hy, .exI hy hu pa]
  exact line [k1, k2]
/-- ∗10·11·28. -/
theorem ex_imp (d : ∀ y, G y = some a → Pr G Ax (.imp (rat y u) (rat y w))) : Pr G Ax (.imp (.ex a u) (.ex a w)) :=
  exE rich pa ⟨pa, hw⟩ hu fun y hy => line [d y hy, .exI hy hw pa]
/-- ∗10·22. -/
theorem all_conj : Pr G Ax (.iff (.all a (.conj u w)) (.conj (.all a u) (.all a w))) := by
  have t : QTyped Predicative G (rpush a rnil) (.conj u w) := ⟨hu, hw⟩
  have k1 : Pr G Ax (.imp (.all a (.conj u w)) (.all a u)) := genC rich pa ⟨pa, t⟩ hu fun y hy => line [.inst hy t pa]
  have k2 : Pr G Ax (.imp (.all a (.conj u w)) (.all a w)) := genC rich pa ⟨pa, t⟩ hw fun y hy => line [.inst hy t pa]
  have k3 : Pr G Ax (.imp (.conj (.all a u) (.all a w)) (.all a (.conj u w))) := genC rich pa ⟨⟨pa, hu⟩, pa, hw⟩ t fun y hy => line [.inst hy hu pa, .inst hy hw pa]
  exact line [k1, k2, k3]
end Steps
end M3

#print axioms M3.pv_neg
#print axioms M3.pv_disj
#print axioms M3.pv_imp
#print axioms M3.pv_conj
#print axioms M3.pv_iff
#print axioms M3.leaves_ok
#print axioms M3.pick_at
#print axioms M3.skel_sub
#print axioms M3.skel_val
#print axioms M3.lin0
#print axioms M3.pr_ok
#print axioms M3.lin1
#print axioms M3.r_neg
#print axioms M3.r_disj
#print axioms M3.r_bind
#print axioms M3.r_bind'
#print axioms M3.r_ident
#print axioms M3.a_free
#print axioms M3.a_free'
#print axioms M3.a_0
#print axioms M3.a_1
#print axioms M3.a_0'
#print axioms M3.a_1'
#print axioms M3.a_2'
#print axioms M3.a_0''
#print axioms M3.a_1''
#print axioms M3.a_2''
#print axioms M3.a_f''
#print axioms M3.lift1_under
#print axioms M3.w_0
#print axioms M3.w_1
#print axioms M3.w_f
#print axioms M3.w0_0
#print axioms M3.w0_f
#print axioms M3.a_app
#print axioms M3.r_atom
#print axioms M3.a_3'
#print axioms M3.a_3''
#print axioms M3.a3_0
#print axioms M3.a3_1
#print axioms M3.a3_2
#print axioms M3.a3_3
#print axioms M3.r_bind''
#print axioms M3.open_lift2
#print axioms M3.lift2_under
#print axioms M3.lift1_isThe
#print axioms M3.r_iff
#print axioms M3.r_imp
#print axioms M3.r_conj
#print axioms M3.q_lift2
#print axioms M3.q_at
#print axioms M3.gen0
#print axioms M3.genC
#print axioms M3.exE
#print axioms M3.all_iffC
#print axioms M3.ex_iffC
#print axioms M3.ex_impC
#print axioms M3.all_iff
#print axioms M3.ex_iff
#print axioms M3.ex_imp
#print axioms M3.all_conj
