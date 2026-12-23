import Research.M3.Reducibility
/-
CC-032 · Equivalences under binders in `RTrace`, for the embedding of M2.
Experimental, AI-drafted, pending review by Codex.

`Eqv G Ax B p r`: under every replacement of the loose variables of B by names of
the same types, ⊢ p ≡ r. It is a congruence for ∼, ∨, (x) and (∃x), and contains
the equivalences that ∗9·01 to ∗9·08 state as definitions. No axiom is used.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a : RTy} {p q r u v : RF}

/-! ## 1. Closed equivalences -/

theorem iff_symm (hp : Ok G p) (hq : Ok G q) (d : RTrace G Ax (.iff p q)) : RTrace G Ax (.iff q p) :=
  .mp d (tautL [p, q] (.i (.e (.v 0) (.v 1)) (.e (.v 1) (.v 0))) (by oks) hp (by table))
theorem iff_trans (hp : Ok G p) (hq : Ok G q) (hr : Ok G r) (d : RTrace G Ax (.iff p q)) (e : RTrace G Ax (.iff q r)) :
    RTrace G Ax (.iff p r) :=
  .mp e (.mp d (tautL [p, q, r] (.i (.e (.v 0) (.v 1)) (.i (.e (.v 1) (.v 2)) (.e (.v 0) (.v 2)))) (by oks) hp (by table)))
theorem iff_neg (hp : Ok G p) (hq : Ok G q) (d : RTrace G Ax (.iff p q)) : RTrace G Ax (.iff (.neg p) (.neg q)) :=
  .mp d (tautL [p, q] (.i (.e (.v 0) (.v 1)) (.e (.n (.v 0)) (.n (.v 1)))) (by oks) hp (by table))
theorem iff_disj {s : RF} (hp : Ok G p) (hq : Ok G q) (hr : Ok G r) (hs : Ok G s) (d : RTrace G Ax (.iff p q))
    (e : RTrace G Ax (.iff r s)) : RTrace G Ax (.iff (.disj p r) (.disj q s)) :=
  .mp e (.mp d (tautL [p, q, r, s] (.i (.e (.v 0) (.v 1)) (.i (.e (.v 2) (.v 3)) (.e (.d (.v 0) (.v 2)) (.d (.v 1) (.v 3)))))
    (by oks) hp (by table)))

section Quant
variable (wa : WF a) (sa : Sup G a) (hu : RTyped G (rpush a rnil) u) (hv : RTyped G (rpush a rnil) v)
include wa sa hu hv

theorem all_mono (d : ∀ y, G y = some a → RTrace G Ax (.imp (rat y u) (rat y v))) : RTrace G Ax (.imp (.all a u) (.all a v)) := by
  obtain ⟨y, y1, hy⟩ := sa (top u + top v)
  exact gen_imp hy wa ⟨wa, hu⟩ hv (show ¬ mentions y u from top_fresh (by omega)) (top_fresh (by omega))
    (imp_trans (.inst hy hu) (d y hy) ⟨wa, hu⟩ (rat_ok hy hu) (rat_ok hy hv))
theorem ex_mono (d : ∀ y, G y = some a → RTrace G Ax (.imp (rat y u) (rat y v))) : RTrace G Ax (.imp (.ex a u) (.ex a v)) := by
  obtain ⟨y, y1, hy⟩ := sa (top u + top v)
  exact ex_elim hy wa ⟨wa, hv⟩ hu (show ¬ mentions y v from top_fresh (by omega)) (top_fresh (by omega))
    (imp_trans (d y hy) (.exI hy hv) (rat_ok hy hu) (rat_ok hy hv) ⟨wa, hv⟩)
theorem bind_iff (k : Q) (d : ∀ y, G y = some a → RTrace G Ax (.iff (rat y u) (rat y v))) :
    RTrace G Ax (.iff (.bind k a u) (.bind k a v)) := by
  have l : ∀ y, G y = some a → RTrace G Ax (.imp (rat y u) (rat y v)) := fun y h => .mp (d y h) (iff_left (rat_ok h hu) (rat_ok h hv))
  have m : ∀ y, G y = some a → RTrace G Ax (.imp (rat y v) (rat y u)) := fun y h => .mp (d y h) (iff_right (rat_ok h hu) (rat_ok h hv))
  cases k with
  | univ => exact iff_mk ⟨wa, hu⟩ ⟨wa, hv⟩ (all_mono wa sa hu hv l) (all_mono wa sa hv hu m)
  | exist => exact iff_mk ⟨wa, hu⟩ ⟨wa, hv⟩ (ex_mono wa sa hu hv l) (ex_mono wa sa hv hu m)
end Quant

theorem ratShift (y : Nat) (p : RF) : rat y (rshift p) = p := by
  have : ∀ (p : RF) {s d : Action}, Inverse s d → rapply d (rapply s p) = p := by
    intro p
    induction p with
    | atom t => exact fun h => congrArg RF.atom (inverse_term h t)
    | neg _ ih => exact fun h => congrArg RF.neg (ih h)
    | disj _ _ ih jh => intro s d h; show RF.disj _ _ = _; rw [ih h, jh h]
    | bind k b _ ih => exact fun h => congrArg (RF.bind k b) (ih (inverse_under h))
  exact this p ⟨fun _ => rfl, fun _ => rfl⟩

section Scope
variable (wa : WF a) (sa : Sup G a) (hu : RTyped G (rpush a rnil) u) (hr : Ok G r)
include wa sa hu

/-- ∗9·01. -/
theorem neg_all : RTrace G Ax (.iff (.neg (.all a u)) (.ex a (.neg u))) := by
  have oA : Ok G (.all a u) := ⟨wa, hu⟩
  have oE : Ok G (.ex a (.neg u)) := ⟨wa, hu⟩
  obtain ⟨y, y1, hy⟩ := sa (top u)
  have f : ¬ mentions y u := top_fresh y1
  have hy' := rat_ok hy hu
  refine iff_mk oA oE ?_ ?_
  · have k : RTrace G Ax (.imp (.neg (.ex a (.neg u))) (rat y u)) :=
      .mp (.exI (u := .neg u) hy hu) (tautL [.ex a (.neg u), rat y u] (.i (.i (.n (.v 1)) (.v 0)) (.i (.n (.v 0)) (.v 1))) (by oks) oE (by table))
    exact .mp (gen_imp (C := .neg (.ex a (.neg u))) hy wa oE hu f f k)
      (tautL [.ex a (.neg u), .all a u] (.i (.i (.n (.v 0)) (.v 1)) (.i (.n (.v 1)) (.v 0))) (by oks) oE (by table))
  · refine ex_elim (C := .neg (.all a u)) hy wa oA hu f f ?_
    exact .mp (.inst hy hu) (tautL [.all a u, rat y u] (.i (.i (.v 0) (.v 1)) (.i (.n (.v 1)) (.n (.v 0)))) (by oks) oA (by table))
/-- ∗9·02. -/
theorem neg_ex : RTrace G Ax (.iff (.neg (.ex a u)) (.all a (.neg u))) := by
  have oA : Ok G (.all a (.neg u)) := ⟨wa, hu⟩
  have oE : Ok G (.ex a u) := ⟨wa, hu⟩
  obtain ⟨y, y1, hy⟩ := sa (top u)
  have f : ¬ mentions y u := top_fresh y1
  have hy' := rat_ok hy hu
  refine iff_mk oE oA ?_ ?_
  · refine gen_imp (C := .neg (.ex a u)) (u := .neg u) hy wa oE hu f f ?_
    exact .mp (.exI hy hu) (tautL [.ex a u, rat y u] (.i (.i (.v 1) (.v 0)) (.i (.n (.v 0)) (.n (.v 1)))) (by oks) oE (by table))
  · exact .mp (.exDef wa hu) (tautL [.ex a u, .all a (.neg u)] (.i (.i (.v 0) (.n (.v 1))) (.i (.v 1) (.n (.v 0)))) (by oks) oE (by table))

include hr
/-- ∗9·04. -/
theorem scope_all_right : RTrace G Ax (.iff (.disj r (.all a u)) (.all a (.disj (rshift r) u))) := by
  have tb : RTyped G (rpush a rnil) (.disj (rshift r) u) := ⟨shift_ok hr, hu⟩
  obtain ⟨y, y1, hy⟩ := sa (top u + top r)
  have f : ¬ mentions y u := top_fresh (by omega)
  have g : ¬ mentions y r := top_fresh (by omega)
  have hy' := rat_ok hy hu
  have oA : Ok G (.all a u) := ⟨wa, hu⟩
  refine iff_mk ⟨hr, oA⟩ ⟨wa, tb⟩ ?_ (.dist wa hr hu)
  refine gen_imp hy wa ⟨hr, oA⟩ tb (fun o => o.elim g f) (fun o => o.elim (fun o => g ((mentions_bare bare_weak).mp o)) f) ?_
  show RTrace G Ax (.imp _ (.disj (rat y (rshift r)) (rat y u)))
  rw [ratShift]
  exact .mp (.inst hy hu) (tautL [.all a u, rat y u, r] (.i (.i (.v 0) (.v 1)) (.i (.d (.v 2) (.v 0)) (.d (.v 2) (.v 1)))) (by oks) oA (by table))
/-- ∗9·06. -/
theorem scope_ex_right : RTrace G Ax (.iff (.disj r (.ex a u)) (.ex a (.disj (rshift r) u))) := by
  have tb : RTyped G (rpush a rnil) (.disj (rshift r) u) := ⟨shift_ok hr, hu⟩
  obtain ⟨y, y1, hy⟩ := sa (top u + top r)
  have f : ¬ mentions y u := top_fresh (by omega)
  have g : ¬ mentions y r := top_fresh (by omega)
  have g' : ¬ mentions y (rshift r) := fun o => g ((mentions_bare bare_weak).mp o)
  have hy' := rat_ok hy hu
  have oE : Ok G (.ex a u) := ⟨wa, hu⟩
  have oF : Ok G (.ex a (.disj (rshift r) u)) := ⟨wa, tb⟩
  have i : RTrace G Ax (.imp (.disj r (rat y u)) (.ex a (.disj (rshift r) u))) := by
    have := RTrace.exI (Ax := Ax) hy tb
    show RTrace G Ax _
    rwa [show rat y (.disj (rshift r) u) = .disj (rat y (rshift r)) (rat y u) from rfl, ratShift] at this
  refine iff_mk ⟨hr, oE⟩ oF ?_ ?_
  · have k := ex_elim hy wa oF hu (fun o => o.elim g' f) f (.mp i (tautL [r, rat y u, .ex a (.disj (rshift r) u)]
      (.i (.i (.d (.v 0) (.v 1)) (.v 2)) (.i (.v 1) (.v 2))) (by oks) hr (by table)))
    exact .mp k (.mp i (tautL [r, rat y u, .ex a (.disj (rshift r) u), .ex a u]
      (.i (.i (.d (.v 0) (.v 1)) (.v 2)) (.i (.i (.v 3) (.v 2)) (.i (.d (.v 0) (.v 3)) (.v 2)))) (by oks) hr (by table)))
  · refine ex_elim hy wa ⟨hr, oE⟩ tb (fun o => o.elim g f) (fun o => o.elim g' f) ?_
    show RTrace G Ax (.imp (.disj (rat y (rshift r)) (rat y u)) _)
    rw [ratShift]
    exact .mp (.exI hy hu) (tautL [.ex a u, rat y u, r] (.i (.i (.v 1) (.v 0)) (.i (.d (.v 2) (.v 1)) (.d (.v 2) (.v 0)))) (by oks) oE (by table))
/-- Both scope laws on the right. -/
theorem scope_right (k : Q) : RTrace G Ax (.iff (.disj r (.bind k a u)) (.bind k a (.disj (rshift r) u))) := by
  cases k with
  | univ => exact scope_all_right wa sa hu hr
  | exist => exact scope_ex_right wa sa hu hr
/-- ∗9·03, ∗9·05. -/
theorem scope_left (k : Q) : RTrace G Ax (.iff (.disj (.bind k a u) r) (.bind k a (.disj u (rshift r)))) := by
  have tb : RTyped G (rpush a rnil) (.disj (rshift r) u) := ⟨shift_ok hr, hu⟩
  have o1 : Ok G (.bind k a u) := ⟨wa, hu⟩
  have o2 : Ok G (.bind k a (.disj (rshift r) u)) := ⟨wa, tb⟩
  have sw : ∀ {p q : RF}, Ok G p → Ok G q → RTrace G Ax (.iff (.disj p q) (.disj q p)) := fun hp hq =>
    iff_mk ⟨hp, hq⟩ ⟨hq, hp⟩ (.perm hp hq) (.perm hq hp)
  refine iff_trans (q := .disj r (.bind k a u)) ⟨o1, hr⟩ ⟨hr, o1⟩ ⟨wa, hu, shift_ok hr⟩ (sw o1 hr) (iff_trans (q := .bind k a (.disj (rshift r) u)) ⟨hr, o1⟩ o2 ⟨wa, hu, shift_ok hr⟩ (scope_right wa sa hu hr k) ?_)
  exact bind_iff (u := .disj (rshift r) u) (v := .disj u (rshift r)) wa sa tb ⟨hu, shift_ok hr⟩ k fun y hy => sw (rat_ok hy (shift_ok hr)) (rat_ok hy hu)
end Scope

/-! ## 2. Composition of actions -/

structure Then (s d e : Action) : Prop where
  names : ∀ z, act d (s.name z) = e.name z
  indices : ∀ i, act d (s.idx i) = e.idx i
theorem then_under {s d e : Action} (h : Then s d e) : Then (under s) (under d) (under e) where
  names z := (weaken_act d (s.name z)).trans (congrArg liftT (h.names z))
  indices i := by
    cases i with
    | zero => rfl
    | succ j => exact (weaken_act d (s.idx j)).trans (congrArg liftT (h.indices j))
theorem act_then {t : T} : ∀ {s d e : Action}, Then s d e → act d (act s t) = act e t := by
  induction t with
  | free z => exact fun h => h.names z
  | bound i => exact fun h => h.indices i
  | app f u ih jh => exact fun h => congrArg₂ app (ih h) (jh h)
  | all k t ih => exact fun h => congrArg (T.all k) (ih (then_under h))
theorem rapply_then {p : RF} : ∀ {s d e : Action}, Then s d e → rapply d (rapply s p) = rapply e p := by
  induction p with
  | atom t => exact fun h => congrArg RF.atom (act_then h)
  | neg _ ih => exact fun h => congrArg RF.neg (ih h)
  | disj _ _ ih jh => intro s d e h; show RF.disj _ _ = RF.disj _ _; rw [ih h, jh h]
  | bind k b _ ih => exact fun h => congrArg (RF.bind k b) (ih (then_under h))
theorem act_weak' (t : T) : act weak t = liftT t := by
  have : ∀ (t : T) (s : Action) (r : Nat → Nat), (∀ y, s.name y = free y) → (∀ i, s.idx i = bound (r i)) → act s t = ren r t := by
    intro t
    induction t with
    | free z => exact fun s r h _ => h z
    | bound i => exact fun s r _ k => k i
    | app f u ih jh => exact fun s r h k => congrArg₂ app (ih s r h k) (jh s r h k)
    | all b t ih =>
      intro s r h k
      refine congrArg (T.all b) (ih _ _ (fun y => by show liftT (s.name y) = _; rw [h y]; rfl) fun i => ?_)
      cases i with
      | zero => rfl
      | succ j => show liftT (s.idx j) = _; rw [k j]; rfl
  exact this t weak Nat.succ (fun _ => rfl) (fun _ => rfl)
/-- Lifting and then acting under a binder is acting and then lifting. -/
theorem under_shift (s : Action) (p : RF) : rapply (under s) (rshift p) = rshift (rapply s p) :=
  (rapply_then (e := ⟨fun z => liftT (s.name z), fun i => liftT (s.idx i)⟩) ⟨fun _ => rfl, fun _ => rfl⟩).trans
    (rapply_then ⟨fun _ => act_weak' _, fun _ => act_weak' _⟩).symm

/-! ## 3. Equivalence of open matrices -/

/-- Loose variables of B go to names of their types; names stay. -/
structure Ground (s : Action) (G B : RCtx) : Prop where
  names : ∀ z, s.name z = free z
  indices : ∀ i b, B i = some b → ∃ y, s.idx i = free y ∧ G y = some b
theorem ground_maps {s : Action} {B : RCtx} (h : Ground s G B) : RMaps s G B rnil where
  names z b e := by rw [h.names z]; exact .var e
  indices i b e := by obtain ⟨y, k, m⟩ := h.indices i b e; rw [k]; exact .var m
/-- Add a name for the innermost variable. -/
def cons (y : Nat) (s : Action) : Action := ⟨s.name, fun | 0 => free y | i+1 => s.idx i⟩
theorem ground_cons {s : Action} {B : RCtx} (h : Ground s G B) {y : Nat} (hy : G y = some a) : Ground (cons y s) G (rpush a B) where
  names := h.names
  indices i b e := by
    cases i with
    | zero => cases e; exact ⟨y, rfl, hy⟩
    | succ j => exact h.indices j b e
theorem act_open_lift (y : Nat) (t : T) : act (openA (free y)) (liftT t) = t := by
  rw [← act_weak']; exact inverse_term (s := weak) ⟨fun _ => rfl, fun _ => rfl⟩ t
theorem open_under (y : Nat) (s : Action) (p : RF) : rat y (rapply (under s) p) = rapply (cons y s) p :=
  rapply_then ⟨fun z => act_open_lift y (s.name z), fun i => by cases i with | zero => rfl | succ j => exact act_open_lift y (s.idx j)⟩

def Eqv (G : RCtx) (Ax : RF → Prop) (B : RCtx) (p r : RF) : Prop :=
  ∀ s, Ground s G B → RTrace G Ax (.iff (rapply s p) (rapply s r))

variable {B : RCtx}
theorem ground_ok {s : Action} (h : Ground s G B) (hp : RTyped G B p) : Ok G (rapply s p) := rtyped_apply (ground_maps h) hp
theorem under_ok {s : Action} (h : Ground s G B) (hu : RTyped G (rpush a B) u) : RTyped G (rpush a rnil) (rapply (under s) u) :=
  rtyped_apply (rmaps_under (ground_maps h) a) hu

theorem eqv_refl (hp : RTyped G B p) : Eqv G Ax B p p := fun _ h => iff_refl (ground_ok h hp)
theorem eqv_trans (hp : RTyped G B p) (hq : RTyped G B q) (hr : RTyped G B r) (d : Eqv G Ax B p q) (e : Eqv G Ax B q r) : Eqv G Ax B p r :=
  fun s h => iff_trans (ground_ok h hp) (ground_ok h hq) (ground_ok h hr) (d s h) (e s h)
theorem eqv_neg (hp : RTyped G B p) (hq : RTyped G B q) (d : Eqv G Ax B p q) : Eqv G Ax B (.neg p) (.neg q) :=
  fun s h => iff_neg (ground_ok h hp) (ground_ok h hq) (d s h)
theorem eqv_disj {t : RF} (hp : RTyped G B p) (hq : RTyped G B q) (hr : RTyped G B r) (ht : RTyped G B t) (d : Eqv G Ax B p q)
    (e : Eqv G Ax B r t) : Eqv G Ax B (.disj p r) (.disj q t) :=
  fun s h => iff_disj (ground_ok h hp) (ground_ok h hq) (ground_ok h hr) (ground_ok h ht) (d s h) (e s h)
theorem eqv_bind (wa : WF a) (sa : Sup G a) (hu : RTyped G (rpush a B) u) (hv : RTyped G (rpush a B) v) (k : Q)
    (d : Eqv G Ax (rpush a B) u v) : Eqv G Ax B (.bind k a u) (.bind k a v) := fun s h =>
  bind_iff wa sa (under_ok h hu) (under_ok h hv) k fun y hy => by
    rw [open_under, open_under]; exact d _ (ground_cons h hy)

section Laws
variable (wa : WF a) (sa : Sup G a) (hu : RTyped G (rpush a B) u) (hr : RTyped G B r)
include wa sa hu
theorem eqv_neg_all : Eqv G Ax B (.neg (.all a u)) (.ex a (.neg u)) := fun _ h => neg_all wa sa (under_ok h hu)
theorem eqv_neg_ex : Eqv G Ax B (.neg (.ex a u)) (.all a (.neg u)) := fun _ h => neg_ex wa sa (under_ok h hu)
include hr
theorem eqv_left (k : Q) : Eqv G Ax B (.disj (.bind k a u) r) (.bind k a (.disj u (rshift r))) := fun s h => by
  show RTrace G Ax (.iff _ (.bind k a (.disj (rapply (under s) u) (rapply (under s) (rshift r)))))
  rw [under_shift]; exact scope_left wa sa (under_ok h hu) (ground_ok h hr) k
theorem eqv_right (k : Q) : Eqv G Ax B (.disj r (.bind k a u)) (.bind k a (.disj (rshift r) u)) := fun s h => by
  show RTrace G Ax (.iff _ (.bind k a (.disj (rapply (under s) (rshift r)) (rapply (under s) u))))
  rw [under_shift]; exact scope_right wa sa (under_ok h hu) (ground_ok h hr) k
end Laws

/-- On closed formulas `Eqv` is provable equivalence. -/
theorem eqv_closed (hp : Ok G p) (hr : Ok G r) (e : Eqv G Ax rnil p r) (d : RTrace G Ax r) : RTrace G Ax p := by
  have id_act : ∀ p : RF, rapply ⟨free, bound⟩ p = p := by
    intro p
    have : ∀ (p : RF) (s : Action), (∀ z, s.name z = free z) → (∀ i, s.idx i = bound i) → rapply s p = p := by
      intro p
      induction p with
      | atom t =>
        intro s h k
        refine congrArg RF.atom ?_
        induction t generalizing s with
        | free z => exact h z
        | bound i => exact k i
        | app f u ih jh => exact congrArg₂ app (ih s h k) (jh s h k)
        | all b t ih =>
          exact congrArg (T.all b) (ih _ (fun z => by show liftT (s.name z) = _; rw [h z]; rfl) fun i => by
            cases i with | zero => rfl | succ j => show liftT (s.idx j) = _; rw [k j]; rfl)
      | neg _ ih => exact fun s h k => congrArg RF.neg (ih s h k)
      | disj _ _ ih jh => intro s h k; show RF.disj _ _ = _; rw [ih s h k, jh s h k]
      | bind q b _ ih =>
        exact fun s h k => congrArg (RF.bind q b) (ih _ (fun z => by show liftT (s.name z) = _; rw [h z]; rfl) fun i => by
          cases i with | zero => rfl | succ j => show liftT (s.idx j) = _; rw [k j]; rfl)
    exact this p _ (fun _ => rfl) (fun _ => rfl)
  have k := e ⟨free, bound⟩ ⟨fun _ => rfl, fun i b h => by cases h⟩
  rw [id_act, id_act] at k
  exact .mp d (.mp k (iff_right hp hr))
theorem eqv_symm (hp : RTyped G B p) (hr : RTyped G B r) (e : Eqv G Ax B p r) : Eqv G Ax B r p :=
  fun s h => iff_symm (ground_ok h hp) (ground_ok h hr) (e s h)

end M3

#print axioms M3.iff_symm
#print axioms M3.iff_trans
#print axioms M3.iff_neg
#print axioms M3.iff_disj
#print axioms M3.all_mono
#print axioms M3.ex_mono
#print axioms M3.bind_iff
#print axioms M3.ratShift
#print axioms M3.neg_all
#print axioms M3.neg_ex
#print axioms M3.scope_all_right
#print axioms M3.scope_ex_right
#print axioms M3.scope_right
#print axioms M3.scope_left
#print axioms M3.then_under
#print axioms M3.act_then
#print axioms M3.rapply_then
#print axioms M3.act_weak'
#print axioms M3.under_shift
#print axioms M3.ground_maps
#print axioms M3.ground_cons
#print axioms M3.act_open_lift
#print axioms M3.open_under
#print axioms M3.ground_ok
#print axioms M3.under_ok
#print axioms M3.eqv_refl
#print axioms M3.eqv_trans
#print axioms M3.eqv_neg
#print axioms M3.eqv_disj
#print axioms M3.eqv_bind
#print axioms M3.eqv_neg_all
#print axioms M3.eqv_neg_ex
#print axioms M3.eqv_left
#print axioms M3.eqv_right
#print axioms M3.eqv_closed
#print axioms M3.eqv_symm
