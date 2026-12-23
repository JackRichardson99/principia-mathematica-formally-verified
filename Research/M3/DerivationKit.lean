import Research.M3.RamifiedCalculus
/-
CC-029, CC-034 · Derived rules of the ramified calculus `RTrace`.
Experimental, AI-drafted, pending review by Codex.

Every result here is an object-language derivation, valid for every set `Ax`
of further axioms, so also with none.

* `taut`      : every truth-table tautology in typed formulas is derivable
                (Kalmár's method, from ∗1·2 to ∗1·6 and detachment).
* `gen_imp`   : from C ⊃ φy infer C ⊃ (x).φx, y in neither C nor φ.
* `ex_elim`   : from φy ⊃ C infer (∃x).φx ⊃ C, under the same condition.
* `Sup G a`   : the context has names of type a beyond every bound.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}

/-- A typed closed formula. -/
abbrev Ok (G : RCtx) (p : RF) : Prop := RTyped G rnil p

/-- Typing of a formula built by ∼ and ∨ from formulas typed by hypothesis. -/
syntax "ok" : tactic
macro_rules | `(tactic| ok) => `(tactic| first | assumption | (refine And.intro ?_ ?_ <;> ok))

/-! ## 1. Propositional rules -/

section Propositional
variable {p q r s H : RF}

theorem syl (a : RTrace G Ax (.imp p q)) (b : RTrace G Ax (.imp q r))
    (hp : Ok G p := by ok) (hq : Ok G q := by ok) (hr : Ok G r := by ok) : RTrace G Ax (.imp p r) :=
  .mp a (.mp b (.sum (p := .neg p) hp hq hr))
theorem ident (hp : Ok G p := by ok) : RTrace G Ax (.imp p p) :=
  syl (q := .disj p p) (.add hp hp) (.taut hp)
theorem lem (hp : Ok G p := by ok) : RTrace G Ax (.disj p (.neg p)) := .mp ident (.perm (p := .neg p) hp hp)
theorem dni (hp : Ok G p := by ok) : RTrace G Ax (.imp p (.neg (.neg p))) := lem (p := .neg p) hp
theorem right (a : RTrace G Ax (.imp p q)) (hr : Ok G r := by ok) (hp : Ok G p := by ok) (hq : Ok G q := by ok) :
    RTrace G Ax (.imp (.disj r p) (.disj r q)) := .mp a (.sum hr hp hq)
theorem left (a : RTrace G Ax (.imp p q)) (hr : Ok G r := by ok) (hp : Ok G p := by ok) (hq : Ok G q := by ok) :
    RTrace G Ax (.imp (.disj p r) (.disj q r)) :=
  syl (q := .disj r p) (.perm hp hr) (syl (q := .disj r q) (right a) (.perm hr hq))
theorem orMap {p' q' : RF} (a : RTrace G Ax (.imp p p')) (b : RTrace G Ax (.imp q q')) (hp : Ok G p := by ok)
    (hq : Ok G q := by ok) (hp' : Ok G p' := by ok) (hq' : Ok G q' := by ok) :
    RTrace G Ax (.imp (.disj p q) (.disj p' q')) := syl (q := .disj p' q) (left a) (right b)
theorem inl (hp : Ok G p := by ok) (hq : Ok G q := by ok) : RTrace G Ax (.imp p (.disj p q)) :=
  syl (q := .disj q p) (.add hq hp) (.perm hq hp)
theorem inr (hp : Ok G p := by ok) (hq : Ok G q := by ok) : RTrace G Ax (.imp q (.disj p q)) := .add hp hq
theorem orElim (a : RTrace G Ax (.imp p r)) (b : RTrace G Ax (.imp q r)) (hp : Ok G p := by ok)
    (hq : Ok G q := by ok) (hr : Ok G r := by ok) : RTrace G Ax (.imp (.disj p q) r) :=
  syl (q := .disj r r) (orMap a b) (.taut hr)
/-- (p ∨ q) ∨ r ⊃ p ∨ (q ∨ r). -/
theorem assocR (hp : Ok G p := by ok) (hq : Ok G q := by ok) (hr : Ok G r := by ok) :
    RTrace G Ax (.imp (.disj (.disj p q) r) (.disj p (.disj q r))) :=
  orElim (right (inl hq hr)) (syl (q := .disj q r) (inr hq hr) (inr hp (And.intro hq hr)))
theorem assocL (hp : Ok G p := by ok) (hq : Ok G q := by ok) (hr : Ok G r := by ok) :
    RTrace G Ax (.imp (.disj p (.disj q r)) (.disj (.disj p q) r)) :=
  orElim (syl (q := .disj p q) (inl hp hq) (inl (And.intro hp hq) hr)) (left (inr hp hq))
/-- Detachment under a side formula H. -/
theorem mpH (a : RTrace G Ax (.disj H p)) (b : RTrace G Ax (.disj H (.imp p q))) (hH : Ok G H := by ok)
    (hp : Ok G p := by ok) (hq : Ok G q := by ok) : RTrace G Ax (.disj H q) := by
  have c : RTrace G Ax (.imp (.imp p q) (.imp (.disj H p) (.disj H q))) := .sum hH hp hq
  have d : RTrace G Ax (.imp (.imp p q) (.disj H q)) :=
    .mp a (.mp c (.assoc (p := .neg (.imp p q)) (q := .neg (.disj H p)) (And.intro hp hq) (And.intro hH hp) (And.intro hH hq)))
  exact .mp b (orElim (inl hH hq) d)
theorem nor (hp : Ok G p := by ok) (hq : Ok G q := by ok) :
    RTrace G Ax (.imp (.neg p) (.imp (.neg q) (.neg (.disj p q)))) :=
  .mp (.mp (lem (p := .disj p q)) assocR) (orMap dni (left dni))
end Propositional

/-! ## 2. Truth-table completeness -/

/-- Propositional schemes. -/
inductive PF where
  | v (i : Nat)
  | n (p : PF)
  | d (p q : PF)
namespace PF
abbrev i (p q : PF) : PF := .d (.n p) q
abbrev c (p q : PF) : PF := .n (.d (.n p) (.n q))
abbrev e (p q : PF) : PF := c (i p q) (i q p)
def val (b : Nat → Bool) : PF → Bool
  | v k => b k
  | n p => !(val b p)
  | d p q => val b p || val b q
def sub (s : Nat → RF) : PF → RF
  | v k => s k
  | n p => .neg (sub s p)
  | d p q => .disj (sub s p) (sub s q)
def bound : PF → Nat
  | v k => k + 1
  | n p => bound p
  | d p q => max (bound p) (bound q)
end PF

theorem sub_ok {s : Nat → RF} (h : ∀ k, Ok G (s k)) : ∀ p : PF, Ok G (p.sub s)
  | .v k => h k
  | .n p => sub_ok h p
  | .d p q => ⟨sub_ok h p, sub_ok h q⟩

def sgn (b : Bool) (p : RF) : RF := if b then p else .neg p
theorem sgn_ok {b : Bool} {p : RF} (h : Ok G p) : Ok G (sgn b p) := by cases b <;> exact h

theorem kalmar {s : Nat → RF} (h : ∀ k, Ok G (s k)) {H : RF} (hH : Ok G H) (b : Nat → Bool) :
    ∀ p : PF, (∀ k, k < p.bound → RTrace G Ax (.disj H (sgn (b k) (s k)))) →
      RTrace G Ax (.disj H (sgn (p.val b) (p.sub s)))
  | .v k, l => l k (Nat.lt_succ_self k)
  | .n p, l => by
    have a := kalmar h hH b p l
    have hp := sub_ok h p
    show RTrace G Ax (.disj H (sgn (!(p.val b)) (.neg (p.sub s))))
    cases e : p.val b <;> rw [e] at a
    · exact a
    · exact .mp a (right dni)
  | .d p q, l => by
    have a := kalmar h hH b p fun k hk => l k (Nat.lt_of_lt_of_le hk (Nat.le_max_left _ _))
    have c := kalmar h hH b q fun k hk => l k (Nat.lt_of_lt_of_le hk (Nat.le_max_right _ _))
    have hp := sub_ok h p; have hq := sub_ok h q
    show RTrace G Ax (.disj H (sgn (p.val b || q.val b) (.disj (p.sub s) (q.sub s))))
    cases e : p.val b <;> rw [e] at a
    · cases e' : q.val b <;> rw [e'] at c
      · have n : RTrace G Ax (.disj H (.imp (.neg (p.sub s)) (.imp (.neg (q.sub s)) (.neg (.disj (p.sub s) (q.sub s)))))) :=
          .mp nor (inr hH)
        exact mpH (p := .neg (q.sub s)) c (mpH (p := .neg (p.sub s)) a n)
      · exact .mp c (right (inr hp hq))
    · exact .mp a (right (inl hp hq))

/-- The side formula that denies the first k signed letters. -/
def deny (s : Nat → RF) (b : Nat → Bool) (z : RF) : Nat → RF
  | 0 => z
  | k+1 => .disj (deny s b z k) (.neg (sgn (b k) (s k)))
theorem deny_ok {s : Nat → RF} (h : ∀ k, Ok G (s k)) {z : RF} (hz : Ok G z) (b : Nat → Bool) : ∀ k, Ok G (deny s b z k)
  | 0 => hz
  | k+1 => ⟨deny_ok h hz b k, sgn_ok (h k)⟩
theorem deny_has {s : Nat → RF} (h : ∀ k, Ok G (s k)) {z : RF} (hz : Ok G z) (b : Nat → Bool) :
    ∀ n k, k < n → RTrace G Ax (.disj (deny s b z n) (sgn (b k) (s k)))
  | n+1, k, hk => by
    have hd := deny_ok h hz b n; have hs : Ok G (sgn (b n) (s n)) := sgn_ok (h n)
    have hk' : Ok G (sgn (b k) (s k)) := sgn_ok (h k)
    by_cases e : k = n
    · subst e
      exact .mp (ident hs) (left (r := sgn (b k) (s k)) (inr (p := deny s b z k) (q := .neg (sgn (b k) (s k))) hd hs))
    · exact .mp (deny_has h hz b n k (by omega)) (left (inl (q := .neg (sgn (b n) (s n))) hd hs))
theorem deny_congr {s : Nat → RF} {z : RF} {b c : Nat → Bool} : ∀ n, (∀ k, k < n → b k = c k) → deny s b z n = deny s c z n
  | 0, _ => rfl
  | n+1, h => by show RF.disj _ _ = RF.disj _ _; rw [deny_congr n fun k hk => h k (by omega), h n (by omega)]

theorem undeny {s : Nat → RF} (h : ∀ k, Ok G (s k)) {z u : RF} (hz : Ok G z) (hu : Ok G u) :
    ∀ n, (∀ b, RTrace G Ax (.disj (deny s b z n) u)) → ∀ b, RTrace G Ax (.disj (deny s b z 0) u)
  | 0, l => l
  | n+1, l => by
    refine undeny h hz hu n fun b => ?_
    have hd := deny_ok h hz b n; have hs := h n
    have get : ∀ x : Bool, RTrace G Ax (.disj (.disj (deny s b z n) (.neg (sgn x (s n)))) u) := fun x => by
      have := l fun k => if k = n then x else b k
      have e : deny s (fun k => if k = n then x else b k) z n = deny s b z n :=
        deny_congr n fun k hk => by simp; omega
      show RTrace G Ax _
      simpa [deny, e] using this
    have t := get true; have f := get false
    have t' : RTrace G Ax (.disj (deny s b z n) (.imp (s n) u)) := .mp t (assocR hd hs hu)
    have f' : RTrace G Ax (.disj (deny s b z n) (.imp (.neg (s n)) u)) := .mp f (assocR hd hs hu)
    -- (s ⊃ u) ⊃ ((∼s ⊃ u) ⊃ u)
    have nn : RTrace G Ax (.imp (.neg (.neg (s n))) (s n)) :=
      .mp (.mp (lem hs) (right (dni (p := .neg (s n)) hs))) (.perm (q := .neg (.neg (.neg (s n)))) hs hs)
    have k1 : RTrace G Ax (.imp (.imp (.neg (s n)) u) (.disj u (s n))) := syl (q := .disj (s n) u) (left nn) (.perm hs hu)
    have k2 : RTrace G Ax (.imp (.imp (s n) u) (.imp (.disj u (s n)) (.disj u u))) := .sum hu hs hu
    have k3 : RTrace G Ax (.imp (.imp (.disj u (s n)) (.disj u u)) (.imp (.imp (.neg (s n)) u) (.disj u u))) := by
      have a : RTrace G Ax (.imp (.imp (.disj u (s n)) (.disj u u))
          (.imp (.disj (.neg (.imp (.neg (s n)) u)) (.disj u (s n))) (.disj (.neg (.imp (.neg (s n)) u)) (.disj u u)))) :=
        .sum (p := .neg (.imp (.neg (s n)) u)) (And.intro hs hu) (And.intro hu hs) (And.intro hu hu)
      refine .mp k1 (.mp a (.assoc (p := .neg (.imp (.disj u (s n)) (.disj u u))) (q := .neg (.imp (.imp (.neg (s n)) u) (.disj u (s n)))) ?_ ?_ ?_)) <;> ok
    have k4 : RTrace G Ax (.imp (.imp (.imp (.neg (s n)) u) (.disj u u)) (.imp (.imp (.neg (s n)) u) u)) :=
      right (r := .neg (.imp (.neg (s n)) u)) (.taut hu)
    exact mpH f' (.mp t' (right (syl (syl k2 k3) k4)))

/-- **Every tautology in typed formulas is derivable**, with no axioms added. -/
theorem taut {s : Nat → RF} (h : ∀ k, Ok G (s k)) (p : PF) (t : ∀ b, p.val b = true) : RTrace G Ax (p.sub s) := by
  have hz : Ok G (.neg (.imp (s 0) (s 0))) := ⟨h 0, h 0⟩
  have hp := sub_ok h p
  have a := undeny (Ax := Ax) h hz hp p.bound (fun b => by
    have k := kalmar (Ax := Ax) h (deny_ok h hz b p.bound) b p (deny_has h hz b p.bound)
    rw [t b] at k; exact k) (fun _ => true)
  exact .mp (ident (h 0)) (show RTrace G Ax (.imp (.imp (s 0) (s 0)) (p.sub s)) from a)

/-- Letters from a list, the first one repeated beyond its end. -/
def pick (z : RF) : List RF → Nat → RF
  | [], _ => z
  | p :: _, 0 => p
  | _ :: l, k+1 => pick z l k
theorem pick_ok {z : RF} (hz : Ok G z) : ∀ {l : List RF}, (∀ p ∈ l, Ok G p) → ∀ k, Ok G (pick z l k)
  | [], _, _ => hz
  | _ :: _, h, 0 => h _ (.head _)
  | _ :: _, h, k+1 => pick_ok hz (fun p hp => h p (.tail _ hp)) k

/-- The scheme `p` at the listed formulas. -/
theorem tautL (l : List RF) (p : PF) (h : ∀ q ∈ l, Ok G q) {z : RF} (hz : Ok G z) (t : ∀ b, p.val b = true) :
    RTrace G Ax (p.sub (pick z l)) := taut (pick_ok hz h) p t

/-- Decide a truth table with at most seven letters. -/
macro "table" : tactic => `(tactic| (intro b; simp only [PF.val]; cases (b 0) <;> cases (b 1) <;> cases (b 2) <;> cases (b 3) <;>
  cases (b 4) <;> cases (b 5) <;> cases (b 6) <;> rfl))
/-- Typing of the members of a list. -/
macro "oks" : tactic => `(tactic| (simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; ok))

theorem imp_trans {p q r : RF} (a : RTrace G Ax (.imp p q)) (b : RTrace G Ax (.imp q r))
    (hp : Ok G p) (hq : Ok G q) (hr : Ok G r) : RTrace G Ax (.imp p r) := syl a b
theorem iff_left {p q : RF} (hp : Ok G p) (hq : Ok G q) : RTrace G Ax (.imp (.iff p q) (.imp p q)) :=
  tautL [p, q] (.i (.e (.v 0) (.v 1)) (.i (.v 0) (.v 1))) (by oks) hp (by table)
theorem iff_right {p q : RF} (hp : Ok G p) (hq : Ok G q) : RTrace G Ax (.imp (.iff p q) (.imp q p)) :=
  tautL [p, q] (.i (.e (.v 0) (.v 1)) (.i (.v 1) (.v 0))) (by oks) hp (by table)
theorem iff_mk {p q : RF} (hp : Ok G p) (hq : Ok G q) (a : RTrace G Ax (.imp p q)) (b : RTrace G Ax (.imp q p)) :
    RTrace G Ax (.iff p q) :=
  .mp b (.mp a (tautL [p, q] (.i (.i (.v 0) (.v 1)) (.i (.i (.v 1) (.v 0)) (.e (.v 0) (.v 1)))) (by oks) hp (by table)))
theorem iff_refl {p : RF} (hp : Ok G p) : RTrace G Ax (.iff p p) := iff_mk hp hp (ident hp) (ident hp)

/-! ## 3. Names -/

/-- The name y occurs in the formula. -/
def mentions (y : Nat) : RF → Prop
  | .atom t => FV y t
  | .neg p => mentions y p
  | .disj p r => mentions y p ∨ mentions y r
  | .bind _ _ p => mentions y p

theorem act_fresh {y : Nat} {t : T} : ∀ {s d : Action}, (∀ z, z ≠ y → s.name z = d.name z) → (∀ i, s.idx i = d.idx i) →
    ¬ FV y t → act s t = act d t := by
  induction t with
  | free z => exact fun n _ f => n z f
  | bound i => exact fun _ k _ => k i
  | app f a ih jh => exact fun n k h => congrArg₂ app (ih n k fun o => h (.inl o)) (jh n k fun o => h (.inr o))
  | all a t ih =>
    intro s d n k h
    exact congrArg (T.all a) (ih (fun z e => congrArg liftT (n z e))
      (fun i => by cases i with | zero => rfl | succ j => exact congrArg liftT (k j)) h)

theorem rapply_fresh {y : Nat} {p : RF} : ∀ {s d : Action}, (∀ z, z ≠ y → s.name z = d.name z) → (∀ i, s.idx i = d.idx i) →
    ¬ mentions y p → rapply s p = rapply d p := by
  induction p with
  | atom t => exact fun n k h => congrArg RF.atom (act_fresh n k h)
  | neg _ ih => exact fun n k h => congrArg RF.neg (ih n k h)
  | disj p r ih jh =>
    intro s d n k h
    show RF.disj _ _ = RF.disj _ _
    rw [ih n k fun o => h (.inl o), jh n k fun o => h (.inr o)]
  | bind q a p ih =>
    intro s d n k h
    exact congrArg (RF.bind q a) (ih (fun z e => congrArg liftT (n z e))
      (fun i => by cases i with | zero => rfl | succ j => exact congrArg liftT (k j)) h)

/-- Closing over a name that does not occur is the lift. -/
theorem close_absent {y : Nat} {p : RF} (h : ¬ mentions y p) : rapply (closeA y) p = rshift p :=
  rapply_fresh (fun z e => by simp [closeA, weak, e]) (fun _ => rfl) h

theorem away_rf {y : Nat} {p : RF} : ∀ {s d : Action}, Away y s d → ¬ mentions y p → rapply d (rapply s p) = p := by
  induction p with
  | atom t => exact fun h f => congrArg RF.atom (away_term h f)
  | neg _ ih => exact fun h f => congrArg RF.neg (ih h f)
  | disj p r ih jh =>
    intro s d h f
    show RF.disj _ _ = RF.disj _ _
    rw [ih h fun o => f (.inl o), jh h fun o => f (.inr o)]
  | bind q a p ih => exact fun h f => congrArg (RF.bind q a) (ih (away_under h) f)

theorem close_open {y : Nat} {u : RF} (h : ¬ mentions y u) : rapply (closeA y) (rat y u) = u :=
  away_rf ⟨fun z e => by simp [openA, closeA, act, e], fun i => by cases i <;> simp [openA, closeA, act]⟩ h

theorem rtyped_apply {p : RF} : ∀ {s : Action} {B D : RCtx}, RMaps s G B D → RTyped G B p → RTyped G D (rapply s p) := by
  induction p with
  | atom t => rintro s B D h ⟨n, k⟩; exact ⟨n, rhas_act h k⟩
  | neg _ ih => exact fun h k => ih h k
  | disj _ _ ih jh => exact fun h k => ⟨ih h k.1, jh h k.2⟩
  | bind q a p ih => exact fun h k => ⟨k.1, ih (rmaps_under h a) k.2⟩

theorem open_maps {y : Nat} {a : RTy} {B : RCtx} (hy : G y = some a) : RMaps (openA (free y)) G (rpush a B) B where
  names _ _ e := .var e
  indices i b e := by
    cases i with
    | zero => cases e; exact .var hy
    | succ j => exact .idx e
theorem weak_rmaps (a : RTy) (B : RCtx) : RMaps weak G B (rpush a B) := ⟨fun _ _ e => .var e, fun _ _ e => .idx e⟩

theorem rat_ok {y : Nat} {a : RTy} {u : RF} (hy : G y = some a) (hu : RTyped G (rpush a rnil) u) : Ok G (rat y u) :=
  rtyped_apply (open_maps hy) hu
theorem shift_ok {a : RTy} {p : RF} (hp : Ok G p) : RTyped G (rpush a rnil) (rshift p) := rtyped_apply (weak_rmaps a _) hp

/-- An action that fixes every name and moves indices only to indices. -/
structure Bare (s : Action) : Prop where
  names : ∀ z, s.name z = free z
  indices : ∀ i, ∃ j, s.idx i = bound j
theorem bare_under {s : Action} (h : Bare s) : Bare (under s) where
  names z := by show liftT (s.name z) = _; rw [h.names z]; rfl
  indices i := by
    cases i with
    | zero => exact ⟨0, rfl⟩
    | succ k => obtain ⟨j, e⟩ := h.indices k; exact ⟨j+1, by show liftT (s.idx k) = _; rw [e]; rfl⟩
theorem bare_weak : Bare weak := ⟨fun _ => rfl, fun i => ⟨i+1, rfl⟩⟩
theorem fv_bare {y : Nat} {t : T} : ∀ {s : Action}, Bare s → (FV y (act s t) ↔ FV y t) := by
  induction t with
  | free z => intro s h; show FV y (s.name z) ↔ _; rw [h.names z]
  | bound i => intro s h; obtain ⟨j, e⟩ := h.indices i; show FV y (s.idx i) ↔ _; rw [e]; exact .rfl
  | app f a ih jh => exact fun h => or_congr (ih h) (jh h)
  | all a t ih => exact fun h => ih (bare_under h)
theorem mentions_bare {y : Nat} {p : RF} : ∀ {s : Action}, Bare s → (mentions y (rapply s p) ↔ mentions y p) := by
  induction p with
  | atom t => exact fun h => fv_bare h
  | neg _ ih => exact fun h => ih h
  | disj _ _ ih jh => exact fun h => or_congr (ih h) (jh h)
  | bind q a p ih => exact fun h => ih (bare_under h)
theorem mentions_lift {y : Nat} (p : RF) : mentions y (rapply (under weak) p) ↔ mentions y p := mentions_bare (bare_under bare_weak)

theorem fv_lift {y : Nat} (t : T) : FV y (liftT t) ↔ FV y t := by
  have : ∀ (t : T) (r : Nat → Nat), FV y (ren r t) ↔ FV y t := by
    intro t
    induction t with
    | free z => exact fun _ => .rfl
    | bound i => exact fun _ => .rfl
    | app f a ih jh => exact fun r => or_congr (ih r) (jh r)
    | all a t ih => exact fun r => ih _
  exact this t _
/-- An action that brings in no occurrence of the name y. -/
structure Misses (y : Nat) (s : Action) : Prop where
  names : ∀ z, FV y (s.name z) → z = y
  indices : ∀ i, ¬ FV y (s.idx i)
theorem misses_under {y : Nat} {s : Action} (h : Misses y s) : Misses y (under s) where
  names z e := h.names z ((fv_lift _).mp e)
  indices i := by
    cases i with
    | zero => exact id
    | succ j => exact fun e => h.indices j ((fv_lift _).mp e)
theorem fv_misses {y : Nat} {t : T} : ∀ {s : Action}, Misses y s → ¬ FV y t → ¬ FV y (act s t) := by
  induction t with
  | free z => exact fun h n e => n (h.names z e)
  | bound i => exact fun h _ => h.indices i
  | app f a ih jh => exact fun h n e => e.elim (ih h fun o => n (.inl o)) (jh h fun o => n (.inr o))
  | all a t ih => exact fun h n => ih (misses_under h) n
theorem mentions_misses {y : Nat} {p : RF} : ∀ {s : Action}, Misses y s → ¬ mentions y p → ¬ mentions y (rapply s p) := by
  induction p with
  | atom t => exact fun h n => fv_misses h n
  | neg _ ih => exact fun h n => ih h n
  | disj _ _ ih jh => exact fun h n e => e.elim (ih h fun o => n (.inl o)) (jh h fun o => n (.inr o))
  | bind q a p ih => exact fun h n => ih (misses_under h) n
theorem rat_fresh {x y : Nat} {p : RF} (ne : x ≠ y) (h : ¬ mentions y p) : ¬ mentions y (rat x p) :=
  mentions_misses ⟨fun _ => id, fun i => by cases i with | zero => exact ne | succ _ => exact id⟩ h

/-- A bound for the names in a formula. -/
def topT : T → Nat
  | .free y => y + 1
  | .bound _ => 0
  | .app f a => max (topT f) (topT a)
  | .all _ t => topT t
def top : RF → Nat
  | .atom t => topT t
  | .neg p => top p
  | .disj p r => max (top p) (top r)
  | .bind _ _ p => top p
theorem topT_fresh {y : Nat} : ∀ {t : T}, topT t ≤ y → ¬ FV y t
  | .free z, h => fun e => by have : z = y := e; simp [topT] at h; omega
  | .bound _, _ => id
  | .app f a, h => fun o => o.elim (topT_fresh (Nat.le_trans (Nat.le_max_left _ _) h)) (topT_fresh (Nat.le_trans (Nat.le_max_right _ _) h))
  | .all _ t, h => topT_fresh (t := t) h
theorem top_fresh {y : Nat} : ∀ {p : RF}, top p ≤ y → ¬ mentions y p
  | .atom _, h => topT_fresh h
  | .neg p, h => top_fresh (p := p) h
  | .disj _ _, h => fun o => o.elim (top_fresh (Nat.le_trans (Nat.le_max_left _ _) h)) (top_fresh (Nat.le_trans (Nat.le_max_right _ _) h))
  | .bind _ _ p, h => top_fresh (p := p) h

/-- Names of type a are available beyond every bound. -/
def Sup (G : RCtx) (a : RTy) : Prop := ∀ N, ∃ y, N ≤ y ∧ G y = some a

/-! ## 4. Quantifier rules -/

theorem gen_imp {y : Nat} {a : RTy} {C u : RF} (hy : G y = some a) (wa : WF a) (hC : Ok G C)
    (hu : RTyped G (rpush a rnil) u) (fC : ¬ mentions y C) (fu : ¬ mentions y u)
    (d : RTrace G Ax (.imp C (rat y u))) : RTrace G Ax (.imp C (.all a u)) := by
  have g := RTrace.gen hy d
  have e : rgen y a (.imp C (rat y u)) = .all a (.disj (rshift (.neg C)) u) := by
    show RF.bind univ a (.disj (.neg (rapply (closeA y) C)) (rapply (closeA y) (rat y u))) = _
    rw [close_absent fC, close_open fu]; rfl
  rw [e] at g
  exact .mp g (.dist (p := .neg C) wa hC hu)

theorem gen_all {y : Nat} {a : RTy} {u : RF} (hy : G y = some a) (fu : ¬ mentions y u)
    (d : RTrace G Ax (rat y u)) : RTrace G Ax (.all a u) := by
  have g := RTrace.gen hy d
  have e : rgen y a (rat y u) = .all a u := by
    show RF.bind univ a (rapply (closeA y) (rat y u)) = _
    rw [close_open fu]
  rwa [e] at g

theorem ex_elim {y : Nat} {a : RTy} {C u : RF} (hy : G y = some a) (wa : WF a) (hC : Ok G C)
    (hu : RTyped G (rpush a rnil) u) (fC : ¬ mentions y C) (fu : ¬ mentions y u)
    (d : RTrace G Ax (.imp (rat y u) C)) : RTrace G Ax (.imp (.ex a u) C) := by
  have hi := rat_ok hy hu
  have c : RTrace G Ax (.imp (.neg C) (rat y (.neg u))) :=
    .mp d (tautL [rat y u, C] (.i (.i (.v 0) (.v 1)) (.i (.n (.v 1)) (.n (.v 0)))) (by oks) hC (by table))
  have g := gen_imp (C := .neg C) (u := .neg u) hy wa hC hu fC fu c
  have hE : Ok G (.ex a u) := ⟨wa, hu⟩
  have hA : Ok G (.all a (.neg u)) := ⟨wa, hu⟩
  exact .mp (.exDef wa hu) (.mp g (tautL [.ex a u, .all a (.neg u), C]
    (.i (.i (.n (.v 2)) (.v 1)) (.i (.i (.v 0) (.n (.v 1))) (.i (.v 0) (.v 2)))) (by oks) hC (by table)))

/-- Two instances at once. -/
abbrev rat2 (x y : Nat) (u : RF) : RF := rat y (rapply (under (openA (free x))) u)
theorem inst2 {x y : Nat} {a b : RTy} {u : RF} (hx : G x = some a) (hy : G y = some b) (wa : WF a) (wb : WF b)
    (hu : RTyped G (rpush b (rpush a rnil)) u) : RTrace G Ax (.imp (.all a (.all b u)) (rat2 x y u)) := by
  have hv : RTyped G (rpush b rnil) (rapply (under (openA (free x))) u) := rtyped_apply (rmaps_under (open_maps hx) b) hu
  exact imp_trans (q := .all b (rapply (under (openA (free x))) u)) (.inst (u := .all b u) hx ⟨wb, hu⟩) (.inst hy hv)
    ⟨wa, wb, hu⟩ ⟨wb, hv⟩ (rat_ok hy hv)

end M3

#print axioms M3.syl
#print axioms M3.ident
#print axioms M3.lem
#print axioms M3.dni
#print axioms M3.right
#print axioms M3.left
#print axioms M3.orMap
#print axioms M3.inl
#print axioms M3.inr
#print axioms M3.orElim
#print axioms M3.assocR
#print axioms M3.assocL
#print axioms M3.mpH
#print axioms M3.nor
#print axioms M3.sub_ok
#print axioms M3.sgn_ok
#print axioms M3.kalmar
#print axioms M3.deny_ok
#print axioms M3.deny_has
#print axioms M3.deny_congr
#print axioms M3.undeny
#print axioms M3.taut
#print axioms M3.pick_ok
#print axioms M3.tautL
#print axioms M3.imp_trans
#print axioms M3.iff_left
#print axioms M3.iff_right
#print axioms M3.iff_mk
#print axioms M3.iff_refl
#print axioms M3.act_fresh
#print axioms M3.rapply_fresh
#print axioms M3.close_absent
#print axioms M3.away_rf
#print axioms M3.close_open
#print axioms M3.rtyped_apply
#print axioms M3.open_maps
#print axioms M3.weak_rmaps
#print axioms M3.rat_ok
#print axioms M3.shift_ok
#print axioms M3.bare_under
#print axioms M3.bare_weak
#print axioms M3.fv_bare
#print axioms M3.mentions_bare
#print axioms M3.mentions_lift
#print axioms M3.fv_lift
#print axioms M3.misses_under
#print axioms M3.fv_misses
#print axioms M3.mentions_misses
#print axioms M3.rat_fresh
#print axioms M3.topT_fresh
#print axioms M3.top_fresh
#print axioms M3.gen_imp
#print axioms M3.gen_all
#print axioms M3.ex_elim
#print axioms M3.inst2
