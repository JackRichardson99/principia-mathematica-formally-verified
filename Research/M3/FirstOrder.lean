import Research.M3.Star13Strength
import Research.M3.HigherArity
import Research.M3.Embedding
import Research.M2.Star12Boundary
/-
CC-061 · What the axioms add, and to which statements.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

Three relations are kept apart.
* Embedding   : derivations of M2's fragment become derivations of M3 (`embed`).
* Soundness   : a theorem of M3 is true in the models concerned (`r_sound`).
* Conservativity: a theorem of the larger system *that belongs to the language of
  the smaller* is a theorem of the smaller.

`FO` marks the first-order formulas: every apparent variable is an individual,
every name an individual or a function of individuals, of any order.

* `fo_complete`      A0, with neither comprehension nor reducibility, proves every
                     first-order formula true in all full models. (Henkin's
                     construction; the names of the context serve as witnesses.)
* `fo_conservative`  Hence comprehension and reducibility, at all arities and
                     orders, prove no first-order formula that A0 does not prove.
* `not_conservative` With an apparent function variable this fails already for
                     comprehension.
* `not_conservative_M2`, `symmetry_not_in_M2`
                     So A proves statements of the embedded language of M2 that
                     `GTrace` does not prove. A is not conservative over M2.
For first-order formulas and `GTrace` see `FirstOrderM2`.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec M2.SectionB.G911X
open T F Q

variable {G : RCtx} {Ax : RF → Prop}

/-! ## 1. First-order formulas -/

def FOTy : RTy → Prop
  | .ind => True
  | .pred as _ => AllInd as
def IndB : RF → Prop
  | .atom _ => True
  | .neg p => IndB p
  | .disj p r => IndB p ∧ IndB r
  | .bind _ a p => a = .ind ∧ IndB p
structure FO (G : RCtx) (p : RF) : Prop where
  binders : IndB p
  names : ∀ y a, mentions y p → G y = some a → FOTy a

theorem indB_apply {p : RF} : ∀ {s : Action}, IndB p → IndB (rapply s p) := by
  induction p with
  | atom => exact fun h => h
  | neg _ ih => exact fun h => ih h
  | disj _ _ ih jh => exact fun h => ⟨ih h.1, jh h.2⟩
  | bind _ _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
theorem fo_rat {p : RF} {y : Nat} (hy : G y = some .ind) (h : FO G p) : FO G (rat y p) :=
  ⟨indB_apply h.binders, fun z a m e => by
    by_cases c : y = z
    · subst c; rw [hy] at e; cases e; trivial
    · exact h.names z a (Classical.byContradiction fun n => rat_fresh c n m) e⟩
theorem fo_neg {p : RF} (h : FO G p) : FO G (.neg p) := ⟨h.binders, h.names⟩
theorem fo_left {p q : RF} (h : FO G (.disj p q)) : FO G p := ⟨h.binders.1, fun y a m => h.names y a (.inl m)⟩
theorem fo_right {p q : RF} (h : FO G (.disj p q)) : FO G q := ⟨h.binders.2, fun y a m => h.names y a (.inr m)⟩
theorem fo_body {k : Q} {p : RF} (h : FO G (.bind k .ind p)) : FO G p := ⟨h.binders.2, h.names⟩

def rsize : RF → Nat
  | .atom _ => 0
  | .neg p => rsize p + 1
  | .disj p r => rsize p + rsize r + 1
  | .bind _ _ p => rsize p + 1
theorem rsize_apply {p : RF} : ∀ {s : Action}, rsize (rapply s p) = rsize p := by
  induction p with
  | atom => exact rfl
  | neg _ ih => intro s; show _ + 1 = _; rw [ih]; rfl
  | disj _ _ ih jh => intro s; show _ + _ + 1 = _; rw [ih, jh]; rfl
  | bind _ _ _ ih => intro s; show _ + 1 = _; rw [ih]; rfl

/-! ## 2. The formulas can be listed -/

def pr (x m : Nat) : Nat := 2^x * (2*m+1)
theorem pr_inj {x m y n : Nat} (h : pr x m = pr y n) : x = y ∧ m = n := pow_odd h
def codeT : T → Nat
  | .free y => pr 0 y
  | .bound i => pr 1 i
  | .app f u => pr 2 (pr (codeT f) (codeT u))
  | .all _ _ => 0
def codeR : RF → Nat
  | .atom t => pr 0 (codeT t)
  | .neg p => pr 1 (codeR p)
  | .disj p r => pr 2 (pr (codeR p) (codeR r))
  | .bind .univ _ p => pr 3 (codeR p)
  | .bind .exist _ p => pr 4 (codeR p)
theorem codeT_inj {B : RCtx} {t : T} {a : RTy} (h : RHas G B t a) : ∀ {D : RCtx} {u : T} {b : RTy}, RHas G D u b → codeT t = codeT u → t = u := by
  induction h with
  | var _ => intro D u b k e; cases k <;> have e := pr_inj e <;> first | exact congrArg free e.2 | exact absurd e.1 (by decide)
  | idx _ => intro D u b k e; cases k <;> have e := pr_inj e <;> first | exact congrArg bound e.2 | exact absurd e.1 (by decide)
  | ap _ _ ih jh =>
    intro D u b k e
    cases k with
    | var _ => exact absurd (pr_inj e).1 (by decide)
    | idx _ => exact absurd (pr_inj e).1 (by decide)
    | ap k1 k2 => have e := pr_inj (pr_inj e).2; rw [ih k1 e.1, jh k2 e.2]
theorem codeR_inj {p : RF} : ∀ {B D : RCtx} {r : RF}, RTyped G B p → IndB p → RTyped G D r → IndB r → codeR p = codeR r → p = r := by
  induction p with
  | atom t =>
    rintro B D r ⟨n, h⟩ _ k _ e
    cases r with
    | atom u => obtain ⟨m, k⟩ := k; rw [codeT_inj h k (pr_inj e).2]
    | neg => exact absurd (pr_inj e).1 (by decide)
    | disj => exact absurd (pr_inj e).1 (by decide)
    | bind q => cases q <;> exact absurd (pr_inj e).1 (by decide)
  | neg p ih =>
    intro B D r h i k j e
    cases r with
    | neg r => exact congrArg RF.neg (ih (r := r) h i k j (pr_inj e).2)
    | atom => exact absurd (pr_inj e).1 (by decide)
    | disj => exact absurd (pr_inj e).1 (by decide)
    | bind q => cases q <;> exact absurd (pr_inj e).1 (by decide)
  | disj p q ih jh =>
    intro B D r h i k j e
    cases r with
    | disj r s => have e := pr_inj (pr_inj e).2; rw [ih h.1 i.1 k.1 j.1 e.1, jh h.2 i.2 k.2 j.2 e.2]
    | atom => exact absurd (pr_inj e).1 (by decide)
    | neg => exact absurd (pr_inj e).1 (by decide)
    | bind q => cases q <;> exact absurd (pr_inj e).1 (by decide)
  | bind q a p ih =>
    intro B D r h i k j e
    cases r with
    | bind q' b r =>
      have := i.1; have := j.1; subst a; subst b
      cases q <;> cases q' <;> have e := pr_inj e <;> first | exact absurd e.1 (by decide) | rw [ih h.2 i.2 k.2 j.2 e.2]
    | atom => cases q <;> exact absurd (pr_inj e).1 (by decide)
    | neg => cases q <;> exact absurd (pr_inj e).1 (by decide)
    | disj => cases q <;> exact absurd (pr_inj e).1 (by decide)

/-! ## 3. Consistent formulas, and how to extend them -/

/-- γ is typed and not refutable. -/
structure Con (G : RCtx) (Ax : RF → Prop) (γ : RF) : Prop where
  ok : Ok G γ
  con : ¬ RTrace G Ax (.neg γ)

section Extend
variable {γ p : RF}

theorem con_split (h : Con G Ax γ) (op : Ok G p) : Con G Ax (.conj γ p) ∨ Con G Ax (.conj γ (.neg p)) := by
  have oγ := h.ok
  refine Classical.byContradiction fun n => ?_
  have a : RTrace G Ax (.neg (.conj γ p)) := Classical.byContradiction fun k => n (.inl ⟨⟨oγ, op⟩, k⟩)
  have b : RTrace G Ax (.neg (.conj γ (.neg p))) := Classical.byContradiction fun k => n (.inr ⟨⟨oγ, op⟩, k⟩)
  exact h.con (.mp b (.mp a (tautL [γ, p] (.i (.n (.c (.v 0) (.v 1))) (.i (.n (.c (.v 0) (.n (.v 1)))) (.n (.v 0)))) (by oks) oγ (by table))))
theorem conj_left (oγ : Ok G γ) (op : Ok G p) : RTrace G Ax (.imp (.conj γ p) γ) :=
  tautL [γ, p] (.i (.c (.v 0) (.v 1)) (.v 0)) (by oks) oγ (by table)
theorem conj_right (oγ : Ok G γ) (op : Ok G p) : RTrace G Ax (.imp (.conj γ p) p) :=
  tautL [γ, p] (.i (.c (.v 0) (.v 1)) (.v 1)) (by oks) oγ (by table)

/-- A witness for an existential formula. -/
theorem con_ex (h : Con G Ax γ) {q : RF} {y : Nat} (hy : G y = some .ind) (tq : RTyped G (rpush .ind rnil) q) (d : RTrace G Ax (.imp γ (.ex .ind q)))
    (fg : ¬ mentions y γ) (fq : ¬ mentions y q) : Con G Ax (.conj γ (rat y q)) := by
  have oγ := h.ok
  have oq := rat_ok hy tq
  have oe : Ok G (.ex .ind q) := ⟨trivial, tq⟩
  refine ⟨⟨oγ, oq⟩, fun k => h.con ?_⟩
  have e : RTrace G Ax (.imp (.ex .ind q) (.neg γ)) := ex_elim hy trivial (show Ok G (.neg γ) from oγ) tq fg fq
    (.mp k (tautL [γ, rat y q] (.i (.n (.c (.v 0) (.v 1))) (.i (.v 1) (.n (.v 0)))) (by oks) oγ (by table)))
  exact .mp e (.mp d (tautL [γ, .ex .ind q] (.i (.i (.v 0) (.v 1)) (.i (.i (.v 1) (.n (.v 0))) (.n (.v 0)))) (by oks) oγ (by table)))
/-- A counterexample for a universal formula that is denied. -/
theorem con_all (h : Con G Ax γ) {q : RF} {y : Nat} (hy : G y = some .ind) (tq : RTyped G (rpush .ind rnil) q) (d : RTrace G Ax (.imp γ (.neg (.all .ind q))))
    (fg : ¬ mentions y γ) (fq : ¬ mentions y q) : Con G Ax (.conj γ (.neg (rat y q))) := by
  have oγ := h.ok
  have oq := rat_ok hy tq
  have oe : Ok G (.all .ind q) := ⟨trivial, tq⟩
  refine ⟨⟨oγ, oq⟩, fun k => h.con ?_⟩
  have e : RTrace G Ax (.imp γ (.all .ind q)) := gen_imp hy trivial oγ tq fg fq
    (.mp k (tautL [γ, rat y q] (.i (.n (.c (.v 0) (.n (.v 1)))) (.i (.v 0) (.v 1))) (by oks) oγ (by table)))
  exact .mp e (.mp d (tautL [γ, .all .ind q] (.i (.i (.v 0) (.n (.v 1))) (.i (.i (.v 0) (.v 1)) (.n (.v 0)))) (by oks) oγ (by table)))
end Extend

/-- δ settles p, with witnesses. -/
structure Settles (G : RCtx) (Ax : RF → Prop) (δ p : RF) : Prop where
  either : RTrace G Ax (.imp δ p) ∨ RTrace G Ax (.imp δ (.neg p))
  ex : ∀ q, p = .ex .ind q → RTrace G Ax (.imp δ p) → ∃ y, G y = some .ind ∧ RTrace G Ax (.imp δ (rat y q))
  all : ∀ q, p = .all .ind q → RTrace G Ax (.imp δ (.neg p)) → ∃ y, G y = some .ind ∧ RTrace G Ax (.imp δ (.neg (rat y q)))

theorem not_both {δ p : RF} (h : Con G Ax δ) (op : Ok G p) (a : RTrace G Ax (.imp δ p)) (b : RTrace G Ax (.imp δ (.neg p))) : False := by
  have oγ := h.ok
  exact h.con (.mp b (.mp a (tautL [δ, p] (.i (.i (.v 0) (.v 1)) (.i (.i (.v 0) (.n (.v 1))) (.n (.v 0)))) (by oks) oγ (by table))))

theorem extend (si : Sup G .ind) {γ p : RF} (h : Con G Ax γ) (op : Ok G p) :
    ∃ δ, Con G Ax δ ∧ RTrace G Ax (.imp δ γ) ∧ Settles G Ax δ p := by
  have oγ := h.ok
  obtain ⟨y, y1, hy⟩ := si (top γ + top p)
  have fg : ¬ mentions y γ := top_fresh (by omega)
  have fp : ¬ mentions y p := top_fresh (by omega)
  rcases con_split h op with c | c
  · have l := conj_left (Ax := Ax) oγ op
    have r := conj_right (Ax := Ax) oγ op
    by_cases e : ∃ q, p = .ex .ind q
    · obtain ⟨q, e⟩ := e; subst e
      have oq := rat_ok hy op.2
      have k := con_ex c hy op.2 r (fun m => by simp only [mentions] at m; exact m.elim fg fp) fp
      have l' := conj_left (Ax := Ax) c.ok oq
      refine ⟨_, k, imp_trans l' l k.ok c.ok oγ, .inl (imp_trans l' r k.ok c.ok op), fun q' e _ => ?_, fun _ e => by cases e⟩
      cases e; exact ⟨y, hy, conj_right c.ok oq⟩
    · exact ⟨_, c, l, .inl r, fun q k => absurd ⟨q, k⟩ e, fun _ _ k => (not_both c op r k).elim⟩
  · have on : Ok G (.neg p) := op
    have l := conj_left (Ax := Ax) oγ on
    have r := conj_right (Ax := Ax) oγ on
    by_cases e : ∃ q, p = .all .ind q
    · obtain ⟨q, e⟩ := e; subst e
      have oq := rat_ok hy op.2
      have k := con_all c hy op.2 r (fun m => by simp only [mentions] at m; exact m.elim fg fp) fp
      have l' := conj_left (Ax := Ax) c.ok (p := .neg (rat y q)) oq
      refine ⟨_, k, imp_trans l' l k.ok c.ok oγ, .inr (imp_trans l' r k.ok c.ok on), (fun _ e => by cases e), fun q' e _ => ?_⟩
      cases e; exact ⟨y, hy, conj_right c.ok (p := .neg (rat y q)) oq⟩
    · exact ⟨_, c, l, .inr r, fun _ _ k => (not_both c op k r).elim, fun q k => absurd ⟨q, k⟩ e⟩

/-! ## 4. A complete theory with witnesses -/

/-- What the construction delivers. -/
structure Henkin (G : RCtx) (𝒯 : RF → Prop) : Prop where
  neg : ∀ p, Ok G p → FO G p → (𝒯 (.neg p) ↔ ¬ 𝒯 p)
  disj : ∀ p r, Ok G (.disj p r) → FO G (.disj p r) → (𝒯 (.disj p r) ↔ 𝒯 p ∨ 𝒯 r)
  all : ∀ q, Ok G (.all .ind q) → FO G (.all .ind q) → (𝒯 (.all .ind q) ↔ ∀ y, G y = some .ind → 𝒯 (rat y q))
  ex : ∀ q, Ok G (.ex .ind q) → FO G (.ex .ind q) → (𝒯 (.ex .ind q) ↔ ∃ y, G y = some .ind ∧ 𝒯 (rat y q))

open Classical in
theorem henkin (si : Sup G .ind) {γ : RF} (h : Con G Ax γ) : ∃ 𝒯 : RF → Prop, Henkin G 𝒯 ∧ 𝒯 γ := by
  -- the n-th formula
  let P : Nat → RF := fun n => if e : ∃ p, Ok G p ∧ FO G p ∧ codeR p = n then e.choose else .neg γ
  have okP : ∀ n, Ok G (P n) := fun n => by
    show Ok G (if e : _ then _ else _)
    split
    · rename_i e; exact e.choose_spec.1
    · exact h.ok
  have hit : ∀ p, Ok G p → FO G p → P (codeR p) = p := fun p o f => by
    have e : ∃ r, Ok G r ∧ FO G r ∧ codeR r = codeR p := ⟨p, o, f, rfl⟩
    show (if e : _ then _ else _) = _
    rw [dite_eq_left e]
    exact codeR_inj e.choose_spec.1 e.choose_spec.2.1.binders o f.binders e.choose_spec.2.2
  let S := {δ : RF // Con G Ax δ}
  let next : Nat → S → S := fun n δ => ⟨(extend si δ.2 (okP n)).choose, (extend si δ.2 (okP n)).choose_spec.1⟩
  let c : Nat → S := fun n => Nat.rec ⟨γ, h⟩ (fun n δ => next n δ) n
  have step : ∀ n, RTrace G Ax (.imp (c (n+1)).1 (c n).1) ∧ Settles G Ax (c (n+1)).1 (P n) := fun n => (extend si (c n).2 (okP n)).choose_spec.2
  have mono : ∀ n k, RTrace G Ax (.imp (c (n+k)).1 (c n).1) := fun n k => by
    induction k with
    | zero => exact ident (c n).2.ok
    | succ k ih => exact imp_trans (step (n+k)).1 ih (c (n+k+1)).2.ok (c (n+k)).2.ok (c n).2.ok
  let 𝒯 : RF → Prop := fun p => ∃ n, RTrace G Ax (.imp (c n).1 p)
  have up : ∀ {p}, Ok G p → ∀ {n}, RTrace G Ax (.imp (c n).1 p) → ∀ k, RTrace G Ax (.imp (c (n+k)).1 p) := fun o _ d k =>
    imp_trans (mono _ k) d (c _).2.ok (c _).2.ok o
  have two : ∀ {p q}, Ok G p → Ok G q → 𝒯 p → 𝒯 q → ∃ n, RTrace G Ax (.imp (c n).1 p) ∧ RTrace G Ax (.imp (c n).1 q) := fun op oq ⟨n, d⟩ ⟨m, e⟩ =>
    ⟨n+m, up op d m, Nat.add_comm m n ▸ up oq e n⟩
  have clash : ∀ {p}, Ok G p → 𝒯 p → 𝒯 (.neg p) → False := fun {p} o a b => by
    obtain ⟨n, d, e⟩ := two o (show Ok G (.neg p) from o) a b
    exact not_both (c n).2 o d e
  have settle : ∀ p, Ok G p → FO G p → ∃ n, Settles G Ax (c n).1 p := fun p o f => ⟨codeR p + 1, by have := (step (codeR p)).2; rwa [hit p o f] at this⟩
  have total : ∀ p, Ok G p → FO G p → 𝒯 p ∨ 𝒯 (.neg p) := fun p o f => by
    obtain ⟨n, s⟩ := settle p o f; exact s.either.imp (⟨n, ·⟩) (⟨n, ·⟩)
  have weaken : ∀ {p q}, Ok G p → Ok G q → RTrace G Ax (.imp p q) → 𝒯 p → 𝒯 q := fun op oq d ⟨n, e⟩ => ⟨n, imp_trans e d (c n).2.ok op oq⟩
  refine ⟨𝒯, ⟨?_, ?_, ?_, ?_⟩, 0, ident h.ok⟩
  · exact fun p o f => ⟨fun a b => clash o b a, fun n => (total p o f).resolve_left n⟩
  · intro p r o f
    have op : Ok G p := o.1
    have oq : Ok G r := o.2
    constructor
    · intro a
      refine Classical.byContradiction fun n => ?_
      have np := (total p op (fo_left f)).resolve_left fun k => n (.inl k)
      have nr := (total r oq (fo_right f)).resolve_left fun k => n (.inr k)
      obtain ⟨m, d, e⟩ := two (p := .neg p) (q := .neg r) op oq np nr
      have oγ := (c m).2.ok
      refine clash o a ⟨m, .mp e (.mp d (tautL [(c m).1, p, r] (.i (.i (.v 0) (.n (.v 1))) (.i (.i (.v 0) (.n (.v 2))) (.i (.v 0) (.n (.d (.v 1) (.v 2))))))
        (by oks) oγ (by table)))⟩
    · exact fun a => a.elim (weaken op o (tautL [p, r] (.i (.v 0) (.d (.v 0) (.v 1))) (by oks) op (by table)))
        (weaken oq o (tautL [p, r] (.i (.v 1) (.d (.v 0) (.v 1))) (by oks) op (by table)))
  · intro q o f
    constructor
    · exact fun a y hy => weaken o (rat_ok hy o.2) (.inst hy o.2) a
    · intro a
      obtain ⟨n, s⟩ := settle _ o f
      refine s.either.elim (⟨n, ·⟩) fun d => ?_
      obtain ⟨y, hy, e⟩ := s.all q rfl d
      exact (clash (rat_ok hy o.2) (a y hy) ⟨n, e⟩).elim
  · intro q o f
    constructor
    · intro a
      obtain ⟨n, s⟩ := settle _ o f
      rcases s.either with d | d
      · obtain ⟨y, hy, e⟩ := s.ex q rfl d; exact ⟨y, hy, n, e⟩
      · exact (clash o a ⟨n, d⟩).elim
    · exact fun ⟨y, hy, a⟩ => weaken (rat_ok hy o.2) o (.exI hy o.2) a

/-! ## 5. The model made of names -/

/-- Individuals are the names of individuals. -/
abbrev Nm (G : RCtx) : Type := {y : Nat // G y = some .ind}

/-- The function that a term denotes. -/
def den (𝒯 : RF → Prop) (d : Nm G) : (as : Args) → T → Dom (Nm G) (eraseA as)
  | .nil, t => (𝒯 (.atom t) : Prop)
  | .cons .ind r, t => fun y : Nm G => den 𝒯 d r (app t (free y.1))
  | .cons (.pred _ _) r, _ => fun _ => dom_default d (eraseA r)
def denN (𝒯 : RF → Prop) (d : Nm G) (y : Nat) : (a : RTy) → G y = some a → Dom (Nm G) (erase a)
  | .ind, h => (⟨y, h⟩ : Nm G)
  | .pred as _, _ => den 𝒯 d as (free y)
open Classical in
noncomputable def σN (G : RCtx) (𝒯 : RF → Prop) (d : Nm G) (y : Nat) : TV (Nm G) :=
  if h : ∃ a, G y = some a then some ⟨erase h.choose, denN 𝒯 d y h.choose h.choose_spec⟩ else none
theorem σN_some {𝒯 : RF → Prop} {d : Nm G} {y : Nat} {a : RTy} (h : G y = some a) : σN G 𝒯 d y = some ⟨erase a, denN 𝒯 d y a h⟩ := by
  have e : ∃ a, G y = some a := ⟨a, h⟩
  have : ∀ b (k : G y = some b), (some ⟨erase b, denN 𝒯 d y b k⟩ : TV (Nm G)) = some ⟨erase a, denN 𝒯 d y a h⟩ := fun b k => by
    have q : b = a := Option.some.inj (k.symm.trans h)
    subst q; rfl
  rw [σN, dite_eq_left e]; exact this _ e.choose_spec
theorem σN_model (𝒯 : RF → Prop) (d : Nm G) : RMod Full G (σN G 𝒯 d) := fun _ _ h => ⟨_, trivial, σN_some h⟩

/-- A closed first-order term denotes what `den` says. -/
theorem den_term {𝒯 : RF → Prop} {d : Nm G} (ρ : Nat → TV (Nm G)) {t : T} : ∀ {a : RTy}, RHas G rnil t a → (∀ y b, FV y t → G y = some b → FOTy b) →
    (a = .ind ∧ ∃ y, t = free y ∧ G y = some .ind) ∨ ∃ as n, a = .pred as n ∧ AllInd as ∧ tev (σN G 𝒯 d) t ρ = some ⟨eraseA as, den 𝒯 d as t⟩ := by
  induction t with
  | free y =>
    intro a h f
    cases h with | var h =>
      cases a with
      | ind => exact .inl ⟨rfl, y, rfl, h⟩
      | pred as n => exact .inr ⟨as, n, rfl, f y _ rfl h, σN_some h⟩
  | bound i => intro a h _; cases h with | idx h => cases h
  | app t u ih jh =>
    intro a h f
    cases h with | @ap _ _ b r n h k =>
      rcases ih h (fun y b m => f y b (.inl m)) with ⟨e, _⟩ | ⟨as, m, e, i, v⟩
      · cases e
      · cases e
        cases b with
        | pred _ _ => exact absurd i id
        | ind =>
          rcases jh k (fun y b m => f y b (.inr m)) with ⟨_, y, e, hy⟩ | ⟨_, _, e, _⟩
          · subst e
            refine .inr ⟨r, n, rfl, i, ?_⟩
            show tapp (tev _ t ρ) (σN G 𝒯 d y) = _
            rw [v, σN_some hy]; exact tapp_same (a := .ind) (b := eraseA r) _ _
          · cases e
  | all _ _ _ => intro a h _; cases h

theorem truth {𝒯 : RF → Prop} (H : Henkin G 𝒯) (d : Nm G) (ρ : Nat → TV (Nm G)) : ∀ n p, rsize p ≤ n → Ok G p → FO G p → (sat Full (σN G 𝒯 d) p ρ ↔ 𝒯 p) := by
  intro n
  induction n with
  | zero =>
    intro p l o f
    cases p with
    | atom t =>
      obtain ⟨n, h⟩ := o
      rcases den_term (𝒯 := 𝒯) (d := d) ρ h f.names with ⟨e, _⟩ | ⟨as, m, e, _, v⟩
      · cases e
      · cases e
        show taccepts (tev _ t ρ) ↔ _
        rw [v]; exact Iff.rfl
    | _ => simp only [rsize] at l; omega
  | succ n ih =>
    intro p l o f
    cases p with
    | atom t => exact ih _ (Nat.zero_le _) o f
    | neg p => exact (not_congr (ih p (by simp only [rsize] at l; omega) o ⟨f.binders, f.names⟩)).trans (H.neg p o ⟨f.binders, f.names⟩).symm
    | disj p r =>
      have l : rsize p + rsize r + 1 ≤ n + 1 := l
      exact (or_congr (ih p (by omega) o.1 (fo_left f)) (ih r (by omega) o.2 (fo_right f))).trans (H.disj p r o f).symm
    | bind k a p =>
      have e : a = .ind := f.binders.1
      subst e
      have at' : ∀ y (hy : G y = some .ind), sat Full (σN G 𝒯 d) p (tcons (some ⟨.ind, (⟨y, hy⟩ : Nm G)⟩) ρ) ↔ 𝒯 (rat y p) := fun y hy => by
        have := sat_open (S := Full) (σN G 𝒯 d) ρ y p
        rw [σN_some hy] at this
        exact this.symm.trans (ih _ (by rw [rsize_apply]; exact Nat.le_of_succ_le_succ l) (rat_ok hy o.2) (fo_rat hy (fo_body f)))
      cases k with
      | univ => exact Iff.trans ⟨fun h y hy => (at' y hy).mp (h ⟨y, hy⟩ trivial), fun h v _ => (at' v.1 v.2).mpr (h v.1 v.2)⟩ (H.all p o f).symm
      | exist => exact Iff.trans ⟨fun ⟨v, _, h⟩ => ⟨v.1, v.2, (at' v.1 v.2).mp h⟩, fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, trivial, (at' y hy).mpr h⟩⟩ (H.ex p o f).symm

/-! ## 6. Completeness and conservativity -/

/-- **A0 is complete for first-order formulas.** One model, made of the names of
    the context, suffices to refute any that it does not prove. -/
theorem fo_complete (si : Sup G .ind) {u : RF} (o : Ok G u) (f : FO G u) (v : Holds (α := Nm G) Full G u) : RTrace G Ax u := by
  refine Classical.byContradiction fun n => ?_
  have c : Con G Ax (.neg u) := ⟨o, fun k => n (.mp k (tautL [u] (.i (.n (.n (.v 0))) (.v 0)) (by oks) o (by table)))⟩
  obtain ⟨𝒯, H, t⟩ := henkin si c
  obtain ⟨y, _, hy⟩ := si 0
  have := (truth H ⟨y, hy⟩ (fun _ => none) _ _ (Nat.le_refl _) (show Ok G (.neg u) from o) (fo_neg f)).mpr t
  exact this (v _ (σN_model 𝒯 _) _)

/-- All the principles considered: comprehension and reducibility at every arity,
    type and order. -/
abbrev AllAx (G : RCtx) : RF → Prop := Or' (CompN G) (RedN G)
theorem all_full {α : Type} : ∀ u, AllAx G u → Holds (Full (α := α)) G u := fun u h => h.elim (full_compN u) (full_redN u)

theorem all_typed (hG : WFC G) : ∀ u, AllAx G u → Ok G u := by
  rintro u (h | h)
  · cases h with
    | @mk as n p h =>
      have a : RTyped G (pushN as (rpush (.pred as n) rnil)) (rapply (undN (lenA as) weak) p) := undN_typed as (weak_rmaps _ _) h.ty
      have b : RTyped G (pushN as (rpush (.pred as n) rnil)) (.atom (sp (lenA as) (bound (lenA as)))) := ⟨n, sp_has as (.idx (pushN_at as _ 0))⟩
      exact ⟨h.wf, allN_typed h.wf.1 ⟨⟨a, b⟩, b, a⟩⟩
  · cases h with
    | @mk as y n hy =>
      have w := hG _ _ hy
      have a : RTyped G (pushN as (rpush (.pred as (maxOrder as + 1)) rnil)) (.atom (sp (lenA as) (free y))) := ⟨n, sp_has as (.var hy)⟩
      have b : RTyped G (pushN as (rpush (.pred as (maxOrder as + 1)) rnil)) (.atom (sp (lenA as) (bound (lenA as)))) := ⟨_, sp_has as (.idx (pushN_at as _ 0))⟩
      exact ⟨⟨w.1, Nat.lt_succ_self _⟩, allN_typed w.1 ⟨⟨a, b⟩, b, a⟩⟩

/-- **Conservativity for first-order formulas.** -/
theorem fo_conservative (hG : WFC G) (si : Sup G .ind) {u : RF} (f : FO G u) (d : RTrace G (AllAx G) u) : RTrace G None' u :=
  fo_complete si (trace_ok hG (all_typed hG) d) f
    (r_sound all_full d)

/-! ## 7. Where conservativity fails -/

/-- Symmetry of identity is not first-order, and A proves it while A0 does not.
    The restriction to first-order formulas cannot be dropped. -/
theorem not_conservative (hp : Sup G (one .ind 1)) {x y : Nat} (hx : G x = some .ind) (hy : G y = some .ind) (ne : x ≠ y) :
    RTrace G (ThA G) (.imp (ident' .ind x y) (ident' .ind y x)) ∧ ¬ RTrace G None' (.imp (ident' .ind x y) (ident' .ind y x)) ∧
    ¬ FO G (.imp (ident' .ind x y) (ident' .ind y x)) :=
  ⟨star13_16 (show WF .ind from trivial) hp hx hy, star13_16_needs_comprehension hx hy ne, fun f => by cases f.binders.1.1⟩

/-- **A is not conservative over M2.** Comprehension at ∼Px lies in the embedded
    language; its M2 original is not a theorem of `GTrace`. -/
theorem not_conservative_M2 : Frag (Star12.shadow (.neg (Star12.Pn 1))) ∧
    RTrace (upC Star12.ctxC) (ThA (upC Star12.ctxC)) (lift (Star12.shadow (.neg (Star12.Pn 1)))) ∧
    ¬ GTrace Star12.ctxC (Star12.shadow (.neg (Star12.Pn 1))) := by
  refine ⟨⟨.inr ⟨rfl, trivial⟩, .inl rfl, ?_⟩, ?_, Star12.shadow_compound_not_derivable⟩
  · exact ⟨⟨⟨trivial, trivial⟩, trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩
  · have h1 : upC Star12.ctxC 1 = some (one .ind 1) := rfl
    have a : Admissible (upC Star12.ctxC) .ind 1 notP := ⟨⟨⟨trivial, trivial⟩, by decide⟩, ⟨1, .ap (.var h1) (.idx rfl)⟩, by
      show max (look (upC Star12.ctxC) 1) (order .ind) ≤ 1
      rw [look_some h1]; decide⟩
    exact .ax (.inl (.inl (.mk a)))

/-- x = y in M2, with a simply typed function variable. -/
abbrev idF (x y : Nat) : F := .bind univ Star12.pT (impliesF (.atom (app (bound 0) (free x))) (.atom (app (bound 0) (free y))))
/-- Functions of individuals that hold of `true` if of `false`. -/
def RUp : Part Bool
  | .arr .ind .prop, v => (v : Bool → Prop) false → (v : Bool → Prop) true
  | _, _ => True
theorem rup_nonempty : Nonempty' RUp
  | .ind => ⟨true, trivial⟩
  | .prop => ⟨True, trivial⟩
  | .arr .ind .prop => ⟨fun _ => True, fun _ => trivial⟩
  | .arr .ind .ind => ⟨dom_default true _, trivial⟩
  | .arr .ind (.arr a b) => ⟨dom_default true (.arr .ind (.arr a b)), trivial⟩
  | .arr .prop b => ⟨dom_default true (.arr .prop b), trivial⟩
  | .arr (.arr a c) b => ⟨dom_default true (.arr (.arr a c) b), trivial⟩
def ctxI2 : Ctx := fun _ => some .ind
def σI2 : Nat → TV Bool := fun n => some ⟨.ind, (decide (n ≠ 0) : Bool)⟩
/-- `GTrace` does not prove x = y .⊃. y = x under the definition of ∗13·01. -/
theorem symmetry_not_in_M2 : ¬ GTrace ctxI2 (impliesF (idF 0 1) (idF 1 0)) := fun d => by
  have h := r_gtrace rup_nonempty d σI2 (fun i a e => by cases e; exact ⟨decide (i ≠ 0), trivial, rfl⟩) (fun _ => none)
  rcases h with h | h
  · refine h fun f hf => ?_
    exact (Classical.em ((f : Bool → Prop) false)).elim (fun k => .inr (hf k)) (fun k => .inl k)
  · have h := h (fun b : Bool => b = true) (fun _ => rfl)
    rcases h with h | h
    · exact h (show (true : Bool) = true from rfl)
    · cases (show (false : Bool) = true from h)
/-- Its translation is ∗13·16 for individuals, a theorem of A in any context with
    enough names. -/
theorem symmetry_lift (x y : Nat) : Frag (impliesF (idF x y) (idF y x)) ∧ lift (impliesF (idF x y) (idF y x)) = .imp (ident' .ind x y) (ident' .ind y x) :=
  ⟨⟨⟨.inr ⟨rfl, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩, .inr ⟨rfl, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩, rfl⟩

end M3

#print axioms M3.indB_apply
#print axioms M3.fo_rat
#print axioms M3.fo_neg
#print axioms M3.fo_left
#print axioms M3.fo_right
#print axioms M3.fo_body
#print axioms M3.rsize_apply
#print axioms M3.pr_inj
#print axioms M3.codeT_inj
#print axioms M3.codeR_inj
#print axioms M3.con_split
#print axioms M3.conj_left
#print axioms M3.conj_right
#print axioms M3.con_ex
#print axioms M3.con_all
#print axioms M3.not_both
#print axioms M3.extend
#print axioms M3.henkin
#print axioms M3.σN_some
#print axioms M3.σN_model
#print axioms M3.den_term
#print axioms M3.truth
#print axioms M3.fo_complete
#print axioms M3.all_full
#print axioms M3.all_typed
#print axioms M3.fo_conservative
#print axioms M3.not_conservative
#print axioms M3.not_conservative_M2
#print axioms M3.rup_nonempty
#print axioms M3.symmetry_not_in_M2
#print axioms M3.symmetry_lift
