import Research.M3.BoundTypes
import Research.M3.FirstOrder
/-
CC-067, CC-077, CC-078 · Applicative structures: a second semantics.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

The models used up to CC-065 are domains inside the full hierarchy of functions
over a set. Here a structure is only a set D, an operation "apply", a set of true
objects, and for each ramified type a set of objects. Functions need not be
extensional and need not be functions. Truth, substitution and soundness are
defined and proved again, without `sat`, `sat_apply` or `r_sound`.

* `s_sound`       every `QTrace Q` is sound in every structure.
* `complete`      if u holds in every structure in which the axioms hold, u is
                  derivable. Conditions: names of every type that may be bound,
                  and axioms closed under changes of names.
* `conservative`  so a derivation that uses apparent variables of further types
                  adds nothing to the theorems without them, *when the axioms are
                  the same*.
* `derives_iff`   both directions together.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

/-! ## 1. Structures and truth -/

structure Str where
  D : Type
  app : D → D → D
  tr : D → Prop
  S : RTy → D → Prop
  /-- the value of the terms that no typed formula contains -/
  junk : D

variable {M : Str}

def scons {X : Type} (v : X) (ρ : Nat → X) : Nat → X
  | 0 => v
  | i+1 => ρ i
def Str.val (M : Str) (σ ρ : Nat → M.D) : T → M.D
  | .free y => σ y
  | .bound i => ρ i
  | .app f u => M.app (M.val σ ρ f) (M.val σ ρ u)
  | .all _ _ => M.junk
def Str.tru (M : Str) (σ : Nat → M.D) : RF → (Nat → M.D) → Prop
  | .atom t, ρ => M.tr (M.val σ ρ t)
  | .neg p, ρ => ¬ M.tru σ p ρ
  | .disj p r, ρ => M.tru σ p ρ ∨ M.tru σ r ρ
  | .bind .univ a p, ρ => ∀ v, M.S a v → M.tru σ p (scons v ρ)
  | .bind .exist a p, ρ => ∃ v, M.S a v ∧ M.tru σ p (scons v ρ)
/-- Each name has a value of its type. -/
def Str.Mod (M : Str) (G : RCtx) (σ : Nat → M.D) : Prop := ∀ i a, G i = some a → M.S a (σ i)
def Str.Valid (M : Str) (G : RCtx) (u : RF) : Prop := ∀ σ, M.Mod G σ → ∀ ρ, M.tru σ u ρ

/-! ## 2. Substitution -/

structure SRep (M : Str) (s : Action) (σ' ρ' σ ρ : Nat → M.D) : Prop where
  names : ∀ y, M.val σ' ρ' (s.name y) = σ y
  indices : ∀ i, M.val σ' ρ' (s.idx i) = ρ i

theorem val_ren {σ : Nat → M.D} {t : T} : ∀ {ρ ρ' : Nat → M.D} {r : Nat → Nat}, (∀ i, ρ' (r i) = ρ i) → M.val σ ρ' (ren r t) = M.val σ ρ t := by
  induction t with
  | free => exact fun _ => rfl
  | bound i => exact fun h => h i
  | app f u ih jh => intro ρ ρ' r h; show M.app _ _ = M.app _ _; rw [ih h, jh h]
  | all _ _ _ => exact fun _ => rfl
theorem val_act {s : Action} {σ' ρ' σ ρ : Nat → M.D} (h : SRep M s σ' ρ' σ ρ) (t : T) : M.val σ' ρ' (act s t) = M.val σ ρ t := by
  induction t with
  | free y => exact h.names y
  | bound i => exact h.indices i
  | app f u ih jh => show M.app _ _ = M.app _ _; rw [ih, jh]
  | all _ _ _ => rfl
theorem SRep.under {s : Action} {σ' ρ' σ ρ : Nat → M.D} (h : SRep M s σ' ρ' σ ρ) (v : M.D) : SRep M (SectionB.under s) σ' (scons v ρ') σ (scons v ρ) where
  names y := (val_ren (ρ := ρ') (ρ' := scons v ρ') (r := Nat.succ) (fun _ => rfl)).trans (h.names y)
  indices i := by
    cases i with
    | zero => rfl
    | succ i => exact (val_ren (ρ := ρ') (ρ' := scons v ρ') (r := Nat.succ) (fun _ => rfl)).trans (h.indices i)
theorem tru_apply {p : RF} : ∀ {s : Action} {σ' ρ' σ ρ : Nat → M.D}, SRep M s σ' ρ' σ ρ → (M.tru σ' (rapply s p) ρ' ↔ M.tru σ p ρ) := by
  induction p with
  | atom t => intro s σ' ρ' σ ρ h; show M.tr _ ↔ M.tr _; rw [val_act h]
  | neg _ ih => exact fun h => not_congr (ih h)
  | disj _ _ ih jh => exact fun h => or_congr (ih h) (jh h)
  | bind q a p ih =>
    intro s σ' ρ' σ ρ h
    cases q with
    | univ => exact forall_congr' fun v => imp_congr .rfl (ih (h.under v))
    | exist => exact exists_congr fun v => and_congr .rfl (ih (h.under v))
theorem tru_open (σ ρ : Nat → M.D) (y : Nat) (u : RF) : M.tru σ (rat y u) ρ ↔ M.tru σ u (scons (σ y) ρ) :=
  tru_apply ⟨fun _ => rfl, fun i => by cases i <;> rfl⟩
theorem tru_shift (σ ρ : Nat → M.D) (v : M.D) (u : RF) : M.tru σ (rshift u) (scons v ρ) ↔ M.tru σ u ρ :=
  tru_apply ⟨fun _ => rfl, fun _ => rfl⟩
/-- Only the names of the context matter. -/
theorem tru_names {Q : RTy → Prop} {G : RCtx} {σ σ' : Nat → M.D} (h : ∀ y a, G y = some a → σ y = σ' y) {p : RF} :
    ∀ {B : RCtx} {ρ : Nat → M.D}, QTyped Q G B p → (M.tru σ p ρ ↔ M.tru σ' p ρ) := by
  have tm : ∀ {t : T} {B : RCtx} {a : RTy} {ρ : Nat → M.D}, RHas G B t a → M.val σ ρ t = M.val σ' ρ t := by
    intro t B a ρ k
    induction k with
    | var e => exact h _ _ e
    | idx _ => rfl
    | ap _ _ ih jh => show M.app _ _ = M.app _ _; rw [ih, jh]
  induction p with
  | atom t => rintro B ρ ⟨n, k⟩; show M.tr _ ↔ M.tr _; rw [tm k]
  | neg _ ih => exact fun k => not_congr (ih k)
  | disj _ _ ih jh => exact fun k => or_congr (ih k.1) (jh k.2)
  | bind q a p ih =>
    intro B ρ k
    cases q with
    | univ => exact forall_congr' fun v => imp_congr .rfl (ih k.2)
    | exist => exact exists_congr fun v => and_congr .rfl (ih k.2)

/-! ## 3. Soundness -/

variable {Q : RTy → Prop} {G : RCtx} {Ax : RF → Prop}

/-- **Soundness.** No condition on the structure: domains may even be empty. -/
theorem s_sound (hA : ∀ u, Ax u → M.Valid G u) {u : RF} (d : QTrace Q G Ax u) : M.Valid G u := by
  induction d with
  | taut _ => exact fun σ _ ρ => by simp only [Str.tru]; exact Classical.byContradiction fun n => by simp at n
  | add _ _ => exact fun σ _ ρ => by simp only [Str.tru]; exact Classical.byContradiction fun n => n (.inr (.inr (Classical.byContradiction fun k => n (.inl k))))
  | @perm p q _ _ =>
    intro σ _ ρ
    show ¬ (M.tru σ p ρ ∨ M.tru σ q ρ) ∨ (M.tru σ q ρ ∨ M.tru σ p ρ)
    exact (Classical.em _).elim (fun h => .inr h.symm) .inl
  | @assoc p q r _ _ _ =>
    intro σ _ ρ
    show ¬ (M.tru σ p ρ ∨ M.tru σ q ρ ∨ M.tru σ r ρ) ∨ (M.tru σ q ρ ∨ M.tru σ p ρ ∨ M.tru σ r ρ)
    exact (Classical.em _).elim (fun h => .inr (h.elim (.inr ∘ .inl) fun h => h.elim .inl (.inr ∘ .inr))) .inl
  | @sum p q r _ _ _ =>
    intro σ _ ρ
    show ¬ (¬ M.tru σ q ρ ∨ M.tru σ r ρ) ∨ (¬ (M.tru σ p ρ ∨ M.tru σ q ρ) ∨ (M.tru σ p ρ ∨ M.tru σ r ρ))
    by_cases a : M.tru σ p ρ
    · exact .inr (.inr (.inl a))
    by_cases b : M.tru σ q ρ
    · by_cases c : M.tru σ r ρ
      · exact .inr (.inr (.inr c))
      · exact .inl fun h => h.elim (· b) c
    · exact .inr (.inl fun h => h.elim a b)
  | mp _ _ ih jh => exact fun σ m ρ => (jh σ m ρ).resolve_left fun n => n (ih σ m ρ)
  | @inst y a u hy _ _ =>
    intro σ m ρ
    show ¬ (∀ v, M.S a v → M.tru σ u (scons v ρ)) ∨ _
    exact (Classical.em _).elim (fun h => .inr ((tru_open σ ρ y u).mpr (h _ (m y a hy)))) .inl
  | @exI y a u hy _ _ =>
    intro σ m ρ
    show ¬ M.tru σ (rat y u) ρ ∨ ∃ v, M.S a v ∧ M.tru σ u (scons v ρ)
    exact (Classical.em _).elim (fun h => .inr ⟨_, m y a hy, (tru_open σ ρ y u).mp h⟩) .inl
  | @dist a p u _ _ _ =>
    intro σ m ρ
    show ¬ (∀ v, M.S a v → M.tru σ (rshift p) (scons v ρ) ∨ M.tru σ u (scons v ρ)) ∨ (M.tru σ p ρ ∨ ∀ v, M.S a v → M.tru σ u (scons v ρ))
    by_cases h : M.tru σ p ρ
    · exact .inr (.inl h)
    · exact (Classical.em _).elim (fun k => .inr (.inr fun v s => (k v s).resolve_left fun n => h ((tru_shift σ ρ v p).mp n))) .inl
  | @exDef a u _ _ =>
    intro σ m ρ
    show ¬ (∃ v, M.S a v ∧ M.tru σ u (scons v ρ)) ∨ ¬ ∀ v, M.S a v → ¬ M.tru σ u (scons v ρ)
    exact (Classical.em _).elim (fun ⟨v, s, h⟩ => .inr fun k => k v s h) .inl
  | @gen y a u hy _ _ ih =>
    intro σ m ρ v s
    have := ih (fun i => if i = y then v else σ i) (fun i b e => by
      by_cases c : i = y
      · subst c; rw [hy] at e; cases e; simpa using s
      · simpa [c] using m i b e) ρ
    refine (tru_apply ⟨fun z => ?_, fun _ => rfl⟩).mpr this
    by_cases c : z = y <;> simp [closeA, c, Str.val, scons]
  | ax h => exact hA _ h

/-! ## 4. Listing the formulas, types included -/

mutual
def codeA : RTy → Nat
  | .ind => 0
  | .pred as n => pr n (codeAs as) + 1
def codeAs : Args → Nat
  | .nil => 0
  | .cons a r => pr (codeA a) (codeAs r) + 1
end
mutual
theorem codeA_inj : ∀ {a b : RTy}, codeA a = codeA b → a = b
  | .ind, .ind, _ => rfl
  | .ind, .pred _ _, h => by simp only [codeA] at h; omega
  | .pred _ _, .ind, h => by simp only [codeA] at h; omega
  | .pred as n, .pred bs m, h => by
    simp only [codeA] at h
    have e := pr_inj (Nat.succ.inj h)
    rw [e.1, codeAs_inj e.2]
theorem codeAs_inj : ∀ {a b : Args}, codeAs a = codeAs b → a = b
  | .nil, .nil, _ => rfl
  | .nil, .cons _ _, h => by simp only [codeAs] at h; omega
  | .cons _ _, .nil, h => by simp only [codeAs] at h; omega
  | .cons a r, .cons b s, h => by
    simp only [codeAs] at h
    have e := pr_inj (Nat.succ.inj h)
    rw [codeA_inj e.1, codeAs_inj e.2]
end
def codeQ : RF → Nat
  | .atom t => pr 0 (codeT t)
  | .neg p => pr 1 (codeQ p)
  | .disj p r => pr 2 (pr (codeQ p) (codeQ r))
  | .bind .univ a p => pr 3 (pr (codeA a) (codeQ p))
  | .bind .exist a p => pr 4 (pr (codeA a) (codeQ p))
theorem codeQ_inj {p : RF} : ∀ {B D : RCtx} {r : RF}, QTyped Q G B p → QTyped Q G D r → codeQ p = codeQ r → p = r := by
  induction p with
  | atom t =>
    rintro B D r ⟨n, h⟩ k e
    cases r with
    | atom u => obtain ⟨m, k⟩ := k; rw [codeT_inj h k (pr_inj e).2]
    | bind q => cases q <;> exact absurd (pr_inj e).1 (by decide)
    | _ => exact absurd (pr_inj e).1 (by decide)
  | neg p ih =>
    intro B D r h k e
    cases r with
    | neg r => exact congrArg RF.neg (ih (r := r) h k (pr_inj e).2)
    | bind q => cases q <;> exact absurd (pr_inj e).1 (by decide)
    | _ => exact absurd (pr_inj e).1 (by decide)
  | disj p q ih jh =>
    intro B D r h k e
    cases r with
    | disj r s => have e := pr_inj (pr_inj e).2; rw [ih h.1 k.1 e.1, jh h.2 k.2 e.2]
    | bind q => cases q <;> exact absurd (pr_inj e).1 (by decide)
    | _ => exact absurd (pr_inj e).1 (by decide)
  | bind q a p ih =>
    intro B D r h k e
    cases r with
    | bind q' b r =>
      cases q <;> cases q' <;> have e := pr_inj e <;> first | exact absurd e.1 (by decide) | (have e := pr_inj e.2; rw [codeA_inj e.1, ih h.2 k.2 e.2])
    | _ => cases q <;> exact absurd (pr_inj e).1 (by decide)

/-! ## 5. Consistent formulas, and how to extend them -/

/-- γ is typed and not refutable. -/
structure QCon (Q : RTy → Prop) (G : RCtx) (Ax : RF → Prop) (γ : RF) : Prop where
  ok : QOk Q G γ
  con : ¬ QTrace Q G Ax (.neg γ)

namespace BT
section Extend
variable {γ p : RF} {a : RTy}

theorem con_split (h : QCon Q G Ax γ) (op : QOk Q G p) : QCon Q G Ax (.conj γ p) ∨ QCon Q G Ax (.conj γ (.neg p)) := by
  have oγ := h.ok
  refine Classical.byContradiction fun n => ?_
  have a : QTrace Q G Ax (.neg (.conj γ p)) := Classical.byContradiction fun k => n (.inl ⟨⟨oγ, op⟩, k⟩)
  have b : QTrace Q G Ax (.neg (.conj γ (.neg p))) := Classical.byContradiction fun k => n (.inr ⟨⟨oγ, op⟩, k⟩)
  exact h.con (.mp b (.mp a (tautL [γ, p] (.i (.n (.c (.v 0) (.v 1))) (.i (.n (.c (.v 0) (.n (.v 1)))) (.n (.v 0)))) (by oks) oγ (by table))))
theorem conj_left (oγ : QOk Q G γ) (op : QOk Q G p) : QTrace Q G Ax (.imp (.conj γ p) γ) :=
  tautL [γ, p] (.i (.c (.v 0) (.v 1)) (.v 0)) (by oks) oγ (by table)
theorem conj_right (oγ : QOk Q G γ) (op : QOk Q G p) : QTrace Q G Ax (.imp (.conj γ p) p) :=
  tautL [γ, p] (.i (.c (.v 0) (.v 1)) (.v 1)) (by oks) oγ (by table)

/-- A witness for an existential formula. -/
theorem con_ex (h : QCon Q G Ax γ) {q : RF} {y : Nat} (hy : G y = some a) (wa : Q a) (tq : QTyped Q G (rpush a rnil) q) (d : QTrace Q G Ax (.imp γ (.ex a q)))
    (fg : ¬ mentions y γ) (fq : ¬ mentions y q) : QCon Q G Ax (.conj γ (rat y q)) := by
  have oγ := h.ok
  have oq := qrat_ok hy tq
  have oe : QOk Q G (.ex a q) := ⟨wa, tq⟩
  refine ⟨⟨oγ, oq⟩, fun k => h.con ?_⟩
  have e : QTrace Q G Ax (.imp (.ex a q) (.neg γ)) := ex_elim hy wa (show QOk Q G (.neg γ) from oγ) tq fg fq
    (.mp k (tautL [γ, rat y q] (.i (.n (.c (.v 0) (.v 1))) (.i (.v 1) (.n (.v 0)))) (by oks) oγ (by table)))
  exact .mp e (.mp d (tautL [γ, .ex a q] (.i (.i (.v 0) (.v 1)) (.i (.i (.v 1) (.n (.v 0))) (.n (.v 0)))) (by oks) oγ (by table)))
/-- A counterexample for a universal formula that is denied. -/
theorem con_all (h : QCon Q G Ax γ) {q : RF} {y : Nat} (hy : G y = some a) (wa : Q a) (tq : QTyped Q G (rpush a rnil) q) (d : QTrace Q G Ax (.imp γ (.neg (.all a q))))
    (fg : ¬ mentions y γ) (fq : ¬ mentions y q) : QCon Q G Ax (.conj γ (.neg (rat y q))) := by
  have oγ := h.ok
  have oq := qrat_ok hy tq
  have oe : QOk Q G (.all a q) := ⟨wa, tq⟩
  refine ⟨⟨oγ, oq⟩, fun k => h.con ?_⟩
  have e : QTrace Q G Ax (.imp γ (.all a q)) := gen_imp hy wa oγ tq fg fq
    (.mp k (tautL [γ, rat y q] (.i (.n (.c (.v 0) (.n (.v 1)))) (.i (.v 0) (.v 1))) (by oks) oγ (by table)))
  exact .mp e (.mp d (tautL [γ, .all a q] (.i (.i (.v 0) (.n (.v 1))) (.i (.i (.v 0) (.v 1)) (.n (.v 0)))) (by oks) oγ (by table)))
end Extend
end BT
open BT

/-- δ settles p, with witnesses. -/
structure QSettles (Q : RTy → Prop) (G : RCtx) (Ax : RF → Prop) (δ p : RF) : Prop where
  either : QTrace Q G Ax (.imp δ p) ∨ QTrace Q G Ax (.imp δ (.neg p))
  ex : ∀ a q, p = .ex a q → QTrace Q G Ax (.imp δ p) → ∃ y, G y = some a ∧ QTrace Q G Ax (.imp δ (rat y q))
  all : ∀ a q, p = .all a q → QTrace Q G Ax (.imp δ (.neg p)) → ∃ y, G y = some a ∧ QTrace Q G Ax (.imp δ (.neg (rat y q)))

theorem BT.not_both {δ p : RF} (h : QCon Q G Ax δ) (op : QOk Q G p) (a : QTrace Q G Ax (.imp δ p)) (b : QTrace Q G Ax (.imp δ (.neg p))) : False := by
  have oγ := h.ok
  exact h.con (.mp b (.mp a (tautL [δ, p] (.i (.i (.v 0) (.v 1)) (.i (.i (.v 0) (.n (.v 1))) (.n (.v 0)))) (by oks) oγ (by table))))

theorem BT.extend (si : ∀ a, Q a → Sup G a) {γ p : RF} (h : QCon Q G Ax γ) (op : QOk Q G p) :
    ∃ δ, QCon Q G Ax δ ∧ QTrace Q G Ax (.imp δ γ) ∧ QSettles Q G Ax δ p := by
  have oγ := h.ok
  rcases con_split h op with c | c
  · have l := conj_left (Ax := Ax) oγ op
    have r := conj_right (Ax := Ax) oγ op
    by_cases e : ∃ a q, p = .ex a q
    · obtain ⟨a, q, e⟩ := e; subst e
      obtain ⟨y, y1, hy⟩ := si a op.1 (top γ + top q)
      have fg : ¬ mentions y γ := top_fresh (by omega)
      have fp : ¬ mentions y q := top_fresh (by omega)
      have oq := qrat_ok hy op.2
      have k := con_ex c hy op.1 op.2 r (fun m => by simp only [mentions] at m; exact m.elim fg fp) fp
      have l' := conj_left (Ax := Ax) c.ok oq
      refine ⟨_, k, imp_trans l' l k.ok c.ok oγ, .inl (imp_trans l' r k.ok c.ok op), fun a' q' e _ => ?_, fun _ _ e => by cases e⟩
      cases e; exact ⟨y, hy, conj_right c.ok oq⟩
    · exact ⟨_, c, l, .inl r, fun a q k => absurd ⟨a, q, k⟩ e, fun _ _ _ k => (not_both c op r k).elim⟩
  · have on : QOk Q G (.neg p) := op
    have l := conj_left (Ax := Ax) oγ on
    have r := conj_right (Ax := Ax) oγ on
    by_cases e : ∃ a q, p = .all a q
    · obtain ⟨a, q, e⟩ := e; subst e
      obtain ⟨y, y1, hy⟩ := si a op.1 (top γ + top q)
      have fg : ¬ mentions y γ := top_fresh (by omega)
      have fp : ¬ mentions y q := top_fresh (by omega)
      have oq := qrat_ok hy op.2
      have k := con_all c hy op.1 op.2 r (fun m => by simp only [mentions] at m; exact m.elim fg fp) fp
      have l' := conj_left (Ax := Ax) c.ok (p := .neg (rat y q)) oq
      refine ⟨_, k, imp_trans l' l k.ok c.ok oγ, .inr (imp_trans l' r k.ok c.ok on), (fun _ _ e => by cases e), fun a' q' e _ => ?_⟩
      cases e; exact ⟨y, hy, conj_right c.ok (p := .neg (rat y q)) oq⟩
    · exact ⟨_, c, l, .inr r, fun _ _ _ k => (not_both c op k r).elim, fun a q k => absurd ⟨a, q, k⟩ e⟩

/-! ## 6. A complete theory with witnesses -/

structure QHenkin (Q : RTy → Prop) (G : RCtx) (𝒯 : RF → Prop) : Prop where
  neg : ∀ p, QOk Q G p → (𝒯 (.neg p) ↔ ¬ 𝒯 p)
  disj : ∀ p r, QOk Q G (.disj p r) → (𝒯 (.disj p r) ↔ 𝒯 p ∨ 𝒯 r)
  all : ∀ a q, QOk Q G (.all a q) → (𝒯 (.all a q) ↔ ∀ y, G y = some a → 𝒯 (rat y q))
  ex : ∀ a q, QOk Q G (.ex a q) → (𝒯 (.ex a q) ↔ ∃ y, G y = some a ∧ 𝒯 (rat y q))

open Classical in
/-- Every consistent formula belongs to a complete theory that contains all
    theorems and in which the names are the witnesses. -/
theorem q_henkin (si : ∀ a, Q a → Sup G a) {γ : RF} (h : QCon Q G Ax γ) :
    ∃ 𝒯 : RF → Prop, QHenkin Q G 𝒯 ∧ 𝒯 γ ∧ ∀ p, QOk Q G p → QTrace Q G Ax p → 𝒯 p := by
  let P : Nat → RF := fun n => if e : ∃ p, QOk Q G p ∧ codeQ p = n then e.choose else .neg γ
  have okP : ∀ n, QOk Q G (P n) := fun n => by
    show QOk Q G (if e : _ then _ else _)
    split
    · rename_i e; exact e.choose_spec.1
    · exact h.ok
  have hit : ∀ p, QOk Q G p → P (codeQ p) = p := fun p o => by
    have e : ∃ r, QOk Q G r ∧ codeQ r = codeQ p := ⟨p, o, rfl⟩
    show (if e : _ then _ else _) = _
    rw [dite_eq_left e]
    exact codeQ_inj e.choose_spec.1 o e.choose_spec.2
  let S := {δ : RF // QCon Q G Ax δ}
  let next : Nat → S → S := fun n δ => ⟨(BT.extend si δ.2 (okP n)).choose, (BT.extend si δ.2 (okP n)).choose_spec.1⟩
  let c : Nat → S := fun n => Nat.rec ⟨γ, h⟩ (fun n δ => next n δ) n
  have step : ∀ n, QTrace Q G Ax (.imp (c (n+1)).1 (c n).1) ∧ QSettles Q G Ax (c (n+1)).1 (P n) := fun n => (BT.extend si (c n).2 (okP n)).choose_spec.2
  have mono : ∀ n k, QTrace Q G Ax (.imp (c (n+k)).1 (c n).1) := fun n k => by
    induction k with
    | zero => exact BT.ident (c n).2.ok
    | succ k ih => exact BT.imp_trans (step (n+k)).1 ih (c (n+k+1)).2.ok (c (n+k)).2.ok (c n).2.ok
  let 𝒯 : RF → Prop := fun p => ∃ n, QTrace Q G Ax (.imp (c n).1 p)
  have up : ∀ {p}, QOk Q G p → ∀ {n}, QTrace Q G Ax (.imp (c n).1 p) → ∀ k, QTrace Q G Ax (.imp (c (n+k)).1 p) := fun o _ d k =>
    BT.imp_trans (mono _ k) d (c _).2.ok (c _).2.ok o
  have two : ∀ {p q}, QOk Q G p → QOk Q G q → 𝒯 p → 𝒯 q → ∃ n, QTrace Q G Ax (.imp (c n).1 p) ∧ QTrace Q G Ax (.imp (c n).1 q) := fun op oq ⟨n, d⟩ ⟨m, e⟩ =>
    ⟨n+m, up op d m, Nat.add_comm m n ▸ up oq e n⟩
  have clash : ∀ {p}, QOk Q G p → 𝒯 p → 𝒯 (.neg p) → False := fun {p} o a b => by
    obtain ⟨n, d, e⟩ := two o (show QOk Q G (.neg p) from o) a b
    exact BT.not_both (c n).2 o d e
  have settle : ∀ p, QOk Q G p → ∃ n, QSettles Q G Ax (c n).1 p := fun p o => ⟨codeQ p + 1, by have := (step (codeQ p)).2; rwa [hit p o] at this⟩
  have total : ∀ p, QOk Q G p → 𝒯 p ∨ 𝒯 (.neg p) := fun p o => by
    obtain ⟨n, s⟩ := settle p o; exact s.either.imp (⟨n, ·⟩) (⟨n, ·⟩)
  have weaken : ∀ {p q}, QOk Q G p → QOk Q G q → QTrace Q G Ax (.imp p q) → 𝒯 p → 𝒯 q := fun op oq d ⟨n, e⟩ => ⟨n, BT.imp_trans e d (c n).2.ok op oq⟩
  refine ⟨𝒯, ⟨?_, ?_, ?_, ?_⟩, ⟨0, BT.ident h.ok⟩, fun p o d => ?_⟩
  · exact fun p o => ⟨fun a b => clash o b a, fun n => (total p o).resolve_left n⟩
  · intro p r o
    have op : QOk Q G p := o.1
    have oq : QOk Q G r := o.2
    constructor
    · intro a
      refine Classical.byContradiction fun n => ?_
      have np := (total p op).resolve_left fun k => n (.inl k)
      have nr := (total r oq).resolve_left fun k => n (.inr k)
      obtain ⟨m, d, e⟩ := two (p := .neg p) (q := .neg r) op oq np nr
      have oγ := (c m).2.ok
      refine clash o a ⟨m, .mp e (.mp d (BT.tautL [(c m).1, p, r] (.i (.i (.v 0) (.n (.v 1))) (.i (.i (.v 0) (.n (.v 2))) (.i (.v 0) (.n (.d (.v 1) (.v 2))))))
        (by oks) oγ (by table)))⟩
    · exact fun a => a.elim (weaken op o (BT.tautL [p, r] (.i (.v 0) (.d (.v 0) (.v 1))) (by oks) op (by table)))
        (weaken oq o (BT.tautL [p, r] (.i (.v 1) (.d (.v 0) (.v 1))) (by oks) op (by table)))
  · intro a q o
    constructor
    · exact fun k y hy => weaken o (qrat_ok hy o.2) (.inst hy o.2 o.1) k
    · intro k
      obtain ⟨n, s⟩ := settle _ o
      refine s.either.elim (⟨n, ·⟩) fun d => ?_
      obtain ⟨y, hy, e⟩ := s.all a q rfl d
      exact (clash (qrat_ok hy o.2) (k y hy) ⟨n, e⟩).elim
  · intro a q o
    constructor
    · intro k
      obtain ⟨n, s⟩ := settle _ o
      rcases s.either with d | d
      · obtain ⟨y, hy, e⟩ := s.ex a q rfl d; exact ⟨y, hy, n, e⟩
      · exact (clash o k ⟨n, d⟩).elim
    · exact fun ⟨y, hy, k⟩ => weaken (qrat_ok hy o.2) o (.exI hy o.2 o.1) k
  · exact ⟨0, .mp d (BT.tautL [(c 0).1, p] (.i (.v 1) (.i (.v 0) (.v 1))) (by have := (c 0).2.ok; oks) o (by table))⟩

/-! ## 7. The structure made of terms, and completeness -/

/-- Objects are terms; the objects of type a are the names of type a. -/
def TermStr (G : RCtx) (𝒯 : RF → Prop) : Str := ⟨T, T.app, fun t => 𝒯 (.atom t), fun a t => ∃ y, t = free y ∧ G y = some a, bound 0⟩

theorem termstr_val {𝒯 : RF → Prop} {ρ : Nat → T} {t : T} {a : RTy} (h : RHas G rnil t a) : (TermStr G 𝒯).val free ρ t = t := by
  generalize e : rnil = B at h
  induction h with
  | var _ => rfl
  | idx k => subst e; cases k
  | ap _ _ ih jh => show T.app _ _ = _; rw [ih, jh] <;> exact e
theorem termstr_truth {𝒯 : RF → Prop} (H : QHenkin Q G 𝒯) : ∀ n p (ρ : Nat → T), rsize p ≤ n → QOk Q G p → ((TermStr G 𝒯).tru free p ρ ↔ 𝒯 p) := by
  intro n
  induction n with
  | zero =>
    intro p ρ l o
    cases p with
    | atom t => obtain ⟨n, h⟩ := o; show 𝒯 (.atom _) ↔ _; rw [termstr_val h]
    | _ => simp only [rsize] at l; omega
  | succ n ih =>
    intro p ρ l o
    cases p with
    | atom t => exact ih _ ρ (Nat.zero_le _) o
    | neg p => exact (not_congr (ih p ρ (by simp only [rsize] at l; omega) o)).trans (H.neg p o).symm
    | disj p r =>
      have l : rsize p + rsize r + 1 ≤ n + 1 := l
      exact (or_congr (ih p ρ (by omega) o.1) (ih r ρ (by omega) o.2)).trans (H.disj p r o).symm
    | bind k a p =>
      have at' : ∀ y, G y = some a → ((TermStr G 𝒯).tru free p (scons (free y) ρ) ↔ 𝒯 (rat y p)) := fun y hy =>
        (tru_open (M := TermStr G 𝒯) free ρ y p).symm.trans (ih _ ρ (by rw [rsize_apply]; exact Nat.le_of_succ_le_succ l) (qrat_ok hy o.2))
      cases k with
      | univ => exact Iff.trans ⟨fun h y hy => (at' y hy).mp (h _ ⟨y, rfl, hy⟩), fun h v ⟨y, e, hy⟩ => e ▸ (at' y hy).mpr (h y hy)⟩ (H.all a p o).symm
      | exist => exact Iff.trans ⟨fun ⟨v, ⟨y, e, hy⟩, h⟩ => ⟨y, hy, (at' y hy).mp (e ▸ h)⟩, fun ⟨y, hy, h⟩ => ⟨_, ⟨y, rfl, hy⟩, (at' y hy).mpr h⟩⟩ (H.ex a p o).symm

/-- Change of names. -/
def renA (r : Nat → Nat) : Action := ⟨fun y => free (r y), bound⟩
/-- The axioms are typed, and remain theorems when names are replaced by names of
    the same type. -/
structure Closed (Q : RTy → Prop) (G : RCtx) (Ax : RF → Prop) : Prop where
  ok : ∀ u, Ax u → QOk Q G u
  ren : ∀ u, Ax u → ∀ r : Nat → Nat, (∀ y a, G y = some a → G (r y) = some a) → QTrace Q G Ax (rapply (renA r) u)
theorem renA_maps {r : Nat → Nat} (h : ∀ y a, G y = some a → G (r y) = some a) (B : RCtx) : RMaps (renA r) G B B :=
  ⟨fun y a e => .var (h y a e), fun _ _ e => .idx e⟩

open Classical in
/-- **Completeness.** -/
theorem complete (si : ∀ a, Q a → Sup G a) (cl : Closed Q G Ax) {u : RF} (o : QOk Q G u)
    (v : ∀ M : Str, (∀ w, Ax w → M.Valid G w) → M.Valid G u) : QTrace Q G Ax u := by
  refine Classical.byContradiction fun n => ?_
  have c : QCon Q G Ax (.neg u) := ⟨o, fun k => n (.mp k (BT.tautL [u] (.i (.n (.n (.v 0))) (.v 0)) (by oks) o (by table)))⟩
  obtain ⟨𝒯, H, t, thm⟩ := q_henkin si c
  have key := v (TermStr G 𝒯) (fun w hw σ m ρ => ?_) free (fun y a h => ⟨y, rfl, h⟩) (fun _ => free 0)
  · exact ((H.neg u o).mp t) ((termstr_truth H _ u _ (Nat.le_refl _) o).mp key)
  · -- the assignment is a change of names
    let r : Nat → Nat := fun y => if h : ∃ z a, σ y = free z ∧ G y = some a ∧ G z = some a then h.choose else y
    have hr : ∀ y a, G y = some a → σ y = free (r y) ∧ G (r y) = some a := fun y a h => by
      have e : ∃ z a, σ y = free z ∧ G y = some a ∧ G z = some a := by obtain ⟨z, e, k⟩ := m y a h; exact ⟨z, a, e, h, k⟩
      show σ y = free (dite _ _ _) ∧ G (dite _ _ _) = _
      rw [dite_eq_left e]
      obtain ⟨b, k1, k2, k3⟩ := e.choose_spec
      rw [h] at k2; cases k2; exact ⟨k1, k3⟩
    have ow := cl.ok w hw
    have o' := qtyped_apply (Q := Q) (renA_maps (fun y a h => (hr y a h).2) rnil) ow
    have := (termstr_truth H _ _ ρ (Nat.le_refl _) o').mpr (thm _ o' (cl.ren w hw r fun y a h => (hr y a h).2))
    refine (tru_names (Q := Q) (fun y a h => (hr y a h).1) ow).mpr ?_
    exact (tru_apply (M := TermStr G 𝒯) (s := renA r) ⟨fun _ => rfl, fun _ => rfl⟩).mp this

/-- **Derivability is truth in all structures.** -/
theorem derives_iff (si : ∀ a, Q a → Sup G a) (cl : Closed Q G Ax) {u : RF} (o : QOk Q G u) :
    QTrace Q G Ax u ↔ ∀ M : Str, (∀ w, Ax w → M.Valid G w) → M.Valid G u :=
  ⟨fun d _ h => s_sound h d, complete si cl o⟩

/-- **Conservativity of the logic.** With the same axioms, apparent variables of
    further types prove nothing new about formulas without them. -/
theorem conservative {P : RTy → Prop} (si : ∀ a, Q a → Sup G a) (cl : Closed Q G Ax) {u : RF} (o : QOk Q G u) (d : QTrace P G Ax u) : QTrace Q G Ax u :=
  complete si cl o fun _ h => s_sound h d

end M3

#print axioms M3.val_ren
#print axioms M3.val_act
#print axioms M3.SRep.under
#print axioms M3.tru_apply
#print axioms M3.tru_open
#print axioms M3.tru_shift
#print axioms M3.tru_names
#print axioms M3.s_sound
#print axioms M3.codeA_inj
#print axioms M3.codeAs_inj
#print axioms M3.codeQ_inj
#print axioms M3.BT.con_split
#print axioms M3.BT.conj_left
#print axioms M3.BT.conj_right
#print axioms M3.BT.con_ex
#print axioms M3.BT.con_all
#print axioms M3.BT.not_both
#print axioms M3.BT.extend
#print axioms M3.q_henkin
#print axioms M3.termstr_val
#print axioms M3.termstr_truth
#print axioms M3.renA_maps
#print axioms M3.complete
#print axioms M3.derives_iff
#print axioms M3.conservative
