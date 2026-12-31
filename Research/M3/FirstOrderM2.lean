import Research.M3.FirstOrder
import Research.M2.QuantKit
import Research.M2.Conservativity911
/-
CC-061, CC-062 · First-order completeness inside M2.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

The language: `Fine` formulas (typed, no quantifier inside a term, every
quantifier over individuals and binding an occurrence) in a context whose names
are individuals, propositions and functions of individuals (`FlatC`).

* `complete`          Any system that contains `XTrace`, is closed under its rules
                      and has ∗1·2 at every `Fine` formula proves every formula of
                      the language true in all typed models.
* `gtrace_complete`   So does `GTrace`.
* `four_agree`        For these formulas four things coincide: provability in
                      `GTrace`; provability of the translation in A0; the same
                      with comprehension and reducibility at every arity; truth.
* `gtrace_eq_xtrace_iff`
                      The open question whether `GTrace` exceeds `XTrace` is, for
                      this language, whether `XTrace` is complete, and that is
                      whether it has ∗1·2 at existential formulas.
-/
namespace M3.InM2
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec M2.SectionB.Quant
open T F Q M2.SectionB.Scope921 M2.SectionB.XScope M2.SectionB.GenX M2.SectionB.GenC M2.SectionB.GenP M2.SectionB.SupS M2.SectionB.G911X
open Principia.NoTaut (DerivesC)
open Principia.NoTaut.Package

variable {G : Ctx} {D : F → Prop}

/-- A system with the rules of `XTrace` and ∗1·2 at every admissible formula. -/
structure Full2 (G : Ctx) (D : F → Prop) : Prop where
  kit : Kit G D
  taut : ∀ {p}, Fine G p → D (impliesF (disj p p) p)

/-! ## 1. Rules for δ ∨ p -/

section Rules
variable (K : Full2 G D) (sup : GenX.Supply G) {d e p q r : F}
include K sup

theorem cut (hd : Fine G d) (hp : Fine G p) (h : D (disj d p)) (k : D (impliesF p d)) : D d :=
  K.kit.mp (K.kit.mp h (K.kit.mono_disj sup hd hp hd hd (K.kit.id' sup hd) k)) (K.taut hd)
theorem swap' (hp : Fine G p) (hq : Fine G q) (h : D (disj p q)) : D (disj q p) :=
  K.kit.mp h (K.kit.pc sup hp hq hq hq (.perm v0 v1))
/-- δ ∨ ∼p is p ⊃ δ. -/
theorem turn (hd : Fine G d) (hp : Fine G p) (h : D (disj d (.neg p))) : D (impliesF p d) := swap' K sup hd hp.neg h
theorem back (hd : Fine G d) (hp : Fine G p) (h : D (impliesF p d)) : D (disj d (.neg p)) := swap' K sup hp.neg hd h
theorem left' (hd : Fine G d) (hq : Fine G q) : D (impliesF d (disj d q)) := K.kit.pc sup hd hq hq hq (free_2_2 v0 v1)
theorem right' (hd : Fine G d) (hq : Fine G q) : D (impliesF q (disj d q)) := K.kit.pc sup hd hq hq hq (.add v0 v1)
theorem weaken (hd : Fine G d) (he : Fine G e) (hp : Fine G p) (h : D (impliesF d e)) (k : D (disj d p)) : D (disj e p) :=
  K.kit.mp k (K.kit.mono_disj sup hd hp he hp h (K.kit.id' sup hp))
theorem conseq (hd : Fine G d) (hp : Fine G p) (hq : Fine G q) (h : D (impliesF p q)) (k : D (disj d p)) : D (disj d q) :=
  K.kit.mp k (K.kit.mono_disj sup hd hp hd hq (K.kit.id' sup hd) h)
theorem cases' (hp : Fine G p) (hq : Fine G q) (hr : Fine G r) (h : D (impliesF p r)) (k : D (impliesF q r)) : D (impliesF (disj p q) r) :=
  K.kit.syl sup (hp.disj hq) (hr.disj hr) hr (K.kit.mono_disj sup hp hq hr hr h k) (K.taut hr)
/-- δ ∨ φz, z new, gives δ ∨ (x).φx. -/
theorem genD (hd : Fine G d) {u : F} (hu : Body G u) (o : GenX.Uses 0 u) {z : Nat} (hz : G z = some .ind) (fd : ¬ Occurs z d) (fu : ¬ Occurs z u)
    (h : D (disj d (at' z u))) : D (disj d (.bind univ .ind u)) := by
  have a : D (impliesF (.neg d) (at' z u)) :=
    weaken K sup hd hd.neg.neg (hu.at' hz) (K.kit.pc sup hd hd hd hd (free_2_12 v0)) h
  have b : D (impliesF (.neg d) (.bind univ .ind u)) := K.kit.genI hz (p := .neg d) fd fu o a
  exact weaken K sup hd.neg.neg hd (Fine.bind univ hu o) (K.kit.pc sup hd hd hd hd (free_2_14 v0)) b
end Rules

/-! ## 2. Extending an unprovable formula

δ plays the part of ∼γ in `FirstOrder`: γ is consistent when δ is unprovable, and
γ proves p when δ ∨ p is provable. -/

structure Unp (G : Ctx) (D : F → Prop) (d : F) : Prop where
  fine : Fine G d
  no : ¬ D d

structure Settles (G : Ctx) (D : F → Prop) (d p : F) : Prop where
  either : D (disj d p) ∨ D (disj d (.neg p))
  ex : ∀ q, p = .bind exist .ind q → D (disj d p) → ∃ y, G y = some .ind ∧ D (disj d (at' y q))
  all : ∀ q, p = .bind univ .ind q → D (disj d (.neg p)) → ∃ y, G y = some .ind ∧ D (disj d (.neg (at' y q)))

theorem not_both (K : Full2 G D) (sup : GenX.Supply G) {d p : F} (h : Unp G D d) (hp : Fine G p) (a : D (disj d p)) (b : D (disj d (.neg p))) : False :=
  h.no (cut K sup h.fine hp a (turn K sup h.fine hp b))

theorem extend (K : Full2 G D) (sup : GenX.Supply G) {d p : F} (h : Unp G D d) (hp : Fine G p) :
    ∃ e, Unp G D e ∧ D (impliesF d e) ∧ Settles G D e p := by
  have hd := h.fine
  obtain ⟨y, hy, fr⟩ := sup (disj d p)
  have fd : ¬ Occurs y d := fun o => fr (.inl o)
  have fp : ¬ Occurs y p := fun o => fr (.inr o)
  have em : D (disj (.neg p) p) := K.kit.id' sup hp
  by_cases c : D (disj d (.neg p))
  · -- ∼p can be assumed
    have k : Unp G D (disj d p) := ⟨hd.disj hp, fun a => not_both K sup h hp a c⟩
    have l := left' K sup hd hp
    have r : D (disj (disj d p) (.neg p)) := weaken K sup hp k.fine hp.neg (right' K sup hd hp) (swap' K sup hp.neg hp em)
    by_cases e : ∃ q, p = .bind univ .ind q
    · obtain ⟨q, e⟩ := e; subst e
      have ⟨hq, o⟩ := body_of hp
      have hq' := hq.at' hy
      have k2 : Unp G D (disj (disj d (.bind univ .ind q)) (at' y q)) := ⟨k.fine.disj hq', fun a =>
        not_both K sup k hp (genD K sup k.fine hq o hy (fun o => o.elim fd fp) fp a) r⟩
      have l2 := left' K sup k.fine hq'
      refine ⟨_, k2, K.kit.syl sup hd k.fine k2.fine l l2, .inr (weaken K sup k.fine k2.fine hp.neg l2 r), (fun _ e => by cases e), fun q' e _ => ?_⟩
      cases e
      exact ⟨y, hy, weaken K sup hq' k2.fine hq'.neg (right' K sup k.fine hq') (swap' K sup hq'.neg hq' (K.kit.id' sup hq'))⟩
    · exact ⟨_, k, l, .inr r, fun _ _ a => (not_both K sup k hp a r).elim, fun q k => absurd ⟨q, k⟩ e⟩
  · -- p can be assumed
    have k : Unp G D (disj d (.neg p)) := ⟨hd.disj hp.neg, c⟩
    have l := left' K sup hd hp.neg
    have r : D (disj (disj d (.neg p)) p) := weaken K sup hp.neg k.fine hp (right' K sup hd hp.neg) em
    by_cases e : ∃ q, p = .bind exist .ind q
    · obtain ⟨q, e⟩ := e; subst e
      have ⟨hq, o⟩ := body_of hp
      have hq' := hq.at' hy
      have k2 : Unp G D (disj (disj d (.neg (.bind exist .ind q))) (.neg (at' y q))) := ⟨k.fine.disj hq'.neg, fun a =>
        k.no (cut K sup k.fine hp r (K.kit.exE hy (fun o => o.elim fd fp) fp o (turn K sup k.fine hq' a)))⟩
      have l2 := left' K sup k.fine hq'.neg
      refine ⟨_, k2, K.kit.syl sup hd k.fine k2.fine l l2, .inl (weaken K sup k.fine k2.fine hp l2 r), fun q' e _ => ?_, fun _ e => by cases e⟩
      cases e
      exact ⟨y, hy, weaken K sup hq'.neg k2.fine hq' (right' K sup k.fine hq'.neg) (K.kit.id' sup hq')⟩
    · exact ⟨_, k, l, .inl r, fun q k => absurd ⟨q, k⟩ e, fun _ _ b => (not_both K sup k hp r b).elim⟩

/-! ## 3. The complete theory -/

def codeF : F → Nat
  | .atom t => pr 0 (codeT t)
  | .neg p => pr 1 (codeF p)
  | .disj p r => pr 2 (pr (codeF p) (codeF r))
  | .bind .univ _ p => pr 3 (codeF p)
  | .bind .exist _ p => pr 4 (codeF p)
theorem plain_inj : ∀ {t u : T}, PlainTerm t → PlainTerm u → codeT t = codeT u → t = u
  | .free _, .free _, _, _, e => congrArg free (pr_inj e).2
  | .bound _, .bound _, _, _, e => congrArg bound (pr_inj e).2
  | .app _ _, .app _ _, h, k, e => by have e := pr_inj (pr_inj e).2; rw [plain_inj h.1 k.1 e.1, plain_inj h.2 k.2 e.2]
  | .free _, .bound _, _, _, e => absurd (pr_inj e).1 (by decide)
  | .free _, .app _ _, _, _, e => absurd (pr_inj e).1 (by decide)
  | .bound _, .free _, _, _, e => absurd (pr_inj e).1 (by decide)
  | .bound _, .app _ _, _, _, e => absurd (pr_inj e).1 (by decide)
  | .app _ _, .free _, _, _, e => absurd (pr_inj e).1 (by decide)
  | .app _ _, .bound _, _, _, e => absurd (pr_inj e).1 (by decide)
  | .all _ _, _, h, _, _ => h.elim
  | _, .all _ _, _, h, _ => h.elim
theorem codeF_inj {p : F} : ∀ {r : F}, SectionB.GenX.Adm p → IndOnly p → SectionB.GenX.Adm r → IndOnly r → codeF p = codeF r → p = r := by
  induction p with
  | atom t =>
    intro r h _ k _ e
    cases r with
    | atom u => rw [plain_inj h k (pr_inj e).2]
    | neg => exact absurd (pr_inj e).1 (by decide)
    | disj => exact absurd (pr_inj e).1 (by decide)
    | bind q => cases q <;> exact absurd (pr_inj e).1 (by decide)
  | neg p ih =>
    intro r h i k j e
    cases r with
    | neg r => exact congrArg F.neg (ih (r := r) h i k j (pr_inj e).2)
    | atom => exact absurd (pr_inj e).1 (by decide)
    | disj => exact absurd (pr_inj e).1 (by decide)
    | bind q => cases q <;> exact absurd (pr_inj e).1 (by decide)
  | disj p q ih jh =>
    intro r h i k j e
    cases r with
    | disj r s => have e := pr_inj (pr_inj e).2; rw [ih h.1 i.1 k.1 j.1 e.1, jh h.2 i.2 k.2 j.2 e.2]
    | atom => exact absurd (pr_inj e).1 (by decide)
    | neg => exact absurd (pr_inj e).1 (by decide)
    | bind q => cases q <;> exact absurd (pr_inj e).1 (by decide)
  | bind q a p ih =>
    intro r h i k j e
    cases r with
    | bind q' b r =>
      have := i.1; have := j.1; subst a; subst b
      cases q <;> cases q' <;> have e := pr_inj e <;> first | exact absurd e.1 (by decide) | exact congrArg _ (ih (r := r) h i.2 k j.2 e.2)
    | atom => cases q <;> exact absurd (pr_inj e).1 (by decide)
    | neg => cases q <;> exact absurd (pr_inj e).1 (by decide)
    | disj => cases q <;> exact absurd (pr_inj e).1 (by decide)

structure Henkin (G : Ctx) (𝒯 : F → Prop) : Prop where
  neg : ∀ p, Fine G p → (𝒯 (.neg p) ↔ ¬ 𝒯 p)
  disj : ∀ p r, Fine G p → Fine G r → (𝒯 (.disj p r) ↔ 𝒯 p ∨ 𝒯 r)
  all : ∀ q, Fine G (.bind univ .ind q) → (𝒯 (.bind univ .ind q) ↔ ∀ y, G y = some .ind → 𝒯 (at' y q))
  ex : ∀ q, Fine G (.bind exist .ind q) → (𝒯 (.bind exist .ind q) ↔ ∃ y, G y = some .ind ∧ 𝒯 (at' y q))

open Classical in
theorem henkin (K : Full2 G D) (sup : GenX.Supply G) {d : F} (h : Unp G D d) : ∃ 𝒯 : F → Prop, Henkin G 𝒯 ∧ ¬ 𝒯 d := by
  let P : Nat → F := fun n => if e : ∃ p, Fine G p ∧ codeF p = n then e.choose else d
  have okP : ∀ n, Fine G (P n) := fun n => by
    show Fine G (if e : _ then _ else _)
    split
    · rename_i e; exact e.choose_spec.1
    · exact h.fine
  have hit : ∀ p, Fine G p → P (codeF p) = p := fun p o => by
    have e : ∃ r, Fine G r ∧ codeF r = codeF p := ⟨p, o, rfl⟩
    show (if e : _ then _ else _) = _
    rw [dite_eq_left e]
    exact codeF_inj e.choose_spec.1.good.adm e.choose_spec.1.good.ind o.good.adm o.good.ind e.choose_spec.2
  let S := {δ : F // Unp G D δ}
  let next : Nat → S → S := fun n δ => ⟨(extend K sup δ.2 (okP n)).choose, (extend K sup δ.2 (okP n)).choose_spec.1⟩
  let c : Nat → S := fun n => Nat.rec ⟨d, h⟩ (fun n δ => next n δ) n
  have step : ∀ n, D (impliesF (c n).1 (c (n+1)).1) ∧ Settles G D (c (n+1)).1 (P n) := fun n => (extend K sup (c n).2 (okP n)).choose_spec.2
  have mono : ∀ n k, D (impliesF (c n).1 (c (n+k)).1) := fun n k => by
    induction k with
    | zero => exact K.kit.id' sup (c n).2.fine
    | succ k ih => exact K.kit.syl sup (c n).2.fine (c (n+k)).2.fine (c (n+k+1)).2.fine ih (step (n+k)).1
  let 𝒯 : F → Prop := fun p => ∃ n, D (disj (c n).1 p)
  have up : ∀ {p}, Fine G p → ∀ {n}, D (disj (c n).1 p) → ∀ k, D (disj (c (n+k)).1 p) := fun o _ a k =>
    weaken K sup (c _).2.fine (c _).2.fine o (mono _ k) a
  have two : ∀ {p q}, Fine G p → Fine G q → 𝒯 p → 𝒯 q → ∃ n, D (disj (c n).1 p) ∧ D (disj (c n).1 q) := fun op oq ⟨n, a⟩ ⟨m, b⟩ =>
    ⟨n+m, up op a m, Nat.add_comm m n ▸ up oq b n⟩
  have clash : ∀ {p}, Fine G p → 𝒯 p → 𝒯 (.neg p) → False := fun o a b => by
    obtain ⟨n, x, y⟩ := two o o.neg a b
    exact not_both K sup (c n).2 o x y
  have settle : ∀ p, Fine G p → ∃ n, Settles G D (c n).1 p := fun p o => ⟨codeF p + 1, by have := (step (codeF p)).2; rwa [hit p o] at this⟩
  have total : ∀ p, Fine G p → 𝒯 p ∨ 𝒯 (.neg p) := fun p o => by
    obtain ⟨n, s⟩ := settle p o; exact s.either.imp (⟨n, ·⟩) (⟨n, ·⟩)
  have infer : ∀ {p q}, Fine G p → Fine G q → D (impliesF p q) → 𝒯 p → 𝒯 q := fun op oq a ⟨n, b⟩ => ⟨n, conseq K sup (c n).2.fine op oq a b⟩
  refine ⟨𝒯, ⟨fun p o => ⟨fun a b => clash o b a, fun n => (total p o).resolve_left n⟩, ?_, ?_, ?_⟩, fun a => clash h.fine a ⟨0, back K sup h.fine h.fine (K.kit.id' sup h.fine)⟩⟩
  · intro p r op or'
    constructor
    · intro a
      refine Classical.byContradiction fun n => ?_
      have np := (total p op).resolve_left fun k => n (.inl k)
      have nr := (total r or').resolve_left fun k => n (.inr k)
      obtain ⟨i, x, y⟩ := two op.neg or'.neg np nr
      have hc := (c i).2.fine
      exact clash (op.disj or') a ⟨i, back K sup hc (op.disj or') (cases' K sup op or' hc (turn K sup hc op x) (turn K sup hc or' y))⟩
    · exact fun a => a.elim (infer op (op.disj or') (left' K sup op or')) (infer or' (op.disj or') (right' K sup op or'))
  · intro q o
    have ⟨hq, u⟩ := body_of o
    constructor
    · exact fun a y hy => infer o (hq.at' hy) (K.kit.spec sup hy hq u) a
    · intro a
      obtain ⟨n, s⟩ := settle _ o
      refine s.either.elim (⟨n, ·⟩) fun x => ?_
      obtain ⟨y, hy, e⟩ := s.all q rfl x
      exact (clash (hq.at' hy) (a y hy) ⟨n, e⟩).elim
  · intro q o
    have ⟨hq, u⟩ := body_of o
    constructor
    · intro a
      obtain ⟨n, s⟩ := settle _ o
      rcases s.either with x | x
      · obtain ⟨y, hy, e⟩ := s.ex q rfl x; exact ⟨y, hy, n, e⟩
      · exact (clash o a ⟨n, x⟩).elim
    · exact fun ⟨y, hy, a⟩ => infer (hq.at' hy) o (K.kit.exI hy hq) a

/-! ## 4. The model made of names -/

abbrev Nm (G : Ctx) : Type := {y : Nat // G y = some .ind}
def den (𝒯 : F → Prop) (d : Nm G) : (k : Ty) → T → Dom (Nm G) k
  | .ind, _ => d
  | .prop, t => (𝒯 (.atom t) : Prop)
  | .arr .ind k, t => fun y : Nm G => den 𝒯 d k (app t (free y.1))
  | .arr .prop k, _ => fun _ => dom_default d k
  | .arr (.arr _ _) k, _ => fun _ => dom_default d k
def denN (𝒯 : F → Prop) (d : Nm G) (y : Nat) : (k : Ty) → G y = some k → Dom (Nm G) k
  | .ind, h => (⟨y, h⟩ : Nm G)
  | .prop, _ => den 𝒯 d .prop (free y)
  | .arr a b, _ => den 𝒯 d (.arr a b) (free y)
open Classical in
noncomputable def σN (G : Ctx) (𝒯 : F → Prop) (d : Nm G) (y : Nat) : TV (Nm G) :=
  if h : ∃ k, G y = some k then some ⟨h.choose, denN 𝒯 d y h.choose h.choose_spec⟩ else none
theorem σN_some {𝒯 : F → Prop} {d : Nm G} {y : Nat} {k : Ty} (h : G y = some k) : σN G 𝒯 d y = some ⟨k, denN 𝒯 d y k h⟩ := by
  have e : ∃ k, G y = some k := ⟨k, h⟩
  have : ∀ b (m : G y = some b), (some ⟨b, denN 𝒯 d y b m⟩ : TV (Nm G)) = some ⟨k, denN 𝒯 d y k h⟩ := fun b m => by
    have q : b = k := Option.some.inj (m.symm.trans h)
    subst q; rfl
  rw [σN, dite_eq_left e]; exact this _ e.choose_spec
theorem σN_model (𝒯 : F → Prop) (d : Nm G) : TModels G (σN G 𝒯 d) := fun _ _ h => ⟨_, σN_some h⟩

theorem den_term (hG : FlatC G) {𝒯 : F → Prop} {d : Nm G} (ρ : Nat → TV (Nm G)) {t : T} : ∀ {k : Ty}, Has G emptyB t k → PlainTerm t →
    (k = .ind ∧ ∃ y, t = free y ∧ G y = some .ind) ∨ (Fn k ∧ tev (σN G 𝒯 d) t ρ = some ⟨k, den 𝒯 d k t⟩) := by
  induction t with
  | free y =>
    intro k h _
    cases h with | var h =>
      rcases hG y k h with e | f
      · subst e; exact .inl ⟨rfl, y, rfl, h⟩
      · refine .inr ⟨f, (σN_some h).trans ?_⟩
        cases k with | ind => exact f.elim | prop => rfl | arr => rfl
  | bound i => intro k h _; cases h with | idx h => cases h
  | app t u ih jh =>
    intro k h p
    cases h with | ap h m =>
      rcases ih h p.1 with ⟨e, _⟩ | ⟨f, v⟩
      · cases e
      · obtain ⟨e, f⟩ := f
        subst e
        rcases jh m p.2 with ⟨_, y, e, hy⟩ | ⟨g, _⟩
        · subst e
          refine .inr ⟨f, ?_⟩
          show tapp (tev _ t ρ) (σN G 𝒯 d y) = _
          rw [v, σN_some hy]; exact tapp_same (a := .ind) _ _
        · exact g.elim
  | all _ _ _ => intro _ _ p; exact p.elim

def fsize : F → Nat
  | .atom _ => 0
  | .neg p => fsize p + 1
  | .disj p r => fsize p + fsize r + 1
  | .bind _ _ p => fsize p + 1
theorem fsize_apply {p : F} : ∀ {s : Action}, fsize (applyF s p) = fsize p := by
  induction p with
  | atom => exact rfl
  | neg _ ih => intro s; show _ + 1 = _; rw [ih]; rfl
  | disj _ _ ih jh => intro s; show _ + _ + 1 = _; rw [ih, jh]; rfl
  | bind _ _ _ ih => intro s; show _ + 1 = _; rw [ih]; rfl
theorem rF_all {α : Type} (p : F) : ∀ σ ρ : Nat → TV α, rF (fun _ _ => True) σ p ρ ↔ tF σ p ρ := by
  induction p with
  | atom => exact fun _ _ => .rfl
  | neg _ ih => exact fun σ ρ => not_congr (ih σ ρ)
  | disj _ _ ih jh => exact fun σ ρ => or_congr (ih σ ρ) (jh σ ρ)
  | bind q a p ih =>
    intro σ ρ
    cases q with
    | univ => exact ⟨fun h v => (ih _ _).mp (h v trivial), fun h v _ => (ih _ _).mpr (h v)⟩
    | exist => exact ⟨fun ⟨v, _, h⟩ => ⟨v, (ih _ _).mp h⟩, fun ⟨v, h⟩ => ⟨v, trivial, (ih _ _).mpr h⟩⟩
theorem tF_open {α : Type} (σ ρ : Nat → TV α) (y : Nat) (u : F) : tF σ (at' y u) ρ ↔ tF σ u (tcons (σ y) ρ) :=
  (rF_all _ _ _).symm.trans ((r_apply u ⟨fun _ => rfl, fun i => by cases i <;> rfl⟩).trans (rF_all _ _ _))

theorem truth (hG : FlatC G) {𝒯 : F → Prop} (H : Henkin G 𝒯) (d : Nm G) (ρ : Nat → TV (Nm G)) : ∀ n p, fsize p ≤ n → Fine G p → (tF (σN G 𝒯 d) p ρ ↔ 𝒯 p) := by
  intro n
  induction n with
  | zero =>
    intro p l o
    cases p with
    | atom t =>
      rcases den_term hG (𝒯 := 𝒯) (d := d) ρ o.ready.1 o.good.adm with ⟨e, _⟩ | ⟨_, v⟩
      · cases e
      · show taccepts (tev _ t ρ) ↔ _
        rw [v]; exact Iff.rfl
    | _ => simp only [fsize] at l; omega
  | succ n ih =>
    intro p l o
    cases p with
    | atom t => exact ih _ (Nat.zero_le _) o
    | neg p =>
      have op : Fine G p := ⟨o.ready, ⟨o.good.adm, o.good.nonvac, o.good.ind⟩⟩
      exact (not_congr (ih p (by simp only [fsize] at l; omega) op)).trans (H.neg p op).symm
    | disj p r =>
      have l : fsize p + fsize r + 1 ≤ n + 1 := l
      have op : Fine G p := ⟨⟨o.ready.1.1, o.ready.2.1⟩, ⟨o.good.adm.1, o.good.nonvac.1, o.good.ind.1⟩⟩
      have or' : Fine G r := ⟨⟨o.ready.1.2, o.ready.2.2⟩, ⟨o.good.adm.2, o.good.nonvac.2, o.good.ind.2⟩⟩
      exact (or_congr (ih p (by omega) op) (ih r (by omega) or')).trans (H.disj p r op or').symm
    | bind k a p =>
      have e : a = .ind := o.good.ind.1
      subst e
      have ⟨hp, _⟩ := body_of o
      have at'' : ∀ y (hy : G y = some .ind), tF (σN G 𝒯 d) p (tcons (some ⟨.ind, (⟨y, hy⟩ : Nm G)⟩) ρ) ↔ 𝒯 (at' y p) := fun y hy => by
        have := tF_open (σN G 𝒯 d) ρ y p
        rw [σN_some hy] at this
        exact this.symm.trans (ih _ (by rw [fsize_apply]; exact Nat.le_of_succ_le_succ l) (hp.at' hy))
      cases k with
      | univ => exact Iff.trans ⟨fun h y hy => (at'' y hy).mp (h ⟨y, hy⟩), fun h v => (at'' v.1 v.2).mpr (h v.1 v.2)⟩ (H.all p o).symm
      | exist => exact Iff.trans ⟨fun ⟨v, h⟩ => ⟨v.1, v.2, (at'' v.1 v.2).mp h⟩, fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, (at'' y hy).mpr h⟩⟩ (H.ex p o).symm

/-! ## 5. Completeness -/

theorem complete (hG : FlatC G) (K : Full2 G D) (sup : GenX.Supply G) {u : F} (o : Fine G u)
    (v : ∀ σ : Nat → TV (Nm G), TModels G σ → ∀ ρ, tF σ u ρ) : D u := by
  refine Classical.byContradiction fun n => ?_
  obtain ⟨𝒯, H, t⟩ := henkin K sup ⟨o, n⟩
  obtain ⟨y, hy, _⟩ := sup u
  exact t ((truth hG H ⟨y, hy⟩ (fun _ => none) _ _ (Nat.le_refl _) o).mp (v _ (σN_model 𝒯 _) _))

theorem gfull (sup : GenX.Supply G) : Full2 G (GTrace G) := ⟨kitG, fun hp => pcG sup hp hp hp hp (.taut v0)⟩
theorem gtrace_complete (hG : FlatC G) (sup : GenX.Supply G) {u : F} (o : Fine G u) (v : ∀ σ : Nat → TV (Nm G), TModels G σ → ∀ ρ, tF σ u ρ) :
    GTrace G u := complete hG (gfull sup) sup o v
theorem gtrace_sound {α : Type} (x : α) {u : F} (d : GTrace G u) : ∀ σ : Nat → TV α, TModels G σ → ∀ ρ, tF σ u ρ := fun σ m ρ =>
  (rF_all _ _ _).mp (r_gtrace (R := fun _ _ => True) (fun k => ⟨dom_default x k, trivial⟩) d σ (fun i a h => (m i a h).imp fun _ e => ⟨trivial, e⟩) ρ)

/-! ## 6. M2 and M3 -/

theorem fine_frag {u : F} (h : SectionB.GenX.Adm u) (i : IndOnly u) : Frag u := by
  induction u with
  | atom => exact h
  | neg _ ih => exact ih h i
  | disj _ _ ih jh => exact ⟨ih h.1 i.1, jh h.2 i.2⟩
  | bind _ _ _ ih => exact ⟨.inl i.1, ih h i.2⟩
/-- Models of the original context are models of the translated one. -/
theorem models_up {α : Type} (hG : FlatC G) {σ : Nat → TV α} (m : TModels G σ) : RMod Full (upC G) σ := fun i a e => by
  have move : ∀ {k : Ty} (v : Dom α k), k = erase a → σ i = some ⟨k, v⟩ → ∃ v : Dom α (erase a), Full a v ∧ σ i = some ⟨erase a, v⟩ :=
    fun v e s => by subst e; exact ⟨v, trivial, s⟩
  cases c : G i with
  | none => simp [upC, c] at e
  | some k =>
    simp only [upC, c, Option.map_some, Option.some.injEq] at e
    obtain ⟨v, s⟩ := m i k c
    exact move v (by rw [← e, up_erase (hG i k c)]) s
theorem supply_sup (sup : GenX.Supply G) : Sup (upC G) .ind := fun N => by
  have : ∀ N, ∃ p : F, ∀ i, i < N → Occurs i p := fun N => by
    induction N with
    | zero => exact ⟨.atom (free 0), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ N ih =>
      obtain ⟨p, h⟩ := ih
      refine ⟨.disj p (.atom (free N)), fun i l => ?_⟩
      by_cases e : i = N
      · subst e; exact .inr rfl
      · exact .inl (h i (by omega))
  obtain ⟨p, h⟩ := this N
  obtain ⟨z, hz, f⟩ := sup p
  exact ⟨z, Classical.byContradiction fun n => f (h z (by omega)), upC_some hz⟩
theorem flat_fo {k : Ty} (h : Flat k) : FOTy (up k) := by
  have : ∀ {k : Ty}, Fn k → AllInd (places k) := fun {k} => by
    induction k with
    | ind => exact fun h => h.elim
    | prop => exact fun _ => trivial
    | arr _ _ _ ih => exact fun h => ih h.2
  rcases h with e | h
  · subst e; trivial
  · rw [up_fn h]; exact this h
/-- The translation of an M2 first-order formula is first-order. -/
theorem lift_fo (hG : FlatC G) {u : F} (i : IndOnly u) : FO (upC G) (lift u) := by
  refine ⟨?_, fun y a _ e => ?_⟩
  · induction u with
    | atom => trivial
    | neg _ ih => exact ih i
    | disj _ _ ih jh => exact ⟨ih i.1, jh i.2⟩
    | bind _ _ _ ih => exact ⟨by rw [i.1]; rfl, ih i.2⟩
  · cases c : G y with
    | none => simp [upC, c] at e
    | some k => simp only [upC, c, Option.map_some, Option.some.injEq] at e; exact e ▸ flat_fo (hG y k c)

theorem retype {α : Type} {t : TV α} {j k : Ty} (v : Dom α j) (e : j = k) (s : t = some ⟨j, v⟩) : ∃ v : Dom α k, t = some ⟨k, v⟩ := by
  subst e; exact ⟨v, s⟩

/-- **CC-061. For first-order formulas M2 and M3 prove the same**, whatever is
    added to M3 by way of comprehension and reducibility: provability in `GTrace`,
    in A0, in A0 with every comprehension and reducibility axiom, and truth in all
    typed models coincide. -/
theorem four_agree (hG : FlatC G) (sup : GenX.Supply G) {u : F} (o : Fine G u) :
    (GTrace G u ↔ RTrace (upC G) None' (lift u)) ∧
    (GTrace G u ↔ RTrace (upC G) (AllAx (upC G)) (lift u)) ∧
    (GTrace G u ↔ ∀ (α : Type) (_ : α) (σ : Nat → TV α), TModels G σ → ∀ ρ, tF σ u ρ) := by
  obtain ⟨y, hy, _⟩ := sup u
  have fr := fine_frag o.good.adm o.good.ind
  have down : RTrace (upC G) (AllAx (upC G)) (lift u) → GTrace G u := fun d =>
    gtrace_complete hG sup o fun σ m ρ => (lift_meaning fr σ ρ).mp (r_sound all_full d σ (models_up hG m) ρ)
  have weak : RTrace (upC G) None' (lift u) → RTrace (upC G) (AllAx (upC G)) (lift u) := fun d => d.mono fun _ h => h.elim
  have up' : GTrace G u → RTrace (upC G) (AllAx (upC G)) (lift u) ∧ RTrace (upC G) None' (lift u) := fun d => by
    have k : RTrace (upC G) None' (lift u) := by
      refine fo_complete (supply_sup sup) (lift_typed hG flat_empty fr o.ready.1) (lift_fo hG o.good.ind) fun σ m ρ => ?_
      refine (lift_meaning fr σ ρ).mpr (gtrace_sound (⟨y, upC_some hy⟩ : M3.Nm (upC G)) d σ (fun i k e => ?_) ρ)
      obtain ⟨v, _, s⟩ := m i _ (upC_some e)
      exact retype v (up_erase (hG i k e)) s
    exact ⟨weak k, k⟩
  exact ⟨⟨fun d => (up' d).2, fun d => down (weak d)⟩, ⟨fun d => (up' d).1, down⟩,
    ⟨fun d _ x => gtrace_sound x d, fun v => gtrace_complete hG sup o (v _ ⟨y, hy⟩)⟩⟩

/-- **CC-062.** Three forms of one open question, for this language: `XTrace`
    proves what `GTrace` proves; `XTrace` has ∗1·2 at every admissible formula;
    `XTrace` proves every formula true in all typed models. -/
theorem gtrace_eq_xtrace_iff (hG : FlatC G) (sup : GenX.Supply G) :
    ((∀ u, Fine G u → GTrace G u → XTrace G u) ↔ ∀ p, Fine G p → XTrace G (impliesF (disj p p) p)) ∧
    ((∀ u, Fine G u → GTrace G u → XTrace G u) ↔
      ∀ u, Fine G u → (∀ (α : Type) (_ : α) (σ : Nat → TV α), TModels G σ → ∀ ρ, tF σ u ρ) → XTrace G u) := by
  constructor
  · constructor
    · exact fun h p hp => h _ ((hp.disj hp).neg.disj hp) ((gfull sup).taut hp)
    · intro h u o d
      obtain ⟨y, hy, _⟩ := sup u
      exact complete hG ⟨kitX, fun {p} => h p⟩ sup o (gtrace_sound (⟨y, hy⟩ : Nm G) d)
  · exact forall_congr' fun u => forall_congr' fun o => imp_congr (four_agree hG sup o).2.2 .rfl

end M3.InM2

#print axioms M3.InM2.cut
#print axioms M3.InM2.swap'
#print axioms M3.InM2.turn
#print axioms M3.InM2.back
#print axioms M3.InM2.left'
#print axioms M3.InM2.right'
#print axioms M3.InM2.weaken
#print axioms M3.InM2.conseq
#print axioms M3.InM2.cases'
#print axioms M3.InM2.genD
#print axioms M3.InM2.not_both
#print axioms M3.InM2.extend
#print axioms M3.InM2.plain_inj
#print axioms M3.InM2.codeF_inj
#print axioms M3.InM2.henkin
#print axioms M3.InM2.σN_some
#print axioms M3.InM2.σN_model
#print axioms M3.InM2.den_term
#print axioms M3.InM2.fsize_apply
#print axioms M3.InM2.rF_all
#print axioms M3.InM2.tF_open
#print axioms M3.InM2.truth
#print axioms M3.InM2.complete
#print axioms M3.InM2.gfull
#print axioms M3.InM2.gtrace_complete
#print axioms M3.InM2.gtrace_sound
#print axioms M3.InM2.fine_frag
#print axioms M3.InM2.models_up
#print axioms M3.InM2.supply_sup
#print axioms M3.InM2.flat_fo
#print axioms M3.InM2.lift_fo
#print axioms M3.InM2.retype
#print axioms M3.InM2.four_agree
#print axioms M3.InM2.gtrace_eq_xtrace_iff
