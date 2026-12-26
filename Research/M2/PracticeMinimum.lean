import Research.M2.PracticeRoutes

/-
CC-152 · How far ∗9·1 has to be generalized.
Experimental, AI-drafted, pending review by Codex. No earlier calculus is changed.

All the calculi here are `HistX` with ∗9·1 at more functions; ∗9·11 stays elementary.

Depth     : no quantifier (`HistX`) is too few for ∗9·21, ∗9·22, ∗9·3; one is enough for each.
Polarity  : functions with ∀ only, any number of them and in any place, do not help: `AllU` proves
            none of the three (`not_allU`). One ∃ in the function of line (3) is what is needed.
Structure : `Line3`, with the exact form (∃y). α(x) ∨ β(y) of line (3), proves ∗9·21 and ∗9·22 (`line3_921`,
            `line3_922`) and not ∗9·3 (`not_line3_93`). `Prac` proves all three and ∗9·31.
Prefix    : `Stage`, ∗9·1 at (∃y).φ(x, y), and `Prac` contain neither the other (`prac_stage`).
None of this says that `Prac` is the least calculus that proves the four.
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X S11B S11 Multi

variable {G : Ctx} {A : F → Prop} {p q r u v w a b : F} {x y z c n : Nat} {k : Ty}

/-! ## `Line3` does not prove ∗9·3 -/

mutual
/-- No conjunction has a quantifier that comes out as ∃ in both parts. -/
def NB : F → Prop
  | .atom _ => True
  | .neg p => NB' p
  | .disj p r => NB p ∧ NB r
  | .bind _ _ p => NB p
def NB' : F → Prop
  | .atom _ => True
  | .neg p => NB p
  | .disj p r => NB' p ∧ NB' r ∧ ((cnt p).2 = 0 ∨ (cnt r).2 = 0)
  | .bind _ _ p => NB' p
end
theorem nb_few (p : F) : ((cnt p).1 ≤ 1 → NB p) ∧ ((cnt p).2 ≤ 1 → NB' p) := by
  induction p with
  | atom => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | neg p ih => exact ⟨ih.2, ih.1⟩
  | disj p r ih jh =>
    simp only [cnt]
    exact ⟨fun h => ⟨ih.1 (by omega), jh.1 (by omega)⟩, fun h => ⟨ih.2 (by omega), jh.2 (by omega), by omega⟩⟩
  | bind c k p ih => cases c <;> simp only [cnt] <;> exact ⟨fun h => ih.1 (by omega), fun h => ih.2 (by omega)⟩
theorem nb_apply (p : F) : ∀ s, (NB (applyF s p) ↔ NB p) ∧ (NB' (applyF s p) ↔ NB' p) := by
  induction p with
  | atom => exact fun _ => ⟨Iff.rfl, Iff.rfl⟩
  | neg p ih => exact fun s => ⟨(ih s).2, (ih s).1⟩
  | disj p r ih jh => exact fun s => ⟨and_congr (ih s).1 (jh s).1, and_congr (ih s).2 (and_congr (jh s).2 (by rw [cnt_apply, cnt_apply]))⟩
  | bind c k p ih => exact fun s => ⟨(ih _).1, (ih _).2⟩
theorem nb_go (p : F) : (NB p → NB (go univ k p)) ∧ (NB' p → NB' (go exist k p)) := by
  have up := fun q => nb_apply q (openA (free 0))
  have uc := fun q => cnt_apply (openA (free 0)) q
  induction p with
  | atom | bind => exact ⟨id, id⟩
  | neg p ih => exact ⟨ih.2, ih.1⟩
  | disj p r ih jh =>
    by_cases hp : GenX.Uses 0 p
    · by_cases hr : GenX.Uses 0 r
      · simp only [go, hp, hr, ite_true]; exact ⟨id, id⟩
      · simp only [go, hp, hr, ite_true, ite_false]
        exact ⟨fun h => ⟨ih.1 h.1, (up r).1.mpr h.2⟩, fun h => ⟨ih.2 h.1, (up r).2.mpr h.2.1, by rw [(cnt_go p).1, un, uc]; exact h.2.2⟩⟩
    · simp only [go, hp, ite_false]
      exact ⟨fun h => ⟨(up p).1.mpr h.1, jh.1 h.2⟩, fun h => ⟨(up p).2.mpr h.1, jh.2 h.2.1, by rw [(cnt_go r).1, un, uc]; exact h.2.2⟩⟩
theorem nb_sink (h : NB p) : NB (sink univ k p) := by
  unfold sink; split
  · exact (nb_go p).1 h
  · exact (nb_apply p _).1.mpr h
theorem cnt_sink (p : F) : (cnt (sink exist k p)).1 ≤ (cnt p).1 + 1 ∧ (cnt (sink univ k p)).1 ≤ (cnt p).1 := by
  unfold sink; split
  · rw [(cnt_go p).1, (cnt_go p).2]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · rw [un, cnt_apply]; exact ⟨Nat.le_succ _, Nat.le_refl _⟩
/-- **What every theorem of `Line3` is like.** -/
theorem line3_nb (h : Line3 G p) : NB (inner p) := by
  have np : ∀ {p}, Plain p → NB (inner p) := fun h => by rw [inner_plain h]; exact (nb_few _).1 (by rw [cnt_plain h]; exact Nat.zero_le _)
  induction h with
  | pm12 a _ => exact np ⟨⟨a, a⟩, a⟩
  | pm13 a b _ _ => exact np ⟨b, a, b⟩
  | pm14 a b _ _ => exact np ⟨⟨a, b⟩, b, a⟩
  | pm15 a b d _ _ _ => exact np ⟨⟨a, b, d⟩, b, a, d⟩
  | pm16 a b d _ _ _ => exact np ⟨⟨b, d⟩, ⟨a, b⟩, a, d⟩
  | pm21 a _ => exact np ⟨a, a⟩
  | @pm91 u y k a _ _ =>
    rcases a with a | ⟨j, a, b, rfl, la, lb, oa, ob⟩
    · refine (nb_few _).1 ?_
      have := (cnt_sink (k := k) u).1
      simp only [inner, inner_apply, inner_plain a, cnt, cnt_apply, cnt_plain a] at this ⊢; omega
    · have ob' : ¬ GenX.Uses 0 (sink exist j b) := fun h => ob ((inner_uses (.bind exist j b) 0).mp (by simpa only [inner, inner_plain lb] using h))
      have e : sink exist j (disj a b) = disj (un a) (shift (un (sink exist j b))) := by
        rw [shift_eq ob']; have := sink_right (k := j) exist b (un a); rwa [shift_eq oa] at this
      have ca := cnt_plain la
      have cb := cnt_plain lb
      have c1 := (cnt_sink (k := j) b).1
      have c2 := (cnt_sink (k := k) (un a)).1
      have z : (cnt (sink exist j b)).2 = 0 := by unfold sink; split <;> simp only [(cnt_go b).1, un, cnt_apply, cb]
      simp only [inner, inner_plain la, inner_plain lb, inner_apply]
      rw [e, sink_left]
      rw [un, cnt_apply, ca] at c2
      rw [cb] at c1
      exact ⟨(nb_apply _ _).2.mpr ((nb_few _).2 (by simp only [cnt, un, shift, cnt_apply, ca, z]; decide)),
        (nb_few _).1 c2, (nb_few _).1 (by rw [un, cnt_apply]; exact c1)⟩
  | @pm911 i j k u l r f =>
    have a := f.elementary
    refine (nb_few _).1 ?_
    have := (cnt_sink (k := k) u).1
    simp only [f.leftEq, f.rightEq, inner, inner_apply, inner_plain a, cnt, cnt_apply, cnt_plain a] at this ⊢; omega
  | detach _ _ _ jh => exact jh.2
  | context s _ ih => rw [inner_step s]; exact ih
  | unfoldDef s _ _ ih => rw [← inner_step s]; exact ih
  | generalize _ _ _ ih => show NB (sink univ _ (inner (abstractF _ _))); rw [inner_apply]; exact nb_sink ((nb_apply _ _).1.mpr ih)
/-- **The form of line (3) alone does not give ∗9·3.** -/
theorem not_line3_93 (ou : GenX.Uses 0 u) (l : Plain u) : ¬ Line3 G (disj (every u) (every u) ⇒ every u) := fun h => by
  have k := (line3_nb h).1.2.2
  have e : (cnt (inner (every u))).2 = 1 := by
    simp only [inner, inner_plain l, sink, ou, ite_true, (cnt_go u).2, cnt_plain l]
  rw [e] at k; exact k.elim nofun nofun
theorem line3_strict (ou : GenX.Uses 0 u) (sup : GenX.Supply G) (hu : Body G u) (l : Plain u) :
    (∀ p, Line3 G p → Prac G p) ∧ Prac G (disj (every u) (every u) ⇒ every u) ∧ ¬ Line3 G (disj (every u) (every u) ⇒ every u) :=
  ⟨fun _ => line3_prac, p9_3 sup hu ou l, not_line3_93 ou l⟩

/-! ## Quantifiers of one kind only -/

/-- Every quantifier of the function comes out as ∀. -/
def NoEx (u : F) : Prop := (cnt u).1 = 0
/-- `HistX` with ∗9·1 at every function whose quantifiers all come out as ∀. -/
abbrev AllU (G : Ctx) : F → Prop := HTrace XAtStep NoEx G

/-- How many ∃ have no ∀ in their scope, and how many ∀ have no ∃. -/
def fr : F → Nat × Nat
  | .atom _ => (0, 0)
  | .neg p => ((fr p).2, (fr p).1)
  | .disj p r => ((fr p).1 + (fr r).1, (fr p).2 + (fr r).2)
  | .bind .exist _ p => (if (cnt p).2 = 0 then (fr p).1 + 1 else (fr p).1, (fr p).2)
  | .bind .univ _ p => ((fr p).1, if (cnt p).1 = 0 then (fr p).2 + 1 else (fr p).2)
theorem fr_apply (p : F) : ∀ s, fr (applyF s p) = fr p := by
  induction p with
  | atom => exact fun _ => rfl
  | neg p ih => exact fun s => by simp only [applyF, fr, ih]
  | disj p r ih jh => exact fun s => by simp only [applyF, fr, ih, jh]
  | bind c k p ih => exact fun s => by cases c <;> simp only [applyF, fr, ih, cnt_apply]
theorem fr_cnt (p : F) : (fr p).1 ≤ (cnt p).1 ∧ (fr p).2 ≤ (cnt p).2 := by
  induction p with
  | atom => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | neg p ih => exact ⟨ih.2, ih.1⟩
  | disj p r ih jh => exact ⟨Nat.add_le_add ih.1 jh.1, Nat.add_le_add ih.2 jh.2⟩
  | bind c k p ih => cases c <;> simp only [fr, cnt] <;> constructor <;> (try split) <;> omega
theorem fr_go (p : F) : (fr (go univ k p)).1 ≤ (fr p).1 ∧ (fr (go exist k p)).2 ≤ (fr p).2 := by
  induction p with
  | atom | bind => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | neg p ih => exact ⟨ih.2, ih.1⟩
  | disj p r ih jh =>
    by_cases hp : GenX.Uses 0 p
    · by_cases hr : GenX.Uses 0 r
      · simp only [go, hp, hr, ite_true]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · simp only [go, hp, hr, ite_true, ite_false, fr, un, fr_apply]; omega
    · simp only [go, hp, ite_false, fr, un, fr_apply]; omega
theorem fr_sink (p : F) : (fr (sink univ k p)).1 ≤ (fr p).1 := by
  unfold sink; split
  · exact (fr_go p).1
  · rw [un, fr_apply]; exact Nat.le_refl _

def IsBind (p : F) : Prop := ∃ c k q, p = .bind c k q
/-- Behind universal quantifiers, ∼α ∨ β, where α and β have the same skeleton, β at most one ∃ with no ∀ in its
    scope, and β begins with a quantifier if α does with ∀. -/
def Inst : F → Prop
  | .disj (.neg p) r => sk p = sk r ∧ (fr r).1 ≤ 1 ∧ ((∃ k q, p = .bind univ k q) → IsBind r)
  | .bind .univ _ p => Inst p
  | _ => False
theorem bind_apply (s : Action) (h : IsBind p) : IsBind (applyF s p) := by obtain ⟨c, k, q, rfl⟩ := h; exact ⟨_, _, _, rfl⟩
theorem root_apply {s : Action} {c : Q} (h : ∃ k q, applyF s p = .bind c k q) : ∃ k q, p = .bind c k q := by
  obtain ⟨k, q, h⟩ := h
  cases p with
  | bind d j p => cases h; exact ⟨_, _, rfl⟩
  | atom | neg | disj => cases h
theorem sk_go (c : Q) (p : F) : sk (go c k p) = sk p := by
  induction p generalizing c with
  | atom | bind => rfl
  | neg p ih => exact congrArg Sk.no (ih _)
  | disj p r ih jh => simp only [go]; split <;> (try split) <;> simp only [sk, un, sk_apply, ih, jh]
theorem sk_sink (c : Q) (p : F) : sk (sink c k p) = sk p := by
  unfold sink; split
  · exact sk_go c p
  · exact sk_apply _ _
theorem sk_inner (p : F) : sk (inner p) = sk p := by
  induction p with
  | atom => rfl
  | neg p ih => exact congrArg Sk.no ih
  | disj p r ih jh => simp only [inner, sk, ih, jh]
  | bind c k p ih => exact (sk_sink c _).trans ih
theorem root_go (o : GenX.Uses 0 p) (h : ∃ j q, go exist k p = .bind univ j q) : False := by
  obtain ⟨j, q, h⟩ := h
  cases p with
  | atom | bind => cases h
  | neg => cases h
  | disj a b => simp only [go] at h; split at h <;> (try split at h) <;> cases h
theorem inst_apply (p : F) : ∀ s, Inst p → Inst (applyF s p) := by
  induction p with
  | atom | neg => exact fun _ h => h.elim
  | disj p r _ _ =>
    intro s h
    cases p with
    | neg p =>
      obtain ⟨a, b, c⟩ := h
      exact ⟨by rw [sk_apply, sk_apply]; exact a, by rw [fr_apply]; exact b, fun r => bind_apply s (c (root_apply r))⟩
    | atom | disj | bind => exact h.elim
  | bind c k p ih =>
    intro s h
    cases c with
    | univ => exact ih _ h
    | exist => exact h.elim
theorem inst_sink (h : Inst p) : Inst (sink univ k p) := by
  unfold sink
  split
  · next o =>
    match p, h with
    | .bind .univ _ p, h => exact h
    | .disj (.neg p) r, h =>
      obtain ⟨a, b, c⟩ := h
      by_cases hp : GenX.Uses 0 (.neg p)
      · by_cases hr : GenX.Uses 0 r
        · simp only [go, hp, hr, ite_true]; exact ⟨a, b, c⟩
        · simp only [go, hp, hr, ite_true, ite_false, flipQ]
          exact ⟨by rw [sk_go, un, sk_apply]; exact a, by rw [un, fr_apply]; exact b, fun r => (root_go (p := p) hp r).elim⟩
      · simp only [go, hp, ite_false]
        refine ⟨by rw [sk_go, sk_apply]; exact a, Nat.le_trans (fr_go r).1 b, fun x => ?_⟩
        obtain ⟨_, _, _, e⟩ := c (root_apply x)
        subst e; exact ⟨_, _, _, rfl⟩
  · exact inst_apply p _ h
theorem fr_few (h : (cnt p).1 = 0) : (fr (sink exist k p)).1 ≤ 1 := Nat.le_trans (fr_cnt _).1 (by have := (cnt_sink (k := k) p).1; omega)
theorem cnt_inner_le (p : F) : (cnt (inner p)).1 ≤ (cnt p).1 ∧ (cnt (inner p)).2 ≤ (cnt p).2 := by
  induction p with
  | atom => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | neg p ih => exact ⟨ih.2, ih.1⟩
  | disj p r ih jh => exact ⟨Nat.add_le_add ih.1 jh.1, Nat.add_le_add ih.2 jh.2⟩
  | bind c k p ih =>
    show (cnt (sink c k (inner p))).1 ≤ _ ∧ (cnt (sink c k (inner p))).2 ≤ _
    unfold sink; split
    · cases c with
      | univ => rw [(cnt_go _).2]; exact ⟨ih.1, Nat.succ_le_succ ih.2⟩
      | exist => rw [(cnt_go _).1]; exact ⟨Nat.succ_le_succ ih.1, ih.2⟩
    · rw [un, cnt_apply]; cases c <;> simp only [cnt] <;> omega
/-- **A theorem of `AllU` has at most one ∃ with no ∀ in its scope, or is of the form of an instance of ∗9·1.** -/
theorem allU_form (h : AllU G p) : (fr (inner p)).1 ≤ 1 ∨ Inst (inner p) := by
  have np : ∀ {p}, Plain p → (fr (inner p)).1 ≤ 1 ∨ Inst (inner p) := fun h => by
    rw [inner_plain h]; exact .inl (Nat.le_trans (fr_cnt _).1 (by rw [cnt_plain h]; exact Nat.zero_le _))
  induction h with
  | pm12 a _ => exact np ⟨⟨a, a⟩, a⟩
  | pm13 a b _ _ => exact np ⟨b, a, b⟩
  | pm14 a b _ _ => exact np ⟨⟨a, b⟩, b, a⟩
  | pm15 a b d _ _ _ => exact np ⟨⟨a, b, d⟩, b, a, d⟩
  | pm16 a b d _ _ _ => exact np ⟨⟨b, d⟩, ⟨a, b⟩, a, d⟩
  | pm21 a _ => exact np ⟨a, a⟩
  | @pm91 u y k a _ _ =>
    refine .inr ?_
    simp only [inner, inner_apply]
    refine ⟨by rw [sk_apply, sk_sink], fr_few (Nat.le_zero.mp (Nat.le_trans (cnt_inner_le u).1 (Nat.le_of_eq a))), fun h => ?_⟩
    obtain ⟨j, q, e⟩ := root_apply h
    rw [e]; unfold sink; split
    · exact ⟨_, _, _, rfl⟩
    · exact ⟨_, _, _, rfl⟩
  | @pm911 i j k u l r f =>
    have a := f.elementary
    refine .inl (Nat.le_trans (fr_cnt _).1 ?_)
    have := (cnt_sink (k := k) u).1
    simp only [f.leftEq, f.rightEq, inner, inner_apply, inner_plain a, cnt, cnt_apply, cnt_plain a] at this ⊢; omega
  | detach _ _ _ jh => exact .inl (jh.elim (fun h => Nat.le_trans (Nat.le_add_left _ _) h) fun h => h.2.1)
  | context s _ ih => rw [inner_step s]; exact ih
  | unfoldDef s _ _ ih => rw [← inner_step s]; exact ih
  | generalize _ _ _ ih =>
    show (fr (sink univ _ (inner (abstractF _ _)))).1 ≤ 1 ∨ Inst (sink univ _ (inner (abstractF _ _)))
    rw [inner_apply]
    exact ih.imp (fun h => Nat.le_trans (fr_sink _) (by rw [fr_apply]; exact h)) fun h => inst_sink (inst_apply _ _ h)

/-- The parts of the three propositions: one quantifier before an elementary matrix. -/
theorem fr_one (o : GenX.Uses 0 u) (l : Plain u) : fr (inner (ex u)) = (1, 0) ∧ fr (inner (every u)) = (0, 1) := by
  have g : ∀ {p : F}, Plain p → (∀ c : Q, (c = exist → fr (go c .ind p) = (1, 0)) ∧ (c = univ → fr (go c .ind p) = (0, 1))) := by
    intro p
    induction p with
    | atom => exact fun _ c => ⟨fun e => by subst e; rfl, fun e => by subst e; rfl⟩
    | bind => exact fun h => h.elim
    | neg p ih => exact fun h c => ⟨fun e => by subst e; simp only [go, flipQ, fr, (ih h univ).2 rfl], fun e => by subst e; simp only [go, flipQ, fr, (ih h exist).1 rfl]⟩
    | disj p r ih jh =>
      intro h c
      have z : ∀ {q : F}, Plain q → fr q = (0, 0) := fun {q} h => by
        have := fr_cnt q; rw [cnt_plain h] at this; exact Prod.ext (Nat.le_zero.mp this.1) (Nat.le_zero.mp this.2)
      by_cases hp : GenX.Uses 0 p
      · by_cases hr : GenX.Uses 0 r
        · simp only [go, hp, hr, ite_true]
          exact ⟨fun e => by subst e; simp only [fr, z h.1, z h.2, cnt, cnt_plain h.1, cnt_plain h.2]; rfl, fun e => by subst e; simp only [fr, z h.1, z h.2, cnt, cnt_plain h.1, cnt_plain h.2]; rfl⟩
        · simp only [go, hp, hr, ite_true, ite_false]
          exact ⟨fun e => by simp only [fr, (ih h.1 c).1 e, un, fr_apply, z h.2], fun e => by simp only [fr, (ih h.1 c).2 e, un, fr_apply, z h.2]⟩
      · simp only [go, hp, ite_false]
        exact ⟨fun e => by simp only [fr, (jh h.2 c).1 e, un, fr_apply, z h.1], fun e => by simp only [fr, (jh h.2 c).2 e, un, fr_apply, z h.1]⟩
  simp only [inner, inner_plain l, sink, o, ite_true]
  exact ⟨(g l exist).1 rfl, (g l univ).2 rfl⟩
/-- **∗9·1 at functions with ∀ only brings back none of ∗9·21, ∗9·22 and ∗9·3**, however many ∀ they have. -/
theorem not_allU (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) :
    ¬ AllU G (every (u ⇒ v) ⇒ every u ⇒ every v) ∧ ¬ AllU G (every (u ⇒ v) ⇒ ex u ⇒ ex v) ∧
      ¬ AllU G (disj (every u) (every u) ⇒ every u) := by
  have d : GenX.Uses 0 (u ⇒ v) := .inl ou
  have su := fr_one ou lu
  have sv := fr_one ov lv
  have sd := fr_one (u := u ⇒ v) d ⟨lu, lv⟩
  -- (x).φx ⊃ ψx begins with its quantifier, which is in both parts; (x).φx .⊃. (x).ψx does not begin with one.
  have root : ∀ {B C : F}, ¬ ((∃ k q, inner (every (u ⇒ v)) = .bind univ k q) → IsBind (disj B C)) := fun h => by
    obtain ⟨_, _, _, e⟩ := h ⟨.ind, disj (.neg u) v, by
      have n : GenX.Uses 0 (.neg u) := ou
      simp only [inner, inner_plain lu, inner_plain lv, sink, d, ite_true, go, n, ov]⟩
    cases e
  refine ⟨fun h => (allU_form h).elim (fun k => ?_) fun k => ?_, fun h => (allU_form h).elim (fun k => ?_) fun k => ?_, fun h => (allU_form h).elim (fun k => ?_) fun k => ?_⟩
  · simp only [inner, fr] at su sv sd k; rw [su.2, sv.2, sd.2] at k; exact absurd k (by decide)
  · exact root k.2.2
  · simp only [inner, fr] at su sv sd k; rw [su.1, sv.1, sd.2] at k; exact absurd k (by decide)
  · exact root k.2.2
  · simp only [inner, fr] at su k; rw [su.2] at k; exact absurd k (by decide)
  · have := congrArg Sk.size k.1; simp only [sk_inner, sk, Sk.size] at this; omega

/-! ## `Prac` beside the earlier calculi -/

/-- A(x, x) ∨ (∃y).A(y, y) ∨ … (`many`) is a function at which `Prac` has ∗9·1. -/
theorem many_apt (n : Nat) : Apt (many n) := by
  have h : ∀ n, Out 0 (many n) ∧ Flat (many n) := fun n => by
    induction n with
    | zero => exact ⟨trivial, trivial⟩
    | succ n ih => exact ⟨⟨ih.1, by rintro ((h | h) | h) <;> cases h⟩, ih.2, ⟨trivial, trivial⟩, trivial⟩
  exact ⟨_, .refl _, h n⟩
/-- **No number of repetitions of ∗9, counted by quantifiers, contains `Prac`.** -/
theorem prac_no_rep (n : Nat) : ∃ p, Prac Obs.ctxO p ∧ ¬ Rep (fun _ => True) Obs.ctxO n p := by
  obtain ⟨a, b, _⟩ := many_spec (2 * n + 1)
  obtain ⟨y, hy, _⟩ := supplyO (.atom (free 0))
  exact ⟨_, .pm91 (many_apt _) hy b.body, not_91_rep y (by rw [a]; exact Nat.lt_succ_self _)⟩
/-- ∗9·1 at (∃y).A(x, y). -/
abbrev deep (z : Nat) : F := ex (Obs.A (free z) (bound 0)) ⇒ ex (ex (Obs.A (bound 1) (bound 0)))
/-- **`Stage` and `Prac` contain neither the other:** ∗9·1 at (∃y).A(x, y) is in the first alone, ∗9·31 in the second alone. -/
theorem prac_stage (hz : Obs.ctxO z = some .ind) (hu : Body Obs.ctxO u) (ou : GenX.Uses 0 u) (l : Plain u) :
    Stage Obs.ctxO (deep z) ∧ ¬ Prac Obs.ctxO (deep z) ∧ Prac Obs.ctxO (disj (ex u) (ex u) ⇒ ex u) ∧ ¬ Stage Obs.ctxO (disj (ex u) (ex u) ⇒ ex u) := by
  have b : BodyAt Obs.ctxO .ind (ex (Obs.A (bound 1) (bound 0))) := by unfold BodyAt; rd
  exact ⟨.pm91 (u := ex (Obs.A (bound 1) (bound 0))) ⟨⟨trivial, trivial⟩, trivial⟩ hz b, not_in_prac (by no_ap), (print_931 supplyO hu ou l).2.2.2, not_931_stage l⟩
end M2.SectionB.Hist

#print axioms M2.SectionB.Hist.nb_few
#print axioms M2.SectionB.Hist.nb_apply
#print axioms M2.SectionB.Hist.nb_go
#print axioms M2.SectionB.Hist.nb_sink
#print axioms M2.SectionB.Hist.cnt_sink
#print axioms M2.SectionB.Hist.line3_nb
#print axioms M2.SectionB.Hist.not_line3_93
#print axioms M2.SectionB.Hist.line3_strict
#print axioms M2.SectionB.Hist.fr_apply
#print axioms M2.SectionB.Hist.fr_cnt
#print axioms M2.SectionB.Hist.fr_go
#print axioms M2.SectionB.Hist.fr_sink
#print axioms M2.SectionB.Hist.bind_apply
#print axioms M2.SectionB.Hist.root_apply
#print axioms M2.SectionB.Hist.sk_go
#print axioms M2.SectionB.Hist.sk_sink
#print axioms M2.SectionB.Hist.sk_inner
#print axioms M2.SectionB.Hist.root_go
#print axioms M2.SectionB.Hist.inst_apply
#print axioms M2.SectionB.Hist.inst_sink
#print axioms M2.SectionB.Hist.fr_few
#print axioms M2.SectionB.Hist.cnt_inner_le
#print axioms M2.SectionB.Hist.allU_form
#print axioms M2.SectionB.Hist.fr_one
#print axioms M2.SectionB.Hist.not_allU
#print axioms M2.SectionB.Hist.many_apt
#print axioms M2.SectionB.Hist.prac_no_rep
#print axioms M2.SectionB.Hist.prac_stage
