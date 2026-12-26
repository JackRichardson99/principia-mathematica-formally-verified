import Research.M2.HistTable
import Research.M2.HistRepeat

/-
CC-134, second round · The entries of `HistTable` that are not theorems of the restricted calculus.
Experimental, AI-drafted, pending review by Codex. The statements are the same, with elementary letters.

`f…` : a theorem of `HistX`, so that wider scope definitions are enough.
`g…` : not a theorem of `Hist911`, so that not even generalized ∗9·11 is enough without ∗9·1
       at quantified functions. `Hist911` contains `HistX`.
`_f` and `_b` are the two halves of an equivalence.

Written by `scripts/hist_table_2.py`; Lean checks every line.
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X S11B S11 Multi

variable {G : Ctx} {A B : F}

theorem in_histX (sup : GenX.Supply G) (h : Fine G A) (g : GTrace G A) (c : (cnt A).1 ≤ 1) (f : Free A) : HistX G A :=
  (histX_of_free sup _ _ (Nat.le_refl _) h c f (gtrace_valid g)).1
theorem not_in_911 (h : Fine G A) (c : 1 < (cnt A).1) (s : ¬ Shape A) : ¬ Hist911 G A := not_hist911 h.good.nonvac c s
/-- No ∀ under an ∃, computed from the letters. -/
macro "free" : tactic => `(tactic| (simp only [Free, Free', free_apply, cnt, cnt_apply, *]; decide))
/-- Admissible, for three quantifiers of one kind before a matrix. -/
macro "triple" : tactic => `(tactic| repeat' first
  | exact BN.alls (n := 3) (by assumption) | exact BN.alls (n := 3) (bn_rot (by assumption))
  | exact BN.exs (n := 3) (by assumption) | exact BN.exs (n := 3) (bn_rot (by assumption))
  | apply Fine.neg | apply Fine.disj)
macro "one_ex" : tactic => `(tactic| (simp only [cnt, cnt_apply, *]; decide))
/-- **Half of ∗11·7, (∃x, y).φ(x, y) ∨ φ(y, x) .⊃. (∃x, y).φ(x, y)**, is of that form, but its two quantifiers on
    the left stand before a disjunction whose sides both have both variables. -/
theorem not_117_911 {u : F} (hu : B2 G u) (l : Plain u) : ¬ Hist911 G (E2 (u ∨' swap u) ⇒ E2 u) := fun d => by
  have ls : Plain (swap u) := plain_app (s := swapA) ⟨fun _ => True.intro, fun | 0 | 1 | _+2 => True.intro⟩ l
  have i : GenX.Uses 0 (swap u) := uses_swap0 hu.o
  have o : GenX.Uses 1 (swap u) := uses_swap1 hu.i
  have c := cnt_plain l
  have cs := cnt_plain ls
  have e : inner (E2 (u ∨' swap u)) = E2 (u ∨' swap u) := by
    simp only [inner, inner_plain l, inner_plain ls, sink, go, GenX.Uses, hu.i, i, hu.o, true_or, ite_true]
  have e' : inner (E2 u) = sink exist .ind (sink exist .ind u) := by simp only [inner, inner_plain l]
  have n : (cnt (inner (E2 u))).1 = 2 := by
    have v : NonVac (E2 u) := (hu.bn.exs (n := 2)).good.nonvac
    rw [cnt_inner v]; simp only [cnt, c]
  rcases hist911_form d with k | ⟨_, k⟩
  · have k : (cnt (inner (E2 (u ∨' swap u)))).2 + (cnt (inner (E2 u))).1 ≤ 1 := k
    omega
  · have k : _ ∧ 2 * (cnt (inner (E2 u))).1 ≤ _ ∧ (2 * (cnt (inner (E2 u))).1 < (cnt (inner (E2 (u ∨' swap u)))).1 + 2 ∨ IsOr (inner (E2 (u ∨' swap u)))) := k
    rw [n, e] at k
    rcases k.2.2 with h | ⟨_, _, h⟩
    · simp only [cnt, c, cs] at h; omega
    · cases h

theorem g9_21 {u v : F} (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (every (u ⇒ v) ⇒ every u ⇒ every v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g9_22 {u v : F} (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (every (u ⇒ v) ⇒ ex u ⇒ ex v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g9_3 {u : F} (ou : GenX.Uses 0 u) (lu : Plain u) : ¬ Hist911 G (every u ∨' every u ⇒ every u) := not_93_911 ou lu
theorem f9_31 (sup : GenX.Supply G) {u : F} (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : HistX G (ex u ∨' ex u ⇒ ex u) := by
  have eu := cnt_plain lu; have fu := free_plain lu; have au := fu.1; have bu := fu.2;
  exact in_histX sup (by fine) (by first | known (S9Q.pm931 sup hu ou) | known (S9Q.pm931 hu ou)) (by one_ex) (by free)
theorem g10_01 {u : F} (_hu : Body G u) (_ou : GenX.Uses 0 u) (lu : Plain u) : ¬ Hist911 G (ex u ⇔ .neg (every (.neg u))) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_14 {u v : F} {y : Nat} (_hy : G y = some .ind) (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (every u & every v ⇒ at' y u & at' y v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_2 {p u : F} (_hp : Fine G p) (_hu : Body G u) (_ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G (every (shift p ∨' u) ⇔ p ∨' every u) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_21 {p u : F} (_hp : Fine G p) (_hu : Body G u) (_ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G (every (shift p ⇒ u) ⇔ p ⇒ every u) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_22 {u v : F} (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (every (u & v) ⇔ every u & every v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem f10_22_f (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : HistX G ((every (u & v)) ⇒ (every u & every v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have fu := free_plain lu; have au := fu.1; have bu := fu.2; have fv := free_plain lv; have av := fv.1; have bv := fv.2;
  exact in_histX sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm1022 sup hu hv ou ov) | known (S10.pm1022 hu hv ou ov)) (by one_ex) (by free)
theorem g10_22_b {u v : F} (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G ((every u & every v) ⇒ (every (u & v))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_23 {p u : F} (_hp : Fine G p) (_hu : Body G u) (_ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G (every (u ⇒ shift p) ⇔ ex u ⇒ p) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_25 {u : F} (_hu : Body G u) (_ou : GenX.Uses 0 u) (lu : Plain u) : ¬ Hist911 G (every u ⇒ ex u) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_252 {u : F} (_hu : Body G u) (_ou : GenX.Uses 0 u) (lu : Plain u) : ¬ Hist911 G (.neg (ex u) ⇔ every (.neg u)) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_253 {u : F} (_hu : Body G u) (_ou : GenX.Uses 0 u) (lu : Plain u) : ¬ Hist911 G (.neg (every u) ⇔ ex (.neg u)) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_251 {u : F} (_hu : Body G u) (_ou : GenX.Uses 0 u) (lu : Plain u) : ¬ Hist911 G (every (.neg u) ⇒ .neg (every u)) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_27 {u v : F} (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (every (u ⇒ v) ⇒ every u ⇒ every v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_28 {u v : F} (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (every (u ⇒ v) ⇒ ex u ⇒ ex v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_271 {u v : F} (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (every (u ⇔ v) ⇒ (every u ⇔ every v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_281 {u v : F} (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (every (u ⇔ v) ⇒ (ex u ⇔ ex v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_29 {u v w : F} (_hu : Body G u) (_hv : Body G v) (_hw : Body G w) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (_ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist911 G (every (u ⇒ v) & every (u ⇒ w) ⇔ every (u ⇒ v & w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_29_f {u v w : F} (_hu : Body G u) (_hv : Body G v) (_hw : Body G w) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (_ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist911 G ((every (u ⇒ v) & every (u ⇒ w)) ⇒ (every (u ⇒ v & w))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem f10_29_b (sup : GenX.Supply G) {u v w : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : HistX G ((every (u ⇒ v & w)) ⇒ (every (u ⇒ v) & every (u ⇒ w))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; have fu := free_plain lu; have au := fu.1; have bu := fu.2; have fv := free_plain lv; have av := fv.1; have bv := fv.2; have fw := free_plain lw; have aw := fw.1; have bw := fw.2;
  exact in_histX sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm1029 sup hu hv hw ou ov ow) | known (S10.pm1029 hu hv hw ou ov ow)) (by one_ex) (by free)
theorem g10_3 {u v w : F} (_hu : Body G u) (_hv : Body G v) (_hw : Body G w) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (_ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist911 G (every (u ⇒ v) & every (v ⇒ w) ⇒ every (u ⇒ w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_301 {u v w : F} (_hu : Body G u) (_hv : Body G v) (_hw : Body G w) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (_ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist911 G (every (u ⇔ v) & every (v ⇔ w) ⇒ every (u ⇔ w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_32 {u v : F} (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (every (u ⇔ v) ⇔ every (v ⇔ u)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_321 {u v w : F} (_hu : Body G u) (_hv : Body G v) (_hw : Body G w) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (_ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist911 G (every (u ⇔ v) & every (u ⇔ w) ⇒ every (v ⇔ w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_322 {u v w : F} (_hu : Body G u) (_hv : Body G v) (_hw : Body G w) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (_ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist911 G (every (v ⇔ u) & every (w ⇔ u) ⇒ every (v ⇔ w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_33 {p u : F} (_hp : Fine G p) (_hu : Body G u) (_ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G (every (u & shift p) ⇔ every u & p) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_34 {p u : F} (_hp : Fine G p) (_hu : Body G u) (_ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G (ex (u ⇒ shift p) ⇔ every u ⇒ p) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_35 {p u : F} (_hp : Fine G p) (_hu : Body G u) (_ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G (ex (shift p & u) ⇔ p & ex u) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_36 {p u : F} (_hp : Fine G p) (_hu : Body G u) (_ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G (ex (u ∨' shift p) ⇔ ex u ∨' p) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_37 {p u : F} (_hp : Fine G p) (_hu : Body G u) (_ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G (ex (shift p ⇒ u) ⇔ p ⇒ ex u) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_39 {u v w t : F} (_hu : Body G u) (_hv : Body G v) (_hw : Body G w) (_ht : Body G t) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (_ow : GenX.Uses 0 w) (_ot : GenX.Uses 0 t) (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : ¬ Hist911 G (every (u ⇒ w) & every (v ⇒ t) ⇒ every (u & v ⇒ w & t)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; have et := cnt_plain lt; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_4 {u v w t : F} (_hu : Body G u) (_hv : Body G v) (_hw : Body G w) (_ht : Body G t) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (_ow : GenX.Uses 0 w) (_ot : GenX.Uses 0 t) (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : ¬ Hist911 G (every (u ⇔ w) & every (v ⇔ t) ⇒ every (u & v ⇔ w & t)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; have et := cnt_plain lt; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_41 {u v : F} (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (every u ∨' every v ⇒ every (u ∨' v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_411 {u v w t : F} (_hu : Body G u) (_hv : Body G v) (_hw : Body G w) (_ht : Body G t) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (_ow : GenX.Uses 0 w) (_ot : GenX.Uses 0 t) (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : ¬ Hist911 G (every (u ⇔ w) & every (v ⇔ t) ⇒ every (u ∨' v ⇔ w ∨' t)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; have et := cnt_plain lt; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_412 {u v : F} (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (every (u ⇔ v) ⇔ every (.neg u ⇔ .neg v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_413 {u v w t : F} (_hu : Body G u) (_hv : Body G v) (_hw : Body G w) (_ht : Body G t) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (_ow : GenX.Uses 0 w) (_ot : GenX.Uses 0 t) (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : ¬ Hist911 G (every (u ⇔ w) & every (v ⇔ t) ⇒ every ((u ⇒ v) ⇔ (w ⇒ t))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; have et := cnt_plain lt; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_414 {u v w t : F} (_hu : Body G u) (_hv : Body G v) (_hw : Body G w) (_ht : Body G t) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (_ow : GenX.Uses 0 w) (_ot : GenX.Uses 0 t) (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : ¬ Hist911 G (every (u ⇔ w) & every (v ⇔ t) ⇒ every ((u ⇔ v) ⇔ (w ⇔ t))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; have et := cnt_plain lt; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_42 {u v : F} (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (ex u ∨' ex v ⇔ ex (u ∨' v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem f10_42_f (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : HistX G ((ex u ∨' ex v) ⇒ (ex (u ∨' v))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have fu := free_plain lu; have au := fu.1; have bu := fu.2; have fv := free_plain lv; have av := fv.1; have bv := fv.2;
  exact in_histX sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm1042 sup hu hv ou ov) | known (S10.pm1042 hu hv ou ov)) (by one_ex) (by free)
theorem g10_42_b {u v : F} (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G ((ex (u ∨' v)) ⇒ (ex u ∨' ex v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_43 {u v : F} {y : Nat} (_hy : G y = some .ind) (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (every (u ⇔ v) & at' y u ⇔ every (u ⇔ v) & at' y v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_5 {u v : F} (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (ex (u & v) ⇒ ex u & ex v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_51 {u v : F} (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (.neg (ex (u & v)) ⇔ every (u ⇒ .neg v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem f10_52 (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : HistX G (ex u ⇒ (every (u ⇒ shift p) ⇔ p)) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; have fp := free_plain lp; have ap := fp.1; have bp := fp.2; have fu := free_plain lu; have au := fu.1; have bu := fu.2;
  exact in_histX sup (by fine) (by first | known (S10.pm1052 sup hp hu ou) | known (S10.pm1052 hp hu ou)) (by one_ex) (by free)
theorem g10_541 {p u v : F} (_hp : Fine G p) (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lp : Plain p) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (every (u ⇒ shift p ∨' v) ⇔ p ∨' every (u ⇒ v)) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_542 {p u v : F} (_hp : Fine G p) (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lp : Plain p) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (every (u ⇒ shift p ⇒ v) ⇔ p ⇒ every (u ⇒ v)) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_55 {u v : F} (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (ex (u & v) & every (u ⇒ v) ⇔ ex u & every (u ⇒ v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_55_f {u v : F} (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G ((ex (u & v) & every (u ⇒ v)) ⇒ (ex u & every (u ⇒ v))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_55_b {u v : F} (_hu : Body G u) (_hv : Body G v) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G ((ex u & every (u ⇒ v)) ⇒ (ex (u & v) & every (u ⇒ v))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_56 {u v w : F} (_hu : Body G u) (_hv : Body G v) (_hw : Body G w) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (_ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist911 G (every (u ⇒ v) & ex (u & w) ⇒ ex (v & w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g10_57 {u v w : F} (_hu : Body G u) (_hv : Body G v) (_hw : Body G w) (_ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (_ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist911 G (every (u ⇒ v ∨' w) ⇒ every (u ⇒ v) ∨' ex (u & w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_in_911 (by fine) (by two_ex) (by no_shape)
theorem g11_1 {u : F} {z y : Nat} (_hu : B2 G u) (_hz : G z = some .ind) (_hy : G y = some .ind) (lu : Plain u) : ¬ Hist911 G (A2 u ⇒ at2 z y u) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_12 {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G (A2 (s2 p ∨' u) ⇒ p ∨' A2 u) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_14 {u v : F} {z y : Nat} (_hu : B2 G u) (_hv : B2 G v) (_hz : G z = some .ind) (_hy : G y = some .ind) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (A2 u & A2 v ⇒ at2 z y u & at2 z y v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_2 {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G (A2 u ⇔ A2 (swap u)) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_2_f {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G ((A2 u) ⇒ (A2 (swap u))) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_2_b {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G ((A2 (swap u)) ⇒ (A2 u)) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_22 {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G (E2 u ⇔ .neg (A2 (.neg u))) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_22_f {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G ((E2 u) ⇒ (.neg (A2 (.neg u)))) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_22_b {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G ((.neg (A2 (.neg u))) ⇒ (E2 u)) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_23 {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G (E2 u ⇔ E2 (swap u)) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_23_f {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G ((E2 u) ⇒ (E2 (swap u))) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_23_b {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G ((E2 (swap u)) ⇒ (E2 u)) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_25 {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G (.neg (E2 u) ⇔ A2 (.neg u)) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_25_f {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G ((.neg (E2 u)) ⇒ (A2 (.neg u))) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_25_b {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G ((A2 (.neg u)) ⇒ (.neg (E2 u))) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_26 {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G (ex (every u) ⇒ every (ex (swap u))) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_21 {u : F} (_hu : BN G 3 u) (lu : Plain u) : ¬ Hist911 G (every (every (every u)) ⇔ every (every (every (applyF (renA rot) u)))) := by
  have eu := cnt_plain lu; exact not_in_911 (by triple) (by two_ex) (by no_shape)
theorem g11_21_f {u : F} (_hu : BN G 3 u) (lu : Plain u) : ¬ Hist911 G ((every (every (every u))) ⇒ (every (every (every (applyF (renA rot) u))))) := by
  have eu := cnt_plain lu; exact not_in_911 (by triple) (by two_ex) (by no_shape)
theorem g11_21_b {u : F} (_hu : BN G 3 u) (lu : Plain u) : ¬ Hist911 G ((every (every (every (applyF (renA rot) u)))) ⇒ (every (every (every u)))) := by
  have eu := cnt_plain lu; exact not_in_911 (by triple) (by two_ex) (by no_shape)
theorem g11_24 {u : F} (_hu : BN G 3 u) (lu : Plain u) : ¬ Hist911 G (ex (ex (ex u)) ⇔ ex (ex (ex (applyF (renA rot) u)))) := by
  have eu := cnt_plain lu; exact not_in_911 (by triple) (by two_ex) (by no_shape)
theorem g11_24_f {u : F} (_hu : BN G 3 u) (lu : Plain u) : ¬ Hist911 G ((ex (ex (ex u))) ⇒ (ex (ex (ex (applyF (renA rot) u))))) := by
  have eu := cnt_plain lu; exact not_in_911 (by triple) (by two_ex) (by no_shape)
theorem g11_24_b {u : F} (_hu : BN G 3 u) (lu : Plain u) : ¬ Hist911 G ((ex (ex (ex (applyF (renA rot) u)))) ⇒ (ex (ex (ex u)))) := by
  have eu := cnt_plain lu; exact not_in_911 (by triple) (by two_ex) (by no_shape)
theorem g11_27 {u : F} (_hu : BN G 3 u) (lu : Plain u) : ¬ Hist911 G (E2 (ex u) ⇔ ex (E2 u)) := by
  have eu := cnt_plain lu; exact not_in_911 (by triple) (by two_ex) (by no_shape)
theorem g11_27_f {u : F} (_hu : BN G 3 u) (lu : Plain u) : ¬ Hist911 G ((E2 (ex u)) ⇒ (ex (E2 u))) := by
  have eu := cnt_plain lu; exact not_in_911 (by triple) (by two_ex) (by no_shape)
theorem g11_27_b {u : F} (_hu : BN G 3 u) (lu : Plain u) : ¬ Hist911 G ((ex (E2 u)) ⇒ (E2 (ex u))) := by
  have eu := cnt_plain lu; exact not_in_911 (by triple) (by two_ex) (by no_shape)
theorem g11_3 {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G (p ⇒ A2 u ⇔ A2 (s2 p ⇒ u)) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_3_f {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G ((p ⇒ A2 u) ⇒ (A2 (s2 p ⇒ u))) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_3_b {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G ((A2 (s2 p ⇒ u)) ⇒ (p ⇒ A2 u)) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_31 {u v : F} (_hu : B2 G u) (_hv : B2 G v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (A2 u & A2 v ⇔ A2 (u & v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_31_f {u v : F} (_hu : B2 G u) (_hv : B2 G v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G ((A2 u & A2 v) ⇒ (A2 (u & v))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_31_b {u v : F} (_hu : B2 G u) (_hv : B2 G v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G ((A2 (u & v)) ⇒ (A2 u & A2 v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_32 {u v : F} (_hu : B2 G u) (_hv : B2 G v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (A2 (u ⇒ v) ⇒ A2 u ⇒ A2 v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_34 {u v : F} (_hu : B2 G u) (_hv : B2 G v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (A2 (u ⇒ v) ⇒ E2 u ⇒ E2 v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_35 {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G (A2 (u ⇒ s2 p) ⇔ E2 u ⇒ p) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_35_f {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G ((A2 (u ⇒ s2 p)) ⇒ (E2 u ⇒ p)) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_35_b {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G ((E2 u ⇒ p) ⇒ (A2 (u ⇒ s2 p))) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_36 {u : F} {z y : Nat} (_hu : B2 G u) (_hz : G z = some .ind) (_hy : G y = some .ind) (lu : Plain u) : ¬ Hist911 G (at2 z y u ⇒ E2 u) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_37 {u v w : F} (_hu : B2 G u) (_hv : B2 G v) (_hw : B2 G w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist911 G (A2 (u ⇒ v) & A2 (v ⇒ w) ⇒ A2 (u ⇒ w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_371 {u v w : F} (_hu : B2 G u) (_hv : B2 G v) (_hw : B2 G w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist911 G (A2 (u ⇔ v) & A2 (v ⇔ w) ⇒ A2 (u ⇔ w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_38 {u v w : F} (_hu : B2 G u) (_hv : B2 G v) (_hw : B2 G w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist911 G (A2 (u ⇒ v) ⇒ A2 (u & w ⇒ v & w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_39 {u v w t : F} (_hu : B2 G u) (_hv : B2 G v) (_hw : B2 G w) (_ht : B2 G t) (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : ¬ Hist911 G (A2 (u ⇒ v) & A2 (w ⇒ t) ⇒ A2 (u & w ⇒ v & t)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; have et := cnt_plain lt; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_391 {u v w : F} (_hu : B2 G u) (_hv : B2 G v) (_hw : B2 G w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist911 G (A2 (u ⇒ v) & A2 (u ⇒ w) ⇔ A2 (u ⇒ v & w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_391_f {u v w : F} (_hu : B2 G u) (_hv : B2 G v) (_hw : B2 G w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist911 G ((A2 (u ⇒ v) & A2 (u ⇒ w)) ⇒ (A2 (u ⇒ v & w))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_391_b {u v w : F} (_hu : B2 G u) (_hv : B2 G v) (_hw : B2 G w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist911 G ((A2 (u ⇒ v & w)) ⇒ (A2 (u ⇒ v) & A2 (u ⇒ w))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_4 {u v w t : F} (_hu : B2 G u) (_hv : B2 G v) (_hw : B2 G w) (_ht : B2 G t) (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : ¬ Hist911 G (A2 (u ⇔ v) & A2 (w ⇔ t) ⇒ A2 (u & w ⇔ v & t)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; have et := cnt_plain lt; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_401 {u v w : F} (_hu : B2 G u) (_hv : B2 G v) (_hw : B2 G w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist911 G (A2 (u ⇔ v) ⇒ A2 (u & w ⇔ v & w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_42 {u v : F} (_hu : B2 G u) (_hv : B2 G v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (E2 (u & v) ⇒ E2 u & E2 v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_421 {u v : F} (_hu : B2 G u) (_hv : B2 G v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (A2 u ∨' A2 v ⇒ A2 (u ∨' v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_43 {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G (E2 (u ⇒ s2 p) ⇔ A2 u ⇒ p) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_43_f {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G ((E2 (u ⇒ s2 p)) ⇒ (A2 u ⇒ p)) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_43_b {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G ((A2 u ⇒ p) ⇒ (E2 (u ⇒ s2 p))) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_44 {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G (A2 (u ∨' s2 p) ⇔ A2 u ∨' p) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_44_f {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G ((A2 (u ∨' s2 p)) ⇒ (A2 u ∨' p)) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_44_b {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G ((A2 u ∨' p) ⇒ (A2 (u ∨' s2 p))) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_45 {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G (E2 (s2 p & u) ⇔ p & E2 u) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_45_f {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G ((E2 (s2 p & u)) ⇒ (p & E2 u)) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_45_b {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G ((p & E2 u) ⇒ (E2 (s2 p & u))) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_46 {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G (E2 (s2 p ⇒ u) ⇔ p ⇒ E2 u) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_46_f {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G ((E2 (s2 p ⇒ u)) ⇒ (p ⇒ E2 u)) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_46_b {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G ((p ⇒ E2 u) ⇒ (E2 (s2 p ⇒ u))) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_5a {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G (ex (.neg (every u)) ⇔ .neg (A2 u)) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_5a_f {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G ((ex (.neg (every u))) ⇒ (.neg (A2 u))) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_5a_b {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G ((.neg (A2 u)) ⇒ (ex (.neg (every u)))) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_5b {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G (.neg (A2 u) ⇔ E2 (.neg u)) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_5b_f {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G ((.neg (A2 u)) ⇒ (E2 (.neg u))) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_5b_b {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G ((E2 (.neg u)) ⇒ (.neg (A2 u))) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_51 {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G (ex (every u) ⇔ .neg (every (ex (.neg u)))) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_51_f {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G ((ex (every u)) ⇒ (.neg (every (ex (.neg u))))) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_51_b {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G ((.neg (every (ex (.neg u)))) ⇒ (ex (every u))) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_52 {u v : F} (_hu : B2 G u) (_hv : B2 G v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (E2 (u & v) ⇔ .neg (A2 (u ⇒ .neg v))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_52_f {u v : F} (_hu : B2 G u) (_hv : B2 G v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G ((E2 (u & v)) ⇒ (.neg (A2 (u ⇒ .neg v)))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_52_b {u v : F} (_hu : B2 G u) (_hv : B2 G v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G ((.neg (A2 (u ⇒ .neg v))) ⇒ (E2 (u & v))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_521 {u v : F} (_hu : B2 G u) (_hv : B2 G v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (.neg (E2 (u & .neg v)) ⇔ A2 (u ⇒ v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_521_f {u v : F} (_hu : B2 G u) (_hv : B2 G v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G ((.neg (E2 (u & .neg v))) ⇒ (A2 (u ⇒ v))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_521_b {u v : F} (_hu : B2 G u) (_hv : B2 G v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G ((A2 (u ⇒ v)) ⇒ (.neg (E2 (u & .neg v)))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_53 {a b : F} (_ha : Body G a) (_hb : Body G b) (_oa : GenX.Uses 0 a) (_ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : ¬ Hist911 G (A2 (shift a ⇒ ins b) ⇔ ex a ⇒ every b) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_53_f {a b : F} (_ha : Body G a) (_hb : Body G b) (_oa : GenX.Uses 0 a) (_ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : ¬ Hist911 G ((A2 (shift a ⇒ ins b)) ⇒ (ex a ⇒ every b)) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_53_b {a b : F} (_ha : Body G a) (_hb : Body G b) (_oa : GenX.Uses 0 a) (_ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : ¬ Hist911 G ((ex a ⇒ every b) ⇒ (A2 (shift a ⇒ ins b))) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_54 {a b : F} (_ha : Body G a) (_hb : Body G b) (_oa : GenX.Uses 0 a) (_ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : ¬ Hist911 G (E2 (shift a & ins b) ⇔ ex a & ex b) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_54_f {a b : F} (_ha : Body G a) (_hb : Body G b) (_oa : GenX.Uses 0 a) (_ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : ¬ Hist911 G ((E2 (shift a & ins b)) ⇒ (ex a & ex b)) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_54_b {a b : F} (_ha : Body G a) (_hb : Body G b) (_oa : GenX.Uses 0 a) (_ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : ¬ Hist911 G ((ex a & ex b) ⇒ (E2 (shift a & ins b))) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_55 {a v : F} (_ha : Body G a) (_oa : GenX.Uses 0 a) (_hv : B2 G v) (la : Plain a) (lv : Plain v) : ¬ Hist911 G (E2 (shift a & v) ⇔ ex (a & ex v)) := by
  have ea := cnt_plain la; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_55_f {a v : F} (_ha : Body G a) (_oa : GenX.Uses 0 a) (_hv : B2 G v) (la : Plain a) (lv : Plain v) : ¬ Hist911 G ((E2 (shift a & v)) ⇒ (ex (a & ex v))) := by
  have ea := cnt_plain la; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_55_b {a v : F} (_ha : Body G a) (_oa : GenX.Uses 0 a) (_hv : B2 G v) (la : Plain a) (lv : Plain v) : ¬ Hist911 G ((ex (a & ex v)) ⇒ (E2 (shift a & v))) := by
  have ea := cnt_plain la; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_6 {u c b : F} (_hu : B2 G u) (_hc : Body G c) (_oc : GenX.Uses 0 c) (_hb : Body G b) (_ob : GenX.Uses 0 b) (lu : Plain u) (lc : Plain c) (lb : Plain b) : ¬ Hist911 G (ex (ex (u & ins b) & c) ⇔ ex (ex (swap u & ins c) & b)) := by
  have eu := cnt_plain lu; have ec := cnt_plain lc; have eb := cnt_plain lb; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_6_f {u c b : F} (_hu : B2 G u) (_hc : Body G c) (_oc : GenX.Uses 0 c) (_hb : Body G b) (_ob : GenX.Uses 0 b) (lu : Plain u) (lc : Plain c) (lb : Plain b) : ¬ Hist911 G ((ex (ex (u & ins b) & c)) ⇒ (ex (ex (swap u & ins c) & b))) := by
  have eu := cnt_plain lu; have ec := cnt_plain lc; have eb := cnt_plain lb; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_6_b {u c b : F} (_hu : B2 G u) (_hc : Body G c) (_oc : GenX.Uses 0 c) (_hb : Body G b) (_ob : GenX.Uses 0 b) (lu : Plain u) (lc : Plain c) (lb : Plain b) : ¬ Hist911 G ((ex (ex (swap u & ins c) & b)) ⇒ (ex (ex (u & ins b) & c))) := by
  have eu := cnt_plain lu; have ec := cnt_plain lc; have eb := cnt_plain lb; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_61 {a v : F} (_ha : Body G a) (_oa : GenX.Uses 0 a) (_hv : B2 G v) (la : Plain a) (lv : Plain v) : ¬ Hist911 G (ex (every (ins a ⇒ swap v)) ⇒ every (a ⇒ ex v)) := by
  have ea := cnt_plain la; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_62 {a v w : F} (_ha : Body G a) (_oa : GenX.Uses 0 a) (_hv : B2 G v) (_hw : B2 G w) (la : Plain a) (lv : Plain v) (lw : Plain w) : ¬ Hist911 G (A2 (shift a & v ⇒ w) ⇔ every (a ⇒ every (v ⇒ w))) := by
  have ea := cnt_plain la; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_62_f {a v w : F} (_ha : Body G a) (_oa : GenX.Uses 0 a) (_hv : B2 G v) (_hw : B2 G w) (la : Plain a) (lv : Plain v) (lw : Plain w) : ¬ Hist911 G ((A2 (shift a & v ⇒ w)) ⇒ (every (a ⇒ every (v ⇒ w)))) := by
  have ea := cnt_plain la; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_62_b {a v w : F} (_ha : Body G a) (_oa : GenX.Uses 0 a) (_hv : B2 G v) (_hw : B2 G w) (la : Plain a) (lv : Plain v) (lw : Plain w) : ¬ Hist911 G ((every (a ⇒ every (v ⇒ w))) ⇒ (A2 (shift a & v ⇒ w))) := by
  have ea := cnt_plain la; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_63 {u v : F} (_hu : B2 G u) (_hv : B2 G v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (.neg (E2 u) ⇒ A2 (u ⇒ v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_33 {u v : F} (_hu : B2 G u) (_hv : B2 G v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (A2 (u ⇔ v) ⇒ (A2 u ⇔ A2 v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_341 {u v : F} (_hu : B2 G u) (_hv : B2 G v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (A2 (u ⇔ v) ⇒ (E2 u ⇔ E2 v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_41 {u v : F} (_hu : B2 G u) (_hv : B2 G v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G (E2 u ∨' E2 v ⇔ E2 (u ∨' v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_41_f {u v : F} (_hu : B2 G u) (_hv : B2 G v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G ((E2 u ∨' E2 v) ⇒ (E2 (u ∨' v))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_41_b {u v : F} (_hu : B2 G u) (_hv : B2 G v) (lu : Plain u) (lv : Plain v) : ¬ Hist911 G ((E2 (u ∨' v)) ⇒ (E2 u ∨' E2 v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_47 {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G (A2 (s2 p & u) ⇔ p & A2 u) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_47_f {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G ((A2 (s2 p & u)) ⇒ (p & A2 u)) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_47_b {p u : F} (_hp : Fine G p) (_hu : B2 G u) (lp : Plain p) (lu : Plain u) : ¬ Hist911 G ((p & A2 u) ⇒ (A2 (s2 p & u))) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_56 {a b : F} (_ha : Body G a) (_hb : Body G b) (_oa : GenX.Uses 0 a) (_ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : ¬ Hist911 G (every a & every b ⇔ A2 (shift a & ins b)) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_56_f {a b : F} (_ha : Body G a) (_hb : Body G b) (_oa : GenX.Uses 0 a) (_ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : ¬ Hist911 G ((every a & every b) ⇒ (A2 (shift a & ins b))) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_56_b {a b : F} (_ha : Body G a) (_hb : Body G b) (_oa : GenX.Uses 0 a) (_ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : ¬ Hist911 G ((A2 (shift a & ins b)) ⇒ (every a & every b)) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_57 {a : F} (_ha : Body G a) (_oa : GenX.Uses 0 a) (la : Plain a) : ¬ Hist911 G (every a ⇔ A2 (shift a & ins a)) := by
  have ea := cnt_plain la; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem f11_57_f (sup : GenX.Supply G) {a : F} (ha : Body G a) (oa : GenX.Uses 0 a) (la : Plain a) : HistX G ((every a) ⇒ (A2 (shift a & ins a))) := by
  have ea := cnt_plain la; have fa := free_plain la; have aa := fa.1; have ba := fa.2;
  exact in_histX sup (by fine2) (by refine half_f sup (by fine2) (by fine2) ?_; first | known (S11.pm1157G sup ha oa) | known (S11.pm1157G ha oa)) (by one_ex) (by free)
theorem g11_57_b {a : F} (_ha : Body G a) (_oa : GenX.Uses 0 a) (la : Plain a) : ¬ Hist911 G ((A2 (shift a & ins a)) ⇒ (every a)) := by
  have ea := cnt_plain la; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_58 {a : F} (_ha : Body G a) (_oa : GenX.Uses 0 a) (la : Plain a) : ¬ Hist911 G (ex a ⇔ E2 (shift a & ins a)) := by
  have ea := cnt_plain la; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_58_f {a : F} (_ha : Body G a) (_oa : GenX.Uses 0 a) (la : Plain a) : ¬ Hist911 G ((ex a) ⇒ (E2 (shift a & ins a))) := by
  have ea := cnt_plain la; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem f11_58_b (sup : GenX.Supply G) {a : F} (ha : Body G a) (oa : GenX.Uses 0 a) (la : Plain a) : HistX G ((E2 (shift a & ins a)) ⇒ (ex a)) := by
  have ea := cnt_plain la; have fa := free_plain la; have aa := fa.1; have ba := fa.2;
  exact in_histX sup (by fine2) (by refine half_b sup (by fine2) (by fine2) ?_; first | known (S11.pm1158G sup ha oa) | known (S11.pm1158G ha oa)) (by one_ex) (by free)
theorem g11_59 {a b : F} (_ha : Body G a) (_hb : Body G b) (_oa : GenX.Uses 0 a) (_ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : ¬ Hist911 G (every (a ⇒ b) ⇔ A2 (shift a & ins a ⇒ shift b & ins b)) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem f11_59_f (sup : GenX.Supply G) {a b : F} (ha : Body G a) (hb : Body G b) (oa : GenX.Uses 0 a) (ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : HistX G ((every (a ⇒ b)) ⇒ (A2 (shift a & ins a ⇒ shift b & ins b))) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; have fa := free_plain la; have aa := fa.1; have ba := fa.2; have fb := free_plain lb; have ab := fb.1; have bb := fb.2;
  exact in_histX sup (by fine2) (by refine half_f sup (by fine2) (by fine2) ?_; first | known (S11.pm1159G sup ha hb oa ob) | known (S11.pm1159G ha hb oa ob)) (by one_ex) (by free)
theorem g11_59_b {a b : F} (_ha : Body G a) (_hb : Body G b) (_oa : GenX.Uses 0 a) (_ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : ¬ Hist911 G ((A2 (shift a & ins a ⇒ shift b & ins b)) ⇒ (every (a ⇒ b))) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_7 {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G (E2 (u ∨' swap u) ⇔ E2 u) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_7_f {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G ((E2 (u ∨' swap u)) ⇒ (E2 u)) := by
  exact not_117_911 _hu lu
theorem g11_7_b {u : F} (_hu : B2 G u) (lu : Plain u) : ¬ Hist911 G ((E2 u) ⇒ (E2 (u ∨' swap u))) := by
  have eu := cnt_plain lu; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
theorem g11_71 {a c b d : F} (_ha : Body G a) (_hc : Body G c) (_hb : Body G b) (_hd : Body G d) (_oa : GenX.Uses 0 a) (_oc : GenX.Uses 0 c) (_ob : GenX.Uses 0 b) (_od : GenX.Uses 0 d) (la : Plain a) (lc : Plain c) (lb : Plain b) (ld : Plain d) : ¬ Hist911 G (ex a & ex c ⇒ (every (a ⇒ b) & every (c ⇒ d) ⇔ A2 (shift a & ins c ⇒ shift b & ins d))) := by
  have ea := cnt_plain la; have ec := cnt_plain lc; have eb := cnt_plain lb; have ed := cnt_plain ld; exact not_in_911 (by fine2) (by two_ex) (by no_shape)
end M2.SectionB.Hist

#print axioms M2.SectionB.Hist.in_histX
#print axioms M2.SectionB.Hist.not_in_911
#print axioms M2.SectionB.Hist.not_117_911
#print axioms M2.SectionB.Hist.g9_21
#print axioms M2.SectionB.Hist.g9_22
#print axioms M2.SectionB.Hist.g9_3
#print axioms M2.SectionB.Hist.f9_31
#print axioms M2.SectionB.Hist.g10_01
#print axioms M2.SectionB.Hist.g10_14
#print axioms M2.SectionB.Hist.g10_2
#print axioms M2.SectionB.Hist.g10_21
#print axioms M2.SectionB.Hist.g10_22
#print axioms M2.SectionB.Hist.f10_22_f
#print axioms M2.SectionB.Hist.g10_22_b
#print axioms M2.SectionB.Hist.g10_23
#print axioms M2.SectionB.Hist.g10_25
#print axioms M2.SectionB.Hist.g10_252
#print axioms M2.SectionB.Hist.g10_253
#print axioms M2.SectionB.Hist.g10_251
#print axioms M2.SectionB.Hist.g10_27
#print axioms M2.SectionB.Hist.g10_28
#print axioms M2.SectionB.Hist.g10_271
#print axioms M2.SectionB.Hist.g10_281
#print axioms M2.SectionB.Hist.g10_29
#print axioms M2.SectionB.Hist.g10_29_f
#print axioms M2.SectionB.Hist.f10_29_b
#print axioms M2.SectionB.Hist.g10_3
#print axioms M2.SectionB.Hist.g10_301
#print axioms M2.SectionB.Hist.g10_32
#print axioms M2.SectionB.Hist.g10_321
#print axioms M2.SectionB.Hist.g10_322
#print axioms M2.SectionB.Hist.g10_33
#print axioms M2.SectionB.Hist.g10_34
#print axioms M2.SectionB.Hist.g10_35
#print axioms M2.SectionB.Hist.g10_36
#print axioms M2.SectionB.Hist.g10_37
#print axioms M2.SectionB.Hist.g10_39
#print axioms M2.SectionB.Hist.g10_4
#print axioms M2.SectionB.Hist.g10_41
#print axioms M2.SectionB.Hist.g10_411
#print axioms M2.SectionB.Hist.g10_412
#print axioms M2.SectionB.Hist.g10_413
#print axioms M2.SectionB.Hist.g10_414
#print axioms M2.SectionB.Hist.g10_42
#print axioms M2.SectionB.Hist.f10_42_f
#print axioms M2.SectionB.Hist.g10_42_b
#print axioms M2.SectionB.Hist.g10_43
#print axioms M2.SectionB.Hist.g10_5
#print axioms M2.SectionB.Hist.g10_51
#print axioms M2.SectionB.Hist.f10_52
#print axioms M2.SectionB.Hist.g10_541
#print axioms M2.SectionB.Hist.g10_542
#print axioms M2.SectionB.Hist.g10_55
#print axioms M2.SectionB.Hist.g10_55_f
#print axioms M2.SectionB.Hist.g10_55_b
#print axioms M2.SectionB.Hist.g10_56
#print axioms M2.SectionB.Hist.g10_57
#print axioms M2.SectionB.Hist.g11_1
#print axioms M2.SectionB.Hist.g11_12
#print axioms M2.SectionB.Hist.g11_14
#print axioms M2.SectionB.Hist.g11_2
#print axioms M2.SectionB.Hist.g11_2_f
#print axioms M2.SectionB.Hist.g11_2_b
#print axioms M2.SectionB.Hist.g11_22
#print axioms M2.SectionB.Hist.g11_22_f
#print axioms M2.SectionB.Hist.g11_22_b
#print axioms M2.SectionB.Hist.g11_23
#print axioms M2.SectionB.Hist.g11_23_f
#print axioms M2.SectionB.Hist.g11_23_b
#print axioms M2.SectionB.Hist.g11_25
#print axioms M2.SectionB.Hist.g11_25_f
#print axioms M2.SectionB.Hist.g11_25_b
#print axioms M2.SectionB.Hist.g11_26
#print axioms M2.SectionB.Hist.g11_21
#print axioms M2.SectionB.Hist.g11_21_f
#print axioms M2.SectionB.Hist.g11_21_b
#print axioms M2.SectionB.Hist.g11_24
#print axioms M2.SectionB.Hist.g11_24_f
#print axioms M2.SectionB.Hist.g11_24_b
#print axioms M2.SectionB.Hist.g11_27
#print axioms M2.SectionB.Hist.g11_27_f
#print axioms M2.SectionB.Hist.g11_27_b
#print axioms M2.SectionB.Hist.g11_3
#print axioms M2.SectionB.Hist.g11_3_f
#print axioms M2.SectionB.Hist.g11_3_b
#print axioms M2.SectionB.Hist.g11_31
#print axioms M2.SectionB.Hist.g11_31_f
#print axioms M2.SectionB.Hist.g11_31_b
#print axioms M2.SectionB.Hist.g11_32
#print axioms M2.SectionB.Hist.g11_34
#print axioms M2.SectionB.Hist.g11_35
#print axioms M2.SectionB.Hist.g11_35_f
#print axioms M2.SectionB.Hist.g11_35_b
#print axioms M2.SectionB.Hist.g11_36
#print axioms M2.SectionB.Hist.g11_37
#print axioms M2.SectionB.Hist.g11_371
#print axioms M2.SectionB.Hist.g11_38
#print axioms M2.SectionB.Hist.g11_39
#print axioms M2.SectionB.Hist.g11_391
#print axioms M2.SectionB.Hist.g11_391_f
#print axioms M2.SectionB.Hist.g11_391_b
#print axioms M2.SectionB.Hist.g11_4
#print axioms M2.SectionB.Hist.g11_401
#print axioms M2.SectionB.Hist.g11_42
#print axioms M2.SectionB.Hist.g11_421
#print axioms M2.SectionB.Hist.g11_43
#print axioms M2.SectionB.Hist.g11_43_f
#print axioms M2.SectionB.Hist.g11_43_b
#print axioms M2.SectionB.Hist.g11_44
#print axioms M2.SectionB.Hist.g11_44_f
#print axioms M2.SectionB.Hist.g11_44_b
#print axioms M2.SectionB.Hist.g11_45
#print axioms M2.SectionB.Hist.g11_45_f
#print axioms M2.SectionB.Hist.g11_45_b
#print axioms M2.SectionB.Hist.g11_46
#print axioms M2.SectionB.Hist.g11_46_f
#print axioms M2.SectionB.Hist.g11_46_b
#print axioms M2.SectionB.Hist.g11_5a
#print axioms M2.SectionB.Hist.g11_5a_f
#print axioms M2.SectionB.Hist.g11_5a_b
#print axioms M2.SectionB.Hist.g11_5b
#print axioms M2.SectionB.Hist.g11_5b_f
#print axioms M2.SectionB.Hist.g11_5b_b
#print axioms M2.SectionB.Hist.g11_51
#print axioms M2.SectionB.Hist.g11_51_f
#print axioms M2.SectionB.Hist.g11_51_b
#print axioms M2.SectionB.Hist.g11_52
#print axioms M2.SectionB.Hist.g11_52_f
#print axioms M2.SectionB.Hist.g11_52_b
#print axioms M2.SectionB.Hist.g11_521
#print axioms M2.SectionB.Hist.g11_521_f
#print axioms M2.SectionB.Hist.g11_521_b
#print axioms M2.SectionB.Hist.g11_53
#print axioms M2.SectionB.Hist.g11_53_f
#print axioms M2.SectionB.Hist.g11_53_b
#print axioms M2.SectionB.Hist.g11_54
#print axioms M2.SectionB.Hist.g11_54_f
#print axioms M2.SectionB.Hist.g11_54_b
#print axioms M2.SectionB.Hist.g11_55
#print axioms M2.SectionB.Hist.g11_55_f
#print axioms M2.SectionB.Hist.g11_55_b
#print axioms M2.SectionB.Hist.g11_6
#print axioms M2.SectionB.Hist.g11_6_f
#print axioms M2.SectionB.Hist.g11_6_b
#print axioms M2.SectionB.Hist.g11_61
#print axioms M2.SectionB.Hist.g11_62
#print axioms M2.SectionB.Hist.g11_62_f
#print axioms M2.SectionB.Hist.g11_62_b
#print axioms M2.SectionB.Hist.g11_63
#print axioms M2.SectionB.Hist.g11_33
#print axioms M2.SectionB.Hist.g11_341
#print axioms M2.SectionB.Hist.g11_41
#print axioms M2.SectionB.Hist.g11_41_f
#print axioms M2.SectionB.Hist.g11_41_b
#print axioms M2.SectionB.Hist.g11_47
#print axioms M2.SectionB.Hist.g11_47_f
#print axioms M2.SectionB.Hist.g11_47_b
#print axioms M2.SectionB.Hist.g11_56
#print axioms M2.SectionB.Hist.g11_56_f
#print axioms M2.SectionB.Hist.g11_56_b
#print axioms M2.SectionB.Hist.g11_57
#print axioms M2.SectionB.Hist.f11_57_f
#print axioms M2.SectionB.Hist.g11_57_b
#print axioms M2.SectionB.Hist.g11_58
#print axioms M2.SectionB.Hist.g11_58_f
#print axioms M2.SectionB.Hist.f11_58_b
#print axioms M2.SectionB.Hist.g11_59
#print axioms M2.SectionB.Hist.f11_59_f
#print axioms M2.SectionB.Hist.g11_59_b
#print axioms M2.SectionB.Hist.g11_7
#print axioms M2.SectionB.Hist.g11_7_f
#print axioms M2.SectionB.Hist.g11_7_b
#print axioms M2.SectionB.Hist.g11_71
