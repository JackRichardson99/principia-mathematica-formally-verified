import Research.M2.PracticeExact

/-
CC-157 · The propositions of ∗9 to ∗11 in the calculus of the printed practice.
Experimental, AI-drafted, pending review by Codex.

`p…` : a theorem of `Prac`, for any elementary letters.
`n…` : not a theorem of `Prac` when the letters are atoms: `R f` is an atom f(x, y), `P f` an atom f(x), `C f`
       an atom without variables. For other letters it can be one, as when φ(x, y) is χx ∨ ψy.
What `HistX` proves is left out, since `Prac` contains it (`histX_prac`).
`_f` and `_b` are the two halves of an equivalence.

Written by `scripts/practice_table.py`; Lean checks every line.
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X S11B S11 Multi

variable {G : Ctx} {A : F}

theorem in_prac (sup : GenX.Supply G) (h : Fine G A) (g : GTrace G A) (f : Fl (inner A)) : Prac G A := (prac_iff sup h f).2.2.mp g
theorem not_in_prac (h : ¬ Ap (inner A)) : ¬ Prac G A := fun d => h (prac_ap d)
abbrev R (f : Nat) : F := .atom (app (app (free f) (bound 1)) (bound 0))
abbrev P (f : Nat) : F := .atom (app (free f) (bound 0))
abbrev C (f : Nat) : F := .atom (free f)
abbrev R3 (f : Nat) : F := .atom (app (app (app (free f) (bound 2)) (bound 1)) (bound 0))
/-- The condition of `prac_iff` for a formula and its negation. -/
def Both (p : F) : Prop := Fl (inner p) ∧ Fl' (inner p)
theorem both_neg (h : Both A) : Both (.neg A) := ⟨h.2, h.1⟩
theorem both_disj {B : F} (h : Both A) (k : Both B) : Both (disj A B) := ⟨⟨h.1, k.1⟩, h.2, k.2⟩
theorem both_one (c : Q) {a : F} (h : Plain a) : Both (.bind c .ind a) := by
  simp only [Both, inner, inner_plain h]; exact fl_sink_plain c h
/-- Two variables in different parts: the quantifiers part. -/
theorem inner_sep (c c' : Q) (a b : F) : inner (.bind c .ind (.bind c' .ind (disj (shift a) (insertOuter b)))) = disj (inner (.bind c .ind a)) (inner (.bind c' .ind b)) := by
  simp only [inner, inner_apply]
  rw [sink_right, ← sink_apply]; exact sink_left _ _ _
theorem both_imp (c c' : Q) {a b : F} (h : Plain a) (k : Plain b) : Both (.bind c .ind (.bind c' .ind (disj (.neg (shift a)) (insertOuter b)))) := by
  have e := inner_sep c c' (.neg a) b
  have : Both (disj (.bind c .ind (.neg a)) (.bind c' .ind b)) := both_disj (both_one c (a := .neg a) h) (both_one c' k)
  unfold Both at this ⊢
  exact (show inner (.bind c .ind (.bind c' .ind (disj (.neg (shift a)) (insertOuter b)))) = _ from e) ▸ this
theorem both_and (c c' : Q) {a b : F} (h : Plain a) (k : Plain b) : Both (.bind c .ind (.bind c' .ind (.neg (disj (.neg (shift a)) (.neg (insertOuter b)))))) := by
  have e : inner (.bind c .ind (.bind c' .ind (.neg (disj (.neg (shift a)) (.neg (insertOuter b)))))) = .neg (inner (.bind (flipQ c) .ind (.bind (flipQ c') .ind (disj (shift (.neg a)) (insertOuter (.neg b)))))) := by
    simp only [inner, sink_neg]; rfl
  have := both_neg (show Both _ from both_disj (both_one (flipQ c) (a := .neg a) h) (both_one (flipQ c') (a := .neg b) k))
  unfold Both at this ⊢
  rw [e, inner_sep]; exact this
theorem fl_of {p : F} (h : Plain p) : Fl p ∧ Fl' p := ⟨(fe_fl p).1 (fe_plain h), (fe_fl p).2 (fe_plain h)⟩
theorem fl_one {p : F} (h : Plain p) (c : Q) : Fl (.bind c .ind p) ∧ Fl' (.bind c .ind p) := by
  cases c
  · exact ⟨(fl_of h).1, h⟩
  · exact ⟨h, (fl_of h).2⟩
theorem plain_shift {p : F} (h : Plain p) : Plain (shift p) := plain_app plainAct_weak h
theorem plain_ins {p : F} (h : Plain p) : Plain (insertOuter p) := plain_app (plainAct_under plainAct_weak) h
theorem plain_swap {p : F} (h : Plain p) : Plain (applyF swapA p) := plain_app (s := swapA) ⟨fun _ => trivial, fun | 0 | 1 | _+2 => trivial⟩ h
theorem fl_yes {p : F} (h : Plain p) : Fl p := (fl_of h).1
theorem fl_no {p : F} (h : Plain p) : Fl' p := (fl_of h).2
/-- Elementary, from the hypotheses on the letters. -/
macro "pl" : tactic => `(tactic| simp only [Plain, plain_shift, plain_ins, plain_swap, inst_plain, and_true, *])
/-- The condition, for ∃ and ∀ before separate parts. -/
macro "fl_sep" : tactic => `(tactic| (refine And.left (b := Fl' (inner _)) (show Both _ from ?_); repeat' first
  | exact both_imp _ _ (by assumption) (by assumption) | exact both_and _ _ (by assumption) (by assumption)
  | exact both_one _ (by assumption) | with_reducible refine both_neg ?_ | with_reducible refine both_disj ?_ ?_))
/-- The same, read off the letters. -/
macro "fl" : tactic => `(tactic| (refine (fl_inner _).1 ?_; simp_all only [Fl, Fl', Plain, plain_shift, plain_ins, plain_swap, inst_plain, fl_yes, fl_no, and_true]))
/-- Compute the pushed-in form of a formula with atoms for letters, and find the variable that is in another's scope. -/
macro "no_ap" : tactic => `(tactic| (
  simp [inner, sink, go, un, GenX.Uses, UsesT, applyF, act, openA, flipQ, Ap, Ap', Out, weak, swapA, renA, rot, under, liftT, ren, s2, at2, shift, insertOuter]))

theorem p9_21 (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Prac G (every (u ⇒ v) ⇒ every u ⇒ every v) := by
  exact in_prac sup (by fine) (by first | known (S9Q.pm921 sup hu hv ou ov) | known (S9Q.pm921 hu hv ou ov)) (by fl)
theorem p9_22 (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Prac G (every (u ⇒ v) ⇒ ex u ⇒ ex v) := by
  exact in_prac sup (by fine) (by first | known (S9Q.pm922 sup hu hv ou ov) | known (S9Q.pm922 hu hv ou ov)) (by fl)
theorem p9_3 (sup : GenX.Supply G) {u : F} (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : Prac G (every u ∨' every u ⇒ every u) := by
  exact in_prac sup (by fine) (by first | known (S9Q.pm93 sup hu ou) | known (S9Q.pm93 hu ou)) (by fl)
theorem p10_01 (sup : GenX.Supply G) {u : F} (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : Prac G (ex u ⇔ .neg (every (.neg u))) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1001 sup hu ou) | known (S10.pm1001 hu ou)) (by fl)
theorem p10_14 (sup : GenX.Supply G) {u v : F} {y : Nat} (hy : G y = some .ind) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Prac G (every u & every v ⇒ at' y u & at' y v) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1014 sup hy hu hv ou ov) | known (S10.pm1014 hy hu hv ou ov)) (by fl)
theorem p10_2 (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Prac G (every (shift p ∨' u) ⇔ p ∨' every u) := by
  exact in_prac sup (by fine) (by first | known (S10.pm102 sup hp hu ou) | known (S10.pm102 hp hu ou)) (by fl)
theorem p10_21 (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Prac G (every (shift p ⇒ u) ⇔ p ⇒ every u) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1021 sup hp hu ou) | known (S10.pm1021 hp hu ou)) (by fl)
theorem p10_22 (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Prac G (every (u & v) ⇔ every u & every v) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1022 sup hu hv ou ov) | known (S10.pm1022 hu hv ou ov)) (by fl)
theorem p10_22_b (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Prac G ((every u & every v) ⇒ (every (u & v))) := by
  exact in_prac sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm1022 sup hu hv ou ov) | known (S10.pm1022 hu hv ou ov)) (by fl)
theorem p10_23 (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Prac G (every (u ⇒ shift p) ⇔ ex u ⇒ p) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1023 sup hp hu ou) | known (S10.pm1023 hp hu ou)) (by fl)
theorem p10_25 (sup : GenX.Supply G) {u : F} (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : Prac G (every u ⇒ ex u) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1025 sup hu ou) | known (S10.pm1025 hu ou)) (by fl)
theorem p10_252 (sup : GenX.Supply G) {u : F} (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : Prac G (.neg (ex u) ⇔ every (.neg u)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm10252 sup hu ou) | known (S10.pm10252 hu ou)) (by fl)
theorem p10_253 (sup : GenX.Supply G) {u : F} (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : Prac G (.neg (every u) ⇔ ex (.neg u)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm10253 sup hu ou) | known (S10.pm10253 hu ou)) (by fl)
theorem p10_251 (sup : GenX.Supply G) {u : F} (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : Prac G (every (.neg u) ⇒ .neg (every u)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm10251 sup hu ou) | known (S10.pm10251 hu ou)) (by fl)
theorem p10_27 (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Prac G (every (u ⇒ v) ⇒ every u ⇒ every v) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1027 sup hu hv ou ov) | known (S10.pm1027 hu hv ou ov)) (by fl)
theorem p10_28 (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Prac G (every (u ⇒ v) ⇒ ex u ⇒ ex v) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1028 sup hu hv ou ov) | known (S10.pm1028 hu hv ou ov)) (by fl)
theorem p10_271 (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Prac G (every (u ⇔ v) ⇒ (every u ⇔ every v)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm10271 sup hu hv ou ov) | known (S10.pm10271 hu hv ou ov)) (by fl)
theorem p10_281 (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Prac G (every (u ⇔ v) ⇒ (ex u ⇔ ex v)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm10281 sup hu hv ou ov) | known (S10.pm10281 hu hv ou ov)) (by fl)
theorem p10_29 (sup : GenX.Supply G) {u v w : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : Prac G (every (u ⇒ v) & every (u ⇒ w) ⇔ every (u ⇒ v & w)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1029 sup hu hv hw ou ov ow) | known (S10.pm1029 hu hv hw ou ov ow)) (by fl)
theorem p10_29_f (sup : GenX.Supply G) {u v w : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : Prac G ((every (u ⇒ v) & every (u ⇒ w)) ⇒ (every (u ⇒ v & w))) := by
  exact in_prac sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm1029 sup hu hv hw ou ov ow) | known (S10.pm1029 hu hv hw ou ov ow)) (by fl)
theorem p10_3 (sup : GenX.Supply G) {u v w : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : Prac G (every (u ⇒ v) & every (v ⇒ w) ⇒ every (u ⇒ w)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm103 sup hu hv hw ou ov ow) | known (S10.pm103 hu hv hw ou ov ow)) (by fl)
theorem p10_301 (sup : GenX.Supply G) {u v w : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : Prac G (every (u ⇔ v) & every (v ⇔ w) ⇒ every (u ⇔ w)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm10301 sup hu hv hw ou ov ow) | known (S10.pm10301 hu hv hw ou ov ow)) (by fl)
theorem p10_32 (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Prac G (every (u ⇔ v) ⇔ every (v ⇔ u)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1032 sup hu hv ou ov) | known (S10.pm1032 hu hv ou ov)) (by fl)
theorem p10_321 (sup : GenX.Supply G) {u v w : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : Prac G (every (u ⇔ v) & every (u ⇔ w) ⇒ every (v ⇔ w)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm10321 sup hu hv hw ou ov ow) | known (S10.pm10321 hu hv hw ou ov ow)) (by fl)
theorem p10_322 (sup : GenX.Supply G) {u v w : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : Prac G (every (v ⇔ u) & every (w ⇔ u) ⇒ every (v ⇔ w)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm10322 sup hu hv hw ou ov ow) | known (S10.pm10322 hu hv hw ou ov ow)) (by fl)
theorem p10_33 (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Prac G (every (u & shift p) ⇔ every u & p) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1033 sup hp hu ou) | known (S10.pm1033 hp hu ou)) (by fl)
theorem p10_34 (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Prac G (ex (u ⇒ shift p) ⇔ every u ⇒ p) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1034 sup hp hu ou) | known (S10.pm1034 hp hu ou)) (by fl)
theorem p10_35 (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Prac G (ex (shift p & u) ⇔ p & ex u) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1035 sup hp hu ou) | known (S10.pm1035 hp hu ou)) (by fl)
theorem p10_36 (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Prac G (ex (u ∨' shift p) ⇔ ex u ∨' p) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1036 sup hp hu ou) | known (S10.pm1036 hp hu ou)) (by fl)
theorem p10_37 (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Prac G (ex (shift p ⇒ u) ⇔ p ⇒ ex u) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1037 sup hp hu ou) | known (S10.pm1037 hp hu ou)) (by fl)
theorem p10_39 (sup : GenX.Supply G) {u v w t : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ht : Body G t) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (ot : GenX.Uses 0 t) (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : Prac G (every (u ⇒ w) & every (v ⇒ t) ⇒ every (u & v ⇒ w & t)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1039 sup hu hv hw ht ou ov ow ot) | known (S10.pm1039 hu hv hw ht ou ov ow ot)) (by fl)
theorem p10_4 (sup : GenX.Supply G) {u v w t : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ht : Body G t) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (ot : GenX.Uses 0 t) (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : Prac G (every (u ⇔ w) & every (v ⇔ t) ⇒ every (u & v ⇔ w & t)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm104 sup hu hv hw ht ou ov ow ot) | known (S10.pm104 hu hv hw ht ou ov ow ot)) (by fl)
theorem p10_41 (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Prac G (every u ∨' every v ⇒ every (u ∨' v)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1041 sup hu hv ou ov) | known (S10.pm1041 hu hv ou ov)) (by fl)
theorem p10_411 (sup : GenX.Supply G) {u v w t : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ht : Body G t) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (ot : GenX.Uses 0 t) (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : Prac G (every (u ⇔ w) & every (v ⇔ t) ⇒ every (u ∨' v ⇔ w ∨' t)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm10411 sup hu hv hw ht ou ov ow ot) | known (S10.pm10411 hu hv hw ht ou ov ow ot)) (by fl)
theorem p10_412 (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Prac G (every (u ⇔ v) ⇔ every (.neg u ⇔ .neg v)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm10412 sup hu hv ou ov) | known (S10.pm10412 hu hv ou ov)) (by fl)
theorem p10_413 (sup : GenX.Supply G) {u v w t : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ht : Body G t) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (ot : GenX.Uses 0 t) (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : Prac G (every (u ⇔ w) & every (v ⇔ t) ⇒ every ((u ⇒ v) ⇔ (w ⇒ t))) := by
  exact in_prac sup (by fine) (by first | known (S10.pm10413 sup hu hv hw ht ou ov ow ot) | known (S10.pm10413 hu hv hw ht ou ov ow ot)) (by fl)
theorem p10_414 (sup : GenX.Supply G) {u v w t : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ht : Body G t) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (ot : GenX.Uses 0 t) (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : Prac G (every (u ⇔ w) & every (v ⇔ t) ⇒ every ((u ⇔ v) ⇔ (w ⇔ t))) := by
  exact in_prac sup (by fine) (by first | known (S10.pm10414 sup hu hv hw ht ou ov ow ot) | known (S10.pm10414 hu hv hw ht ou ov ow ot)) (by fl)
theorem p10_42 (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Prac G (ex u ∨' ex v ⇔ ex (u ∨' v)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1042 sup hu hv ou ov) | known (S10.pm1042 hu hv ou ov)) (by fl)
theorem p10_42_b (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Prac G ((ex (u ∨' v)) ⇒ (ex u ∨' ex v)) := by
  exact in_prac sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm1042 sup hu hv ou ov) | known (S10.pm1042 hu hv ou ov)) (by fl)
theorem p10_43 (sup : GenX.Supply G) {u v : F} {y : Nat} (hy : G y = some .ind) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Prac G (every (u ⇔ v) & at' y u ⇔ every (u ⇔ v) & at' y v) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1043 sup hy hu hv ou ov) | known (S10.pm1043 hy hu hv ou ov)) (by fl)
theorem p10_5 (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Prac G (ex (u & v) ⇒ ex u & ex v) := by
  exact in_prac sup (by fine) (by first | known (S10.pm105 sup hu hv ou ov) | known (S10.pm105 hu hv ou ov)) (by fl)
theorem p10_51 (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Prac G (.neg (ex (u & v)) ⇔ every (u ⇒ .neg v)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1051 sup hu hv ou ov) | known (S10.pm1051 hu hv ou ov)) (by fl)
theorem p10_541 (sup : GenX.Supply G) {p u v : F} (hp : Fine G p) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lp : Plain p) (lu : Plain u) (lv : Plain v) : Prac G (every (u ⇒ shift p ∨' v) ⇔ p ∨' every (u ⇒ v)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm10541 sup hp hu hv ou ov) | known (S10.pm10541 hp hu hv ou ov)) (by fl)
theorem p10_542 (sup : GenX.Supply G) {p u v : F} (hp : Fine G p) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lp : Plain p) (lu : Plain u) (lv : Plain v) : Prac G (every (u ⇒ shift p ⇒ v) ⇔ p ⇒ every (u ⇒ v)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm10542 sup hp hu hv ou ov) | known (S10.pm10542 hp hu hv ou ov)) (by fl)
theorem p10_55 (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Prac G (ex (u & v) & every (u ⇒ v) ⇔ ex u & every (u ⇒ v)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1055 sup hu hv ou ov) | known (S10.pm1055 hu hv ou ov)) (by fl)
theorem p10_55_f (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Prac G ((ex (u & v) & every (u ⇒ v)) ⇒ (ex u & every (u ⇒ v))) := by
  exact in_prac sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm1055 sup hu hv ou ov) | known (S10.pm1055 hu hv ou ov)) (by fl)
theorem p10_55_b (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Prac G ((ex u & every (u ⇒ v)) ⇒ (ex (u & v) & every (u ⇒ v))) := by
  exact in_prac sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm1055 sup hu hv ou ov) | known (S10.pm1055 hu hv ou ov)) (by fl)
theorem p10_56 (sup : GenX.Supply G) {u v w : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : Prac G (every (u ⇒ v) & ex (u & w) ⇒ ex (v & w)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1056 sup hu hv hw ou ov ow) | known (S10.pm1056 hu hv hw ou ov ow)) (by fl)
theorem p10_57 (sup : GenX.Supply G) {u v w : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : Prac G (every (u ⇒ v ∨' w) ⇒ every (u ⇒ v) ∨' ex (u & w)) := by
  exact in_prac sup (by fine) (by first | known (S10.pm1057 sup hu hv hw ou ov ow) | known (S10.pm1057 hu hv hw ou ov ow)) (by fl)
theorem n11_1 (f0 z y : Nat) : ¬ Prac G (A2 (R f0) ⇒ at2 z y (R f0)) := not_in_prac (by no_ap)
theorem n11_12 (f0 f1 : Nat) : ¬ Prac G (A2 (s2 (C f0) ∨' (R f1)) ⇒ (C f0) ∨' A2 (R f1)) := not_in_prac (by no_ap)
theorem n11_14 (f0 f1 z y : Nat) : ¬ Prac G (A2 (R f0) & A2 (R f1) ⇒ at2 z y (R f0) & at2 z y (R f1)) := not_in_prac (by no_ap)
theorem n11_2 (f0 : Nat) : ¬ Prac G (A2 (R f0) ⇔ A2 (swap (R f0))) := not_in_prac (by no_ap)
theorem n11_2_f (f0 : Nat) : ¬ Prac G ((A2 (R f0)) ⇒ (A2 (swap (R f0)))) := not_in_prac (by no_ap)
theorem n11_2_b (f0 : Nat) : ¬ Prac G ((A2 (swap (R f0))) ⇒ (A2 (R f0))) := not_in_prac (by no_ap)
theorem n11_22 (f0 : Nat) : ¬ Prac G (E2 (R f0) ⇔ .neg (A2 (.neg (R f0)))) := not_in_prac (by no_ap)
theorem n11_22_f (f0 : Nat) : ¬ Prac G ((E2 (R f0)) ⇒ (.neg (A2 (.neg (R f0))))) := not_in_prac (by no_ap)
theorem n11_22_b (f0 : Nat) : ¬ Prac G ((.neg (A2 (.neg (R f0)))) ⇒ (E2 (R f0))) := not_in_prac (by no_ap)
theorem n11_23 (f0 : Nat) : ¬ Prac G (E2 (R f0) ⇔ E2 (swap (R f0))) := not_in_prac (by no_ap)
theorem n11_23_f (f0 : Nat) : ¬ Prac G ((E2 (R f0)) ⇒ (E2 (swap (R f0)))) := not_in_prac (by no_ap)
theorem n11_23_b (f0 : Nat) : ¬ Prac G ((E2 (swap (R f0))) ⇒ (E2 (R f0))) := not_in_prac (by no_ap)
theorem n11_25 (f0 : Nat) : ¬ Prac G (.neg (E2 (R f0)) ⇔ A2 (.neg (R f0))) := not_in_prac (by no_ap)
theorem n11_25_f (f0 : Nat) : ¬ Prac G ((.neg (E2 (R f0))) ⇒ (A2 (.neg (R f0)))) := not_in_prac (by no_ap)
theorem n11_25_b (f0 : Nat) : ¬ Prac G ((A2 (.neg (R f0))) ⇒ (.neg (E2 (R f0)))) := not_in_prac (by no_ap)
theorem p11_26 (sup : GenX.Supply G) {u : F} (hu : B2 G u) (lu : Plain u) : Prac G (ex (every u) ⇒ every (ex (swap u))) := by
  exact in_prac sup (by fine2) (by first | known (S11.pm1126 sup hu) | known (S11.pm1126 hu)) (by fl)
theorem n11_21 (f0 : Nat) : ¬ Prac G (every (every (every (R3 f0))) ⇔ every (every (every (applyF (renA rot) (R3 f0))))) := not_in_prac (by no_ap)
theorem n11_21_f (f0 : Nat) : ¬ Prac G ((every (every (every (R3 f0)))) ⇒ (every (every (every (applyF (renA rot) (R3 f0)))))) := not_in_prac (by no_ap)
theorem n11_21_b (f0 : Nat) : ¬ Prac G ((every (every (every (applyF (renA rot) (R3 f0))))) ⇒ (every (every (every (R3 f0))))) := not_in_prac (by no_ap)
theorem n11_24 (f0 : Nat) : ¬ Prac G (ex (ex (ex (R3 f0))) ⇔ ex (ex (ex (applyF (renA rot) (R3 f0))))) := not_in_prac (by no_ap)
theorem n11_24_f (f0 : Nat) : ¬ Prac G ((ex (ex (ex (R3 f0)))) ⇒ (ex (ex (ex (applyF (renA rot) (R3 f0)))))) := not_in_prac (by no_ap)
theorem n11_24_b (f0 : Nat) : ¬ Prac G ((ex (ex (ex (applyF (renA rot) (R3 f0))))) ⇒ (ex (ex (ex (R3 f0))))) := not_in_prac (by no_ap)
theorem n11_27 (f0 : Nat) : ¬ Prac G (E2 (ex (R3 f0)) ⇔ ex (E2 (R3 f0))) := not_in_prac (by no_ap)
theorem n11_27_f (f0 : Nat) : ¬ Prac G ((E2 (ex (R3 f0))) ⇒ (ex (E2 (R3 f0)))) := not_in_prac (by no_ap)
theorem n11_27_b (f0 : Nat) : ¬ Prac G ((ex (E2 (R3 f0))) ⇒ (E2 (ex (R3 f0)))) := not_in_prac (by no_ap)
theorem n11_3 (f0 f1 : Nat) : ¬ Prac G ((C f0) ⇒ A2 (R f1) ⇔ A2 (s2 (C f0) ⇒ (R f1))) := not_in_prac (by no_ap)
theorem n11_3_f (f0 f1 : Nat) : ¬ Prac G (((C f0) ⇒ A2 (R f1)) ⇒ (A2 (s2 (C f0) ⇒ (R f1)))) := not_in_prac (by no_ap)
theorem n11_3_b (f0 f1 : Nat) : ¬ Prac G ((A2 (s2 (C f0) ⇒ (R f1))) ⇒ ((C f0) ⇒ A2 (R f1))) := not_in_prac (by no_ap)
theorem n11_31 (f0 f1 : Nat) : ¬ Prac G (A2 (R f0) & A2 (R f1) ⇔ A2 ((R f0) & (R f1))) := not_in_prac (by no_ap)
theorem n11_31_f (f0 f1 : Nat) : ¬ Prac G ((A2 (R f0) & A2 (R f1)) ⇒ (A2 ((R f0) & (R f1)))) := not_in_prac (by no_ap)
theorem n11_31_b (f0 f1 : Nat) : ¬ Prac G ((A2 ((R f0) & (R f1))) ⇒ (A2 (R f0) & A2 (R f1))) := not_in_prac (by no_ap)
theorem n11_32 (f0 f1 : Nat) : ¬ Prac G (A2 ((R f0) ⇒ (R f1)) ⇒ A2 (R f0) ⇒ A2 (R f1)) := not_in_prac (by no_ap)
theorem n11_34 (f0 f1 : Nat) : ¬ Prac G (A2 ((R f0) ⇒ (R f1)) ⇒ E2 (R f0) ⇒ E2 (R f1)) := not_in_prac (by no_ap)
theorem n11_35 (f0 f1 : Nat) : ¬ Prac G (A2 ((R f1) ⇒ s2 (C f0)) ⇔ E2 (R f1) ⇒ (C f0)) := not_in_prac (by no_ap)
theorem n11_35_f (f0 f1 : Nat) : ¬ Prac G ((A2 ((R f1) ⇒ s2 (C f0))) ⇒ (E2 (R f1) ⇒ (C f0))) := not_in_prac (by no_ap)
theorem n11_35_b (f0 f1 : Nat) : ¬ Prac G ((E2 (R f1) ⇒ (C f0)) ⇒ (A2 ((R f1) ⇒ s2 (C f0)))) := not_in_prac (by no_ap)
theorem n11_36 (f0 z y : Nat) : ¬ Prac G (at2 z y (R f0) ⇒ E2 (R f0)) := not_in_prac (by no_ap)
theorem n11_37 (f0 f1 f2 : Nat) : ¬ Prac G (A2 ((R f0) ⇒ (R f1)) & A2 ((R f1) ⇒ (R f2)) ⇒ A2 ((R f0) ⇒ (R f2))) := not_in_prac (by no_ap)
theorem n11_371 (f0 f1 f2 : Nat) : ¬ Prac G (A2 ((R f0) ⇔ (R f1)) & A2 ((R f1) ⇔ (R f2)) ⇒ A2 ((R f0) ⇔ (R f2))) := not_in_prac (by no_ap)
theorem n11_38 (f0 f1 f2 : Nat) : ¬ Prac G (A2 ((R f0) ⇒ (R f1)) ⇒ A2 ((R f0) & (R f2) ⇒ (R f1) & (R f2))) := not_in_prac (by no_ap)
theorem n11_39 (f0 f1 f2 f3 : Nat) : ¬ Prac G (A2 ((R f0) ⇒ (R f1)) & A2 ((R f2) ⇒ (R f3)) ⇒ A2 ((R f0) & (R f2) ⇒ (R f1) & (R f3))) := not_in_prac (by no_ap)
theorem n11_391 (f0 f1 f2 : Nat) : ¬ Prac G (A2 ((R f0) ⇒ (R f1)) & A2 ((R f0) ⇒ (R f2)) ⇔ A2 ((R f0) ⇒ (R f1) & (R f2))) := not_in_prac (by no_ap)
theorem n11_391_f (f0 f1 f2 : Nat) : ¬ Prac G ((A2 ((R f0) ⇒ (R f1)) & A2 ((R f0) ⇒ (R f2))) ⇒ (A2 ((R f0) ⇒ (R f1) & (R f2)))) := not_in_prac (by no_ap)
theorem n11_391_b (f0 f1 f2 : Nat) : ¬ Prac G ((A2 ((R f0) ⇒ (R f1) & (R f2))) ⇒ (A2 ((R f0) ⇒ (R f1)) & A2 ((R f0) ⇒ (R f2)))) := not_in_prac (by no_ap)
theorem n11_4 (f0 f1 f2 f3 : Nat) : ¬ Prac G (A2 ((R f0) ⇔ (R f1)) & A2 ((R f2) ⇔ (R f3)) ⇒ A2 ((R f0) & (R f2) ⇔ (R f1) & (R f3))) := not_in_prac (by no_ap)
theorem n11_401 (f0 f1 f2 : Nat) : ¬ Prac G (A2 ((R f0) ⇔ (R f1)) ⇒ A2 ((R f0) & (R f2) ⇔ (R f1) & (R f2))) := not_in_prac (by no_ap)
theorem n11_42 (f0 f1 : Nat) : ¬ Prac G (E2 ((R f0) & (R f1)) ⇒ E2 (R f0) & E2 (R f1)) := not_in_prac (by no_ap)
theorem n11_421 (f0 f1 : Nat) : ¬ Prac G (A2 (R f0) ∨' A2 (R f1) ⇒ A2 ((R f0) ∨' (R f1))) := not_in_prac (by no_ap)
theorem n11_43 (f0 f1 : Nat) : ¬ Prac G (E2 ((R f1) ⇒ s2 (C f0)) ⇔ A2 (R f1) ⇒ (C f0)) := not_in_prac (by no_ap)
theorem n11_43_f (f0 f1 : Nat) : ¬ Prac G ((E2 ((R f1) ⇒ s2 (C f0))) ⇒ (A2 (R f1) ⇒ (C f0))) := not_in_prac (by no_ap)
theorem n11_43_b (f0 f1 : Nat) : ¬ Prac G ((A2 (R f1) ⇒ (C f0)) ⇒ (E2 ((R f1) ⇒ s2 (C f0)))) := not_in_prac (by no_ap)
theorem n11_44 (f0 f1 : Nat) : ¬ Prac G (A2 ((R f1) ∨' s2 (C f0)) ⇔ A2 (R f1) ∨' (C f0)) := not_in_prac (by no_ap)
theorem n11_44_f (f0 f1 : Nat) : ¬ Prac G ((A2 ((R f1) ∨' s2 (C f0))) ⇒ (A2 (R f1) ∨' (C f0))) := not_in_prac (by no_ap)
theorem n11_44_b (f0 f1 : Nat) : ¬ Prac G ((A2 (R f1) ∨' (C f0)) ⇒ (A2 ((R f1) ∨' s2 (C f0)))) := not_in_prac (by no_ap)
theorem n11_45 (f0 f1 : Nat) : ¬ Prac G (E2 (s2 (C f0) & (R f1)) ⇔ (C f0) & E2 (R f1)) := not_in_prac (by no_ap)
theorem n11_45_f (f0 f1 : Nat) : ¬ Prac G ((E2 (s2 (C f0) & (R f1))) ⇒ ((C f0) & E2 (R f1))) := not_in_prac (by no_ap)
theorem n11_45_b (f0 f1 : Nat) : ¬ Prac G (((C f0) & E2 (R f1)) ⇒ (E2 (s2 (C f0) & (R f1)))) := not_in_prac (by no_ap)
theorem n11_46 (f0 f1 : Nat) : ¬ Prac G (E2 (s2 (C f0) ⇒ (R f1)) ⇔ (C f0) ⇒ E2 (R f1)) := not_in_prac (by no_ap)
theorem n11_46_f (f0 f1 : Nat) : ¬ Prac G ((E2 (s2 (C f0) ⇒ (R f1))) ⇒ ((C f0) ⇒ E2 (R f1))) := not_in_prac (by no_ap)
theorem n11_46_b (f0 f1 : Nat) : ¬ Prac G (((C f0) ⇒ E2 (R f1)) ⇒ (E2 (s2 (C f0) ⇒ (R f1)))) := not_in_prac (by no_ap)
theorem n11_5a (f0 : Nat) : ¬ Prac G (ex (.neg (every (R f0))) ⇔ .neg (A2 (R f0))) := not_in_prac (by no_ap)
theorem n11_5a_f (f0 : Nat) : ¬ Prac G ((ex (.neg (every (R f0)))) ⇒ (.neg (A2 (R f0)))) := not_in_prac (by no_ap)
theorem n11_5a_b (f0 : Nat) : ¬ Prac G ((.neg (A2 (R f0))) ⇒ (ex (.neg (every (R f0))))) := not_in_prac (by no_ap)
theorem n11_5b (f0 : Nat) : ¬ Prac G (.neg (A2 (R f0)) ⇔ E2 (.neg (R f0))) := not_in_prac (by no_ap)
theorem n11_5b_f (f0 : Nat) : ¬ Prac G ((.neg (A2 (R f0))) ⇒ (E2 (.neg (R f0)))) := not_in_prac (by no_ap)
theorem n11_5b_b (f0 : Nat) : ¬ Prac G ((E2 (.neg (R f0))) ⇒ (.neg (A2 (R f0)))) := not_in_prac (by no_ap)
theorem n11_51 (f0 : Nat) : ¬ Prac G (ex (every (R f0)) ⇔ .neg (every (ex (.neg (R f0))))) := not_in_prac (by no_ap)
theorem n11_51_f (f0 : Nat) : ¬ Prac G ((ex (every (R f0))) ⇒ (.neg (every (ex (.neg (R f0)))))) := not_in_prac (by no_ap)
theorem n11_51_b (f0 : Nat) : ¬ Prac G ((.neg (every (ex (.neg (R f0))))) ⇒ (ex (every (R f0)))) := not_in_prac (by no_ap)
theorem n11_52 (f0 f1 : Nat) : ¬ Prac G (E2 ((R f0) & (R f1)) ⇔ .neg (A2 ((R f0) ⇒ .neg (R f1)))) := not_in_prac (by no_ap)
theorem n11_52_f (f0 f1 : Nat) : ¬ Prac G ((E2 ((R f0) & (R f1))) ⇒ (.neg (A2 ((R f0) ⇒ .neg (R f1))))) := not_in_prac (by no_ap)
theorem n11_52_b (f0 f1 : Nat) : ¬ Prac G ((.neg (A2 ((R f0) ⇒ .neg (R f1)))) ⇒ (E2 ((R f0) & (R f1)))) := not_in_prac (by no_ap)
theorem n11_521 (f0 f1 : Nat) : ¬ Prac G (.neg (E2 ((R f0) & .neg (R f1))) ⇔ A2 ((R f0) ⇒ (R f1))) := not_in_prac (by no_ap)
theorem n11_521_f (f0 f1 : Nat) : ¬ Prac G ((.neg (E2 ((R f0) & .neg (R f1)))) ⇒ (A2 ((R f0) ⇒ (R f1)))) := not_in_prac (by no_ap)
theorem n11_521_b (f0 f1 : Nat) : ¬ Prac G ((A2 ((R f0) ⇒ (R f1))) ⇒ (.neg (E2 ((R f0) & .neg (R f1))))) := not_in_prac (by no_ap)
theorem p11_53 (sup : GenX.Supply G) {a b : F} (ha : Body G a) (hb : Body G b) (oa : GenX.Uses 0 a) (ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : Prac G (A2 (shift a ⇒ ins b) ⇔ ex a ⇒ every b) := by
  exact in_prac sup (by fine2) (by first | known (S11.pm1153 sup ha hb oa ob) | known (S11.pm1153 ha hb oa ob)) (by fl_sep)
theorem p11_53_f (sup : GenX.Supply G) {a b : F} (ha : Body G a) (hb : Body G b) (oa : GenX.Uses 0 a) (ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : Prac G ((A2 (shift a ⇒ ins b)) ⇒ (ex a ⇒ every b)) := by
  exact in_prac sup (by fine2) (by refine half_f sup (by fine2) (by fine2) ?_; first | known (S11.pm1153 sup ha hb oa ob) | known (S11.pm1153 ha hb oa ob)) (by fl_sep)
theorem p11_53_b (sup : GenX.Supply G) {a b : F} (ha : Body G a) (hb : Body G b) (oa : GenX.Uses 0 a) (ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : Prac G ((ex a ⇒ every b) ⇒ (A2 (shift a ⇒ ins b))) := by
  exact in_prac sup (by fine2) (by refine half_b sup (by fine2) (by fine2) ?_; first | known (S11.pm1153 sup ha hb oa ob) | known (S11.pm1153 ha hb oa ob)) (by fl_sep)
theorem p11_54 (sup : GenX.Supply G) {a b : F} (ha : Body G a) (hb : Body G b) (oa : GenX.Uses 0 a) (ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : Prac G (E2 (shift a & ins b) ⇔ ex a & ex b) := by
  exact in_prac sup (by fine2) (by first | known (S11.pm1154 sup ha hb oa ob) | known (S11.pm1154 ha hb oa ob)) (by fl_sep)
theorem p11_54_f (sup : GenX.Supply G) {a b : F} (ha : Body G a) (hb : Body G b) (oa : GenX.Uses 0 a) (ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : Prac G ((E2 (shift a & ins b)) ⇒ (ex a & ex b)) := by
  exact in_prac sup (by fine2) (by refine half_f sup (by fine2) (by fine2) ?_; first | known (S11.pm1154 sup ha hb oa ob) | known (S11.pm1154 ha hb oa ob)) (by fl_sep)
theorem p11_54_b (sup : GenX.Supply G) {a b : F} (ha : Body G a) (hb : Body G b) (oa : GenX.Uses 0 a) (ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : Prac G ((ex a & ex b) ⇒ (E2 (shift a & ins b))) := by
  exact in_prac sup (by fine2) (by refine half_b sup (by fine2) (by fine2) ?_; first | known (S11.pm1154 sup ha hb oa ob) | known (S11.pm1154 ha hb oa ob)) (by fl_sep)
theorem n11_55 (f0 f1 : Nat) : ¬ Prac G (E2 (shift (P f0) & (R f1)) ⇔ ex ((P f0) & ex (R f1))) := not_in_prac (by no_ap)
theorem n11_55_f (f0 f1 : Nat) : ¬ Prac G ((E2 (shift (P f0) & (R f1))) ⇒ (ex ((P f0) & ex (R f1)))) := not_in_prac (by no_ap)
theorem n11_55_b (f0 f1 : Nat) : ¬ Prac G ((ex ((P f0) & ex (R f1))) ⇒ (E2 (shift (P f0) & (R f1)))) := not_in_prac (by no_ap)
theorem n11_6 (f0 f1 f2 : Nat) : ¬ Prac G (ex (ex ((R f0) & ins (P f2)) & (P f1)) ⇔ ex (ex (swap (R f0) & ins (P f1)) & (P f2))) := not_in_prac (by no_ap)
theorem n11_6_f (f0 f1 f2 : Nat) : ¬ Prac G ((ex (ex ((R f0) & ins (P f2)) & (P f1))) ⇒ (ex (ex (swap (R f0) & ins (P f1)) & (P f2)))) := not_in_prac (by no_ap)
theorem n11_6_b (f0 f1 f2 : Nat) : ¬ Prac G ((ex (ex (swap (R f0) & ins (P f1)) & (P f2))) ⇒ (ex (ex ((R f0) & ins (P f2)) & (P f1)))) := not_in_prac (by no_ap)
theorem p11_61 (sup : GenX.Supply G) {a v : F} (ha : Body G a) (oa : GenX.Uses 0 a) (hv : B2 G v) (la : Plain a) (lv : Plain v) : Prac G (ex (every (ins a ⇒ swap v)) ⇒ every (a ⇒ ex v)) := by
  exact in_prac sup (by fine2) (by first | known (S11.pm1161 sup ha oa hv) | known (S11.pm1161 ha oa hv)) (by fl)
theorem n11_62 (f0 f1 f2 : Nat) : ¬ Prac G (A2 (shift (P f0) & (R f1) ⇒ (R f2)) ⇔ every ((P f0) ⇒ every ((R f1) ⇒ (R f2)))) := not_in_prac (by no_ap)
theorem n11_62_f (f0 f1 f2 : Nat) : ¬ Prac G ((A2 (shift (P f0) & (R f1) ⇒ (R f2))) ⇒ (every ((P f0) ⇒ every ((R f1) ⇒ (R f2))))) := not_in_prac (by no_ap)
theorem n11_62_b (f0 f1 f2 : Nat) : ¬ Prac G ((every ((P f0) ⇒ every ((R f1) ⇒ (R f2)))) ⇒ (A2 (shift (P f0) & (R f1) ⇒ (R f2)))) := not_in_prac (by no_ap)
theorem n11_63 (f0 f1 : Nat) : ¬ Prac G (.neg (E2 (R f0)) ⇒ A2 ((R f0) ⇒ (R f1))) := not_in_prac (by no_ap)
theorem n11_33 (f0 f1 : Nat) : ¬ Prac G (A2 ((R f0) ⇔ (R f1)) ⇒ (A2 (R f0) ⇔ A2 (R f1))) := not_in_prac (by no_ap)
theorem n11_341 (f0 f1 : Nat) : ¬ Prac G (A2 ((R f0) ⇔ (R f1)) ⇒ (E2 (R f0) ⇔ E2 (R f1))) := not_in_prac (by no_ap)
theorem n11_41 (f0 f1 : Nat) : ¬ Prac G (E2 (R f0) ∨' E2 (R f1) ⇔ E2 ((R f0) ∨' (R f1))) := not_in_prac (by no_ap)
theorem n11_41_f (f0 f1 : Nat) : ¬ Prac G ((E2 (R f0) ∨' E2 (R f1)) ⇒ (E2 ((R f0) ∨' (R f1)))) := not_in_prac (by no_ap)
theorem n11_41_b (f0 f1 : Nat) : ¬ Prac G ((E2 ((R f0) ∨' (R f1))) ⇒ (E2 (R f0) ∨' E2 (R f1))) := not_in_prac (by no_ap)
theorem n11_47 (f0 f1 : Nat) : ¬ Prac G (A2 (s2 (C f0) & (R f1)) ⇔ (C f0) & A2 (R f1)) := not_in_prac (by no_ap)
theorem n11_47_f (f0 f1 : Nat) : ¬ Prac G ((A2 (s2 (C f0) & (R f1))) ⇒ ((C f0) & A2 (R f1))) := not_in_prac (by no_ap)
theorem n11_47_b (f0 f1 : Nat) : ¬ Prac G (((C f0) & A2 (R f1)) ⇒ (A2 (s2 (C f0) & (R f1)))) := not_in_prac (by no_ap)
theorem p11_56 (sup : GenX.Supply G) {a b : F} (ha : Body G a) (hb : Body G b) (oa : GenX.Uses 0 a) (ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : Prac G (every a & every b ⇔ A2 (shift a & ins b)) := by
  exact in_prac sup (by fine2) (by first | known (S11.pm1156G sup ha hb oa ob) | known (S11.pm1156G ha hb oa ob)) (by fl_sep)
theorem p11_56_f (sup : GenX.Supply G) {a b : F} (ha : Body G a) (hb : Body G b) (oa : GenX.Uses 0 a) (ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : Prac G ((every a & every b) ⇒ (A2 (shift a & ins b))) := by
  exact in_prac sup (by fine2) (by refine half_f sup (by fine2) (by fine2) ?_; first | known (S11.pm1156G sup ha hb oa ob) | known (S11.pm1156G ha hb oa ob)) (by fl_sep)
theorem p11_56_b (sup : GenX.Supply G) {a b : F} (ha : Body G a) (hb : Body G b) (oa : GenX.Uses 0 a) (ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : Prac G ((A2 (shift a & ins b)) ⇒ (every a & every b)) := by
  exact in_prac sup (by fine2) (by refine half_b sup (by fine2) (by fine2) ?_; first | known (S11.pm1156G sup ha hb oa ob) | known (S11.pm1156G ha hb oa ob)) (by fl_sep)
theorem p11_57 (sup : GenX.Supply G) {a : F} (ha : Body G a) (oa : GenX.Uses 0 a) (la : Plain a) : Prac G (every a ⇔ A2 (shift a & ins a)) := by
  exact in_prac sup (by fine2) (by first | known (S11.pm1157G sup ha oa) | known (S11.pm1157G ha oa)) (by fl_sep)
theorem p11_57_b (sup : GenX.Supply G) {a : F} (ha : Body G a) (oa : GenX.Uses 0 a) (la : Plain a) : Prac G ((A2 (shift a & ins a)) ⇒ (every a)) := by
  exact in_prac sup (by fine2) (by refine half_b sup (by fine2) (by fine2) ?_; first | known (S11.pm1157G sup ha oa) | known (S11.pm1157G ha oa)) (by fl_sep)
theorem p11_58 (sup : GenX.Supply G) {a : F} (ha : Body G a) (oa : GenX.Uses 0 a) (la : Plain a) : Prac G (ex a ⇔ E2 (shift a & ins a)) := by
  exact in_prac sup (by fine2) (by first | known (S11.pm1158G sup ha oa) | known (S11.pm1158G ha oa)) (by fl_sep)
theorem p11_58_f (sup : GenX.Supply G) {a : F} (ha : Body G a) (oa : GenX.Uses 0 a) (la : Plain a) : Prac G ((ex a) ⇒ (E2 (shift a & ins a))) := by
  exact in_prac sup (by fine2) (by refine half_f sup (by fine2) (by fine2) ?_; first | known (S11.pm1158G sup ha oa) | known (S11.pm1158G ha oa)) (by fl_sep)
theorem n11_59 (f0 f1 : Nat) : ¬ Prac G (every ((P f0) ⇒ (P f1)) ⇔ A2 (shift (P f0) & ins (P f0) ⇒ shift (P f1) & ins (P f1))) := not_in_prac (by no_ap)
theorem n11_59_b (f0 f1 : Nat) : ¬ Prac G ((A2 (shift (P f0) & ins (P f0) ⇒ shift (P f1) & ins (P f1))) ⇒ (every ((P f0) ⇒ (P f1)))) := not_in_prac (by no_ap)
theorem n11_7 (f0 : Nat) : ¬ Prac G (E2 ((R f0) ∨' swap (R f0)) ⇔ E2 (R f0)) := not_in_prac (by no_ap)
theorem n11_7_f (f0 : Nat) : ¬ Prac G ((E2 ((R f0) ∨' swap (R f0))) ⇒ (E2 (R f0))) := not_in_prac (by no_ap)
theorem n11_7_b (f0 : Nat) : ¬ Prac G ((E2 (R f0)) ⇒ (E2 ((R f0) ∨' swap (R f0)))) := not_in_prac (by no_ap)
theorem n11_71 (f0 f1 f2 f3 : Nat) : ¬ Prac G (ex (P f0) & ex (P f1) ⇒ (every ((P f0) ⇒ (P f2)) & every ((P f1) ⇒ (P f3)) ⇔ A2 (shift (P f0) & ins (P f1) ⇒ shift (P f2) & ins (P f3)))) := not_in_prac (by no_ap)
end M2.SectionB.Hist

#print axioms M2.SectionB.Hist.in_prac
#print axioms M2.SectionB.Hist.not_in_prac
#print axioms M2.SectionB.Hist.both_neg
#print axioms M2.SectionB.Hist.both_disj
#print axioms M2.SectionB.Hist.both_one
#print axioms M2.SectionB.Hist.inner_sep
#print axioms M2.SectionB.Hist.both_imp
#print axioms M2.SectionB.Hist.both_and
#print axioms M2.SectionB.Hist.fl_of
#print axioms M2.SectionB.Hist.fl_one
#print axioms M2.SectionB.Hist.plain_shift
#print axioms M2.SectionB.Hist.plain_ins
#print axioms M2.SectionB.Hist.plain_swap
#print axioms M2.SectionB.Hist.fl_yes
#print axioms M2.SectionB.Hist.fl_no
#print axioms M2.SectionB.Hist.p9_21
#print axioms M2.SectionB.Hist.p9_22
#print axioms M2.SectionB.Hist.p9_3
#print axioms M2.SectionB.Hist.p10_01
#print axioms M2.SectionB.Hist.p10_14
#print axioms M2.SectionB.Hist.p10_2
#print axioms M2.SectionB.Hist.p10_21
#print axioms M2.SectionB.Hist.p10_22
#print axioms M2.SectionB.Hist.p10_22_b
#print axioms M2.SectionB.Hist.p10_23
#print axioms M2.SectionB.Hist.p10_25
#print axioms M2.SectionB.Hist.p10_252
#print axioms M2.SectionB.Hist.p10_253
#print axioms M2.SectionB.Hist.p10_251
#print axioms M2.SectionB.Hist.p10_27
#print axioms M2.SectionB.Hist.p10_28
#print axioms M2.SectionB.Hist.p10_271
#print axioms M2.SectionB.Hist.p10_281
#print axioms M2.SectionB.Hist.p10_29
#print axioms M2.SectionB.Hist.p10_29_f
#print axioms M2.SectionB.Hist.p10_3
#print axioms M2.SectionB.Hist.p10_301
#print axioms M2.SectionB.Hist.p10_32
#print axioms M2.SectionB.Hist.p10_321
#print axioms M2.SectionB.Hist.p10_322
#print axioms M2.SectionB.Hist.p10_33
#print axioms M2.SectionB.Hist.p10_34
#print axioms M2.SectionB.Hist.p10_35
#print axioms M2.SectionB.Hist.p10_36
#print axioms M2.SectionB.Hist.p10_37
#print axioms M2.SectionB.Hist.p10_39
#print axioms M2.SectionB.Hist.p10_4
#print axioms M2.SectionB.Hist.p10_41
#print axioms M2.SectionB.Hist.p10_411
#print axioms M2.SectionB.Hist.p10_412
#print axioms M2.SectionB.Hist.p10_413
#print axioms M2.SectionB.Hist.p10_414
#print axioms M2.SectionB.Hist.p10_42
#print axioms M2.SectionB.Hist.p10_42_b
#print axioms M2.SectionB.Hist.p10_43
#print axioms M2.SectionB.Hist.p10_5
#print axioms M2.SectionB.Hist.p10_51
#print axioms M2.SectionB.Hist.p10_541
#print axioms M2.SectionB.Hist.p10_542
#print axioms M2.SectionB.Hist.p10_55
#print axioms M2.SectionB.Hist.p10_55_f
#print axioms M2.SectionB.Hist.p10_55_b
#print axioms M2.SectionB.Hist.p10_56
#print axioms M2.SectionB.Hist.p10_57
#print axioms M2.SectionB.Hist.n11_1
#print axioms M2.SectionB.Hist.n11_12
#print axioms M2.SectionB.Hist.n11_14
#print axioms M2.SectionB.Hist.n11_2
#print axioms M2.SectionB.Hist.n11_2_f
#print axioms M2.SectionB.Hist.n11_2_b
#print axioms M2.SectionB.Hist.n11_22
#print axioms M2.SectionB.Hist.n11_22_f
#print axioms M2.SectionB.Hist.n11_22_b
#print axioms M2.SectionB.Hist.n11_23
#print axioms M2.SectionB.Hist.n11_23_f
#print axioms M2.SectionB.Hist.n11_23_b
#print axioms M2.SectionB.Hist.n11_25
#print axioms M2.SectionB.Hist.n11_25_f
#print axioms M2.SectionB.Hist.n11_25_b
#print axioms M2.SectionB.Hist.p11_26
#print axioms M2.SectionB.Hist.n11_21
#print axioms M2.SectionB.Hist.n11_21_f
#print axioms M2.SectionB.Hist.n11_21_b
#print axioms M2.SectionB.Hist.n11_24
#print axioms M2.SectionB.Hist.n11_24_f
#print axioms M2.SectionB.Hist.n11_24_b
#print axioms M2.SectionB.Hist.n11_27
#print axioms M2.SectionB.Hist.n11_27_f
#print axioms M2.SectionB.Hist.n11_27_b
#print axioms M2.SectionB.Hist.n11_3
#print axioms M2.SectionB.Hist.n11_3_f
#print axioms M2.SectionB.Hist.n11_3_b
#print axioms M2.SectionB.Hist.n11_31
#print axioms M2.SectionB.Hist.n11_31_f
#print axioms M2.SectionB.Hist.n11_31_b
#print axioms M2.SectionB.Hist.n11_32
#print axioms M2.SectionB.Hist.n11_34
#print axioms M2.SectionB.Hist.n11_35
#print axioms M2.SectionB.Hist.n11_35_f
#print axioms M2.SectionB.Hist.n11_35_b
#print axioms M2.SectionB.Hist.n11_36
#print axioms M2.SectionB.Hist.n11_37
#print axioms M2.SectionB.Hist.n11_371
#print axioms M2.SectionB.Hist.n11_38
#print axioms M2.SectionB.Hist.n11_39
#print axioms M2.SectionB.Hist.n11_391
#print axioms M2.SectionB.Hist.n11_391_f
#print axioms M2.SectionB.Hist.n11_391_b
#print axioms M2.SectionB.Hist.n11_4
#print axioms M2.SectionB.Hist.n11_401
#print axioms M2.SectionB.Hist.n11_42
#print axioms M2.SectionB.Hist.n11_421
#print axioms M2.SectionB.Hist.n11_43
#print axioms M2.SectionB.Hist.n11_43_f
#print axioms M2.SectionB.Hist.n11_43_b
#print axioms M2.SectionB.Hist.n11_44
#print axioms M2.SectionB.Hist.n11_44_f
#print axioms M2.SectionB.Hist.n11_44_b
#print axioms M2.SectionB.Hist.n11_45
#print axioms M2.SectionB.Hist.n11_45_f
#print axioms M2.SectionB.Hist.n11_45_b
#print axioms M2.SectionB.Hist.n11_46
#print axioms M2.SectionB.Hist.n11_46_f
#print axioms M2.SectionB.Hist.n11_46_b
#print axioms M2.SectionB.Hist.n11_5a
#print axioms M2.SectionB.Hist.n11_5a_f
#print axioms M2.SectionB.Hist.n11_5a_b
#print axioms M2.SectionB.Hist.n11_5b
#print axioms M2.SectionB.Hist.n11_5b_f
#print axioms M2.SectionB.Hist.n11_5b_b
#print axioms M2.SectionB.Hist.n11_51
#print axioms M2.SectionB.Hist.n11_51_f
#print axioms M2.SectionB.Hist.n11_51_b
#print axioms M2.SectionB.Hist.n11_52
#print axioms M2.SectionB.Hist.n11_52_f
#print axioms M2.SectionB.Hist.n11_52_b
#print axioms M2.SectionB.Hist.n11_521
#print axioms M2.SectionB.Hist.n11_521_f
#print axioms M2.SectionB.Hist.n11_521_b
#print axioms M2.SectionB.Hist.p11_53
#print axioms M2.SectionB.Hist.p11_53_f
#print axioms M2.SectionB.Hist.p11_53_b
#print axioms M2.SectionB.Hist.p11_54
#print axioms M2.SectionB.Hist.p11_54_f
#print axioms M2.SectionB.Hist.p11_54_b
#print axioms M2.SectionB.Hist.n11_55
#print axioms M2.SectionB.Hist.n11_55_f
#print axioms M2.SectionB.Hist.n11_55_b
#print axioms M2.SectionB.Hist.n11_6
#print axioms M2.SectionB.Hist.n11_6_f
#print axioms M2.SectionB.Hist.n11_6_b
#print axioms M2.SectionB.Hist.p11_61
#print axioms M2.SectionB.Hist.n11_62
#print axioms M2.SectionB.Hist.n11_62_f
#print axioms M2.SectionB.Hist.n11_62_b
#print axioms M2.SectionB.Hist.n11_63
#print axioms M2.SectionB.Hist.n11_33
#print axioms M2.SectionB.Hist.n11_341
#print axioms M2.SectionB.Hist.n11_41
#print axioms M2.SectionB.Hist.n11_41_f
#print axioms M2.SectionB.Hist.n11_41_b
#print axioms M2.SectionB.Hist.n11_47
#print axioms M2.SectionB.Hist.n11_47_f
#print axioms M2.SectionB.Hist.n11_47_b
#print axioms M2.SectionB.Hist.p11_56
#print axioms M2.SectionB.Hist.p11_56_f
#print axioms M2.SectionB.Hist.p11_56_b
#print axioms M2.SectionB.Hist.p11_57
#print axioms M2.SectionB.Hist.p11_57_b
#print axioms M2.SectionB.Hist.p11_58
#print axioms M2.SectionB.Hist.p11_58_f
#print axioms M2.SectionB.Hist.n11_59
#print axioms M2.SectionB.Hist.n11_59_b
#print axioms M2.SectionB.Hist.n11_7
#print axioms M2.SectionB.Hist.n11_7_f
#print axioms M2.SectionB.Hist.n11_7_b
#print axioms M2.SectionB.Hist.n11_71
