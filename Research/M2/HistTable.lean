import Research.M2.HistStage
import Research.M2.Star11Full

/-
CC-134 · Which propositions of ∗9, ∗10 and ∗11 need ∗9·1 at a matrix with a quantifier.
Experimental, AI-drafted, pending review by Codex. Statements are those of `Star9Quantified`,
`Star10Full` and `Star11Full`, with every letter elementary.

Each theorem below is one of three verdicts, for all elementary matrices:
  `Hist G A`              : A is a theorem of the restricted calculus.
  `¬ Hist G A ∧ Stage G A`: not of the restricted calculus; ∗9·1 at (∃y).elementary suffices.
  `¬ Stage G A`           : not even then.
`x…` : not a theorem of `HistX` either, where ∗9·03 to ∗9·06 take any side formula, so that
for this proposition it is ∗9·1 (or ∗9·11) that is too weak and not the scope definitions.
All of them are theorems of `GTrace`. `_f` and `_b` are the two halves of an equivalence.
A verdict is about this calculus, in which ∗9·07 and ∗9·08 put ∀ before ∃. It is not about the
alternative method of ∗10, where ∗10·1, ∗10·11 and ∗10·12 are primitive.

Written by `scripts/hist_table.py`; Lean checks every line.
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X S11B S11 Multi

variable {G : Ctx} {A B : F}

theorem half_f (sup : GenX.Supply G) (ha : Fine G A) (hb : Fine G B) (h : GTrace G (A ⇔ B)) : GTrace G (A ⇒ B) :=
  have x := ha.neg.disj hb; have y := hb.neg.disj ha
  .detach h (pcG sup x y x x (Principia.PM_3_26 v0 v1))
theorem half_b (sup : GenX.Supply G) (ha : Fine G A) (hb : Fine G B) (h : GTrace G (A ⇔ B)) : GTrace G (B ⇒ A) :=
  have x := ha.neg.disj hb; have y := hb.neg.disj ha
  .detach h (pcG sup x y x x (Principia.PM_3_27 v0 v1))
theorem in_hist (sup : GenX.Supply G) (h : Fine G A) (g : GTrace G A) (e : low (pre A) = true) : Hist G A := (hist_iff sup h).mpr ⟨g, e⟩
theorem in_stage (sup : GenX.Supply G) (h : Fine G A) (g : GTrace G A) (e : low (pre A) = false) (e' : low2 (pre A) = true) : ¬ Hist G A ∧ Stage G A :=
  ⟨(fun d => by rw [hist_low d] at e; cases e), (stage_iff sup h).mpr ⟨g, e'⟩⟩
theorem not_stage (e : low2 (pre A) = false) : ¬ Stage G A := fun d => by rw [stage_low d] at e; cases e

theorem not_histX (e : 1 < (cnt A).1) : ¬ HistX G A := fun d => absurd (histX_cnt d) (Nat.not_le.mpr e)

/-- Compute the prefix of a formula from the prefixes of its letters. -/
macro "prefix" : tactic => `(tactic| (simp only [pre, pre_apply, *]; decide))
/-- Two existential quantifiers or more: not a theorem of `HistX`. -/
macro "two_ex" : tactic => `(tactic| (simp only [cnt, cnt_apply, *]; decide))
/-- A theorem of an earlier calculus, in `GTrace`. -/
macro "known " t:term : tactic => `(tactic| first | exact $t | exact .ofX $t | exact .base $t)

/-- ∗9·1, `S9Q.pm91`. -/
theorem t9_1 (sup : GenX.Supply G) {u : F} {y : Nat} (hy : G y = some .ind) (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : Hist G (at' y u ⇒ ex u) := by
  have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm91 sup hy hu) | known (S9Q.pm91 hy hu)) (by prefix)

/-- ∗9·2, `S9Q.pm92`. -/
theorem t9_2 (sup : GenX.Supply G) {u : F} {y : Nat} (hy : G y = some .ind) (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : Hist G (every u ⇒ at' y u) := by
  have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm92 sup hy hu ou) | known (S9Q.pm92 hy hu ou)) (by prefix)

/-- ∗9·21, `S9Q.pm921`. -/
theorem t9_21 (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist G (every (u ⇒ v) ⇒ every u ⇒ every v) ∧ Stage G (every (u ⇒ v) ⇒ every u ⇒ every v) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact in_stage sup (by fine) (by first | known (S9Q.pm921 sup hu hv ou ov) | known (S9Q.pm921 hu hv ou ov)) (by prefix) (by prefix)
theorem x9_21 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (every (u ⇒ v) ⇒ every u ⇒ every v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗9·22, `S9Q.pm922`. -/
theorem t9_22 (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist G (every (u ⇒ v) ⇒ ex u ⇒ ex v) ∧ Stage G (every (u ⇒ v) ⇒ ex u ⇒ ex v) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact in_stage sup (by fine) (by first | known (S9Q.pm922 sup hu hv ou ov) | known (S9Q.pm922 hu hv ou ov)) (by prefix) (by prefix)
theorem x9_22 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (every (u ⇒ v) ⇒ ex u ⇒ ex v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗9·23, `S9Q.pm923`. -/
theorem t9_23 (sup : GenX.Supply G) {u : F} (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : Hist G (every u ⇒ every u) := by
  have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm923 sup hu ou) | known (S9Q.pm923 hu ou)) (by prefix)

/-- ∗9·24, `S9Q.pm924`. -/
theorem t9_24 (sup : GenX.Supply G) {u : F} (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : Hist G (ex u ⇒ ex u) := by
  have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm924 sup hu ou) | known (S9Q.pm924 hu ou)) (by prefix)

/-- ∗9·25, `S9Q.pm925`. -/
theorem t9_25 (sup : GenX.Supply G) {P u : F} (hP : Fine G P) (hu : Body G u) (ou : GenX.Uses 0 u) (lP : Plain P) (lu : Plain u) : Hist G (every (shift P ∨' u) ⇒ P ∨' every u) := by
  have eP := pre_plain lP; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm925 sup hP hu ou) | known (S9Q.pm925 hP hu ou)) (by prefix)

/-- ∗9·3, `S9Q.pm93`. -/
theorem t9_3 (sup : GenX.Supply G) {u : F} (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : ¬ Hist G (every u ∨' every u ⇒ every u) ∧ Stage G (every u ∨' every u ⇒ every u) := by
  have eu := pre_plain lu; exact in_stage sup (by fine) (by first | known (S9Q.pm93 sup hu ou) | known (S9Q.pm93 hu ou)) (by prefix) (by prefix)
theorem x9_3 {u : F} (lu : Plain u) : ¬ HistX G (every u ∨' every u ⇒ every u) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗9·31, `S9Q.pm931`. -/
theorem t9_31 {u : F} (lu : Plain u) : ¬ Stage G (ex u ∨' ex u ⇒ ex u) := by
  have eu := pre_plain lu; exact not_stage (by prefix)

/-- ∗9·32, `S9Q.pm932`. -/
theorem t9_32 (sup : GenX.Supply G) {P u : F} (hP : Fine G P) (hu : Body G u) (ou : GenX.Uses 0 u) (lP : Plain P) (lu : Plain u) : Hist G (P ⇒ every u ∨' P) := by
  have eP := pre_plain lP; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm932 sup hP hu ou) | known (S9Q.pm932 hP hu ou)) (by prefix)

/-- ∗9·33, `S9Q.pm933`. -/
theorem t9_33 (sup : GenX.Supply G) {P u : F} (hP : Fine G P) (hu : Body G u) (ou : GenX.Uses 0 u) (lP : Plain P) (lu : Plain u) : Hist G (P ⇒ ex u ∨' P) := by
  have eP := pre_plain lP; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm933 sup hP hu ou) | known (S9Q.pm933 hP hu ou)) (by prefix)

/-- ∗9·34, `S9Q.pm934`. -/
theorem t9_34 (sup : GenX.Supply G) {P u : F} (hP : Fine G P) (hu : Body G u) (ou : GenX.Uses 0 u) (lP : Plain P) (lu : Plain u) : Hist G (every u ⇒ P ∨' every u) := by
  have eP := pre_plain lP; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm934 sup hP hu ou) | known (S9Q.pm934 hP hu ou)) (by prefix)

/-- ∗9·35, `S9Q.pm935`. -/
theorem t9_35 (sup : GenX.Supply G) {P u : F} (hP : Fine G P) (hu : Body G u) (ou : GenX.Uses 0 u) (lP : Plain P) (lu : Plain u) : Hist G (ex u ⇒ P ∨' ex u) := by
  have eP := pre_plain lP; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm935 sup hP hu ou) | known (S9Q.pm935 hP hu ou)) (by prefix)

/-- ∗9·36, `S9Q.pm936`. -/
theorem t9_36 (sup : GenX.Supply G) {P u : F} (hP : Fine G P) (hu : Body G u) (ou : GenX.Uses 0 u) (lP : Plain P) (lu : Plain u) : Hist G (P ∨' every u ⇒ every u ∨' P) := by
  have eP := pre_plain lP; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm936 sup hP hu ou) | known (S9Q.pm936 hP hu ou)) (by prefix)

/-- ∗9·37, `S9Q.pm937`. -/
theorem t9_37 (sup : GenX.Supply G) {P u : F} (hP : Fine G P) (hu : Body G u) (ou : GenX.Uses 0 u) (lP : Plain P) (lu : Plain u) : Hist G (P ∨' ex u ⇒ ex u ∨' P) := by
  have eP := pre_plain lP; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm937 sup hP hu ou) | known (S9Q.pm937 hP hu ou)) (by prefix)

/-- ∗9·361, `S9Q.pm9361`. -/
theorem t9_361 (sup : GenX.Supply G) {P u : F} (hP : Fine G P) (hu : Body G u) (ou : GenX.Uses 0 u) (lP : Plain P) (lu : Plain u) : Hist G (every u ∨' P ⇒ P ∨' every u) := by
  have eP := pre_plain lP; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm9361 sup hP hu ou) | known (S9Q.pm9361 hP hu ou)) (by prefix)

/-- ∗9·371, `S9Q.pm9371`. -/
theorem t9_371 (sup : GenX.Supply G) {P u : F} (hP : Fine G P) (hu : Body G u) (ou : GenX.Uses 0 u) (lP : Plain P) (lu : Plain u) : Hist G (ex u ∨' P ⇒ P ∨' ex u) := by
  have eP := pre_plain lP; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm9371 sup hP hu ou) | known (S9Q.pm9371 hP hu ou)) (by prefix)

/-- ∗9·4, `S9Q.pm94`. -/
theorem t9_4 (sup : GenX.Supply G) {P R u : F} (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) (lP : Plain P) (lR : Plain R) (lu : Plain u) : Hist G (P ∨' (R ∨' every u) ⇒ R ∨' (P ∨' every u)) := by
  have eP := pre_plain lP; have eR := pre_plain lR; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm94 sup hP hR hu ou) | known (S9Q.pm94 hP hR hu ou)) (by prefix)

/-- ∗9·401, `S9Q.pm9401`. -/
theorem t9_401 (sup : GenX.Supply G) {P R u : F} (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) (lP : Plain P) (lR : Plain R) (lu : Plain u) : Hist G (P ∨' (R ∨' ex u) ⇒ R ∨' (P ∨' ex u)) := by
  have eP := pre_plain lP; have eR := pre_plain lR; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm9401 sup hP hR hu ou) | known (S9Q.pm9401 hP hR hu ou)) (by prefix)

/-- ∗9·41, `S9Q.pm941`. -/
theorem t9_41 (sup : GenX.Supply G) {P R u : F} (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) (lP : Plain P) (lR : Plain R) (lu : Plain u) : Hist G (P ∨' (every u ∨' R) ⇒ every u ∨' (P ∨' R)) := by
  have eP := pre_plain lP; have eR := pre_plain lR; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm941 sup hP hR hu ou) | known (S9Q.pm941 hP hR hu ou)) (by prefix)

/-- ∗9·411, `S9Q.pm9411`. -/
theorem t9_411 (sup : GenX.Supply G) {P R u : F} (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) (lP : Plain P) (lR : Plain R) (lu : Plain u) : Hist G (P ∨' (ex u ∨' R) ⇒ ex u ∨' (P ∨' R)) := by
  have eP := pre_plain lP; have eR := pre_plain lR; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm9411 sup hP hR hu ou) | known (S9Q.pm9411 hP hR hu ou)) (by prefix)

/-- ∗9·42, `S9Q.pm942`. -/
theorem t9_42 (sup : GenX.Supply G) {P R u : F} (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) (lP : Plain P) (lR : Plain R) (lu : Plain u) : Hist G (every u ∨' (P ∨' R) ⇒ P ∨' (every u ∨' R)) := by
  have eP := pre_plain lP; have eR := pre_plain lR; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm942 sup hP hR hu ou) | known (S9Q.pm942 hP hR hu ou)) (by prefix)

/-- ∗9·421, `S9Q.pm9421`. -/
theorem t9_421 (sup : GenX.Supply G) {P R u : F} (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) (lP : Plain P) (lR : Plain R) (lu : Plain u) : Hist G (ex u ∨' (P ∨' R) ⇒ P ∨' (ex u ∨' R)) := by
  have eP := pre_plain lP; have eR := pre_plain lR; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm9421 sup hP hR hu ou) | known (S9Q.pm9421 hP hR hu ou)) (by prefix)

/-- ∗9·5, `S9Q.pm95`. -/
theorem t9_5 (sup : GenX.Supply G) {P R u : F} (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) (lP : Plain P) (lR : Plain R) (lu : Plain u) : Hist G ((P ⇒ R) ⇒ P ∨' every u ⇒ R ∨' every u) := by
  have eP := pre_plain lP; have eR := pre_plain lR; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm95 sup hP hR hu ou) | known (S9Q.pm95 hP hR hu ou)) (by prefix)

/-- ∗9·501, `S9Q.pm9501`. -/
theorem t9_501 (sup : GenX.Supply G) {P R u : F} (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) (lP : Plain P) (lR : Plain R) (lu : Plain u) : Hist G ((P ⇒ R) ⇒ P ∨' ex u ⇒ R ∨' ex u) := by
  have eP := pre_plain lP; have eR := pre_plain lR; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm9501 sup hP hR hu ou) | known (S9Q.pm9501 hP hR hu ou)) (by prefix)

/-- ∗9·51, `S9Q.pm951`. -/
theorem t9_51 (sup : GenX.Supply G) {P R u : F} (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) (lP : Plain P) (lR : Plain R) (lu : Plain u) : Hist G ((P ⇒ every u) ⇒ P ∨' R ⇒ every u ∨' R) := by
  have eP := pre_plain lP; have eR := pre_plain lR; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm951 sup hP hR hu ou) | known (S9Q.pm951 hP hR hu ou)) (by prefix)

/-- ∗9·511, `S9Q.pm9511`. -/
theorem t9_511 (sup : GenX.Supply G) {P R u : F} (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) (lP : Plain P) (lR : Plain R) (lu : Plain u) : Hist G ((P ⇒ ex u) ⇒ P ∨' R ⇒ ex u ∨' R) := by
  have eP := pre_plain lP; have eR := pre_plain lR; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm9511 sup hP hR hu ou) | known (S9Q.pm9511 hP hR hu ou)) (by prefix)

/-- ∗9·52, `S9Q.pm952`. -/
theorem t9_52 (sup : GenX.Supply G) {P R u : F} (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) (lP : Plain P) (lR : Plain R) (lu : Plain u) : Hist G ((every u ⇒ P) ⇒ every u ∨' R ⇒ P ∨' R) := by
  have eP := pre_plain lP; have eR := pre_plain lR; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm952 sup hP hR hu ou) | known (S9Q.pm952 hP hR hu ou)) (by prefix)

/-- ∗9·521, `S9Q.pm9521`. -/
theorem t9_521 (sup : GenX.Supply G) {P R u : F} (hP : Fine G P) (hR : Fine G R) (hu : Body G u) (ou : GenX.Uses 0 u) (lP : Plain P) (lR : Plain R) (lu : Plain u) : Hist G ((ex u ⇒ P) ⇒ ex u ∨' R ⇒ P ∨' R) := by
  have eP := pre_plain lP; have eR := pre_plain lR; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S9Q.pm9521 sup hP hR hu ou) | known (S9Q.pm9521 hP hR hu ou)) (by prefix)

/-- ∗10·01, `S10.pm1001`. -/
theorem t10_01 {u : F} (lu : Plain u) : ¬ Stage G (ex u ⇔ .neg (every (.neg u))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x10_01 {u : F} (lu : Plain u) : ¬ HistX G (ex u ⇔ .neg (every (.neg u))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t10_01_f (sup : GenX.Supply G) {u : F} (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : Hist G ((ex u) ⇒ (.neg (every (.neg u)))) := by
  have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm1001 sup hu ou) | known (S10.pm1001 hu ou)) (by prefix)
theorem t10_01_b (sup : GenX.Supply G) {u : F} (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : Hist G ((.neg (every (.neg u))) ⇒ (ex u)) := by
  have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm1001 sup hu ou) | known (S10.pm1001 hu ou)) (by prefix)

/-- ∗10·1, `S10.pm101`. -/
theorem t10_1 (sup : GenX.Supply G) {u : F} {y : Nat} (hy : G y = some .ind) (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : Hist G (every u ⇒ at' y u) := by
  have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S10.pm101 sup hy hu ou) | known (S10.pm101 hy hu ou)) (by prefix)

/-- ∗10·12, `S10.pm1012`. -/
theorem t10_12 (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Hist G (every (shift p ∨' u) ⇒ p ∨' every u) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S10.pm1012 sup hp hu ou) | known (S10.pm1012 hp hu ou)) (by prefix)

/-- ∗10·14, `S10.pm1014`. -/
theorem t10_14 (sup : GenX.Supply G) {u v : F} {y : Nat} (hy : G y = some .ind) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist G (every u & every v ⇒ at' y u & at' y v) ∧ Stage G (every u & every v ⇒ at' y u & at' y v) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact in_stage sup (by fine) (by first | known (S10.pm1014 sup hy hu hv ou ov) | known (S10.pm1014 hy hu hv ou ov)) (by prefix) (by prefix)
theorem x10_14 {u v : F} {y : Nat} (lu : Plain u) (lv : Plain v) : ¬ HistX G (every u & every v ⇒ at' y u & at' y v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗10·2, `S10.pm102`. -/
theorem t10_2 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G (every (shift p ∨' u) ⇔ p ∨' every u) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x10_2 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G (every (shift p ∨' u) ⇔ p ∨' every u) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t10_2_f (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Hist G ((every (shift p ∨' u)) ⇒ (p ∨' every u)) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm102 sup hp hu ou) | known (S10.pm102 hp hu ou)) (by prefix)
theorem t10_2_b (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Hist G ((p ∨' every u) ⇒ (every (shift p ∨' u))) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm102 sup hp hu ou) | known (S10.pm102 hp hu ou)) (by prefix)

/-- ∗10·21, `S10.pm1021`. -/
theorem t10_21 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G (every (shift p ⇒ u) ⇔ p ⇒ every u) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x10_21 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G (every (shift p ⇒ u) ⇔ p ⇒ every u) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t10_21_f (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Hist G ((every (shift p ⇒ u)) ⇒ (p ⇒ every u)) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm1021 sup hp hu ou) | known (S10.pm1021 hp hu ou)) (by prefix)
theorem t10_21_b (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Hist G ((p ⇒ every u) ⇒ (every (shift p ⇒ u))) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm1021 sup hp hu ou) | known (S10.pm1021 hp hu ou)) (by prefix)

/-- ∗10·22, `S10.pm1022`. -/
theorem t10_22 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G (every (u & v) ⇔ every u & every v) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x10_22 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (every (u & v) ⇔ every u & every v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)
theorem t10_22_f {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G ((every (u & v)) ⇒ (every u & every v)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem t10_22_b (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist G ((every u & every v) ⇒ (every (u & v))) ∧ Stage G ((every u & every v) ⇒ (every (u & v))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact in_stage sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm1022 sup hu hv ou ov) | known (S10.pm1022 hu hv ou ov)) (by prefix) (by prefix)
theorem x10_22_b {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G ((every u & every v) ⇒ (every (u & v))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗10·23, `S10.pm1023`. -/
theorem t10_23 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G (every (u ⇒ shift p) ⇔ ex u ⇒ p) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x10_23 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G (every (u ⇒ shift p) ⇔ ex u ⇒ p) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t10_23_f (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Hist G ((every (u ⇒ shift p)) ⇒ (ex u ⇒ p)) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm1023 sup hp hu ou) | known (S10.pm1023 hp hu ou)) (by prefix)
theorem t10_23_b (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Hist G ((ex u ⇒ p) ⇒ (every (u ⇒ shift p))) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm1023 sup hp hu ou) | known (S10.pm1023 hp hu ou)) (by prefix)

/-- ∗10·24, `S10.pm1024`. -/
theorem t10_24 (sup : GenX.Supply G) {u : F} {y : Nat} (hy : G y = some .ind) (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : Hist G (at' y u ⇒ ex u) := by
  have eu := pre_plain lu; exact in_hist sup (by fine) (by first | known (S10.pm1024 sup hy hu) | known (S10.pm1024 hy hu)) (by prefix)

/-- ∗10·25, `S10.pm1025`. -/
theorem t10_25 (sup : GenX.Supply G) {u : F} (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : ¬ Hist G (every u ⇒ ex u) ∧ Stage G (every u ⇒ ex u) := by
  have eu := pre_plain lu; exact in_stage sup (by fine) (by first | known (S10.pm1025 sup hu ou) | known (S10.pm1025 hu ou)) (by prefix) (by prefix)
theorem x10_25 {u : F} (lu : Plain u) : ¬ HistX G (every u ⇒ ex u) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗10·252, `S10.pm10252`. -/
theorem t10_252 {u : F} (lu : Plain u) : ¬ Stage G (.neg (ex u) ⇔ every (.neg u)) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x10_252 {u : F} (lu : Plain u) : ¬ HistX G (.neg (ex u) ⇔ every (.neg u)) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t10_252_f (sup : GenX.Supply G) {u : F} (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : Hist G ((.neg (ex u)) ⇒ (every (.neg u))) := by
  have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm10252 sup hu ou) | known (S10.pm10252 hu ou)) (by prefix)
theorem t10_252_b (sup : GenX.Supply G) {u : F} (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : Hist G ((every (.neg u)) ⇒ (.neg (ex u))) := by
  have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm10252 sup hu ou) | known (S10.pm10252 hu ou)) (by prefix)

/-- ∗10·253, `S10.pm10253`. -/
theorem t10_253 {u : F} (lu : Plain u) : ¬ Stage G (.neg (every u) ⇔ ex (.neg u)) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x10_253 {u : F} (lu : Plain u) : ¬ HistX G (.neg (every u) ⇔ ex (.neg u)) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t10_253_f (sup : GenX.Supply G) {u : F} (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : Hist G ((.neg (every u)) ⇒ (ex (.neg u))) := by
  have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm10253 sup hu ou) | known (S10.pm10253 hu ou)) (by prefix)
theorem t10_253_b (sup : GenX.Supply G) {u : F} (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : Hist G ((ex (.neg u)) ⇒ (.neg (every u))) := by
  have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm10253 sup hu ou) | known (S10.pm10253 hu ou)) (by prefix)

/-- ∗10·251, `S10.pm10251`. -/
theorem t10_251 (sup : GenX.Supply G) {u : F} (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) : ¬ Hist G (every (.neg u) ⇒ .neg (every u)) ∧ Stage G (every (.neg u) ⇒ .neg (every u)) := by
  have eu := pre_plain lu; exact in_stage sup (by fine) (by first | known (S10.pm10251 sup hu ou) | known (S10.pm10251 hu ou)) (by prefix) (by prefix)
theorem x10_251 {u : F} (lu : Plain u) : ¬ HistX G (every (.neg u) ⇒ .neg (every u)) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗10·26, `S10.pm1026`. -/
theorem t10_26 (sup : GenX.Supply G) {u v : F} {y : Nat} (hy : G y = some .ind) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (lu : Plain u) (lv : Plain v) : Hist G (every (u ⇒ v) & at' y u ⇒ at' y v) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact in_hist sup (by fine) (by first | known (S10.pm1026 sup hy hu hv ou) | known (S10.pm1026 hy hu hv ou)) (by prefix)

/-- ∗10·27, `S10.pm1027`. -/
theorem t10_27 (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist G (every (u ⇒ v) ⇒ every u ⇒ every v) ∧ Stage G (every (u ⇒ v) ⇒ every u ⇒ every v) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact in_stage sup (by fine) (by first | known (S10.pm1027 sup hu hv ou ov) | known (S10.pm1027 hu hv ou ov)) (by prefix) (by prefix)
theorem x10_27 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (every (u ⇒ v) ⇒ every u ⇒ every v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗10·28, `S10.pm1028`. -/
theorem t10_28 (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist G (every (u ⇒ v) ⇒ ex u ⇒ ex v) ∧ Stage G (every (u ⇒ v) ⇒ ex u ⇒ ex v) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact in_stage sup (by fine) (by first | known (S10.pm1028 sup hu hv ou ov) | known (S10.pm1028 hu hv ou ov)) (by prefix) (by prefix)
theorem x10_28 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (every (u ⇒ v) ⇒ ex u ⇒ ex v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗10·271, `S10.pm10271`. -/
theorem t10_271 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G (every (u ⇔ v) ⇒ (every u ⇔ every v)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x10_271 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (every (u ⇔ v) ⇒ (every u ⇔ every v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗10·281, `S10.pm10281`. -/
theorem t10_281 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G (every (u ⇔ v) ⇒ (ex u ⇔ ex v)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x10_281 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (every (u ⇔ v) ⇒ (ex u ⇔ ex v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗10·29, `S10.pm1029`. -/
theorem t10_29 {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Stage G (every (u ⇒ v) & every (u ⇒ w) ⇔ every (u ⇒ v & w)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; exact not_stage (by prefix)
theorem x10_29 {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ HistX G (every (u ⇒ v) & every (u ⇒ w) ⇔ every (u ⇒ v & w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_histX (by two_ex)
theorem t10_29_f (sup : GenX.Supply G) {u v w : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist G ((every (u ⇒ v) & every (u ⇒ w)) ⇒ (every (u ⇒ v & w))) ∧ Stage G ((every (u ⇒ v) & every (u ⇒ w)) ⇒ (every (u ⇒ v & w))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; exact in_stage sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm1029 sup hu hv hw ou ov ow) | known (S10.pm1029 hu hv hw ou ov ow)) (by prefix) (by prefix)
theorem x10_29_f {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ HistX G ((every (u ⇒ v) & every (u ⇒ w)) ⇒ (every (u ⇒ v & w))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_histX (by two_ex)
theorem t10_29_b {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Stage G ((every (u ⇒ v & w)) ⇒ (every (u ⇒ v) & every (u ⇒ w))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; exact not_stage (by prefix)

/-- ∗10·3, `S10.pm103`. -/
theorem t10_3 (sup : GenX.Supply G) {u v w : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist G (every (u ⇒ v) & every (v ⇒ w) ⇒ every (u ⇒ w)) ∧ Stage G (every (u ⇒ v) & every (v ⇒ w) ⇒ every (u ⇒ w)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; exact in_stage sup (by fine) (by first | known (S10.pm103 sup hu hv hw ou ov ow) | known (S10.pm103 hu hv hw ou ov ow)) (by prefix) (by prefix)
theorem x10_3 {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ HistX G (every (u ⇒ v) & every (v ⇒ w) ⇒ every (u ⇒ w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_histX (by two_ex)

/-- ∗10·301, `S10.pm10301`. -/
theorem t10_301 (sup : GenX.Supply G) {u v w : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist G (every (u ⇔ v) & every (v ⇔ w) ⇒ every (u ⇔ w)) ∧ Stage G (every (u ⇔ v) & every (v ⇔ w) ⇒ every (u ⇔ w)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; exact in_stage sup (by fine) (by first | known (S10.pm10301 sup hu hv hw ou ov ow) | known (S10.pm10301 hu hv hw ou ov ow)) (by prefix) (by prefix)
theorem x10_301 {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ HistX G (every (u ⇔ v) & every (v ⇔ w) ⇒ every (u ⇔ w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_histX (by two_ex)

/-- ∗10·31, `S10.pm1031`. -/
theorem t10_31 (sup : GenX.Supply G) {u v w : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : Hist G (every (u ⇒ v) ⇒ every (u & w ⇒ v & w)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; exact in_hist sup (by fine) (by first | known (S10.pm1031 sup hu hv hw ou ov ow) | known (S10.pm1031 hu hv hw ou ov ow)) (by prefix)

/-- ∗10·311, `S10.pm10311`. -/
theorem t10_311 (sup : GenX.Supply G) {u v w : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : Hist G (every (u ⇔ v) ⇒ every (u & w ⇔ v & w)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; exact in_hist sup (by fine) (by first | known (S10.pm10311 sup hu hv hw ou ov ow) | known (S10.pm10311 hu hv hw ou ov ow)) (by prefix)

/-- ∗10·32, `S10.pm1032`. -/
theorem t10_32 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G (every (u ⇔ v) ⇔ every (v ⇔ u)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x10_32 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (every (u ⇔ v) ⇔ every (v ⇔ u)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)
theorem t10_32_f (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Hist G ((every (u ⇔ v)) ⇒ (every (v ⇔ u))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact in_hist sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm1032 sup hu hv ou ov) | known (S10.pm1032 hu hv ou ov)) (by prefix)
theorem t10_32_b (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Hist G ((every (v ⇔ u)) ⇒ (every (u ⇔ v))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact in_hist sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm1032 sup hu hv ou ov) | known (S10.pm1032 hu hv ou ov)) (by prefix)

/-- ∗10·321, `S10.pm10321`. -/
theorem t10_321 (sup : GenX.Supply G) {u v w : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist G (every (u ⇔ v) & every (u ⇔ w) ⇒ every (v ⇔ w)) ∧ Stage G (every (u ⇔ v) & every (u ⇔ w) ⇒ every (v ⇔ w)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; exact in_stage sup (by fine) (by first | known (S10.pm10321 sup hu hv hw ou ov ow) | known (S10.pm10321 hu hv hw ou ov ow)) (by prefix) (by prefix)
theorem x10_321 {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ HistX G (every (u ⇔ v) & every (u ⇔ w) ⇒ every (v ⇔ w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_histX (by two_ex)

/-- ∗10·322, `S10.pm10322`. -/
theorem t10_322 (sup : GenX.Supply G) {u v w : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist G (every (v ⇔ u) & every (w ⇔ u) ⇒ every (v ⇔ w)) ∧ Stage G (every (v ⇔ u) & every (w ⇔ u) ⇒ every (v ⇔ w)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; exact in_stage sup (by fine) (by first | known (S10.pm10322 sup hu hv hw ou ov ow) | known (S10.pm10322 hu hv hw ou ov ow)) (by prefix) (by prefix)
theorem x10_322 {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ HistX G (every (v ⇔ u) & every (w ⇔ u) ⇒ every (v ⇔ w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_histX (by two_ex)

/-- ∗10·33, `S10.pm1033`. -/
theorem t10_33 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G (every (u & shift p) ⇔ every u & p) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x10_33 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G (every (u & shift p) ⇔ every u & p) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t10_33_f (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Hist G ((every (u & shift p)) ⇒ (every u & p)) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm1033 sup hp hu ou) | known (S10.pm1033 hp hu ou)) (by prefix)
theorem t10_33_b (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Hist G ((every u & p) ⇒ (every (u & shift p))) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm1033 sup hp hu ou) | known (S10.pm1033 hp hu ou)) (by prefix)

/-- ∗10·34, `S10.pm1034`. -/
theorem t10_34 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G (ex (u ⇒ shift p) ⇔ every u ⇒ p) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x10_34 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G (ex (u ⇒ shift p) ⇔ every u ⇒ p) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t10_34_f (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Hist G ((ex (u ⇒ shift p)) ⇒ (every u ⇒ p)) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm1034 sup hp hu ou) | known (S10.pm1034 hp hu ou)) (by prefix)
theorem t10_34_b (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Hist G ((every u ⇒ p) ⇒ (ex (u ⇒ shift p))) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm1034 sup hp hu ou) | known (S10.pm1034 hp hu ou)) (by prefix)

/-- ∗10·35, `S10.pm1035`. -/
theorem t10_35 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G (ex (shift p & u) ⇔ p & ex u) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x10_35 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G (ex (shift p & u) ⇔ p & ex u) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t10_35_f (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Hist G ((ex (shift p & u)) ⇒ (p & ex u)) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm1035 sup hp hu ou) | known (S10.pm1035 hp hu ou)) (by prefix)
theorem t10_35_b (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Hist G ((p & ex u) ⇒ (ex (shift p & u))) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm1035 sup hp hu ou) | known (S10.pm1035 hp hu ou)) (by prefix)

/-- ∗10·36, `S10.pm1036`. -/
theorem t10_36 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G (ex (u ∨' shift p) ⇔ ex u ∨' p) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x10_36 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G (ex (u ∨' shift p) ⇔ ex u ∨' p) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t10_36_f (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Hist G ((ex (u ∨' shift p)) ⇒ (ex u ∨' p)) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm1036 sup hp hu ou) | known (S10.pm1036 hp hu ou)) (by prefix)
theorem t10_36_b (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Hist G ((ex u ∨' p) ⇒ (ex (u ∨' shift p))) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm1036 sup hp hu ou) | known (S10.pm1036 hp hu ou)) (by prefix)

/-- ∗10·37, `S10.pm1037`. -/
theorem t10_37 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G (ex (shift p ⇒ u) ⇔ p ⇒ ex u) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x10_37 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G (ex (shift p ⇒ u) ⇔ p ⇒ ex u) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t10_37_f (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Hist G ((ex (shift p ⇒ u)) ⇒ (p ⇒ ex u)) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm1037 sup hp hu ou) | known (S10.pm1037 hp hu ou)) (by prefix)
theorem t10_37_b (sup : GenX.Supply G) {p u : F} (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) : Hist G ((p ⇒ ex u) ⇒ (ex (shift p ⇒ u))) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact in_hist sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm1037 sup hp hu ou) | known (S10.pm1037 hp hu ou)) (by prefix)

/-- ∗10·39, `S10.pm1039`. -/
theorem t10_39 (sup : GenX.Supply G) {u v w t : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ht : Body G t) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (ot : GenX.Uses 0 t) (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : ¬ Hist G (every (u ⇒ w) & every (v ⇒ t) ⇒ every (u & v ⇒ w & t)) ∧ Stage G (every (u ⇒ w) & every (v ⇒ t) ⇒ every (u & v ⇒ w & t)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; have et := pre_plain lt; exact in_stage sup (by fine) (by first | known (S10.pm1039 sup hu hv hw ht ou ov ow ot) | known (S10.pm1039 hu hv hw ht ou ov ow ot)) (by prefix) (by prefix)
theorem x10_39 {u v w t : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : ¬ HistX G (every (u ⇒ w) & every (v ⇒ t) ⇒ every (u & v ⇒ w & t)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; have et := cnt_plain lt; exact not_histX (by two_ex)

/-- ∗10·4, `S10.pm104`. -/
theorem t10_4 (sup : GenX.Supply G) {u v w t : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ht : Body G t) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (ot : GenX.Uses 0 t) (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : ¬ Hist G (every (u ⇔ w) & every (v ⇔ t) ⇒ every (u & v ⇔ w & t)) ∧ Stage G (every (u ⇔ w) & every (v ⇔ t) ⇒ every (u & v ⇔ w & t)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; have et := pre_plain lt; exact in_stage sup (by fine) (by first | known (S10.pm104 sup hu hv hw ht ou ov ow ot) | known (S10.pm104 hu hv hw ht ou ov ow ot)) (by prefix) (by prefix)
theorem x10_4 {u v w t : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : ¬ HistX G (every (u ⇔ w) & every (v ⇔ t) ⇒ every (u & v ⇔ w & t)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; have et := cnt_plain lt; exact not_histX (by two_ex)

/-- ∗10·41, `S10.pm1041`. -/
theorem t10_41 (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist G (every u ∨' every v ⇒ every (u ∨' v)) ∧ Stage G (every u ∨' every v ⇒ every (u ∨' v)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact in_stage sup (by fine) (by first | known (S10.pm1041 sup hu hv ou ov) | known (S10.pm1041 hu hv ou ov)) (by prefix) (by prefix)
theorem x10_41 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (every u ∨' every v ⇒ every (u ∨' v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗10·411, `S10.pm10411`. -/
theorem t10_411 (sup : GenX.Supply G) {u v w t : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ht : Body G t) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (ot : GenX.Uses 0 t) (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : ¬ Hist G (every (u ⇔ w) & every (v ⇔ t) ⇒ every (u ∨' v ⇔ w ∨' t)) ∧ Stage G (every (u ⇔ w) & every (v ⇔ t) ⇒ every (u ∨' v ⇔ w ∨' t)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; have et := pre_plain lt; exact in_stage sup (by fine) (by first | known (S10.pm10411 sup hu hv hw ht ou ov ow ot) | known (S10.pm10411 hu hv hw ht ou ov ow ot)) (by prefix) (by prefix)
theorem x10_411 {u v w t : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : ¬ HistX G (every (u ⇔ w) & every (v ⇔ t) ⇒ every (u ∨' v ⇔ w ∨' t)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; have et := cnt_plain lt; exact not_histX (by two_ex)

/-- ∗10·412, `S10.pm10412`. -/
theorem t10_412 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G (every (u ⇔ v) ⇔ every (.neg u ⇔ .neg v)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x10_412 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (every (u ⇔ v) ⇔ every (.neg u ⇔ .neg v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)
theorem t10_412_f (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Hist G ((every (u ⇔ v)) ⇒ (every (.neg u ⇔ .neg v))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact in_hist sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm10412 sup hu hv ou ov) | known (S10.pm10412 hu hv ou ov)) (by prefix)
theorem t10_412_b (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Hist G ((every (.neg u ⇔ .neg v)) ⇒ (every (u ⇔ v))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact in_hist sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm10412 sup hu hv ou ov) | known (S10.pm10412 hu hv ou ov)) (by prefix)

/-- ∗10·413, `S10.pm10413`. -/
theorem t10_413 (sup : GenX.Supply G) {u v w t : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ht : Body G t) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (ot : GenX.Uses 0 t) (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : ¬ Hist G (every (u ⇔ w) & every (v ⇔ t) ⇒ every ((u ⇒ v) ⇔ (w ⇒ t))) ∧ Stage G (every (u ⇔ w) & every (v ⇔ t) ⇒ every ((u ⇒ v) ⇔ (w ⇒ t))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; have et := pre_plain lt; exact in_stage sup (by fine) (by first | known (S10.pm10413 sup hu hv hw ht ou ov ow ot) | known (S10.pm10413 hu hv hw ht ou ov ow ot)) (by prefix) (by prefix)
theorem x10_413 {u v w t : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : ¬ HistX G (every (u ⇔ w) & every (v ⇔ t) ⇒ every ((u ⇒ v) ⇔ (w ⇒ t))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; have et := cnt_plain lt; exact not_histX (by two_ex)

/-- ∗10·414, `S10.pm10414`. -/
theorem t10_414 (sup : GenX.Supply G) {u v w t : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ht : Body G t) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (ot : GenX.Uses 0 t) (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : ¬ Hist G (every (u ⇔ w) & every (v ⇔ t) ⇒ every ((u ⇔ v) ⇔ (w ⇔ t))) ∧ Stage G (every (u ⇔ w) & every (v ⇔ t) ⇒ every ((u ⇔ v) ⇔ (w ⇔ t))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; have et := pre_plain lt; exact in_stage sup (by fine) (by first | known (S10.pm10414 sup hu hv hw ht ou ov ow ot) | known (S10.pm10414 hu hv hw ht ou ov ow ot)) (by prefix) (by prefix)
theorem x10_414 {u v w t : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : ¬ HistX G (every (u ⇔ w) & every (v ⇔ t) ⇒ every ((u ⇔ v) ⇔ (w ⇔ t))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; have et := cnt_plain lt; exact not_histX (by two_ex)

/-- ∗10·42, `S10.pm1042`. -/
theorem t10_42 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G (ex u ∨' ex v ⇔ ex (u ∨' v)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x10_42 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (ex u ∨' ex v ⇔ ex (u ∨' v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)
theorem t10_42_f {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G ((ex u ∨' ex v) ⇒ (ex (u ∨' v))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem t10_42_b (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist G ((ex (u ∨' v)) ⇒ (ex u ∨' ex v)) ∧ Stage G ((ex (u ∨' v)) ⇒ (ex u ∨' ex v)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact in_stage sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm1042 sup hu hv ou ov) | known (S10.pm1042 hu hv ou ov)) (by prefix) (by prefix)
theorem x10_42_b {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G ((ex (u ∨' v)) ⇒ (ex u ∨' ex v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗10·43, `S10.pm1043`. -/
theorem t10_43 {u v : F} {y : Nat} (lu : Plain u) (lv : Plain v) : ¬ Stage G (every (u ⇔ v) & at' y u ⇔ every (u ⇔ v) & at' y v) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x10_43 {u v : F} {y : Nat} (lu : Plain u) (lv : Plain v) : ¬ HistX G (every (u ⇔ v) & at' y u ⇔ every (u ⇔ v) & at' y v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)
theorem t10_43_f (sup : GenX.Supply G) {u v : F} {y : Nat} (hy : G y = some .ind) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Hist G ((every (u ⇔ v) & at' y u) ⇒ (every (u ⇔ v) & at' y v)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact in_hist sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm1043 sup hy hu hv ou ov) | known (S10.pm1043 hy hu hv ou ov)) (by prefix)
theorem t10_43_b (sup : GenX.Supply G) {u v : F} {y : Nat} (hy : G y = some .ind) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Hist G ((every (u ⇔ v) & at' y v) ⇒ (every (u ⇔ v) & at' y u)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact in_hist sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm1043 sup hy hu hv ou ov) | known (S10.pm1043 hy hu hv ou ov)) (by prefix)

/-- ∗10·5, `S10.pm105`. -/
theorem t10_5 (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : ¬ Hist G (ex (u & v) ⇒ ex u & ex v) ∧ Stage G (ex (u & v) ⇒ ex u & ex v) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact in_stage sup (by fine) (by first | known (S10.pm105 sup hu hv ou ov) | known (S10.pm105 hu hv ou ov)) (by prefix) (by prefix)
theorem x10_5 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (ex (u & v) ⇒ ex u & ex v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗10·51, `S10.pm1051`. -/
theorem t10_51 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G (.neg (ex (u & v)) ⇔ every (u ⇒ .neg v)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x10_51 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (.neg (ex (u & v)) ⇔ every (u ⇒ .neg v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)
theorem t10_51_f (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Hist G ((.neg (ex (u & v))) ⇒ (every (u ⇒ .neg v))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact in_hist sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm1051 sup hu hv ou ov) | known (S10.pm1051 hu hv ou ov)) (by prefix)
theorem t10_51_b (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Hist G ((every (u ⇒ .neg v)) ⇒ (.neg (ex (u & v)))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact in_hist sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm1051 sup hu hv ou ov) | known (S10.pm1051 hu hv ou ov)) (by prefix)

/-- ∗10·52, `S10.pm1052`. -/
theorem t10_52 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G (ex u ⇒ (every (u ⇒ shift p) ⇔ p)) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)

/-- ∗10·53, `S10.pm1053`. -/
theorem t10_53 (sup : GenX.Supply G) {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) : Hist G (.neg (ex u) ⇒ every (u ⇒ v)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact in_hist sup (by fine) (by first | known (S10.pm1053 sup hu hv ou ov) | known (S10.pm1053 hu hv ou ov)) (by prefix)

/-- ∗10·541, `S10.pm10541`. -/
theorem t10_541 {p u v : F} (lp : Plain p) (lu : Plain u) (lv : Plain v) : ¬ Stage G (every (u ⇒ shift p ∨' v) ⇔ p ∨' every (u ⇒ v)) := by
  have ep := pre_plain lp; have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x10_541 {p u v : F} (lp : Plain p) (lu : Plain u) (lv : Plain v) : ¬ HistX G (every (u ⇒ shift p ∨' v) ⇔ p ∨' every (u ⇒ v)) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)
theorem t10_541_f (sup : GenX.Supply G) {p u v : F} (hp : Fine G p) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lp : Plain p) (lu : Plain u) (lv : Plain v) : Hist G ((every (u ⇒ shift p ∨' v)) ⇒ (p ∨' every (u ⇒ v))) := by
  have ep := pre_plain lp; have eu := pre_plain lu; have ev := pre_plain lv; exact in_hist sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm10541 sup hp hu hv ou ov) | known (S10.pm10541 hp hu hv ou ov)) (by prefix)
theorem t10_541_b (sup : GenX.Supply G) {p u v : F} (hp : Fine G p) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lp : Plain p) (lu : Plain u) (lv : Plain v) : Hist G ((p ∨' every (u ⇒ v)) ⇒ (every (u ⇒ shift p ∨' v))) := by
  have ep := pre_plain lp; have eu := pre_plain lu; have ev := pre_plain lv; exact in_hist sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm10541 sup hp hu hv ou ov) | known (S10.pm10541 hp hu hv ou ov)) (by prefix)

/-- ∗10·542, `S10.pm10542`. -/
theorem t10_542 {p u v : F} (lp : Plain p) (lu : Plain u) (lv : Plain v) : ¬ Stage G (every (u ⇒ shift p ⇒ v) ⇔ p ⇒ every (u ⇒ v)) := by
  have ep := pre_plain lp; have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x10_542 {p u v : F} (lp : Plain p) (lu : Plain u) (lv : Plain v) : ¬ HistX G (every (u ⇒ shift p ⇒ v) ⇔ p ⇒ every (u ⇒ v)) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)
theorem t10_542_f (sup : GenX.Supply G) {p u v : F} (hp : Fine G p) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lp : Plain p) (lu : Plain u) (lv : Plain v) : Hist G ((every (u ⇒ shift p ⇒ v)) ⇒ (p ⇒ every (u ⇒ v))) := by
  have ep := pre_plain lp; have eu := pre_plain lu; have ev := pre_plain lv; exact in_hist sup (by fine) (by refine half_f sup (by fine) (by fine) ?_; first | known (S10.pm10542 sup hp hu hv ou ov) | known (S10.pm10542 hp hu hv ou ov)) (by prefix)
theorem t10_542_b (sup : GenX.Supply G) {p u v : F} (hp : Fine G p) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lp : Plain p) (lu : Plain u) (lv : Plain v) : Hist G ((p ⇒ every (u ⇒ v)) ⇒ (every (u ⇒ shift p ⇒ v))) := by
  have ep := pre_plain lp; have eu := pre_plain lu; have ev := pre_plain lv; exact in_hist sup (by fine) (by refine half_b sup (by fine) (by fine) ?_; first | known (S10.pm10542 sup hp hu hv ou ov) | known (S10.pm10542 hp hu hv ou ov)) (by prefix)

/-- ∗10·55, `S10.pm1055`. -/
theorem t10_55 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G (ex (u & v) & every (u ⇒ v) ⇔ ex u & every (u ⇒ v)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x10_55 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (ex (u & v) & every (u ⇒ v) ⇔ ex u & every (u ⇒ v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)
theorem t10_55_f {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G ((ex (u & v) & every (u ⇒ v)) ⇒ (ex u & every (u ⇒ v))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x10_55_f {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G ((ex (u & v) & every (u ⇒ v)) ⇒ (ex u & every (u ⇒ v))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)
theorem t10_55_b {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G ((ex u & every (u ⇒ v)) ⇒ (ex (u & v) & every (u ⇒ v))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x10_55_b {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G ((ex u & every (u ⇒ v)) ⇒ (ex (u & v) & every (u ⇒ v))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗10·56, `S10.pm1056`. -/
theorem t10_56 (sup : GenX.Supply G) {u v w : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist G (every (u ⇒ v) & ex (u & w) ⇒ ex (v & w)) ∧ Stage G (every (u ⇒ v) & ex (u & w) ⇒ ex (v & w)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; exact in_stage sup (by fine) (by first | known (S10.pm1056 sup hu hv hw ou ov ow) | known (S10.pm1056 hu hv hw ou ov ow)) (by prefix) (by prefix)
theorem x10_56 {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ HistX G (every (u ⇒ v) & ex (u & w) ⇒ ex (v & w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_histX (by two_ex)

/-- ∗10·57, `S10.pm1057`. -/
theorem t10_57 (sup : GenX.Supply G) {u v w : F} (hu : Body G u) (hv : Body G v) (hw : Body G w) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Hist G (every (u ⇒ v ∨' w) ⇒ every (u ⇒ v) ∨' ex (u & w)) ∧ Stage G (every (u ⇒ v ∨' w) ⇒ every (u ⇒ v) ∨' ex (u & w)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; exact in_stage sup (by fine) (by first | known (S10.pm1057 sup hu hv hw ou ov ow) | known (S10.pm1057 hu hv hw ou ov ow)) (by prefix) (by prefix)
theorem x10_57 {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ HistX G (every (u ⇒ v ∨' w) ⇒ every (u ⇒ v) ∨' ex (u & w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_histX (by two_ex)

/-- ∗11·1, `S11.pm111`. -/
theorem t11_1 (sup : GenX.Supply G) {u : F} {z y : Nat} (hu : B2 G u) (hz : G z = some .ind) (hy : G y = some .ind) (lu : Plain u) : ¬ Hist G (A2 u ⇒ at2 z y u) ∧ Stage G (A2 u ⇒ at2 z y u) := by
  have eu := pre_plain lu; exact in_stage sup (by fine2) (by first | known (S11.pm111 sup hu hz hy) | known (S11.pm111 hu hz hy)) (by prefix) (by prefix)
theorem x11_1 {u : F} {z y : Nat} (lu : Plain u) : ¬ HistX G (A2 u ⇒ at2 z y u) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·12, `S11.pm1112`. -/
theorem t11_12 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G (A2 (s2 p ∨' u) ⇒ p ∨' A2 u) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_12 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G (A2 (s2 p ∨' u) ⇒ p ∨' A2 u) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·14, `S11.pm1114`. -/
theorem t11_14 {u v : F} {z y : Nat} (lu : Plain u) (lv : Plain v) : ¬ Stage G (A2 u & A2 v ⇒ at2 z y u & at2 z y v) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_14 {u v : F} {z y : Nat} (lu : Plain u) (lv : Plain v) : ¬ HistX G (A2 u & A2 v ⇒ at2 z y u & at2 z y v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗11·2, `S11.pm112`. -/
theorem t11_2 {u : F} (lu : Plain u) : ¬ Stage G (A2 u ⇔ A2 (swap u)) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_2 {u : F} (lu : Plain u) : ¬ HistX G (A2 u ⇔ A2 (swap u)) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_2_f {u : F} (lu : Plain u) : ¬ Stage G ((A2 u) ⇒ (A2 (swap u))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_2_f {u : F} (lu : Plain u) : ¬ HistX G ((A2 u) ⇒ (A2 (swap u))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_2_b {u : F} (lu : Plain u) : ¬ Stage G ((A2 (swap u)) ⇒ (A2 u)) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_2_b {u : F} (lu : Plain u) : ¬ HistX G ((A2 (swap u)) ⇒ (A2 u)) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·22, `S11.pm1122`. -/
theorem t11_22 {u : F} (lu : Plain u) : ¬ Stage G (E2 u ⇔ .neg (A2 (.neg u))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_22 {u : F} (lu : Plain u) : ¬ HistX G (E2 u ⇔ .neg (A2 (.neg u))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_22_f {u : F} (lu : Plain u) : ¬ Stage G ((E2 u) ⇒ (.neg (A2 (.neg u)))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_22_f {u : F} (lu : Plain u) : ¬ HistX G ((E2 u) ⇒ (.neg (A2 (.neg u)))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_22_b {u : F} (lu : Plain u) : ¬ Stage G ((.neg (A2 (.neg u))) ⇒ (E2 u)) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_22_b {u : F} (lu : Plain u) : ¬ HistX G ((.neg (A2 (.neg u))) ⇒ (E2 u)) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·23, `S11.pm1123`. -/
theorem t11_23 {u : F} (lu : Plain u) : ¬ Stage G (E2 u ⇔ E2 (swap u)) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_23 {u : F} (lu : Plain u) : ¬ HistX G (E2 u ⇔ E2 (swap u)) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_23_f {u : F} (lu : Plain u) : ¬ Stage G ((E2 u) ⇒ (E2 (swap u))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_23_f {u : F} (lu : Plain u) : ¬ HistX G ((E2 u) ⇒ (E2 (swap u))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_23_b {u : F} (lu : Plain u) : ¬ Stage G ((E2 (swap u)) ⇒ (E2 u)) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_23_b {u : F} (lu : Plain u) : ¬ HistX G ((E2 (swap u)) ⇒ (E2 u)) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·25, `S11.pm1125`. -/
theorem t11_25 {u : F} (lu : Plain u) : ¬ Stage G (.neg (E2 u) ⇔ A2 (.neg u)) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_25 {u : F} (lu : Plain u) : ¬ HistX G (.neg (E2 u) ⇔ A2 (.neg u)) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_25_f {u : F} (lu : Plain u) : ¬ Stage G ((.neg (E2 u)) ⇒ (A2 (.neg u))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_25_f {u : F} (lu : Plain u) : ¬ HistX G ((.neg (E2 u)) ⇒ (A2 (.neg u))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_25_b {u : F} (lu : Plain u) : ¬ Stage G ((A2 (.neg u)) ⇒ (.neg (E2 u))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_25_b {u : F} (lu : Plain u) : ¬ HistX G ((A2 (.neg u)) ⇒ (.neg (E2 u))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·26, `S11.pm1126`. -/
theorem t11_26 (sup : GenX.Supply G) {u : F} (hu : B2 G u) (lu : Plain u) : ¬ Hist G (ex (every u) ⇒ every (ex (swap u))) ∧ Stage G (ex (every u) ⇒ every (ex (swap u))) := by
  have eu := pre_plain lu; exact in_stage sup (by fine2) (by first | known (S11.pm1126 sup hu) | known (S11.pm1126 hu)) (by prefix) (by prefix)
theorem x11_26 {u : F} (lu : Plain u) : ¬ HistX G (ex (every u) ⇒ every (ex (swap u))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·21, `S11.pm1121`. -/
theorem t11_21 {u : F} (lu : Plain u) : ¬ Stage G (every (every (every u)) ⇔ every (every (every (applyF (renA rot) u)))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_21 {u : F} (lu : Plain u) : ¬ HistX G (every (every (every u)) ⇔ every (every (every (applyF (renA rot) u)))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_21_f {u : F} (lu : Plain u) : ¬ Stage G ((every (every (every u))) ⇒ (every (every (every (applyF (renA rot) u))))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_21_f {u : F} (lu : Plain u) : ¬ HistX G ((every (every (every u))) ⇒ (every (every (every (applyF (renA rot) u))))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_21_b {u : F} (lu : Plain u) : ¬ Stage G ((every (every (every (applyF (renA rot) u)))) ⇒ (every (every (every u)))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_21_b {u : F} (lu : Plain u) : ¬ HistX G ((every (every (every (applyF (renA rot) u)))) ⇒ (every (every (every u)))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·24, `S11.pm1124`. -/
theorem t11_24 {u : F} (lu : Plain u) : ¬ Stage G (ex (ex (ex u)) ⇔ ex (ex (ex (applyF (renA rot) u)))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_24 {u : F} (lu : Plain u) : ¬ HistX G (ex (ex (ex u)) ⇔ ex (ex (ex (applyF (renA rot) u)))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_24_f {u : F} (lu : Plain u) : ¬ Stage G ((ex (ex (ex u))) ⇒ (ex (ex (ex (applyF (renA rot) u))))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_24_f {u : F} (lu : Plain u) : ¬ HistX G ((ex (ex (ex u))) ⇒ (ex (ex (ex (applyF (renA rot) u))))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_24_b {u : F} (lu : Plain u) : ¬ Stage G ((ex (ex (ex (applyF (renA rot) u)))) ⇒ (ex (ex (ex u)))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_24_b {u : F} (lu : Plain u) : ¬ HistX G ((ex (ex (ex (applyF (renA rot) u)))) ⇒ (ex (ex (ex u)))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·27, `S11.pm1127`. -/
theorem t11_27 {u : F} (lu : Plain u) : ¬ Stage G (E2 (ex u) ⇔ ex (E2 u)) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_27 {u : F} (lu : Plain u) : ¬ HistX G (E2 (ex u) ⇔ ex (E2 u)) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_27_f {u : F} (lu : Plain u) : ¬ Stage G ((E2 (ex u)) ⇒ (ex (E2 u))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_27_f {u : F} (lu : Plain u) : ¬ HistX G ((E2 (ex u)) ⇒ (ex (E2 u))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_27_b {u : F} (lu : Plain u) : ¬ Stage G ((ex (E2 u)) ⇒ (E2 (ex u))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_27_b {u : F} (lu : Plain u) : ¬ HistX G ((ex (E2 u)) ⇒ (E2 (ex u))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·3, `S11.pm113`. -/
theorem t11_3 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G (p ⇒ A2 u ⇔ A2 (s2 p ⇒ u)) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_3 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G (p ⇒ A2 u ⇔ A2 (s2 p ⇒ u)) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_3_f {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G ((p ⇒ A2 u) ⇒ (A2 (s2 p ⇒ u))) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_3_f {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G ((p ⇒ A2 u) ⇒ (A2 (s2 p ⇒ u))) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_3_b {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G ((A2 (s2 p ⇒ u)) ⇒ (p ⇒ A2 u)) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_3_b {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G ((A2 (s2 p ⇒ u)) ⇒ (p ⇒ A2 u)) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·31, `S11.pm1131_printed`. -/
theorem t11_31 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G (A2 u & A2 v ⇔ A2 (u & v)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_31 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (A2 u & A2 v ⇔ A2 (u & v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)
theorem t11_31_f {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G ((A2 u & A2 v) ⇒ (A2 (u & v))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_31_f {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G ((A2 u & A2 v) ⇒ (A2 (u & v))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)
theorem t11_31_b {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G ((A2 (u & v)) ⇒ (A2 u & A2 v)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_31_b {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G ((A2 (u & v)) ⇒ (A2 u & A2 v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗11·32, `S11.pm1132`. -/
theorem t11_32 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G (A2 (u ⇒ v) ⇒ A2 u ⇒ A2 v) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_32 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (A2 (u ⇒ v) ⇒ A2 u ⇒ A2 v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗11·34, `S11.pm1134`. -/
theorem t11_34 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G (A2 (u ⇒ v) ⇒ E2 u ⇒ E2 v) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_34 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (A2 (u ⇒ v) ⇒ E2 u ⇒ E2 v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗11·35, `S11.pm1135`. -/
theorem t11_35 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G (A2 (u ⇒ s2 p) ⇔ E2 u ⇒ p) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_35 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G (A2 (u ⇒ s2 p) ⇔ E2 u ⇒ p) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_35_f {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G ((A2 (u ⇒ s2 p)) ⇒ (E2 u ⇒ p)) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_35_f {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G ((A2 (u ⇒ s2 p)) ⇒ (E2 u ⇒ p)) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_35_b {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G ((E2 u ⇒ p) ⇒ (A2 (u ⇒ s2 p))) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_35_b {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G ((E2 u ⇒ p) ⇒ (A2 (u ⇒ s2 p))) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·36, `S11.pm1136`. -/
theorem t11_36 (sup : GenX.Supply G) {u : F} {z y : Nat} (hu : B2 G u) (hz : G z = some .ind) (hy : G y = some .ind) (lu : Plain u) : ¬ Hist G (at2 z y u ⇒ E2 u) ∧ Stage G (at2 z y u ⇒ E2 u) := by
  have eu := pre_plain lu; exact in_stage sup (by fine2) (by first | known (S11.pm1136 sup hu hz hy) | known (S11.pm1136 hu hz hy)) (by prefix) (by prefix)
theorem x11_36 {u : F} {z y : Nat} (lu : Plain u) : ¬ HistX G (at2 z y u ⇒ E2 u) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·37, `S11.pm1137`. -/
theorem t11_37 {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Stage G (A2 (u ⇒ v) & A2 (v ⇒ w) ⇒ A2 (u ⇒ w)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; exact not_stage (by prefix)
theorem x11_37 {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ HistX G (A2 (u ⇒ v) & A2 (v ⇒ w) ⇒ A2 (u ⇒ w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_histX (by two_ex)

/-- ∗11·371, `S11.pm11371`. -/
theorem t11_371 {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Stage G (A2 (u ⇔ v) & A2 (v ⇔ w) ⇒ A2 (u ⇔ w)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; exact not_stage (by prefix)
theorem x11_371 {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ HistX G (A2 (u ⇔ v) & A2 (v ⇔ w) ⇒ A2 (u ⇔ w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_histX (by two_ex)

/-- ∗11·38, `S11.pm1138`. -/
theorem t11_38 {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Stage G (A2 (u ⇒ v) ⇒ A2 (u & w ⇒ v & w)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; exact not_stage (by prefix)
theorem x11_38 {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ HistX G (A2 (u ⇒ v) ⇒ A2 (u & w ⇒ v & w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_histX (by two_ex)

/-- ∗11·39, `S11.pm1139`. -/
theorem t11_39 {u v w t : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : ¬ Stage G (A2 (u ⇒ v) & A2 (w ⇒ t) ⇒ A2 (u & w ⇒ v & t)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; have et := pre_plain lt; exact not_stage (by prefix)
theorem x11_39 {u v w t : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : ¬ HistX G (A2 (u ⇒ v) & A2 (w ⇒ t) ⇒ A2 (u & w ⇒ v & t)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; have et := cnt_plain lt; exact not_histX (by two_ex)

/-- ∗11·391, `S11.pm11391G`. -/
theorem t11_391 {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Stage G (A2 (u ⇒ v) & A2 (u ⇒ w) ⇔ A2 (u ⇒ v & w)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; exact not_stage (by prefix)
theorem x11_391 {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ HistX G (A2 (u ⇒ v) & A2 (u ⇒ w) ⇔ A2 (u ⇒ v & w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_histX (by two_ex)
theorem t11_391_f {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Stage G ((A2 (u ⇒ v) & A2 (u ⇒ w)) ⇒ (A2 (u ⇒ v & w))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; exact not_stage (by prefix)
theorem x11_391_f {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ HistX G ((A2 (u ⇒ v) & A2 (u ⇒ w)) ⇒ (A2 (u ⇒ v & w))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_histX (by two_ex)
theorem t11_391_b {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Stage G ((A2 (u ⇒ v & w)) ⇒ (A2 (u ⇒ v) & A2 (u ⇒ w))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; exact not_stage (by prefix)
theorem x11_391_b {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ HistX G ((A2 (u ⇒ v & w)) ⇒ (A2 (u ⇒ v) & A2 (u ⇒ w))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_histX (by two_ex)

/-- ∗11·4, `S11.pm114`. -/
theorem t11_4 {u v w t : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : ¬ Stage G (A2 (u ⇔ v) & A2 (w ⇔ t) ⇒ A2 (u & w ⇔ v & t)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; have et := pre_plain lt; exact not_stage (by prefix)
theorem x11_4 {u v w t : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) (lt : Plain t) : ¬ HistX G (A2 (u ⇔ v) & A2 (w ⇔ t) ⇒ A2 (u & w ⇔ v & t)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; have et := cnt_plain lt; exact not_histX (by two_ex)

/-- ∗11·401, `S11.pm11401`. -/
theorem t11_401 {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ Stage G (A2 (u ⇔ v) ⇒ A2 (u & w ⇔ v & w)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; have ew := pre_plain lw; exact not_stage (by prefix)
theorem x11_401 {u v w : F} (lu : Plain u) (lv : Plain v) (lw : Plain w) : ¬ HistX G (A2 (u ⇔ v) ⇒ A2 (u & w ⇔ v & w)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_histX (by two_ex)

/-- ∗11·42, `S11.pm1142`. -/
theorem t11_42 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G (E2 (u & v) ⇒ E2 u & E2 v) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_42 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (E2 (u & v) ⇒ E2 u & E2 v) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗11·421, `S11.pm11421`. -/
theorem t11_421 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G (A2 u ∨' A2 v ⇒ A2 (u ∨' v)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_421 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (A2 u ∨' A2 v ⇒ A2 (u ∨' v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗11·43, `S11.pm1143`. -/
theorem t11_43 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G (E2 (u ⇒ s2 p) ⇔ A2 u ⇒ p) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_43 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G (E2 (u ⇒ s2 p) ⇔ A2 u ⇒ p) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_43_f {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G ((E2 (u ⇒ s2 p)) ⇒ (A2 u ⇒ p)) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_43_f {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G ((E2 (u ⇒ s2 p)) ⇒ (A2 u ⇒ p)) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_43_b {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G ((A2 u ⇒ p) ⇒ (E2 (u ⇒ s2 p))) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_43_b {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G ((A2 u ⇒ p) ⇒ (E2 (u ⇒ s2 p))) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·44, `S11.pm1144`. -/
theorem t11_44 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G (A2 (u ∨' s2 p) ⇔ A2 u ∨' p) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_44 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G (A2 (u ∨' s2 p) ⇔ A2 u ∨' p) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_44_f {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G ((A2 (u ∨' s2 p)) ⇒ (A2 u ∨' p)) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_44_f {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G ((A2 (u ∨' s2 p)) ⇒ (A2 u ∨' p)) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_44_b {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G ((A2 u ∨' p) ⇒ (A2 (u ∨' s2 p))) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_44_b {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G ((A2 u ∨' p) ⇒ (A2 (u ∨' s2 p))) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·45, `S11.pm1145`. -/
theorem t11_45 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G (E2 (s2 p & u) ⇔ p & E2 u) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_45 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G (E2 (s2 p & u) ⇔ p & E2 u) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_45_f {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G ((E2 (s2 p & u)) ⇒ (p & E2 u)) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_45_f {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G ((E2 (s2 p & u)) ⇒ (p & E2 u)) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_45_b {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G ((p & E2 u) ⇒ (E2 (s2 p & u))) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_45_b {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G ((p & E2 u) ⇒ (E2 (s2 p & u))) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·46, `S11.pm1146`. -/
theorem t11_46 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G (E2 (s2 p ⇒ u) ⇔ p ⇒ E2 u) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_46 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G (E2 (s2 p ⇒ u) ⇔ p ⇒ E2 u) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_46_f {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G ((E2 (s2 p ⇒ u)) ⇒ (p ⇒ E2 u)) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_46_f {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G ((E2 (s2 p ⇒ u)) ⇒ (p ⇒ E2 u)) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_46_b {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G ((p ⇒ E2 u) ⇒ (E2 (s2 p ⇒ u))) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_46_b {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G ((p ⇒ E2 u) ⇒ (E2 (s2 p ⇒ u))) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·5a, `S11.pm115a`. -/
theorem t11_5a {u : F} (lu : Plain u) : ¬ Stage G (ex (.neg (every u)) ⇔ .neg (A2 u)) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_5a {u : F} (lu : Plain u) : ¬ HistX G (ex (.neg (every u)) ⇔ .neg (A2 u)) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_5a_f {u : F} (lu : Plain u) : ¬ Stage G ((ex (.neg (every u))) ⇒ (.neg (A2 u))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_5a_f {u : F} (lu : Plain u) : ¬ HistX G ((ex (.neg (every u))) ⇒ (.neg (A2 u))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_5a_b {u : F} (lu : Plain u) : ¬ Stage G ((.neg (A2 u)) ⇒ (ex (.neg (every u)))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_5a_b {u : F} (lu : Plain u) : ¬ HistX G ((.neg (A2 u)) ⇒ (ex (.neg (every u)))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·5b, `S11.pm115b`. -/
theorem t11_5b {u : F} (lu : Plain u) : ¬ Stage G (.neg (A2 u) ⇔ E2 (.neg u)) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_5b {u : F} (lu : Plain u) : ¬ HistX G (.neg (A2 u) ⇔ E2 (.neg u)) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_5b_f {u : F} (lu : Plain u) : ¬ Stage G ((.neg (A2 u)) ⇒ (E2 (.neg u))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_5b_f {u : F} (lu : Plain u) : ¬ HistX G ((.neg (A2 u)) ⇒ (E2 (.neg u))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_5b_b {u : F} (lu : Plain u) : ¬ Stage G ((E2 (.neg u)) ⇒ (.neg (A2 u))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_5b_b {u : F} (lu : Plain u) : ¬ HistX G ((E2 (.neg u)) ⇒ (.neg (A2 u))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·51, `S11.pm1151`. -/
theorem t11_51 {u : F} (lu : Plain u) : ¬ Stage G (ex (every u) ⇔ .neg (every (ex (.neg u)))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_51 {u : F} (lu : Plain u) : ¬ HistX G (ex (every u) ⇔ .neg (every (ex (.neg u)))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_51_f {u : F} (lu : Plain u) : ¬ Stage G ((ex (every u)) ⇒ (.neg (every (ex (.neg u))))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_51_f {u : F} (lu : Plain u) : ¬ HistX G ((ex (every u)) ⇒ (.neg (every (ex (.neg u))))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_51_b {u : F} (lu : Plain u) : ¬ Stage G ((.neg (every (ex (.neg u)))) ⇒ (ex (every u))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_51_b {u : F} (lu : Plain u) : ¬ HistX G ((.neg (every (ex (.neg u)))) ⇒ (ex (every u))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·52, `S11.pm1152`. -/
theorem t11_52 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G (E2 (u & v) ⇔ .neg (A2 (u ⇒ .neg v))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_52 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (E2 (u & v) ⇔ .neg (A2 (u ⇒ .neg v))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)
theorem t11_52_f {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G ((E2 (u & v)) ⇒ (.neg (A2 (u ⇒ .neg v)))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_52_f {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G ((E2 (u & v)) ⇒ (.neg (A2 (u ⇒ .neg v)))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)
theorem t11_52_b {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G ((.neg (A2 (u ⇒ .neg v))) ⇒ (E2 (u & v))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_52_b {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G ((.neg (A2 (u ⇒ .neg v))) ⇒ (E2 (u & v))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗11·521, `S11.pm11521`. -/
theorem t11_521 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G (.neg (E2 (u & .neg v)) ⇔ A2 (u ⇒ v)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_521 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (.neg (E2 (u & .neg v)) ⇔ A2 (u ⇒ v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)
theorem t11_521_f {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G ((.neg (E2 (u & .neg v))) ⇒ (A2 (u ⇒ v))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_521_f {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G ((.neg (E2 (u & .neg v))) ⇒ (A2 (u ⇒ v))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)
theorem t11_521_b {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G ((A2 (u ⇒ v)) ⇒ (.neg (E2 (u & .neg v)))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_521_b {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G ((A2 (u ⇒ v)) ⇒ (.neg (E2 (u & .neg v)))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗11·53, `S11.pm1153`. -/
theorem t11_53 {a b : F} (la : Plain a) (lb : Plain b) : ¬ Stage G (A2 (shift a ⇒ ins b) ⇔ ex a ⇒ every b) := by
  have ea := pre_plain la; have eb := pre_plain lb; exact not_stage (by prefix)
theorem x11_53 {a b : F} (la : Plain a) (lb : Plain b) : ¬ HistX G (A2 (shift a ⇒ ins b) ⇔ ex a ⇒ every b) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_histX (by two_ex)
theorem t11_53_f {a b : F} (la : Plain a) (lb : Plain b) : ¬ Stage G ((A2 (shift a ⇒ ins b)) ⇒ (ex a ⇒ every b)) := by
  have ea := pre_plain la; have eb := pre_plain lb; exact not_stage (by prefix)
theorem x11_53_f {a b : F} (la : Plain a) (lb : Plain b) : ¬ HistX G ((A2 (shift a ⇒ ins b)) ⇒ (ex a ⇒ every b)) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_histX (by two_ex)
theorem t11_53_b {a b : F} (la : Plain a) (lb : Plain b) : ¬ Stage G ((ex a ⇒ every b) ⇒ (A2 (shift a ⇒ ins b))) := by
  have ea := pre_plain la; have eb := pre_plain lb; exact not_stage (by prefix)
theorem x11_53_b {a b : F} (la : Plain a) (lb : Plain b) : ¬ HistX G ((ex a ⇒ every b) ⇒ (A2 (shift a ⇒ ins b))) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_histX (by two_ex)

/-- ∗11·54, `S11.pm1154`. -/
theorem t11_54 {a b : F} (la : Plain a) (lb : Plain b) : ¬ Stage G (E2 (shift a & ins b) ⇔ ex a & ex b) := by
  have ea := pre_plain la; have eb := pre_plain lb; exact not_stage (by prefix)
theorem x11_54 {a b : F} (la : Plain a) (lb : Plain b) : ¬ HistX G (E2 (shift a & ins b) ⇔ ex a & ex b) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_histX (by two_ex)
theorem t11_54_f {a b : F} (la : Plain a) (lb : Plain b) : ¬ Stage G ((E2 (shift a & ins b)) ⇒ (ex a & ex b)) := by
  have ea := pre_plain la; have eb := pre_plain lb; exact not_stage (by prefix)
theorem x11_54_f {a b : F} (la : Plain a) (lb : Plain b) : ¬ HistX G ((E2 (shift a & ins b)) ⇒ (ex a & ex b)) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_histX (by two_ex)
theorem t11_54_b {a b : F} (la : Plain a) (lb : Plain b) : ¬ Stage G ((ex a & ex b) ⇒ (E2 (shift a & ins b))) := by
  have ea := pre_plain la; have eb := pre_plain lb; exact not_stage (by prefix)
theorem x11_54_b {a b : F} (la : Plain a) (lb : Plain b) : ¬ HistX G ((ex a & ex b) ⇒ (E2 (shift a & ins b))) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_histX (by two_ex)

/-- ∗11·55, `S11.pm1155`. -/
theorem t11_55 {a v : F} (la : Plain a) (lv : Plain v) : ¬ Stage G (E2 (shift a & v) ⇔ ex (a & ex v)) := by
  have ea := pre_plain la; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_55 {a v : F} (la : Plain a) (lv : Plain v) : ¬ HistX G (E2 (shift a & v) ⇔ ex (a & ex v)) := by
  have ea := cnt_plain la; have ev := cnt_plain lv; exact not_histX (by two_ex)
theorem t11_55_f {a v : F} (la : Plain a) (lv : Plain v) : ¬ Stage G ((E2 (shift a & v)) ⇒ (ex (a & ex v))) := by
  have ea := pre_plain la; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_55_f {a v : F} (la : Plain a) (lv : Plain v) : ¬ HistX G ((E2 (shift a & v)) ⇒ (ex (a & ex v))) := by
  have ea := cnt_plain la; have ev := cnt_plain lv; exact not_histX (by two_ex)
theorem t11_55_b {a v : F} (la : Plain a) (lv : Plain v) : ¬ Stage G ((ex (a & ex v)) ⇒ (E2 (shift a & v))) := by
  have ea := pre_plain la; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_55_b {a v : F} (la : Plain a) (lv : Plain v) : ¬ HistX G ((ex (a & ex v)) ⇒ (E2 (shift a & v))) := by
  have ea := cnt_plain la; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗11·6, `S11.pm116`. -/
theorem t11_6 {u c b : F} (lu : Plain u) (lc : Plain c) (lb : Plain b) : ¬ Stage G (ex (ex (u & ins b) & c) ⇔ ex (ex (swap u & ins c) & b)) := by
  have eu := pre_plain lu; have ec := pre_plain lc; have eb := pre_plain lb; exact not_stage (by prefix)
theorem x11_6 {u c b : F} (lu : Plain u) (lc : Plain c) (lb : Plain b) : ¬ HistX G (ex (ex (u & ins b) & c) ⇔ ex (ex (swap u & ins c) & b)) := by
  have eu := cnt_plain lu; have ec := cnt_plain lc; have eb := cnt_plain lb; exact not_histX (by two_ex)
theorem t11_6_f {u c b : F} (lu : Plain u) (lc : Plain c) (lb : Plain b) : ¬ Stage G ((ex (ex (u & ins b) & c)) ⇒ (ex (ex (swap u & ins c) & b))) := by
  have eu := pre_plain lu; have ec := pre_plain lc; have eb := pre_plain lb; exact not_stage (by prefix)
theorem x11_6_f {u c b : F} (lu : Plain u) (lc : Plain c) (lb : Plain b) : ¬ HistX G ((ex (ex (u & ins b) & c)) ⇒ (ex (ex (swap u & ins c) & b))) := by
  have eu := cnt_plain lu; have ec := cnt_plain lc; have eb := cnt_plain lb; exact not_histX (by two_ex)
theorem t11_6_b {u c b : F} (lu : Plain u) (lc : Plain c) (lb : Plain b) : ¬ Stage G ((ex (ex (swap u & ins c) & b)) ⇒ (ex (ex (u & ins b) & c))) := by
  have eu := pre_plain lu; have ec := pre_plain lc; have eb := pre_plain lb; exact not_stage (by prefix)
theorem x11_6_b {u c b : F} (lu : Plain u) (lc : Plain c) (lb : Plain b) : ¬ HistX G ((ex (ex (swap u & ins c) & b)) ⇒ (ex (ex (u & ins b) & c))) := by
  have eu := cnt_plain lu; have ec := cnt_plain lc; have eb := cnt_plain lb; exact not_histX (by two_ex)

/-- ∗11·61, `S11.pm1161`. -/
theorem t11_61 (sup : GenX.Supply G) {a v : F} (ha : Body G a) (oa : GenX.Uses 0 a) (hv : B2 G v) (la : Plain a) (lv : Plain v) : ¬ Hist G (ex (every (ins a ⇒ swap v)) ⇒ every (a ⇒ ex v)) ∧ Stage G (ex (every (ins a ⇒ swap v)) ⇒ every (a ⇒ ex v)) := by
  have ea := pre_plain la; have ev := pre_plain lv; exact in_stage sup (by fine2) (by first | known (S11.pm1161 sup ha oa hv) | known (S11.pm1161 ha oa hv)) (by prefix) (by prefix)
theorem x11_61 {a v : F} (la : Plain a) (lv : Plain v) : ¬ HistX G (ex (every (ins a ⇒ swap v)) ⇒ every (a ⇒ ex v)) := by
  have ea := cnt_plain la; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗11·62, `S11.pm1162`. -/
theorem t11_62 {a v w : F} (la : Plain a) (lv : Plain v) (lw : Plain w) : ¬ Stage G (A2 (shift a & v ⇒ w) ⇔ every (a ⇒ every (v ⇒ w))) := by
  have ea := pre_plain la; have ev := pre_plain lv; have ew := pre_plain lw; exact not_stage (by prefix)
theorem x11_62 {a v w : F} (la : Plain a) (lv : Plain v) (lw : Plain w) : ¬ HistX G (A2 (shift a & v ⇒ w) ⇔ every (a ⇒ every (v ⇒ w))) := by
  have ea := cnt_plain la; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_histX (by two_ex)
theorem t11_62_f {a v w : F} (la : Plain a) (lv : Plain v) (lw : Plain w) : ¬ Stage G ((A2 (shift a & v ⇒ w)) ⇒ (every (a ⇒ every (v ⇒ w)))) := by
  have ea := pre_plain la; have ev := pre_plain lv; have ew := pre_plain lw; exact not_stage (by prefix)
theorem x11_62_f {a v w : F} (la : Plain a) (lv : Plain v) (lw : Plain w) : ¬ HistX G ((A2 (shift a & v ⇒ w)) ⇒ (every (a ⇒ every (v ⇒ w)))) := by
  have ea := cnt_plain la; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_histX (by two_ex)
theorem t11_62_b {a v w : F} (la : Plain a) (lv : Plain v) (lw : Plain w) : ¬ Stage G ((every (a ⇒ every (v ⇒ w))) ⇒ (A2 (shift a & v ⇒ w))) := by
  have ea := pre_plain la; have ev := pre_plain lv; have ew := pre_plain lw; exact not_stage (by prefix)
theorem x11_62_b {a v w : F} (la : Plain a) (lv : Plain v) (lw : Plain w) : ¬ HistX G ((every (a ⇒ every (v ⇒ w))) ⇒ (A2 (shift a & v ⇒ w))) := by
  have ea := cnt_plain la; have ev := cnt_plain lv; have ew := cnt_plain lw; exact not_histX (by two_ex)

/-- ∗11·63, `S11.pm1163`. -/
theorem t11_63 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G (.neg (E2 u) ⇒ A2 (u ⇒ v)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_63 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (.neg (E2 u) ⇒ A2 (u ⇒ v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗11·33, `S11.pm1133G`. -/
theorem t11_33 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G (A2 (u ⇔ v) ⇒ (A2 u ⇔ A2 v)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_33 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (A2 (u ⇔ v) ⇒ (A2 u ⇔ A2 v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗11·341, `S11.pm11341G`. -/
theorem t11_341 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G (A2 (u ⇔ v) ⇒ (E2 u ⇔ E2 v)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_341 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (A2 (u ⇔ v) ⇒ (E2 u ⇔ E2 v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗11·41, `S11.pm1141G`. -/
theorem t11_41 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G (E2 u ∨' E2 v ⇔ E2 (u ∨' v)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_41 {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G (E2 u ∨' E2 v ⇔ E2 (u ∨' v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)
theorem t11_41_f {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G ((E2 u ∨' E2 v) ⇒ (E2 (u ∨' v))) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_41_f {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G ((E2 u ∨' E2 v) ⇒ (E2 (u ∨' v))) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)
theorem t11_41_b {u v : F} (lu : Plain u) (lv : Plain v) : ¬ Stage G ((E2 (u ∨' v)) ⇒ (E2 u ∨' E2 v)) := by
  have eu := pre_plain lu; have ev := pre_plain lv; exact not_stage (by prefix)
theorem x11_41_b {u v : F} (lu : Plain u) (lv : Plain v) : ¬ HistX G ((E2 (u ∨' v)) ⇒ (E2 u ∨' E2 v)) := by
  have eu := cnt_plain lu; have ev := cnt_plain lv; exact not_histX (by two_ex)

/-- ∗11·47, `S11.pm1147G`. -/
theorem t11_47 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G (A2 (s2 p & u) ⇔ p & A2 u) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_47 {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G (A2 (s2 p & u) ⇔ p & A2 u) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_47_f {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G ((A2 (s2 p & u)) ⇒ (p & A2 u)) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_47_f {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G ((A2 (s2 p & u)) ⇒ (p & A2 u)) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_47_b {p u : F} (lp : Plain p) (lu : Plain u) : ¬ Stage G ((p & A2 u) ⇒ (A2 (s2 p & u))) := by
  have ep := pre_plain lp; have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_47_b {p u : F} (lp : Plain p) (lu : Plain u) : ¬ HistX G ((p & A2 u) ⇒ (A2 (s2 p & u))) := by
  have ep := cnt_plain lp; have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·56, `S11.pm1156G`. -/
theorem t11_56 {a b : F} (la : Plain a) (lb : Plain b) : ¬ Stage G (every a & every b ⇔ A2 (shift a & ins b)) := by
  have ea := pre_plain la; have eb := pre_plain lb; exact not_stage (by prefix)
theorem x11_56 {a b : F} (la : Plain a) (lb : Plain b) : ¬ HistX G (every a & every b ⇔ A2 (shift a & ins b)) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_histX (by two_ex)
theorem t11_56_f {a b : F} (la : Plain a) (lb : Plain b) : ¬ Stage G ((every a & every b) ⇒ (A2 (shift a & ins b))) := by
  have ea := pre_plain la; have eb := pre_plain lb; exact not_stage (by prefix)
theorem x11_56_f {a b : F} (la : Plain a) (lb : Plain b) : ¬ HistX G ((every a & every b) ⇒ (A2 (shift a & ins b))) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_histX (by two_ex)
theorem t11_56_b {a b : F} (la : Plain a) (lb : Plain b) : ¬ Stage G ((A2 (shift a & ins b)) ⇒ (every a & every b)) := by
  have ea := pre_plain la; have eb := pre_plain lb; exact not_stage (by prefix)
theorem x11_56_b {a b : F} (la : Plain a) (lb : Plain b) : ¬ HistX G ((A2 (shift a & ins b)) ⇒ (every a & every b)) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_histX (by two_ex)

/-- ∗11·57, `S11.pm1157G`. -/
theorem t11_57 {a : F} (la : Plain a) : ¬ Stage G (every a ⇔ A2 (shift a & ins a)) := by
  have ea := pre_plain la; exact not_stage (by prefix)
theorem x11_57 {a : F} (la : Plain a) : ¬ HistX G (every a ⇔ A2 (shift a & ins a)) := by
  have ea := cnt_plain la; exact not_histX (by two_ex)
theorem t11_57_f {a : F} (la : Plain a) : ¬ Stage G ((every a) ⇒ (A2 (shift a & ins a))) := by
  have ea := pre_plain la; exact not_stage (by prefix)
theorem t11_57_b (sup : GenX.Supply G) {a : F} (ha : Body G a) (oa : GenX.Uses 0 a) (la : Plain a) : ¬ Hist G ((A2 (shift a & ins a)) ⇒ (every a)) ∧ Stage G ((A2 (shift a & ins a)) ⇒ (every a)) := by
  have ea := pre_plain la; exact in_stage sup (by fine2) (by refine half_b sup (by fine2) (by fine2) ?_; first | known (S11.pm1157G sup ha oa) | known (S11.pm1157G ha oa)) (by prefix) (by prefix)
theorem x11_57_b {a : F} (la : Plain a) : ¬ HistX G ((A2 (shift a & ins a)) ⇒ (every a)) := by
  have ea := cnt_plain la; exact not_histX (by two_ex)

/-- ∗11·58, `S11.pm1158G`. -/
theorem t11_58 {a : F} (la : Plain a) : ¬ Stage G (ex a ⇔ E2 (shift a & ins a)) := by
  have ea := pre_plain la; exact not_stage (by prefix)
theorem x11_58 {a : F} (la : Plain a) : ¬ HistX G (ex a ⇔ E2 (shift a & ins a)) := by
  have ea := cnt_plain la; exact not_histX (by two_ex)
theorem t11_58_f (sup : GenX.Supply G) {a : F} (ha : Body G a) (oa : GenX.Uses 0 a) (la : Plain a) : ¬ Hist G ((ex a) ⇒ (E2 (shift a & ins a))) ∧ Stage G ((ex a) ⇒ (E2 (shift a & ins a))) := by
  have ea := pre_plain la; exact in_stage sup (by fine2) (by refine half_f sup (by fine2) (by fine2) ?_; first | known (S11.pm1158G sup ha oa) | known (S11.pm1158G ha oa)) (by prefix) (by prefix)
theorem x11_58_f {a : F} (la : Plain a) : ¬ HistX G ((ex a) ⇒ (E2 (shift a & ins a))) := by
  have ea := cnt_plain la; exact not_histX (by two_ex)
theorem t11_58_b {a : F} (la : Plain a) : ¬ Stage G ((E2 (shift a & ins a)) ⇒ (ex a)) := by
  have ea := pre_plain la; exact not_stage (by prefix)

/-- ∗11·59, `S11.pm1159G`. -/
theorem t11_59 {a b : F} (la : Plain a) (lb : Plain b) : ¬ Stage G (every (a ⇒ b) ⇔ A2 (shift a & ins a ⇒ shift b & ins b)) := by
  have ea := pre_plain la; have eb := pre_plain lb; exact not_stage (by prefix)
theorem x11_59 {a b : F} (la : Plain a) (lb : Plain b) : ¬ HistX G (every (a ⇒ b) ⇔ A2 (shift a & ins a ⇒ shift b & ins b)) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_histX (by two_ex)
theorem t11_59_f {a b : F} (la : Plain a) (lb : Plain b) : ¬ Stage G ((every (a ⇒ b)) ⇒ (A2 (shift a & ins a ⇒ shift b & ins b))) := by
  have ea := pre_plain la; have eb := pre_plain lb; exact not_stage (by prefix)
theorem t11_59_b (sup : GenX.Supply G) {a b : F} (ha : Body G a) (hb : Body G b) (oa : GenX.Uses 0 a) (ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) : ¬ Hist G ((A2 (shift a & ins a ⇒ shift b & ins b)) ⇒ (every (a ⇒ b))) ∧ Stage G ((A2 (shift a & ins a ⇒ shift b & ins b)) ⇒ (every (a ⇒ b))) := by
  have ea := pre_plain la; have eb := pre_plain lb; exact in_stage sup (by fine2) (by refine half_b sup (by fine2) (by fine2) ?_; first | known (S11.pm1159G sup ha hb oa ob) | known (S11.pm1159G ha hb oa ob)) (by prefix) (by prefix)
theorem x11_59_b {a b : F} (la : Plain a) (lb : Plain b) : ¬ HistX G ((A2 (shift a & ins a ⇒ shift b & ins b)) ⇒ (every (a ⇒ b))) := by
  have ea := cnt_plain la; have eb := cnt_plain lb; exact not_histX (by two_ex)

/-- ∗11·7, `S11.pm117G`. -/
theorem t11_7 {u : F} (lu : Plain u) : ¬ Stage G (E2 (u ∨' swap u) ⇔ E2 u) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_7 {u : F} (lu : Plain u) : ¬ HistX G (E2 (u ∨' swap u) ⇔ E2 u) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_7_f {u : F} (lu : Plain u) : ¬ Stage G ((E2 (u ∨' swap u)) ⇒ (E2 u)) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_7_f {u : F} (lu : Plain u) : ¬ HistX G ((E2 (u ∨' swap u)) ⇒ (E2 u)) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)
theorem t11_7_b {u : F} (lu : Plain u) : ¬ Stage G ((E2 u) ⇒ (E2 (u ∨' swap u))) := by
  have eu := pre_plain lu; exact not_stage (by prefix)
theorem x11_7_b {u : F} (lu : Plain u) : ¬ HistX G ((E2 u) ⇒ (E2 (u ∨' swap u))) := by
  have eu := cnt_plain lu; exact not_histX (by two_ex)

/-- ∗11·71, `S11.pm1171G`. -/
theorem t11_71 {a c b d : F} (la : Plain a) (lc : Plain c) (lb : Plain b) (ld : Plain d) : ¬ Stage G (ex a & ex c ⇒ (every (a ⇒ b) & every (c ⇒ d) ⇔ A2 (shift a & ins c ⇒ shift b & ins d))) := by
  have ea := pre_plain la; have ec := pre_plain lc; have eb := pre_plain lb; have ed := pre_plain ld; exact not_stage (by prefix)
theorem x11_71 {a c b d : F} (la : Plain a) (lc : Plain c) (lb : Plain b) (ld : Plain d) : ¬ HistX G (ex a & ex c ⇒ (every (a ⇒ b) & every (c ⇒ d) ⇔ A2 (shift a & ins c ⇒ shift b & ins d))) := by
  have ea := cnt_plain la; have ec := cnt_plain lc; have eb := cnt_plain lb; have ed := cnt_plain ld; exact not_histX (by two_ex)

end M2.SectionB.Hist

#print axioms M2.SectionB.Hist.half_f
#print axioms M2.SectionB.Hist.half_b
#print axioms M2.SectionB.Hist.in_hist
#print axioms M2.SectionB.Hist.in_stage
#print axioms M2.SectionB.Hist.not_stage
#print axioms M2.SectionB.Hist.not_histX
#print axioms M2.SectionB.Hist.t9_1
#print axioms M2.SectionB.Hist.t9_2
#print axioms M2.SectionB.Hist.t9_21
#print axioms M2.SectionB.Hist.x9_21
#print axioms M2.SectionB.Hist.t9_22
#print axioms M2.SectionB.Hist.x9_22
#print axioms M2.SectionB.Hist.t9_23
#print axioms M2.SectionB.Hist.t9_24
#print axioms M2.SectionB.Hist.t9_25
#print axioms M2.SectionB.Hist.t9_3
#print axioms M2.SectionB.Hist.x9_3
#print axioms M2.SectionB.Hist.t9_31
#print axioms M2.SectionB.Hist.t9_32
#print axioms M2.SectionB.Hist.t9_33
#print axioms M2.SectionB.Hist.t9_34
#print axioms M2.SectionB.Hist.t9_35
#print axioms M2.SectionB.Hist.t9_36
#print axioms M2.SectionB.Hist.t9_37
#print axioms M2.SectionB.Hist.t9_361
#print axioms M2.SectionB.Hist.t9_371
#print axioms M2.SectionB.Hist.t9_4
#print axioms M2.SectionB.Hist.t9_401
#print axioms M2.SectionB.Hist.t9_41
#print axioms M2.SectionB.Hist.t9_411
#print axioms M2.SectionB.Hist.t9_42
#print axioms M2.SectionB.Hist.t9_421
#print axioms M2.SectionB.Hist.t9_5
#print axioms M2.SectionB.Hist.t9_501
#print axioms M2.SectionB.Hist.t9_51
#print axioms M2.SectionB.Hist.t9_511
#print axioms M2.SectionB.Hist.t9_52
#print axioms M2.SectionB.Hist.t9_521
#print axioms M2.SectionB.Hist.t10_01
#print axioms M2.SectionB.Hist.x10_01
#print axioms M2.SectionB.Hist.t10_01_f
#print axioms M2.SectionB.Hist.t10_01_b
#print axioms M2.SectionB.Hist.t10_1
#print axioms M2.SectionB.Hist.t10_12
#print axioms M2.SectionB.Hist.t10_14
#print axioms M2.SectionB.Hist.x10_14
#print axioms M2.SectionB.Hist.t10_2
#print axioms M2.SectionB.Hist.x10_2
#print axioms M2.SectionB.Hist.t10_2_f
#print axioms M2.SectionB.Hist.t10_2_b
#print axioms M2.SectionB.Hist.t10_21
#print axioms M2.SectionB.Hist.x10_21
#print axioms M2.SectionB.Hist.t10_21_f
#print axioms M2.SectionB.Hist.t10_21_b
#print axioms M2.SectionB.Hist.t10_22
#print axioms M2.SectionB.Hist.x10_22
#print axioms M2.SectionB.Hist.t10_22_f
#print axioms M2.SectionB.Hist.t10_22_b
#print axioms M2.SectionB.Hist.x10_22_b
#print axioms M2.SectionB.Hist.t10_23
#print axioms M2.SectionB.Hist.x10_23
#print axioms M2.SectionB.Hist.t10_23_f
#print axioms M2.SectionB.Hist.t10_23_b
#print axioms M2.SectionB.Hist.t10_24
#print axioms M2.SectionB.Hist.t10_25
#print axioms M2.SectionB.Hist.x10_25
#print axioms M2.SectionB.Hist.t10_252
#print axioms M2.SectionB.Hist.x10_252
#print axioms M2.SectionB.Hist.t10_252_f
#print axioms M2.SectionB.Hist.t10_252_b
#print axioms M2.SectionB.Hist.t10_253
#print axioms M2.SectionB.Hist.x10_253
#print axioms M2.SectionB.Hist.t10_253_f
#print axioms M2.SectionB.Hist.t10_253_b
#print axioms M2.SectionB.Hist.t10_251
#print axioms M2.SectionB.Hist.x10_251
#print axioms M2.SectionB.Hist.t10_26
#print axioms M2.SectionB.Hist.t10_27
#print axioms M2.SectionB.Hist.x10_27
#print axioms M2.SectionB.Hist.t10_28
#print axioms M2.SectionB.Hist.x10_28
#print axioms M2.SectionB.Hist.t10_271
#print axioms M2.SectionB.Hist.x10_271
#print axioms M2.SectionB.Hist.t10_281
#print axioms M2.SectionB.Hist.x10_281
#print axioms M2.SectionB.Hist.t10_29
#print axioms M2.SectionB.Hist.x10_29
#print axioms M2.SectionB.Hist.t10_29_f
#print axioms M2.SectionB.Hist.x10_29_f
#print axioms M2.SectionB.Hist.t10_29_b
#print axioms M2.SectionB.Hist.t10_3
#print axioms M2.SectionB.Hist.x10_3
#print axioms M2.SectionB.Hist.t10_301
#print axioms M2.SectionB.Hist.x10_301
#print axioms M2.SectionB.Hist.t10_31
#print axioms M2.SectionB.Hist.t10_311
#print axioms M2.SectionB.Hist.t10_32
#print axioms M2.SectionB.Hist.x10_32
#print axioms M2.SectionB.Hist.t10_32_f
#print axioms M2.SectionB.Hist.t10_32_b
#print axioms M2.SectionB.Hist.t10_321
#print axioms M2.SectionB.Hist.x10_321
#print axioms M2.SectionB.Hist.t10_322
#print axioms M2.SectionB.Hist.x10_322
#print axioms M2.SectionB.Hist.t10_33
#print axioms M2.SectionB.Hist.x10_33
#print axioms M2.SectionB.Hist.t10_33_f
#print axioms M2.SectionB.Hist.t10_33_b
#print axioms M2.SectionB.Hist.t10_34
#print axioms M2.SectionB.Hist.x10_34
#print axioms M2.SectionB.Hist.t10_34_f
#print axioms M2.SectionB.Hist.t10_34_b
#print axioms M2.SectionB.Hist.t10_35
#print axioms M2.SectionB.Hist.x10_35
#print axioms M2.SectionB.Hist.t10_35_f
#print axioms M2.SectionB.Hist.t10_35_b
#print axioms M2.SectionB.Hist.t10_36
#print axioms M2.SectionB.Hist.x10_36
#print axioms M2.SectionB.Hist.t10_36_f
#print axioms M2.SectionB.Hist.t10_36_b
#print axioms M2.SectionB.Hist.t10_37
#print axioms M2.SectionB.Hist.x10_37
#print axioms M2.SectionB.Hist.t10_37_f
#print axioms M2.SectionB.Hist.t10_37_b
#print axioms M2.SectionB.Hist.t10_39
#print axioms M2.SectionB.Hist.x10_39
#print axioms M2.SectionB.Hist.t10_4
#print axioms M2.SectionB.Hist.x10_4
#print axioms M2.SectionB.Hist.t10_41
#print axioms M2.SectionB.Hist.x10_41
#print axioms M2.SectionB.Hist.t10_411
#print axioms M2.SectionB.Hist.x10_411
#print axioms M2.SectionB.Hist.t10_412
#print axioms M2.SectionB.Hist.x10_412
#print axioms M2.SectionB.Hist.t10_412_f
#print axioms M2.SectionB.Hist.t10_412_b
#print axioms M2.SectionB.Hist.t10_413
#print axioms M2.SectionB.Hist.x10_413
#print axioms M2.SectionB.Hist.t10_414
#print axioms M2.SectionB.Hist.x10_414
#print axioms M2.SectionB.Hist.t10_42
#print axioms M2.SectionB.Hist.x10_42
#print axioms M2.SectionB.Hist.t10_42_f
#print axioms M2.SectionB.Hist.t10_42_b
#print axioms M2.SectionB.Hist.x10_42_b
#print axioms M2.SectionB.Hist.t10_43
#print axioms M2.SectionB.Hist.x10_43
#print axioms M2.SectionB.Hist.t10_43_f
#print axioms M2.SectionB.Hist.t10_43_b
#print axioms M2.SectionB.Hist.t10_5
#print axioms M2.SectionB.Hist.x10_5
#print axioms M2.SectionB.Hist.t10_51
#print axioms M2.SectionB.Hist.x10_51
#print axioms M2.SectionB.Hist.t10_51_f
#print axioms M2.SectionB.Hist.t10_51_b
#print axioms M2.SectionB.Hist.t10_52
#print axioms M2.SectionB.Hist.t10_53
#print axioms M2.SectionB.Hist.t10_541
#print axioms M2.SectionB.Hist.x10_541
#print axioms M2.SectionB.Hist.t10_541_f
#print axioms M2.SectionB.Hist.t10_541_b
#print axioms M2.SectionB.Hist.t10_542
#print axioms M2.SectionB.Hist.x10_542
#print axioms M2.SectionB.Hist.t10_542_f
#print axioms M2.SectionB.Hist.t10_542_b
#print axioms M2.SectionB.Hist.t10_55
#print axioms M2.SectionB.Hist.x10_55
#print axioms M2.SectionB.Hist.t10_55_f
#print axioms M2.SectionB.Hist.x10_55_f
#print axioms M2.SectionB.Hist.t10_55_b
#print axioms M2.SectionB.Hist.x10_55_b
#print axioms M2.SectionB.Hist.t10_56
#print axioms M2.SectionB.Hist.x10_56
#print axioms M2.SectionB.Hist.t10_57
#print axioms M2.SectionB.Hist.x10_57
#print axioms M2.SectionB.Hist.t11_1
#print axioms M2.SectionB.Hist.x11_1
#print axioms M2.SectionB.Hist.t11_12
#print axioms M2.SectionB.Hist.x11_12
#print axioms M2.SectionB.Hist.t11_14
#print axioms M2.SectionB.Hist.x11_14
#print axioms M2.SectionB.Hist.t11_2
#print axioms M2.SectionB.Hist.x11_2
#print axioms M2.SectionB.Hist.t11_2_f
#print axioms M2.SectionB.Hist.x11_2_f
#print axioms M2.SectionB.Hist.t11_2_b
#print axioms M2.SectionB.Hist.x11_2_b
#print axioms M2.SectionB.Hist.t11_22
#print axioms M2.SectionB.Hist.x11_22
#print axioms M2.SectionB.Hist.t11_22_f
#print axioms M2.SectionB.Hist.x11_22_f
#print axioms M2.SectionB.Hist.t11_22_b
#print axioms M2.SectionB.Hist.x11_22_b
#print axioms M2.SectionB.Hist.t11_23
#print axioms M2.SectionB.Hist.x11_23
#print axioms M2.SectionB.Hist.t11_23_f
#print axioms M2.SectionB.Hist.x11_23_f
#print axioms M2.SectionB.Hist.t11_23_b
#print axioms M2.SectionB.Hist.x11_23_b
#print axioms M2.SectionB.Hist.t11_25
#print axioms M2.SectionB.Hist.x11_25
#print axioms M2.SectionB.Hist.t11_25_f
#print axioms M2.SectionB.Hist.x11_25_f
#print axioms M2.SectionB.Hist.t11_25_b
#print axioms M2.SectionB.Hist.x11_25_b
#print axioms M2.SectionB.Hist.t11_26
#print axioms M2.SectionB.Hist.x11_26
#print axioms M2.SectionB.Hist.t11_21
#print axioms M2.SectionB.Hist.x11_21
#print axioms M2.SectionB.Hist.t11_21_f
#print axioms M2.SectionB.Hist.x11_21_f
#print axioms M2.SectionB.Hist.t11_21_b
#print axioms M2.SectionB.Hist.x11_21_b
#print axioms M2.SectionB.Hist.t11_24
#print axioms M2.SectionB.Hist.x11_24
#print axioms M2.SectionB.Hist.t11_24_f
#print axioms M2.SectionB.Hist.x11_24_f
#print axioms M2.SectionB.Hist.t11_24_b
#print axioms M2.SectionB.Hist.x11_24_b
#print axioms M2.SectionB.Hist.t11_27
#print axioms M2.SectionB.Hist.x11_27
#print axioms M2.SectionB.Hist.t11_27_f
#print axioms M2.SectionB.Hist.x11_27_f
#print axioms M2.SectionB.Hist.t11_27_b
#print axioms M2.SectionB.Hist.x11_27_b
#print axioms M2.SectionB.Hist.t11_3
#print axioms M2.SectionB.Hist.x11_3
#print axioms M2.SectionB.Hist.t11_3_f
#print axioms M2.SectionB.Hist.x11_3_f
#print axioms M2.SectionB.Hist.t11_3_b
#print axioms M2.SectionB.Hist.x11_3_b
#print axioms M2.SectionB.Hist.t11_31
#print axioms M2.SectionB.Hist.x11_31
#print axioms M2.SectionB.Hist.t11_31_f
#print axioms M2.SectionB.Hist.x11_31_f
#print axioms M2.SectionB.Hist.t11_31_b
#print axioms M2.SectionB.Hist.x11_31_b
#print axioms M2.SectionB.Hist.t11_32
#print axioms M2.SectionB.Hist.x11_32
#print axioms M2.SectionB.Hist.t11_34
#print axioms M2.SectionB.Hist.x11_34
#print axioms M2.SectionB.Hist.t11_35
#print axioms M2.SectionB.Hist.x11_35
#print axioms M2.SectionB.Hist.t11_35_f
#print axioms M2.SectionB.Hist.x11_35_f
#print axioms M2.SectionB.Hist.t11_35_b
#print axioms M2.SectionB.Hist.x11_35_b
#print axioms M2.SectionB.Hist.t11_36
#print axioms M2.SectionB.Hist.x11_36
#print axioms M2.SectionB.Hist.t11_37
#print axioms M2.SectionB.Hist.x11_37
#print axioms M2.SectionB.Hist.t11_371
#print axioms M2.SectionB.Hist.x11_371
#print axioms M2.SectionB.Hist.t11_38
#print axioms M2.SectionB.Hist.x11_38
#print axioms M2.SectionB.Hist.t11_39
#print axioms M2.SectionB.Hist.x11_39
#print axioms M2.SectionB.Hist.t11_391
#print axioms M2.SectionB.Hist.x11_391
#print axioms M2.SectionB.Hist.t11_391_f
#print axioms M2.SectionB.Hist.x11_391_f
#print axioms M2.SectionB.Hist.t11_391_b
#print axioms M2.SectionB.Hist.x11_391_b
#print axioms M2.SectionB.Hist.t11_4
#print axioms M2.SectionB.Hist.x11_4
#print axioms M2.SectionB.Hist.t11_401
#print axioms M2.SectionB.Hist.x11_401
#print axioms M2.SectionB.Hist.t11_42
#print axioms M2.SectionB.Hist.x11_42
#print axioms M2.SectionB.Hist.t11_421
#print axioms M2.SectionB.Hist.x11_421
#print axioms M2.SectionB.Hist.t11_43
#print axioms M2.SectionB.Hist.x11_43
#print axioms M2.SectionB.Hist.t11_43_f
#print axioms M2.SectionB.Hist.x11_43_f
#print axioms M2.SectionB.Hist.t11_43_b
#print axioms M2.SectionB.Hist.x11_43_b
#print axioms M2.SectionB.Hist.t11_44
#print axioms M2.SectionB.Hist.x11_44
#print axioms M2.SectionB.Hist.t11_44_f
#print axioms M2.SectionB.Hist.x11_44_f
#print axioms M2.SectionB.Hist.t11_44_b
#print axioms M2.SectionB.Hist.x11_44_b
#print axioms M2.SectionB.Hist.t11_45
#print axioms M2.SectionB.Hist.x11_45
#print axioms M2.SectionB.Hist.t11_45_f
#print axioms M2.SectionB.Hist.x11_45_f
#print axioms M2.SectionB.Hist.t11_45_b
#print axioms M2.SectionB.Hist.x11_45_b
#print axioms M2.SectionB.Hist.t11_46
#print axioms M2.SectionB.Hist.x11_46
#print axioms M2.SectionB.Hist.t11_46_f
#print axioms M2.SectionB.Hist.x11_46_f
#print axioms M2.SectionB.Hist.t11_46_b
#print axioms M2.SectionB.Hist.x11_46_b
#print axioms M2.SectionB.Hist.t11_5a
#print axioms M2.SectionB.Hist.x11_5a
#print axioms M2.SectionB.Hist.t11_5a_f
#print axioms M2.SectionB.Hist.x11_5a_f
#print axioms M2.SectionB.Hist.t11_5a_b
#print axioms M2.SectionB.Hist.x11_5a_b
#print axioms M2.SectionB.Hist.t11_5b
#print axioms M2.SectionB.Hist.x11_5b
#print axioms M2.SectionB.Hist.t11_5b_f
#print axioms M2.SectionB.Hist.x11_5b_f
#print axioms M2.SectionB.Hist.t11_5b_b
#print axioms M2.SectionB.Hist.x11_5b_b
#print axioms M2.SectionB.Hist.t11_51
#print axioms M2.SectionB.Hist.x11_51
#print axioms M2.SectionB.Hist.t11_51_f
#print axioms M2.SectionB.Hist.x11_51_f
#print axioms M2.SectionB.Hist.t11_51_b
#print axioms M2.SectionB.Hist.x11_51_b
#print axioms M2.SectionB.Hist.t11_52
#print axioms M2.SectionB.Hist.x11_52
#print axioms M2.SectionB.Hist.t11_52_f
#print axioms M2.SectionB.Hist.x11_52_f
#print axioms M2.SectionB.Hist.t11_52_b
#print axioms M2.SectionB.Hist.x11_52_b
#print axioms M2.SectionB.Hist.t11_521
#print axioms M2.SectionB.Hist.x11_521
#print axioms M2.SectionB.Hist.t11_521_f
#print axioms M2.SectionB.Hist.x11_521_f
#print axioms M2.SectionB.Hist.t11_521_b
#print axioms M2.SectionB.Hist.x11_521_b
#print axioms M2.SectionB.Hist.t11_53
#print axioms M2.SectionB.Hist.x11_53
#print axioms M2.SectionB.Hist.t11_53_f
#print axioms M2.SectionB.Hist.x11_53_f
#print axioms M2.SectionB.Hist.t11_53_b
#print axioms M2.SectionB.Hist.x11_53_b
#print axioms M2.SectionB.Hist.t11_54
#print axioms M2.SectionB.Hist.x11_54
#print axioms M2.SectionB.Hist.t11_54_f
#print axioms M2.SectionB.Hist.x11_54_f
#print axioms M2.SectionB.Hist.t11_54_b
#print axioms M2.SectionB.Hist.x11_54_b
#print axioms M2.SectionB.Hist.t11_55
#print axioms M2.SectionB.Hist.x11_55
#print axioms M2.SectionB.Hist.t11_55_f
#print axioms M2.SectionB.Hist.x11_55_f
#print axioms M2.SectionB.Hist.t11_55_b
#print axioms M2.SectionB.Hist.x11_55_b
#print axioms M2.SectionB.Hist.t11_6
#print axioms M2.SectionB.Hist.x11_6
#print axioms M2.SectionB.Hist.t11_6_f
#print axioms M2.SectionB.Hist.x11_6_f
#print axioms M2.SectionB.Hist.t11_6_b
#print axioms M2.SectionB.Hist.x11_6_b
#print axioms M2.SectionB.Hist.t11_61
#print axioms M2.SectionB.Hist.x11_61
#print axioms M2.SectionB.Hist.t11_62
#print axioms M2.SectionB.Hist.x11_62
#print axioms M2.SectionB.Hist.t11_62_f
#print axioms M2.SectionB.Hist.x11_62_f
#print axioms M2.SectionB.Hist.t11_62_b
#print axioms M2.SectionB.Hist.x11_62_b
#print axioms M2.SectionB.Hist.t11_63
#print axioms M2.SectionB.Hist.x11_63
#print axioms M2.SectionB.Hist.t11_33
#print axioms M2.SectionB.Hist.x11_33
#print axioms M2.SectionB.Hist.t11_341
#print axioms M2.SectionB.Hist.x11_341
#print axioms M2.SectionB.Hist.t11_41
#print axioms M2.SectionB.Hist.x11_41
#print axioms M2.SectionB.Hist.t11_41_f
#print axioms M2.SectionB.Hist.x11_41_f
#print axioms M2.SectionB.Hist.t11_41_b
#print axioms M2.SectionB.Hist.x11_41_b
#print axioms M2.SectionB.Hist.t11_47
#print axioms M2.SectionB.Hist.x11_47
#print axioms M2.SectionB.Hist.t11_47_f
#print axioms M2.SectionB.Hist.x11_47_f
#print axioms M2.SectionB.Hist.t11_47_b
#print axioms M2.SectionB.Hist.x11_47_b
#print axioms M2.SectionB.Hist.t11_56
#print axioms M2.SectionB.Hist.x11_56
#print axioms M2.SectionB.Hist.t11_56_f
#print axioms M2.SectionB.Hist.x11_56_f
#print axioms M2.SectionB.Hist.t11_56_b
#print axioms M2.SectionB.Hist.x11_56_b
#print axioms M2.SectionB.Hist.t11_57
#print axioms M2.SectionB.Hist.x11_57
#print axioms M2.SectionB.Hist.t11_57_f
#print axioms M2.SectionB.Hist.t11_57_b
#print axioms M2.SectionB.Hist.x11_57_b
#print axioms M2.SectionB.Hist.t11_58
#print axioms M2.SectionB.Hist.x11_58
#print axioms M2.SectionB.Hist.t11_58_f
#print axioms M2.SectionB.Hist.x11_58_f
#print axioms M2.SectionB.Hist.t11_58_b
#print axioms M2.SectionB.Hist.t11_59
#print axioms M2.SectionB.Hist.x11_59
#print axioms M2.SectionB.Hist.t11_59_f
#print axioms M2.SectionB.Hist.t11_59_b
#print axioms M2.SectionB.Hist.x11_59_b
#print axioms M2.SectionB.Hist.t11_7
#print axioms M2.SectionB.Hist.x11_7
#print axioms M2.SectionB.Hist.t11_7_f
#print axioms M2.SectionB.Hist.x11_7_f
#print axioms M2.SectionB.Hist.t11_7_b
#print axioms M2.SectionB.Hist.x11_7_b
#print axioms M2.SectionB.Hist.t11_71
#print axioms M2.SectionB.Hist.x11_71
