import Research.M2.LetterMeasure

/-
CC-189 · Three of the points that PR #212 and PR #217 left open.
Experimental, AI-drafted, pending review by Codex. No earlier calculus is changed.

`prac_two`   : in a theorem of `Prac`, with its quantifiers pushed in, a quantifier that comes out as ∃ has at most one level of quantifiers in its
               scope, and at most one such quantifier has any. So `Ap`, which was known to be necessary, is not sufficient (`ap_not_enough`).
`prac_not_fl`: and `Fl`, which was known to be sufficient, is not necessary.
`no_least_all` : the result `no_least` without the condition that the functions contain their variable.
`own_two`    : in a theorem of `Own n` at most two ∃ have n further ∃ one inside the other in their scope.
`own_three`  : so for every n the instance p = q = r = `tower n` of ∗1·5 and of ∗1·6, n+1 variables in each letter, is not at stage n but at n+1. A family, not every p.
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X S11B S11 Multi

variable {G : Ctx} {A : F → Prop} {p q r u v w a b : F} {x y z c n m : Nat} {k : Ty}

/-! ## `Prac`: how much can stand under an ∃ -/

/-- The most levels of quantifiers under and including a quantifier that comes out as ∃; the same for ∀. -/
def lev : F → Nat × Nat
  | .atom _ => (0, 0)
  | .neg p => ((lev p).2, (lev p).1)
  | .disj p r => (max (lev p).1 (lev r).1, max (lev p).2 (lev r).2)
  | .bind .exist _ p => (max (lev p).1 (dep p + 1), (lev p).2)
  | .bind .univ _ p => ((lev p).1, max (lev p).2 (dep p + 1))
/-- How many quantifiers that come out as ∃ have a quantifier in their scope; the same for ∀. -/
def hv : F → Nat × Nat
  | .atom _ => (0, 0)
  | .neg p => ((hv p).2, (hv p).1)
  | .disj p r => ((hv p).1 + (hv r).1, (hv p).2 + (hv r).2)
  | .bind .exist _ p => ((hv p).1 + (if dep p = 0 then 0 else 1), (hv p).2)
  | .bind .univ _ p => ((hv p).1, (hv p).2 + (if dep p = 0 then 0 else 1))
theorem dep_apply (p : F) : ∀ s, dep (applyF s p) = dep p := by
  induction p with
  | atom => exact fun _ => rfl
  | neg p ih => exact ih
  | disj p r ih jh => exact fun s => by simp only [applyF, dep, ih, jh]
  | bind c k p ih => exact fun s => by simp only [applyF, dep, ih]
theorem lev_apply (p : F) : ∀ s, lev (applyF s p) = lev p ∧ hv (applyF s p) = hv p := by
  induction p with
  | atom => exact fun _ => ⟨rfl, rfl⟩
  | neg p ih => exact fun s => by simp only [applyF, lev, hv, (ih s).1, (ih s).2, and_self]
  | disj p r ih jh => exact fun s => by simp only [applyF, lev, hv, (ih s).1, (ih s).2, (jh s).1, (jh s).2, and_self]
  | bind c k p ih => exact fun s => by cases c <;> simp only [applyF, lev, hv, (ih _).1, (ih _).2, dep_apply, and_self]
theorem dep_go (c : Q) (p : F) : dep (go c k p) ≤ dep p + 1 := by
  induction p generalizing c with
  | atom | bind => exact Nat.le_refl _
  | neg p ih => exact ih _
  | disj p r ih jh => have := ih c; have := jh c; simp only [go]; split <;> (try split) <;> simp only [dep, un, dep_apply] <;> omega
theorem dep_sink (c : Q) (p : F) : dep (sink c k p) ≤ dep p + 1 := by
  unfold sink; split
  · exact dep_go c p
  · rw [un, dep_apply]; exact Nat.le_succ _
theorem dep_inner (p : F) : dep (inner p) ≤ dep p := by
  induction p with
  | atom => exact Nat.le_refl _
  | neg p ih => exact ih
  | disj p r ih jh => simp only [inner, dep]; omega
  | bind c k p ih => have := dep_sink (k := k) c (inner p); simp only [inner, dep]; omega
theorem lev_go (p : F) : ((lev (go exist k p)).1 ≤ max (lev p).1 (dep p + 1) ∧ (lev (go exist k p)).2 ≤ (lev p).2 ∧
      (hv (go exist k p)).1 ≤ (hv p).1 + 1 ∧ (hv (go exist k p)).2 ≤ (hv p).2) ∧
    (lev (go univ k p)).1 ≤ (lev p).1 ∧ (lev (go univ k p)).2 ≤ max (lev p).2 (dep p + 1) ∧
      (hv (go univ k p)).1 ≤ (hv p).1 ∧ (hv (go univ k p)).2 ≤ (hv p).2 + 1 := by
  have b : ∀ q : F, (if dep q = 0 then 0 else 1) ≤ 1 := fun q => by split <;> omega
  induction p with
  | atom => simp [go, lev, hv, dep]
  | bind c j p => have := b (.bind c j p); simp only [go]; cases c <;> simp only [lev, hv] at * <;> omega
  | neg p ih => simp only [go, flipQ, lev, hv, dep]; omega
  | disj p r ih jh =>
    by_cases hp : GenX.Uses 0 p
    · by_cases hr : GenX.Uses 0 r
      · have := b (disj p r); simp only [go, hp, hr, ite_true, lev, hv] at *; omega
      · simp only [go, hp, hr, ite_true, ite_false, lev, hv, dep, un, (lev_apply _ _).1, (lev_apply _ _).2]; omega
    · simp only [go, hp, ite_false, lev, hv, dep, un, (lev_apply _ _).1, (lev_apply _ _).2]; omega
theorem lev_sink (p : F) : ((lev (sink exist k p)).1 ≤ max (lev p).1 (dep p + 1) ∧ (hv (sink exist k p)).1 ≤ (hv p).1 + 1) ∧
    (lev (sink univ k p)).1 ≤ (lev p).1 ∧ (hv (sink univ k p)).1 ≤ (hv p).1 := by
  have := lev_go (k := k) p
  unfold sink; split
  · omega
  · rw [un, (lev_apply _ _).1, (lev_apply _ _).2]; omega
theorem lev_low (p : F) : (lev p).1 ≤ dep p ∧ (lev p).2 ≤ dep p ∧ (dep p ≤ 1 → hv p = (0, 0)) := by
  induction p with
  | atom => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => rfl⟩
  | neg p ih => exact ⟨ih.2.1, ih.1, fun h => by simp only [hv, ih.2.2 h]⟩
  | disj p r ih jh =>
    refine ⟨by simp only [lev, dep]; omega, by simp only [lev, dep]; omega, fun h => ?_⟩
    simp only [dep] at h; simp only [hv, ih.2.2 (by omega), jh.2.2 (by omega)]
  | bind c k p ih =>
    refine ⟨by cases c <;> simp only [lev, dep] <;> omega, by cases c <;> simp only [lev, dep] <;> omega, fun h => ?_⟩
    simp only [dep] at h
    have z : dep p = 0 := by omega
    cases c <;> simp only [hv, ih.2.2 (by omega), z, ite_true]
theorem plain_dep : ∀ {p : F}, Plain p → dep p = 0
  | .atom _, _ => rfl
  | .neg p, h => plain_dep (p := p) h
  | .disj p r, h => by show max (dep p) (dep r) = 0; rw [plain_dep h.1, plain_dep h.2]; rfl
  | .bind _ _ _, h => h.elim
theorem flat_dep : ∀ {p : F}, Flat p → dep p ≤ 1
  | .atom _, _ => Nat.zero_le _
  | .neg p, h => flat_dep (p := p) h
  | .disj _ _, h => Nat.max_le.mpr ⟨flat_dep h.1, flat_dep h.2⟩
  | .bind _ _ p, h => by show dep p + 1 ≤ 1; rw [plain_dep h]; exact Nat.le_refl _
/-- **What can stand under an ∃ in a theorem of `Prac`**: one level of quantifiers at most, and under one ∃ at most. -/
theorem prac_two (h : Prac G p) : (lev (inner p)).1 ≤ 2 ∧ (hv (inner p)).1 ≤ 1 := by
  have low : ∀ {p : F}, dep p ≤ 1 → (lev p).1 ≤ 2 ∧ (hv p).1 ≤ 1 := fun {p} h => by
    have l := lev_low p; rw [l.2.2 h]; exact ⟨by omega, Nat.zero_le _⟩
  have np : ∀ {p}, Plain p → (lev (inner p)).1 ≤ 2 ∧ (hv (inner p)).1 ≤ 1 := fun h => low (by rw [inner_plain h, plain_dep h]; exact Nat.zero_le _)
  induction h with
  | pm12 a _ => exact np ⟨⟨a, a⟩, a⟩
  | pm13 a b _ _ => exact np ⟨b, a, b⟩
  | pm14 a b _ _ => exact np ⟨⟨a, b⟩, b, a⟩
  | pm15 a b d _ _ _ => exact np ⟨⟨a, b, d⟩, b, a, d⟩
  | pm16 a b d _ _ _ => exact np ⟨⟨b, d⟩, ⟨a, b⟩, a, d⟩
  | pm21 a _ => exact np ⟨a, a⟩
  | @pm91 u y k a _ _ =>
    obtain ⟨w, s, _, f⟩ := a
    have d := Nat.le_trans (dep_inner w) (flat_dep f)
    have l := lev_low (inner w)
    have t := (lev_sink (k := k) (inner w)).1
    rw [l.2.2 d] at t
    simp only [inner, inner_apply, ← inner_steps s, lev, hv, (lev_apply _ _).1, (lev_apply _ _).2, l.2.2 d]
    omega
  | pm911 f =>
    have a := f.elementary
    refine low (Nat.le_trans (dep_inner _) ?_)
    simp only [f.leftEq, f.rightEq, dep, dep_apply, plain_dep a]; decide
  | detach _ _ _ jh => simp only [inner, lev, hv] at jh; omega
  | context s _ ih => rw [inner_step s]; exact ih
  | unfoldDef s _ _ ih => rw [← inner_step s]; exact ih
  | @generalize u y k _ _ _ ih =>
    have := (lev_sink (k := k) (inner (abstractF y u))).2
    rw [inner_apply, (lev_apply _ _).1, (lev_apply _ _).2] at this
    show (lev (sink univ k (inner (abstractF y u)))).1 ≤ 2 ∧ (hv (sink univ k (inner (abstractF y u)))).1 ≤ 1
    rw [inner_apply]; omega

/-! ### Examples -/

/-- A(x, x) . A(x, x) ∨ (∃z).A(z, z), as a function of x. -/
def stuck : F := .neg (disj (.neg (Obs.A (bound 0) (bound 0))) (.neg (disj (Obs.A (bound 0) (bound 0)) (ex (Obs.A (bound 0) (bound 0))))))
theorem stuck_body : Body Obs.ctxO stuck := ⟨by unfold BodyAt; exact ⟨⟨.ap (.ap (.var rfl) (.idx rfl)) (.idx rfl), .ap (.ap (.var rfl) (.idx rfl)) (.idx rfl), .ap (.ap (.var rfl) (.idx rfl)) (.idx rfl)⟩,
  ⟨⟨trivial, Nat.zero_lt_one⟩, Nat.zero_lt_one⟩, ⟨⟨trivial, Nat.zero_lt_one⟩, Nat.zero_lt_one⟩, ⟨trivial, Nat.zero_lt_succ _⟩, Nat.zero_lt_succ _⟩, goodB_ok rfl⟩
theorem stuck_uses : GenX.Uses 0 stuck := .inl (.inr rfl)
theorem stuck_apt : Apt stuck :=
  ⟨_, .refl _, ⟨trivial, trivial, by rintro ((h | h) | h) <;> cases h⟩, trivial, trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩
theorem stuck_inner : inner stuck = stuck ∧ inner (ex stuck) = .neg (every (disj (.neg (Obs.A (bound 0) (bound 0))) (.neg (disj (Obs.A (bound 0) (bound 0)) (ex (Obs.A (bound 0) (bound 0))))))) := by
  constructor <;> simp [stuck, inner, sink, go, flipQ, GenX.Uses, UsesT]
/-- **`Fl` is not necessary**: a theorem of `Prac` with a quantifier under an ∃. -/
theorem prac_not_fl : ∃ p, Prac Obs.ctxO p ∧ ¬ Fl (inner p) := by
  obtain ⟨y, hy, _⟩ := supplyO (.atom (free 0))
  refine ⟨_, .pm91 stuck_apt hy stuck_body.body, fun h => ?_⟩
  have h := h.2
  rw [stuck_inner.2] at h
  exact h.2.2
/-- **`Ap` is not sufficient**: r ⊃ r is valid, an `XTrace` theorem and has `Ap`, but is not in `Prac`, where r is q ∨ q and q is (∃x). A(x, x) . A(x, x) ∨ (∃z).A(z, z). -/
theorem ap_not_enough : ∃ p, Fine Obs.ctxO p ∧ Ap (inner p) ∧ Valid Obs.ctxO p ∧ XTrace Obs.ctxO p ∧ ¬ Prac Obs.ctxO p := by
  have f : Fine Obs.ctxO (ex stuck) := Fine.bind exist stuck_body stuck_uses
  have g := f.disj f
  have t := pm21_general supplyO g.ready g.good
  have e := stuck_inner.2
  simp only [inner] at e
  refine ⟨_, g.neg.disj g, ?_, gtrace_valid (.ofX t), t, fun h => ?_⟩
  · have z : ¬ GenX.Uses 1 (Obs.A (bound 0) (bound 0)) := by rintro ((h | h) | h) <;> cases h
    simp only [inner, e, Ap, Ap', Out, and_true, true_and]
    exact ⟨z, z⟩
  · have := (prac_two h).2
    simp only [inner, e] at this
    simp [hv, dep] at this

/-! ## No least calculus, for any functions at all -/

/-- Behind universal quantifiers, ∼P ∨ P. -/
def Same : F → Prop
  | .disj (.neg p) r => p = r
  | .bind .univ _ p => Same p
  | _ => False
theorem same_apply (p : F) : ∀ s, Same p → Same (applyF s p) := by
  induction p with
  | atom | neg => exact fun _ h => h.elim
  | disj p r =>
    intro s h
    cases p with
    | neg p => exact congrArg (applyF s) h
    | atom | disj | bind => exact h.elim
  | bind c _ p ih =>
    cases c with
    | univ => exact fun s h => ih _ h
    | exist => exact fun _ h => h.elim
theorem same_sink (h : Same p) : Same (sink univ k p) := by
  unfold sink; split
  · next o =>
    match p, h with
    | .bind .univ _ p, h => exact h
    | .disj (.neg p) r, h =>
      have e : p = r := h
      subst e
      have o' : GenX.Uses 0 p := o.elim id id
      have n : GenX.Uses 0 (.neg p) := o'
      simp only [go, n, o', ite_true]; exact h
  · exact same_apply _ _ h
/-- The form of `few_form`, with the functions that do not contain their variable. -/
theorem few_form_all (hA : ∀ {u y k}, A u → GenX.Uses 0 u → PT A G (at' y u ⇒ .bind exist k u) → (fr (sink exist k (inner u))).1 ≤ 1) (h : PT A G p) :
    ((fr (inner p)).1 ≤ 1 ∨ Inst (inner p)) ∨ Same (inner p) := by
  have np : ∀ {p}, Plain p → ((fr (inner p)).1 ≤ 1 ∨ Inst (inner p)) ∨ Same (inner p) := fun h => by
    rw [inner_plain h]; exact .inl (.inl (Nat.le_trans (fr_cnt _).1 (by rw [cnt_plain h]; exact Nat.zero_le _)))
  induction h with
  | pm12 a _ => exact np ⟨⟨a, a⟩, a⟩
  | pm13 a b _ _ => exact np ⟨b, a, b⟩
  | pm14 a b _ _ => exact np ⟨⟨a, b⟩, b, a⟩
  | pm15 a b d _ _ _ => exact np ⟨⟨a, b, d⟩, b, a, d⟩
  | pm16 a b d _ _ _ => exact np ⟨⟨b, d⟩, ⟨a, b⟩, a, d⟩
  | pm21 a _ => exact np ⟨a, a⟩
  | @pm91 u y k a hy b =>
    by_cases o : GenX.Uses 0 u
    · have few := hA a o (.pm91 a hy b)
      refine .inl (.inr ?_)
      simp only [inner, inner_apply]
      refine ⟨by rw [sk_apply, sk_sink], few, fun h => ?_⟩
      obtain ⟨j, q, e⟩ := root_apply h
      rw [e]; unfold sink; split
      · exact ⟨_, _, _, rfl⟩
      · exact ⟨_, _, _, rfl⟩
    · have n : ¬ GenX.Uses 0 (inner u) := fun h => o ((inner_uses u 0).mp h)
      refine .inr ?_
      simp only [inner, inner_apply, sink, n, ite_false]
      show at' y (inner u) = un (inner u)
      conv => lhs; rw [← shift_eq n]
      exact open_shift _ _
  | @pm911 i j k u l r f =>
    have a := f.elementary
    refine .inl (.inl (Nat.le_trans (fr_cnt _).1 ?_))
    have := (cnt_sink (k := k) u).1
    simp only [f.leftEq, f.rightEq, inner, inner_apply, inner_plain a, cnt, cnt_apply, cnt_plain a] at this ⊢; omega
  | detach _ _ ih jh =>
    rcases jh with (h | h) | h
    · exact .inl (.inl (Nat.le_trans (Nat.le_add_left _ _) h))
    · exact .inl (.inl h.2.1)
    · have e : inner _ = inner _ := h
      rw [← e]; exact ih
  | context s _ ih => rw [inner_step s]; exact ih
  | unfoldDef s _ _ ih => rw [← inner_step s]; exact ih
  | generalize _ _ _ ih =>
    show ((fr (sink univ _ (inner (abstractF _ _)))).1 ≤ 1 ∨ Inst (sink univ _ (inner (abstractF _ _)))) ∨ Same (sink univ _ (inner (abstractF _ _)))
    rw [inner_apply]
    exact ih.imp (fun ih => ih.imp (fun h => Nat.le_trans (fr_sink _) (by rw [fr_apply]; exact h)) fun h => inst_sink (inst_apply _ _ h)) fun h => same_sink (same_apply _ _ h)
/-- None of the three has the form ∼P ∨ P. -/
theorem same_none (lu : Plain u) (lv : Plain v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) : ¬ Same (inner (every (u ⇒ v) ⇒ every u ⇒ every v)) ∧ ¬ Same (inner (every (u ⇒ v) ⇒ ex u ⇒ ex v)) ∧
    ¬ Same (inner (disj (every u) (every u) ⇒ every u)) := by
  have e : inner (every (u ⇒ v)) = every (disj (.neg u) v) := by
    have d : GenX.Uses 0 (u ⇒ v) := .inl ou
    have n : GenX.Uses 0 (.neg u) := ou
    simp only [inner, inner_plain lu, inner_plain lv, sink, d, ite_true, go, n, ov]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h := e.symm.trans h; cases h
  · have h := e.symm.trans h; cases h
  · have := congrArg Sk.size (congrArg sk h); simp only [sk_inner, sk, Sk.size] at this; omega
/-- **There is no least calculus, whatever functions are allowed.** `no_least` without its first condition. -/
theorem no_least_all (l : ∀ {p}, PT A G p → LeftC G p) (r : ∀ {p}, PT A G p → RightC G p)
    (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) :
    ¬ PT A G (every (u ⇒ v) ⇒ every u ⇒ every v) ∧ ¬ PT A G (every (u ⇒ v) ⇒ ex u ⇒ ex v) ∧ ¬ PT A G (disj (every u) (every u) ⇒ every u) := by
  have f := fun {p} (h : PT A G p) => few_form_all (fun _ o h => both_few o (l h) (r h)) h
  have s := same_none lu lv ou ov
  exact ⟨fun h => (f h).elim (form_none ou ov lu lv (.inl rfl)) s.1, fun h => (f h).elim (form_none ou ov lu lv (.inr (.inl rfl))) s.2.1,
    fun h => (f h).elim (form_none ou ov lu lv (.inr (.inr rfl))) s.2.2⟩
theorem none_least_all (sup : GenX.Supply G) (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) :
    ¬ ∃ A : F → Prop, Four (PT A G) G ∧ ∀ B : F → Prop, Four (PT B G) G → ∀ p, PT A G p → PT B G p := by
  rintro ⟨A, four, least⟩
  have l := least _ fun _ _ hu hv ou ov lu lv => left_four sup hu hv ou ov lu lv
  have r := least _ fun _ _ hu hv ou ov lu lv => right_four sup hu hv ou ov lu lv
  exact (no_least_all (l _) (r _) ou ou lu lu).1 (four u u hu hu ou ou lu lu).1

/-! ## `Own n`: three letters at once -/

/-- How many quantifiers that come out as ∃ have n more of the kind, one inside the other, in their scope; the same for ∀. -/
def hi (n : Nat) : F → Nat × Nat
  | .atom _ => (0, 0)
  | .neg p => ((hi n p).2, (hi n p).1)
  | .disj p r => ((hi n p).1 + (hi n r).1, (hi n p).2 + (hi n r).2)
  | .bind .exist _ p => ((hi n p).1 + (if n ≤ (chain p).1 then 1 else 0), (hi n p).2)
  | .bind .univ _ p => ((hi n p).1, (hi n p).2 + (if n ≤ (chain p).2 then 1 else 0))
theorem hi_apply (p : F) : ∀ s, hi n (applyF s p) = hi n p := by
  induction p with
  | atom => exact fun _ => rfl
  | neg p ih => exact fun s => by simp only [applyF, hi, ih]
  | disj p r ih jh => exact fun s => by simp only [applyF, hi, ih, jh]
  | bind c k p ih => exact fun s => by cases c <;> simp only [applyF, hi, ih, chain_apply]
theorem hi_go (p : F) : ((hi n (go exist k p)).1 ≤ (hi n p).1 + 1 ∧ (hi n (go exist k p)).2 ≤ (hi n p).2) ∧
    (hi n (go univ k p)).1 ≤ (hi n p).1 ∧ (hi n (go univ k p)).2 ≤ (hi n p).2 + 1 := by
  have b : ∀ m, (if n ≤ m then 1 else 0) ≤ 1 := fun m => by split <;> omega
  induction p with
  | atom => simp only [go, hi]; have := b (chain (.atom ‹_›)).1; have := b (chain (.atom ‹_›)).2; omega
  | bind c j p => have := b (chain (.bind c j p)).1; have := b (chain (.bind c j p)).2; simp only [go]; cases c <;> simp only [hi] at * <;> omega
  | neg p ih => simp only [go, flipQ, hi]; omega
  | disj p r ih jh =>
    by_cases hp : GenX.Uses 0 p
    · by_cases hr : GenX.Uses 0 r
      · have := b (chain (disj p r)).1; have := b (chain (disj p r)).2; simp only [go, hp, hr, ite_true, hi] at *; omega
      · simp only [go, hp, hr, ite_true, ite_false, hi, un, hi_apply]; omega
    · simp only [go, hp, ite_false, hi, un, hi_apply]; omega
theorem hi_sink (p : F) : ((hi n (sink exist k p)).1 ≤ (hi n p).1 + 1 ∧ (hi n (sink exist k p)).2 ≤ (hi n p).2) ∧ (hi n (sink univ k p)).1 ≤ (hi n p).1 := by
  have := hi_go (n := n) (k := k) p
  unfold sink; split
  · omega
  · rw [un, hi_apply]; omega
theorem hi_low (h : dep p ≤ n) : hi n p = (0, 0) := by
  induction p with
  | atom => rfl
  | neg p ih => simp only [hi, ih h]
  | disj p r ih jh => simp only [dep] at h; simp only [hi, ih (by omega), jh (by omega)]
  | bind c k p ih =>
    simp only [dep] at h
    have := chain_dep p
    have e1 : ¬ n ≤ (chain p).1 := by omega
    have e2 : ¬ n ≤ (chain p).2 := by omega
    cases c <;> simp only [hi, ih (by omega), e1, e2, ite_false]
theorem hi_91 (h : Fn n u) : (hi n (inner (at' y u ⇒ .bind exist k u))).1 ≤ 2 := by
  have base : ∀ {w : F}, TF n w → hi n (inner w) = (0, 0) := fun {w} t => hi_low (Nat.le_trans (dep_inner w) (tf_dep t))
  have one : (hi n (inner u)).1 ≤ 1 ∧ (hi n (inner u)).2 = 0 := by
    rcases h with t | ⟨j, a, b, rfl, ta, tb, _⟩ | ⟨j, a, b, d, rfl, ta, tb, td, _⟩
    · rw [base t]; exact ⟨Nat.zero_le _, rfl⟩
    · have := (hi_sink (n := n) (k := j) (inner (disj a b))).1
      have t : TF n (disj a b) := ⟨ta, tb⟩
      rw [base t] at this; exact ⟨this.1, Nat.le_zero.mp this.2⟩
    · have := (hi_sink (n := n) (k := j) (inner (disj (.neg (disj a b)) d))).1
      have t : TF n (disj (.neg (disj a b)) d) := ⟨⟨ta, tb⟩, td⟩
      rw [base t] at this; exact ⟨this.1, Nat.le_zero.mp this.2⟩
  have := (hi_sink (n := n) (k := k) (inner u)).1
  simp only [inner, inner_apply, hi, hi_apply]; omega
/-- **At most two ∃ of a theorem of stage n have n further ∃ one inside the other in their scope.** -/
theorem own_two (h : Own n G p) : (hi n (inner p)).1 ≤ 2 := by
  have np : ∀ {p}, Plain p → (hi n (inner p)).1 ≤ 2 := fun h => by rw [inner_plain h, hi_low (by rw [plain_dep h]; exact Nat.zero_le _)]; exact Nat.zero_le _
  have gen : ∀ {p : F} {y k}, (hi n (inner p)).1 ≤ 2 → (hi n (inner (generalizeF y k p))).1 ≤ 2 := fun h => by
    refine Nat.le_trans (hi_sink (inner (abstractF _ _))).2 ?_
    rw [inner_apply, hi_apply]; exact h
  have el : ∀ {u : F} {x y k}, GenX.qc u ≤ n → (hi n (inner (disj (at' x u) (at' y u) ⇒ .bind exist k u))).1 ≤ 2 := fun {u x y k} q => by
    have := (hi_sink (n := n) (k := k) (inner u)).1
    have z : hi n (inner u) = (0, 0) := hi_low (Nat.le_trans (dep_inner u) (Nat.le_trans (dep_qc u) q))
    simp only [inner, inner_apply, hi, hi_apply]; rw [z] at this ⊢; omega
  have lin : ∀ {p}, Lin1 n G p → (hi n (inner p)).1 ≤ 2 := fun h => by
    induction h with
    | pm12 a _ => exact np ⟨⟨a, a⟩, a⟩
    | pm13 a b _ _ => exact np ⟨b, a, b⟩
    | pm14 a b _ _ => exact np ⟨⟨a, b⟩, b, a⟩
    | pm15 a b d _ _ _ => exact np ⟨⟨a, b, d⟩, b, a, d⟩
    | pm16 a b d _ _ _ => exact np ⟨⟨b, d⟩, ⟨a, b⟩, a, d⟩
    | pm21 a _ => exact np ⟨a, a⟩
    | pm91 a _ _ => exact hi_91 a
    | pm911 f => rw [f.leftEq, f.rightEq]; exact el (by rw [qc_plain f.elementary]; exact Nat.zero_le _)
    | detach _ _ _ jh => exact Nat.le_trans (Nat.le_add_left _ _) jh
    | context s _ ih => rw [inner_step s]; exact ih
    | unfoldDef s _ _ ih => rw [← inner_step s]; exact ih
    | generalize _ _ _ ih => exact gen ih
  induction h with
  | base d => exact lin d
  | pm911 q _ _ _ _ _ _ _ => exact el q
  | detach _ _ _ jh => exact Nat.le_trans (Nat.le_add_left _ _) jh
  | context s _ ih => rw [inner_step s]; exact ih
  | unfoldDef s _ _ ih => rw [← inner_step s]; exact ih
  | generalize _ _ _ ih => exact gen ih
/-- ∼(∃x).(…), with n+1 apparent variables that cannot be pushed further in. -/
abbrev tower (n : Nat) : F := .neg (ex (nest n))
theorem tower_spec (n : Nat) : Fine Obs.ctxO (tower n) ∧ GenX.qc (tower n) = n + 1 ∧ (hi n (inner (tower n))).2 = 1 := by
  obtain ⟨a, b, c, g, t, s⟩ := nest_spec n
  have o := (nest_uses n).1
  refine ⟨(Fine.bind exist ⟨⟨t _, s 0⟩, g⟩ o).neg, by simp only [GenX.qc, a], ?_⟩
  have e : inner (ex (nest n)) = ex (nest n) := by
    simp only [inner, b, sink, o, ite_true]
    cases n with
    | zero => rfl
    | succ n =>
      have o1 : GenX.Uses 0 (Obs.A (bound 0) (bound 0)) := .inr rfl
      have o2 : GenX.Uses 0 (ex (disj (Obs.A (bound 1) (bound 0)) (nest n))) := .inl (.inl (.inr rfl))
      simp only [nest, go, o1, o2, ite_true]
  have z : hi n (nest n) = (0, 0) := hi_low (Nat.le_trans (dep_qc _) (Nat.le_of_eq a))
  show (hi n (inner (ex (nest n)))).1 = 1
  rw [e]; simp only [hi, z, c, Nat.le_refl, ite_true]
/-- **Some instances with n+1 apparent variables in each of three letters take the next stage**, for every n: ∗1·5 and ∗1·6 at p = q = r = `tower n` are not at stage n, but at stage n+1. -/
theorem own_three (n : Nat) : let p := tower n
    (¬ Own n Obs.ctxO (disj p (disj p p) ⇒ disj p (disj p p)) ∧ ¬ Own n Obs.ctxO ((p ⇒ p) ⇒ disj p p ⇒ disj p p)) ∧
    Own (n + 1) Obs.ctxO (disj p (disj p p) ⇒ disj p (disj p p)) ∧ Own (n + 1) Obs.ctxO ((p ⇒ p) ⇒ disj p p ⇒ disj p p) := by
  obtain ⟨f, q, h⟩ := tower_spec n
  refine ⟨⟨fun d => ?_, fun d => ?_⟩, (own_linear supplyO f f f).2.2 (.inl ⟨by omega, by omega, by omega⟩)⟩
  · have := own_two d; simp only [inner, hi] at this h; omega
  · have := own_two d; simp only [inner, hi] at this h; omega
end M2.SectionB.Hist

#print axioms M2.SectionB.Hist.dep_apply
#print axioms M2.SectionB.Hist.lev_apply
#print axioms M2.SectionB.Hist.dep_go
#print axioms M2.SectionB.Hist.dep_sink
#print axioms M2.SectionB.Hist.dep_inner
#print axioms M2.SectionB.Hist.lev_go
#print axioms M2.SectionB.Hist.lev_sink
#print axioms M2.SectionB.Hist.lev_low
#print axioms M2.SectionB.Hist.plain_dep
#print axioms M2.SectionB.Hist.flat_dep
#print axioms M2.SectionB.Hist.prac_two
#print axioms M2.SectionB.Hist.stuck_body
#print axioms M2.SectionB.Hist.stuck_uses
#print axioms M2.SectionB.Hist.stuck_apt
#print axioms M2.SectionB.Hist.stuck_inner
#print axioms M2.SectionB.Hist.prac_not_fl
#print axioms M2.SectionB.Hist.ap_not_enough
#print axioms M2.SectionB.Hist.same_apply
#print axioms M2.SectionB.Hist.same_sink
#print axioms M2.SectionB.Hist.few_form_all
#print axioms M2.SectionB.Hist.same_none
#print axioms M2.SectionB.Hist.no_least_all
#print axioms M2.SectionB.Hist.none_least_all
#print axioms M2.SectionB.Hist.hi_apply
#print axioms M2.SectionB.Hist.hi_go
#print axioms M2.SectionB.Hist.hi_sink
#print axioms M2.SectionB.Hist.hi_low
#print axioms M2.SectionB.Hist.hi_91
#print axioms M2.SectionB.Hist.own_two
#print axioms M2.SectionB.Hist.tower_spec
#print axioms M2.SectionB.Hist.own_three
