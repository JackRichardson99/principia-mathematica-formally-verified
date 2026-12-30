import Research.M3.Frames
import Research.M3.Star13Sufficiency
import Research.M3.Minimal
/-
CC-079 · The twenty-five propositions of ∗13 in the historical calculus.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

Six ask for nothing (∗13·1, ·15, ·17, ·18, ·19, ·3). Seven are ∗13·16 in other
words (∗13·11, ·16, ·171, ·172, ·181, ·182, ·183). Twelve are ∗13·101 in other
words (∗13·101, ·12, ·13, ·14, ·191, ·192, ·193, ·194, ·195, ·196, ·21, ·22).
Here that classification is proved again for `HTrace`, for *any* closed theory of
the historical calculus (`six`, `seven`, `twelve`, `twelve_two`), and then what
each choice of axioms supplies:

* strict comprehension gives ∗13·16 (`strict_symm`); without comprehension the
  function-letter form of reducibility does not (`letters_not_symm`), the
  expression form does (`expressions_symm`);
* ∗12·1 for expressions gives ∗13·101 at every expression, with no comprehension
  assumed (`expressions_subs`);
* ∗12·1 for function letters gives it at letters (`letters_subs`) and not at the
  expression f(x̂, c) (`letters_not_subs`);
* ∗13·101 for all expressions does not give ∗12·1 back
  (`subs_not_reducibility`).

The derivations in `Star13`, `Star13Complete` and `Star13Sufficiency` name
functions of non-predicative type and so do not pass over as they stand. The
seven do, by `logic_conservative`. The twelve are proved valid in every structure of
the theory; that they are *derivable* is the completeness theorem of
`Structures`, a proved theorem and not an identification of the two notions.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}

/-! ## 1. Identity in a structure -/

variable {M : Str}

theorem tru_away {σ σ' : Nat → M.D} {p : RF} : ∀ {ρ : Nat → M.D}, (∀ y, mentions y p → σ y = σ' y) → (M.tru σ p ρ ↔ M.tru σ' p ρ) := by
  induction p with
  | atom t =>
    intro ρ h
    have : ∀ t : T, (∀ y, FV y t → σ y = σ' y) → M.val σ ρ t = M.val σ' ρ t := by
      intro t; induction t with
      | free y => exact fun h => h y rfl
      | bound => exact fun _ => rfl
      | app f u ih jh => intro h; show M.app _ _ = M.app _ _; rw [ih fun y m => h y (.inl m), jh fun y m => h y (.inr m)]
      | all => exact fun _ => rfl
    show M.tr _ ↔ M.tr _
    rw [this t h]
  | neg _ ih => exact fun h => not_congr (ih h)
  | disj _ _ ih jh => exact fun h => or_congr (ih fun y m => h y (.inl m)) (jh fun y m => h y (.inr m))
  | bind k a p ih => cases k with
    | univ => exact fun h => forall_congr' fun v => imp_congr .rfl (ih h)
    | exist => exact fun h => exists_congr fun v => and_congr .rfl (ih h)
theorem tru_imp (σ ρ : Nat → M.D) (p r : RF) : M.tru σ (.imp p r) ρ ↔ (M.tru σ p ρ → M.tru σ r ρ) := by
  show ¬ M.tru σ p ρ ∨ M.tru σ r ρ ↔ _
  by_cases h : M.tru σ p ρ <;> simp [h]
theorem tru_conj (σ ρ : Nat → M.D) (p r : RF) : M.tru σ (.conj p r) ρ ↔ (M.tru σ p ρ ∧ M.tru σ r ρ) := by
  show ¬ (¬ M.tru σ p ρ ∨ ¬ M.tru σ r ρ) ↔ _
  by_cases h : M.tru σ p ρ <;> by_cases k : M.tru σ r ρ <;> simp [h, k]

/-- Agreement in predicative functions: the sense of ∗13·01. -/
def Str.same (M : Str) (a : RTy) (u v : M.D) : Prop := ∀ φ, M.S (one a (order a + 1)) φ → M.tr (M.app φ u) → M.tr (M.app φ v)
theorem tru_identT (σ ρ : Nat → M.D) (s t : T) : M.tru σ (identT a s t) ρ ↔ M.same a (M.val σ ρ s) (M.val σ ρ t) :=
  forall_congr' fun φ => imp_congr .rfl ((tru_imp _ _ _ _).trans (by
    show (M.tr (M.app φ (M.val σ (scons φ ρ) (liftT s))) → M.tr (M.app φ (M.val σ (scons φ ρ) (liftT t)))) ↔ _
    rw [show M.val σ (scons φ ρ) (liftT s) = M.val σ ρ s from val_ren fun _ => rfl, show M.val σ (scons φ ρ) (liftT t) = M.val σ ρ t from val_ren fun _ => rfl]))
theorem same_refl (u : M.D) : M.same a u u := fun _ _ => id

/-! ## 2. The propositions, and what each class amounts to -/

abbrev symF (a : RTy) (x y : Nat) : RF := .imp (ident' a x y) (ident' a y x)
/-- ∗13·16 and ∗13·101 in a theory of the historical calculus. -/
abbrev HSymm (G : RCtx) (Ax : RF → Prop) (a : RTy) : Prop := ∀ {x y : Nat}, G x = some a → G y = some a → HTrace G Ax (symF a x y)
abbrev HSubs (G : RCtx) (Ax : RF → Prop) (a : RTy) (p : RF) : Prop := ∀ {x y : Nat}, G x = some a → G y = some a → HTrace G Ax (sub101 a p x y)

theorem pb_ident (pa : Predicative a) (s t : T) : PBound (identT a s t) := ⟨pred_one pa, trivial, trivial⟩
theorem pb_rat {p : RF} (h : PBound p) (x : Nat) : PBound (rat x p) := pbound_apply h

/-- From a derivation with all apparent variables to one with predicative ones. -/
theorem to_h (rich : Rich G) (cl : Closed Predicative G Ax) {u : RF} (hG : WFC G) (d : RTrace G Ax u) (b : PBound u) : HTrace G Ax u :=
  have o := trace_ok hG (fun w h => (qtyped_predicative.mp (cl.ok w h)).1) d
  qtrace_predicative.mp (conservative (fun a h => rich a (predicative_wf a h)) cl (qtyped_predicative.mpr ⟨o, b⟩) ((qtrace_wf hG).mpr d))
theorem of_h {u : RF} (d : HTrace G Ax u) : RTrace G Ax u := d.toR fun _ => .ax
/-- Truth in the structures of a closed theory is derivability in it. -/
theorem h_valid (rich : Rich G) (cl : Closed Predicative G Ax) {u : RF} (o : Ok G u) (b : PBound u)
    (v : ∀ M : Str, (∀ w, HTrace G Ax w → M.Valid G w) → M.Valid G u) : HTrace G Ax u :=
  qtrace_predicative.mp (complete (fun a h => rich a (predicative_wf a h)) cl (qtyped_predicative.mpr ⟨o, b⟩)
    fun M h => v M fun _ d => s_sound h (qtrace_predicative.mpr d))
theorem none_closed (G : RCtx) : Closed Predicative G None' := ⟨fun _ h => h.elim, fun _ h => h.elim⟩
theorem h_none {u : RF} (d : HTrace G None' u) : HTrace G Ax u := d.mono fun _ h => h.elim

section Classes
variable (hG : WFC G) (rich : Rich G) (pa : Predicative a)
include hG rich pa

/-- **The six.** No axiom. -/
theorem six {x y z f : Nat} (hx : G x = some a) (hy : G y = some a) (hz : G z = some a) (hf : G f = some (one a (order a + 1)))
    {p : RF} (tp : RTyped G (rpush a rnil) p) (pp : PBound p) :
    HTrace G None' (sub101 a (.atom (app (free f) (bound 0))) x y) ∧ HTrace G None' (ident' a x x) ∧
    HTrace G None' (.imp (.conj (ident' a x y) (ident' a y z)) (ident' a x z)) ∧
    HTrace G None' (.imp (.conj (ident' a x y) (.neg (ident' a x z))) (.neg (ident' a y z))) ∧
    HTrace G None' (.ex a (identT a (bound 0) (free x))) ∧
    HTrace G None' (.imp (.disj (rat y p) (.neg (rat y p))) (.iff (.disj (rat x p) (.neg (rat x p))) (.disj (ident' a x y) (.neg (ident' a x y))))) := by
  have wa := predicative_wf a pa
  have hp := rich _ (pred_wf wa)
  have k := fun s t => pb_ident pa s t
  have n := none_closed G
  have q := fun x => pb_rat pp x
  exact ⟨to_h rich n hG (star13_101_predicative wa hx hy hf) ⟨k _ _, trivial, trivial⟩, to_h rich n hG (star13_15 hp hx) (k _ _),
    to_h rich n hG (star13_17 wa hp hx hy hz) ⟨⟨k _ _, k _ _⟩, k _ _⟩, to_h rich n hG (star13_18 wa hp hx hy hz) ⟨⟨k _ _, k _ _⟩, k _ _⟩,
    to_h rich n hG (star13_19 wa hp hx) ⟨pa, k _ _⟩,
    to_h rich n hG (star13_3 wa tp hx hy) ⟨⟨q _, q _⟩, ⟨⟨q _, q _⟩, k _ _, k _ _⟩, ⟨k _ _, k _ _⟩, q _, q _⟩⟩

variable (cl : Closed Predicative G Ax)
include cl

/-- **The seven** from ∗13·16. -/
theorem seven (s : HSymm G Ax a) {x y z : Nat} (hx : G x = some a) (hy : G y = some a) (hz : G z = some a) :
    HTrace G Ax (.iff (ident' a x y) (agree a x y)) ∧ HTrace G Ax (.iff (ident' a x y) (ident' a y x)) ∧
    HTrace G Ax (.imp (.conj (ident' a x y) (ident' a x z)) (ident' a y z)) ∧
    HTrace G Ax (.imp (.conj (ident' a y x) (ident' a z x)) (ident' a y z)) ∧
    HTrace G Ax (.imp (.conj (ident' a x y) (.neg (ident' a y z))) (.neg (ident' a x z))) ∧
    HTrace G Ax (.imp (ident' a x y) (.iff (ident' a z x) (ident' a z y))) ∧
    HTrace G Ax (.iff (ident' a x y) (.all a (.iff (identT a (bound 0) (free x)) (identT a (bound 0) (free y))))) := by
  have wa := predicative_wf a pa
  have hp := rich _ (pred_wf wa)
  have sa := rich _ wa
  have k := fun s t => pb_ident pa s t
  have s' : Symm G Ax a := fun h1 h2 => of_h (s h1 h2)
  have po := pred_one pa
  exact ⟨to_h rich cl hG (star13_11_sym wa hp s' hx hy) ⟨⟨k _ _, po, ⟨trivial, trivial⟩, trivial, trivial⟩, ⟨po, ⟨trivial, trivial⟩, trivial, trivial⟩, k _ _⟩,
    to_h rich cl hG (iff_mk (identT_ok wa (.var hx) (.var hy)) (identT_ok wa (.var hy) (.var hx)) (s' hx hy) (s' hy hx)) ⟨⟨k _ _, k _ _⟩, k _ _, k _ _⟩,
    to_h rich cl hG (star13_171_sym wa hp s' hx hy hz) ⟨⟨k _ _, k _ _⟩, k _ _⟩, to_h rich cl hG (star13_172_sym wa hp s' hx hy hz) ⟨⟨k _ _, k _ _⟩, k _ _⟩,
    to_h rich cl hG (star13_181_sym wa hp s' hx hy hz) ⟨⟨k _ _, k _ _⟩, k _ _⟩, to_h rich cl hG (star13_182_sym wa hp s' hx hy hz) ⟨k _ _, ⟨k _ _, k _ _⟩, k _ _, k _ _⟩,
    to_h rich cl hG (star13_183_sym wa hp s' sa hx hy) ⟨⟨k _ _, pa, ⟨k _ _, k _ _⟩, k _ _, k _ _⟩, ⟨pa, ⟨k _ _, k _ _⟩, k _ _, k _ _⟩, k _ _⟩⟩
/-- **Each of the seven gives ∗13·16** back, with no axiom of its own. -/
theorem seven_back {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    (HTrace G Ax (.iff (ident' a x y) (agree a x y)) → HTrace G Ax (symF a x y)) ∧
    (HTrace G Ax (.imp (.conj (ident' a x y) (ident' a x x)) (ident' a y x)) → HTrace G Ax (symF a x y)) ∧
    (HTrace G Ax (.imp (.conj (ident' a y y) (ident' a x y)) (ident' a y x)) → HTrace G Ax (symF a x y)) ∧
    (HTrace G Ax (.imp (.conj (ident' a x y) (.neg (ident' a y x))) (.neg (ident' a x x))) → HTrace G Ax (symF a x y)) ∧
    (HTrace G Ax (.imp (ident' a x y) (.iff (ident' a y x) (ident' a y y))) → HTrace G Ax (symF a x y)) ∧
    (HTrace G Ax (.iff (ident' a x y) (same a x y)) → HTrace G Ax (symF a x y)) := by
  have wa := predicative_wf a pa
  have hp := rich _ (pred_wf wa)
  have b : PBound (symF a x y) := ⟨pb_ident pa _ _, pb_ident pa _ _⟩
  exact ⟨fun d => to_h rich cl hG (sym_of_11 wa hp hx hy (of_h d)) b, fun d => to_h rich cl hG (sym_of_171 wa hp hx hy (of_h d)) b,
    fun d => to_h rich cl hG (sym_of_172 wa hp hx hy (of_h d)) b, fun d => to_h rich cl hG (sym_of_181 wa hp hx hy (of_h d)) b,
    fun d => to_h rich cl hG (sym_of_182 wa hp hx hy (of_h d)) b, fun d => to_h rich cl hG (sym_of_183 wa hp hx hy (of_h d)) b⟩

omit hG cl in
/-- ∗13·16 and ∗13·101 in a structure of the theory. -/
theorem symm_sem (s : HSymm G Ax a) (v : ∀ w, HTrace G Ax w → M.Valid G w) {σ : Nat → M.D} (m : M.Mod G σ) (ρ : Nat → M.D) {u w : M.D} (hu : M.S a u) (hw : M.S a w)
    (h : M.same a u w) : M.same a w u := by
  have wa := predicative_wf a pa
  obtain ⟨x, _, hx⟩ := rich a wa 0
  obtain ⟨y, y1, hy⟩ := rich a wa (x+1)
  have m1 := mod_update (mod_update m hx hu) hy hw
  have e := (tru_imp _ ρ _ _).mp (v _ (s hx hy) _ m1 ρ)
  rw [tru_identT, tru_identT] at e
  simpa [Str.val, show x ≠ y by omega] using e (by simpa [Str.val, show x ≠ y by omega] using h)
omit hG cl in
theorem subs_sem {p : RF} (s : HSubs G Ax a p) (v : ∀ w, HTrace G Ax w → M.Valid G w) {σ : Nat → M.D} (m : M.Mod G σ) (ρ : Nat → M.D) {u w : M.D} (hu : M.S a u) (hw : M.S a w)
    (h : M.same a u w) : M.tru σ p (scons u ρ) → M.tru σ p (scons w ρ) := by
  have wa := predicative_wf a pa
  obtain ⟨x, x1, hx⟩ := rich a wa (top p)
  obtain ⟨y, y1, hy⟩ := rich a wa (x+1)
  have m1 := mod_update (mod_update m hx hu) hy hw
  have e := (tru_imp _ ρ _ _).mp (v _ (s hx hy) _ m1 ρ)
  rw [tru_identT, tru_imp, tru_open, tru_open] at e
  have e := e (by simpa [Str.val, show x ≠ y by omega] using h)
  have aw : ∀ {r : Nat → M.D}, M.tru (fun i => if i = y then w else if i = x then u else σ i) p r ↔ M.tru σ p r := tru_away fun z hz => by
    have : z ≠ y ∧ z ≠ x := ⟨fun q => top_fresh (y := y) (by omega) (q ▸ hz), fun q => top_fresh (y := x) (by omega) (q ▸ hz)⟩
    simp [this]
  rw [aw, aw] at e
  simpa [show x ≠ y by omega] using e

/-- **The twelve, one variable**, from ∗13·16 and ∗13·101 at p. -/
theorem twelve (s : HSymm G Ax a) {p : RF} (tp : RTyped G (rpush a rnil) p) (pp : PBound p) (r : HSubs G Ax a p) {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    HTrace G Ax (.imp (ident' a x y) (.iff (rat x p) (rat y p))) ∧
    HTrace G Ax (.imp (.conj (rat x p) (ident' a x y)) (rat y p)) ∧
    HTrace G Ax (.imp (.conj (rat x p) (.neg (rat y p))) (.neg (ident' a x y))) ∧
    HTrace G Ax (.iff (.all a (.imp (identT a (bound 0) (free x)) p)) (rat x p)) ∧
    HTrace G Ax (.iff (.ex a (body192 a x p)) (rat x p)) ∧
    HTrace G Ax (.iff (.conj (rat x p) (ident' a x y)) (.conj (rat y p) (ident' a x y))) ∧
    HTrace G Ax (.iff (.conj (rat x p) (ident' a x y)) (.conj (.conj (rat x p) (rat y p)) (ident' a x y))) ∧
    HTrace G Ax (.iff (.ex a (.conj (identT a (bound 0) (free x)) p)) (rat x p)) ∧
    HTrace G Ax (.iff (.neg (rat x p)) (.all a (.imp p (.neg (identT a (bound 0) (free x)))))) := by
  have wa := predicative_wf a pa
  have k := fun s t => pb_ident pa s t
  have q := fun x => pb_rat pp x
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := second_class rich wa tp hx hy
  have ok : ∀ {u}, RTrace G (ThS G) u → Ok G u := trace_ok hG fun w h => h.elim (fun h => theory_ok hG h) fun h => by
    cases h with | mk wa hx hy hz => exact ⟨identT_ok wa (.var hx) (.var hy), ⟨_, .ap (.var hz) (.var hx)⟩, _, .ap (.var hz) (.var hy)⟩
  have go : ∀ {u}, RTrace G (ThS G) u → PBound u → (∀ M : Str, (∀ w, HTrace G Ax w → M.Valid G w) → M.Valid G u) → HTrace G Ax u := fun d => h_valid rich cl (ok d)
  refine ⟨go o1 ⟨k _ _, ⟨q _, q _⟩, q _, q _⟩ ?_, go o2 ⟨⟨q _, k _ _⟩, q _⟩ ?_, go o3 ⟨⟨q _, q _⟩, k _ _⟩ ?_,
    go o4 ⟨⟨⟨pa, k _ _, pp⟩, q _⟩, q _, pa, k _ _, pp⟩ ?_, go o5 ⟨⟨⟨pa, ⟨pa, ⟨k _ _, k _ _⟩, k _ _, k _ _⟩, pp⟩, q _⟩, q _, pa, ⟨pa, ⟨k _ _, k _ _⟩, k _ _, k _ _⟩, pp⟩ ?_,
    go o6 ⟨⟨⟨q _, k _ _⟩, q _, k _ _⟩, ⟨q _, k _ _⟩, q _, k _ _⟩ ?_, go o7 ⟨⟨⟨q _, k _ _⟩, ⟨q _, q _⟩, k _ _⟩, ⟨⟨q _, q _⟩, k _ _⟩, q _, k _ _⟩ ?_,
    go o8 ⟨⟨⟨pa, k _ _, pp⟩, q _⟩, q _, pa, k _ _, pp⟩ ?_, go o9 ⟨⟨q _, pa, pp, k _ _⟩, ⟨pa, pp, k _ _⟩, q _⟩ ?_⟩ <;>
  intro M v σ m ρ <;>
  have hx' := m x a hx <;> have hy' := m y a hy <;>
  have S : ∀ {u w : M.D}, M.S a u → M.S a w → M.same a u w → M.same a w u := (fun h1 h2 => symm_sem rich pa s v m ρ h1 h2) <;>
  have R : ∀ {u w : M.D}, M.S a u → M.S a w → M.same a u w → M.tru σ p (scons u ρ) → M.tru σ p (scons w ρ) := (fun h1 h2 => subs_sem rich pa r v m ρ h1 h2)
  · refine (tru_imp _ _ _ _).mpr fun h => ?_
    rw [tru_identT] at h; rw [tru_iff, tru_open, tru_open]
    exact ⟨R hx' hy' h, R hy' hx' (S hx' hy' h)⟩
  · refine (tru_imp _ _ _ _).mpr fun h => ?_
    rw [tru_conj, tru_identT, tru_open] at h; rw [tru_open]
    exact R hx' hy' h.2 h.1
  · refine (tru_imp _ _ _ _).mpr fun h => ?_
    rw [tru_conj, tru_open] at h
    show ¬ M.tru σ (ident' a x y) ρ
    rw [tru_identT]
    exact fun e => h.2 ((tru_open _ _ _ _).mpr (R hx' hy' e h.1))
  · rw [tru_iff, tru_open]
    constructor
    · intro h; exact (tru_imp _ _ _ _).mp (h _ hx') ((tru_identT _ _ _ _).mpr (same_refl _))
    · exact fun h u hu => (tru_imp _ _ _ _).mpr fun e => R hx' hu (S hu hx' ((tru_identT _ _ _ _).mp e)) h
  · rw [tru_iff, tru_open]
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨h, k⟩ := (tru_conj _ _ _ _).mp h
      have e := (tru_iff _ _ _ _).mp (h u hu)
      rw [tru_identT, tru_identT] at e
      exact R hu hx' (e.mpr (same_refl _)) k
    · refine fun h => ⟨_, hx', (tru_conj _ _ _ _).mpr ⟨fun w _ => ?_, h⟩⟩
      rw [tru_iff, tru_identT, tru_identT]; exact .rfl
  · rw [tru_iff, tru_conj, tru_conj, tru_open, tru_open, tru_identT]
    exact ⟨fun h => ⟨R hx' hy' h.2 h.1, h.2⟩, fun h => ⟨R hy' hx' (S hx' hy' h.2) h.1, h.2⟩⟩
  · rw [tru_iff, tru_conj, tru_conj, tru_conj, tru_open, tru_open, tru_identT]
    exact ⟨fun h => ⟨⟨h.1, R hx' hy' h.2 h.1⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  · rw [tru_iff, tru_open]
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨h, k⟩ := (tru_conj _ _ _ _).mp h
      exact R hu hx' ((tru_identT _ _ _ _).mp h) k
    · exact fun h => ⟨_, hx', (tru_conj _ _ _ _).mpr ⟨(tru_identT _ _ _ _).mpr (same_refl _), h⟩⟩
  · rw [tru_iff]
    show (¬ M.tru σ (rat x p) ρ) ↔ _
    rw [tru_open]
    constructor
    · exact fun h u hu => (tru_imp _ _ _ _).mpr fun k e => h (R hu hx' ((tru_identT _ _ _ _).mp e) k)
    · exact fun h k => (tru_imp _ _ _ _).mp (h _ hx') k ((tru_identT _ _ _ _).mpr (same_refl _))
/-- Each of the twelve gives ∗13·101 at p back; ∗13·191 and ∗13·192 with ∗13·16. -/
theorem twelve_back (s : HSymm G Ax a) {p : RF} (tp : RTyped G (rpush a rnil) p) (pp : PBound p) {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    (HTrace G Ax (.imp (ident' a x y) (.iff (rat x p) (rat y p))) → HTrace G Ax (sub101 a p x y)) ∧
    (HTrace G Ax (.imp (.conj (rat x p) (ident' a x y)) (rat y p)) → HTrace G Ax (sub101 a p x y)) ∧
    (HTrace G Ax (.imp (.conj (rat x p) (.neg (rat y p))) (.neg (ident' a x y))) → HTrace G Ax (sub101 a p x y)) ∧
    (HTrace G Ax (.iff (.all a (.imp (identT a (bound 0) (free x)) p)) (rat x p)) → HTrace G Ax (sub101 a p x y)) ∧
    (HTrace G Ax (.iff (.ex a (body192 a y p)) (rat y p)) → HTrace G Ax (sub101 a p x y)) ∧
    (HTrace G Ax (.iff (.conj (rat x p) (ident' a x y)) (.conj (rat y p) (ident' a x y))) → HTrace G Ax (sub101 a p x y)) ∧
    (HTrace G Ax (.iff (.conj (rat x p) (ident' a x y)) (.conj (.conj (rat x p) (rat y p)) (ident' a x y))) → HTrace G Ax (sub101 a p x y)) ∧
    (HTrace G Ax (.iff (.ex a (.conj (identT a (bound 0) (free y)) p)) (rat y p)) → HTrace G Ax (sub101 a p x y)) ∧
    (HTrace G Ax (.iff (.neg (rat y p)) (.all a (.imp p (.neg (identT a (bound 0) (free y)))))) → HTrace G Ax (sub101 a p x y)) := by
  have wa := predicative_wf a pa
  have hp := rich _ (pred_wf wa)
  have sa := rich _ wa
  have s' : Symm G Ax a := fun h1 h2 => of_h (s h1 h2)
  have b : PBound (sub101 a p x y) := ⟨pb_ident pa _ _, pb_rat pp x, pb_rat pp y⟩
  exact ⟨fun d => to_h rich cl hG (subst_of_12 wa tp hx hy (of_h d)) b, fun d => to_h rich cl hG (subst_of_13 wa tp hx hy (of_h d)) b,
    fun d => to_h rich cl hG (subst_of_14 wa tp hx hy (of_h d)) b, fun d => to_h rich cl hG (subst_of_191 wa tp hx hy (s' hx hy) (of_h d)) b,
    fun d => to_h rich cl hG (subst_of_192 wa tp hx hy (star13_183_sym wa hp s' sa hy hx) (s' hx hy) (of_h d)) b, fun d => to_h rich cl hG (subst_of_193 wa tp hx hy (of_h d)) b,
    fun d => to_h rich cl hG (subst_of_194 wa tp hx hy (of_h d)) b, fun d => to_h rich cl hG (subst_of_195 wa tp hx hy (of_h d)) b,
    fun d => to_h rich cl hG (subst_of_196 wa tp hx hy (of_h d)) b⟩

omit hG cl in
/-- Replacement in both places of a formula with two loose variables. -/
theorem subs_two_sem (pb : Predicative b) {p : RF}
    (r1 : ∀ w, G w = some b → HSubs G Ax a (rat w p)) (r2 : ∀ z, G z = some a → HSubs G Ax b (rapply (under (openA (free z))) p))
    (v : ∀ w, HTrace G Ax w → M.Valid G w) {σ : Nat → M.D} (m : M.Mod G σ) (ρ : Nat → M.D) {u u' w w' : M.D} (hu : M.S a u) (hu' : M.S a u') (hw : M.S b w) (hw' : M.S b w')
    (e1 : M.same a u u') (e2 : M.same b w w') (h : M.tru σ p (scons w (scons u ρ))) : M.tru σ p (scons w' (scons u' ρ)) := by
  have wa := predicative_wf a pa; have wb := predicative_wf b pb
  obtain ⟨n, n1, hn⟩ := rich b wb (top p)
  have fn : ¬ mentions n p := top_fresh (by omega)
  have aw : ∀ {t : M.D} {r : Nat → M.D}, M.tru (fun i => if i = n then t else σ i) p r ↔ M.tru σ p r := tru_away fun z hz => by
    have : z ≠ n := fun q => fn (q ▸ hz)
    simp [this]
  have h1 := subs_sem rich pa (r1 n hn) v (mod_update m hn hw) ρ hu hu' e1
  rw [tru_open, tru_open, aw, aw] at h1
  simp only [ite_true] at h1
  have h1 := h1 h
  obtain ⟨n, n1, hn⟩ := rich a wa (top p)
  have fn : ¬ mentions n p := top_fresh (by omega)
  have aw : ∀ {t : M.D} {r : Nat → M.D}, M.tru (fun i => if i = n then t else σ i) p r ↔ M.tru σ p r := tru_away fun z hz => by
    have : z ≠ n := fun q => fn (q ▸ hz)
    simp [this]
  have slot : ∀ {t : M.D} {σ' : Nat → M.D}, M.tru σ' (rapply (under (openA (free n))) p) (scons t ρ) ↔ M.tru σ' p (scons t (scons (σ' n) ρ)) := fun {t σ'} =>
    tru_apply (SRep.under ⟨fun _ => rfl, fun i => by cases i <;> rfl⟩ t)
  have h2 := subs_sem rich pb (r2 n hn) v (mod_update m hn hu') ρ hw hw' e2
  rw [slot, slot, aw, aw] at h2
  simp only [ite_true] at h2
  exact h2 h1
/-- **∗13·21 and ∗13·22**, from ∗13·16 and ∗13·101 in each place. -/
theorem twelve_two (pb : Predicative b) (sa : HSymm G Ax a) (sb : HSymm G Ax b) {p : RF} (tp : RTyped G (rpush b (rpush a rnil)) p) (pp : PBound p)
    (r1 : ∀ w, G w = some b → HSubs G Ax a (rat w p)) (r2 : ∀ z, G z = some a → HSubs G Ax b (rapply (under (openA (free z))) p))
    {x y : Nat} (hx : G x = some a) (hy : G y = some b) :
    HTrace G Ax (.iff (.all a (.all b (.imp (at2 a b x y) p))) (rat2 x y p)) ∧
    HTrace G Ax (.iff (.ex a (.ex b (.conj (at2 a b x y) p))) (rat2 x y p)) := by
  have wa := predicative_wf a pa; have wb := predicative_wf b pb
  obtain ⟨o1, o2⟩ := second_class_two rich wa wb tp hx hy
  have ok : ∀ {u}, RTrace G (ThS G) u → Ok G u := trace_ok hG fun w h => h.elim (fun h => (theory_ok hG h)) fun h => by
    cases h with | mk wa hx hy hz => exact ⟨identT_ok wa (.var hx) (.var hy), ⟨_, .ap (.var hz) (.var hx)⟩, _, .ap (.var hz) (.var hy)⟩
  have q : PBound (rat2 x y p) := pbound_apply (pbound_apply pp)
  have at' : PBound (at2 a b x y) := ⟨pb_ident pa _ _, pb_ident pb _ _⟩
  have key := fun (M : Str) v σ m ρ => fun {u u' w w'} => subs_two_sem (M := M) (σ := σ) (u := u) (u' := u') (w := w) (w' := w') rich pa pb r1 r2 v m ρ
  have two : ∀ M : Str, ∀ σ ρ, M.tru σ (rat2 x y p) ρ ↔ M.tru σ p (scons (σ y) (scons (σ x) ρ)) := fun M σ ρ => by
    rw [← open_swap, tru_open, tru_open]
  have at2' : ∀ M : Str, ∀ σ ρ u w, M.tru σ (at2 a b x y) (scons w (scons u ρ)) ↔ (M.same a u (σ x) ∧ M.same b w (σ y)) := fun M σ ρ u w => by
    rw [tru_conj, tru_identT, tru_identT]; exact .rfl
  refine ⟨h_valid rich cl (ok o1) ⟨⟨⟨pa, pb, at', pp⟩, q⟩, q, pa, pb, at', pp⟩ fun M v σ m ρ => ?_, h_valid rich cl (ok o2) ⟨⟨⟨pa, pb, at', pp⟩, q⟩, q, pa, pb, at', pp⟩ fun M v σ m ρ => ?_⟩
  · rw [tru_iff, two]
    constructor
    · exact fun h => (tru_imp _ _ _ _).mp (h _ (m x a hx) _ (m y b hy)) ((at2' M _ _ _ _).mpr ⟨same_refl _, same_refl _⟩)
    · intro h u hu w hw
      refine (tru_imp _ _ _ _).mpr fun e => ?_
      obtain ⟨e1, e2⟩ := (at2' M _ _ _ _).mp e
      exact key M v σ m ρ (m x a hx) hu (m y b hy) hw (symm_sem rich pa sa v m ρ hu (m x a hx) e1) (symm_sem rich pb sb v m ρ hw (m y b hy) e2) h
  · rw [tru_iff, two]
    constructor
    · rintro ⟨u, hu, w, hw, h⟩
      obtain ⟨e, h⟩ := (tru_conj _ _ _ _).mp h
      obtain ⟨e1, e2⟩ := (at2' M _ _ _ _).mp e
      exact key M v σ m ρ hu (m x a hx) hw (m y b hy) e1 e2 h
    · exact fun h => ⟨_, m x a hx, _, m y b hy, (tru_conj _ _ _ _).mpr ⟨(at2' M _ _ _ _).mpr ⟨same_refl _, same_refl _⟩, h⟩⟩
end Classes

/-! ## 3. What the axioms supply -/

/-- ∗13·16 and ∗13·101 where the function in question has a predicative equivalent. -/
theorem subs_of_comp (hG : WFC G) (rich : Rich G) (pa : Predicative a) (cl : Closed Predicative G Ax) {p : RF} (tp : RTyped G (rpush a rnil) p) (pp : PBound p)
    (c : HTrace G Ax (comp a (order a + 1) p)) : HSubs G Ax a p := fun hx hy =>
  have wa := predicative_wf a pa
  to_h rich cl hG (substitution wa (rich _ (pred_wf wa)) tp (of_h c) hx hy) ⟨pb_ident pa _ _, pb_rat pp _, pb_rat pp _⟩
theorem symm_of_comp (hG : WFC G) (rich : Rich G) (pa : Predicative a) (cl : Closed Predicative G Ax)
    (c : ∀ f, G f = some (one a (order a + 1)) → HTrace G Ax (comp a (order a + 1) (.neg (.atom (app (free f) (bound 0)))))) : HSymm G Ax a := by
  intro x y hx hy
  have wa := predicative_wf a pa
  obtain ⟨f, f1, hf⟩ := rich _ (pred_wf wa) (x+y+1)
  have n : x ≠ f ∧ y ≠ f := ⟨by omega, by omega⟩
  have oI : Ok G (ident' a x y) := identT_ok wa (.var hx) (.var hy)
  have oJ : Ok G (ident' a y x) := identT_ok wa (.var hy) (.var hx)
  have fx : Ok G (.atom (app (free f) (free x))) := ⟨_, .ap (.var hf) (.var hx)⟩
  have fy : Ok G (.atom (app (free f) (free y))) := ⟨_, .ap (.var hf) (.var hy)⟩
  have s := substitution wa (rich _ (pred_wf wa)) (p := .neg (.atom (app (free f) (bound 0)))) ⟨_, .ap (.var hf) (.idx rfl)⟩ (of_h (c f hf)) hx hy
  refine to_h rich cl hG (gen_imp (u := .imp (.atom (app (bound 0) (free y))) (.atom (app (bound 0) (free x)))) hf (pred_wf wa) oI oJ.2
    (by simp [mentions, FV, liftT, ren, n]) (by simp [mentions, FV, n]) ?_) ⟨pb_ident pa _ _, pb_ident pa _ _⟩
  exact .mp s (tautL [ident' a x y, .atom (app (free f) (free x)), .atom (app (free f) (free y))]
    (.i (.i (.v 0) (.i (.n (.v 1)) (.n (.v 2)))) (.i (.v 0) (.i (.v 2) (.v 1)))) (by oks) oI (by table))

theorem pa_one (pa : Predicative a) : PredicativeA (.cons a .nil) := ⟨pa, trivial⟩
theorem comp_one (p : RF) : comp a (order a + 1) p = compN (.cons a .nil) (maxOrder (.cons a .nil) + 1) p := by
  rw [show maxOrder (.cons a .nil) = order a from Nat.max_eq_left (Nat.zero_le _)]; rfl

/-- Strict comprehension gives ∗13·16, at every predicative type. -/
theorem strict_symm (hG : WFC G) (rich : Rich G) (pa : Predicative a) {r : RedMode} {ks : List Nat} : HSymm G (Hist G .strict r ks) a :=
  symm_of_comp hG rich pa (hist_closed hG _ _ _) fun f hf => by
    rw [comp_one]
    refine .ax (.inl (.mk (as := .cons a .nil) ⟨⟨predicativeA_wf _ (pa_one pa), Nat.lt_succ_self _⟩, ⟨_, .ap (.var hf) (.idx rfl)⟩, ?_⟩ (pa_one pa) trivial))
    show max (look G f) (order a) ≤ max (order a) 0 + 1
    simp only [look, hf]; show max (order a + 1) (order a) ≤ _; omega
theorem order_symm (hG : WFC G) (rich : Rich G) (pa : Predicative a) {r : RedMode} {ks : List Nat} : HSymm G (Hist G .order r ks) a := fun hx hy =>
  (strict_symm hG rich pa hx hy).mono fun _ h => .ax (hist_strict_order h)
/-- **∗12·1 for expressions gives ∗13·101 at every expression**, comprehension or not. -/
theorem expressions_subs (hG : WFC G) (rich : Rich G) (pa : Predicative a) {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) {p : RF} (tp : RTyped G (rpush a rnil) p) (pp : PBound p) :
    HSubs G (Hist G c .expressions ks) a p :=
  subs_of_comp hG rich pa (hist_closed hG _ _ _) tp pp (by rw [comp_one]; exact .ax (.inr ⟨1, k, .mk (as := .cons a .nil) rfl (pa_one pa) tp pp⟩))
/-- … and ∗13·16 as well. -/
theorem expressions_symm (hG : WFC G) (rich : Rich G) (pa : Predicative a) {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) : HSymm G (Hist G c .expressions ks) a :=
  symm_of_comp hG rich pa (hist_closed hG _ _ _) fun f hf => by
    rw [comp_one]; exact .ax (.inr ⟨1, k, .mk (as := .cons a .nil) rfl (pa_one pa) ⟨_, .ap (.var hf) (.idx rfl)⟩ trivial⟩)
/-- ∗12·1 for function letters gives ∗13·101 at function letters: PM's own case,
    "ψ". -/
theorem letters_subs (hG : WFC G) (rich : Rich G) (pa : Predicative a) {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) {f n : Nat} (hf : G f = some (one a n)) :
    HSubs G (Hist G c .letters ks) a (.atom (app (free f) (bound 0))) :=
  subs_of_comp hG rich pa (hist_closed hG _ _ _) (p := .atom (app (free f) (bound 0))) ⟨n, .ap (.var hf) (.idx rfl)⟩ trivial (by
    have e := redN_eq (as := .cons a .nil) (y := f)
    rw [← comp_closed (t := free f) trivial] at e
    rw [comp_one, show RF.atom (app (free f) (bound 0)) = .atom (sp (lenA (.cons a .nil)) (free f)) from rfl, ← e]
    exact .ax (.inr ⟨1, k, .mk (as := .cons a .nil) (n := n) rfl (pa_one pa) hf⟩))

/-- Without comprehension the function-letter form gives no ∗13·16. -/
theorem letters_not_symm {x y : Nat} (hx : G x = some .ind) (hy : G y = some .ind) (ne : x ≠ y) {ks : List Nat} : ¬ HTrace G (Hist G .off .letters ks) (symF .ind x y) := fun d =>
  reducibility_not_symmetry hx hy ne (d.toR (Bx := RedN G) fun _ h => h.elim False.elim fun ⟨_, _, h⟩ => .ax (by cases h with | mk _ _ e => exact .mk e))

/-! ## 4. Function letters are not enough for ∗13·101 at expressions -/

/-- Two individuals, and only properties that hold of both or of neither. -/
def Twins : Frame Bool where
  P := Bool
  Co e := (∃ c, e = fun _ => c) ∨ e = id
  Sm A := A true ↔ A false
  const c := .inl ⟨c, rfl⟩
  neg _ h := not_congr h
  disj _ _ h k := or_congr h k
  triv := .rfl
/-- Classes of individuals of every order are such; relations only at order 1. -/
def twinLv : Args → Nat → Prop
  | .cons _ .nil, _ => True
  | _, n => n ≤ 1
theorem twin_low : ∀ as, ∀ n ≤ 1, twinLv as n
  | .nil, _, h => h
  | .cons _ .nil, _, _ => trivial
  | .cons _ (.cons _ _), _, h => h
theorem twin_red : ∀ u, HRed G 1 u → Holds (FM Twins twinLv) G u := by
  intro u h σ m ρ
  cases h with | @mk as y n l _ hy =>
  obtain ⟨φ, s, e⟩ := m _ _ hy
  refine (redN_sat e ρ).mpr ⟨φ, ?_, coF_refl _ _⟩
  match as, l with
  | .cons _ .nil, _ => exact fun _ => s trivial

/-- **CC-079, the point at which the two readings of ∗12·1 part in ∗13.** With
    strict comprehension and ∗12·1 for function letters, ∗13·101 fails for the
    function f(x̂, c) of a relation of order 2. -/
theorem letters_not_subs {x y c f n : Nat} (hG : WFC G) (hx : G x = some .ind) (hy : G y = some .ind) (hc : G c = some .ind) (hf : G f = some (two .ind .ind n)) (hn : 2 ≤ n)
    (ne : x ≠ y) (cx : c ≠ x) (cy : c ≠ y) : ¬ HTrace G (Hist G .strict .letters [1]) (sub101 .ind (.atom (app (app (free f) (bound 0)) (free c))) x y) := fun d => by
  let S := FM Twins twinLv
  let R : Bool → Bool → Prop := fun a _ => a = true
  have fx : x ≠ f := fun e => by rw [e, hf] at hx; cases hx
  have fy : y ≠ f := fun e => by rw [e, hf] at hy; cases hy
  have fc : c ≠ f := fun e => by rw [e, hf] at hc; cases hc
  obtain ⟨σ0, m0, e0⟩ := fm_assign (d := true) (S := S) (fm_default Twins _ true) hf (v := R) fun h => absurd (show n ≤ 1 from h) (by omega)
  have m := rmod_update (S := S) (a := .ind) (v := true) trivial (rmod_update (S := S) (a := .ind) (v := false) trivial (rmod_update (S := S) (a := .ind) (v := true) trivial m0 hc) hy) hx
  have h := r_sound (S := S) (fun u h => ?_) (d.toR fun _ => .ax) _ m fun _ => none
  · rcases h with h | h
    · refine h ((ident_sat (S := S) (a := .ind) (u := (true : Bool)) (v := (false : Bool)) (by simp [tupdate]) (by simp [tupdate, ne.symm]) _).mpr fun φ hφ k => ?_)
      have := hφ trivial id (.inr rfl)
      exact this.mp k
    · have ev : ∀ z, z ≠ f → ∀ b : Bool, tupdate (tupdate (tupdate σ0 c (some ⟨.ind, true⟩)) y (some ⟨.ind, false⟩)) x (some ⟨.ind, true⟩) z = some ⟨.ind, b⟩ →
          (sat S (tupdate (tupdate (tupdate σ0 c (some ⟨.ind, true⟩)) y (some ⟨.ind, false⟩)) x (some ⟨.ind, true⟩)) (.atom (app (app (free f) (free z)) (free c))) (fun _ => none) ↔ b = true) := fun z _ b hz => by
        show taccepts (tapp (tapp (tupdate _ x _ f) (tupdate _ x _ z)) (tupdate _ x _ c)) ↔ _
        rw [hz]
        simp only [tupdate, fx.symm, fy.symm, fc.symm, cx, cy, ite_false, ite_true, e0]
        rw [show tapp (some ⟨erase (two .ind .ind n), R⟩) (some ⟨.ind, b⟩) = some ⟨.arr .ind .prop, R b⟩ from tapp_same (a := .ind) (b := .arr .ind .prop) R b,
          show tapp (some ⟨.arr .ind .prop, R b⟩) (some ⟨.ind, true⟩) = some ⟨.prop, R b true⟩ from tapp_same (a := .ind) (b := .prop) (R b) true]
        exact .rfl
      rcases h with h | h
      · exact h ((ev x fx true (by simp [tupdate])).mpr rfl)
      · exact absurd ((ev y fy false (by simp [tupdate, ne.symm])).mp h) (by decide)
  · rcases h with h | ⟨k, mk, h⟩
    · exact fm_strict twin_low hG u h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mk; subst mk; exact twin_red u h

/-! ## 5. ∗13·101 for all expressions is weaker than ∗12·1 -/

/-- Every instance of ∗13·101, at any expression. -/
inductive SubE (G : RCtx) : RF → Prop
  | mk {a p x y} : WF a → G x = some a → G y = some a → RTyped G (rpush a rnil) p → SubE G (sub101 a p x y)
theorem ram_subE : ∀ u, SubE G u → Holds Ram G u := by
  rintro _ ⟨wa, hx, hy, tp⟩ σ m ρ
  rename_i a p x y
  obtain ⟨u, _, e1⟩ := m _ _ hx
  obtain ⟨v, _, e2⟩ := m _ _ hy
  refine (not_or_imp_iff .rfl (not_or_imp_iff .rfl .rfl)).mpr fun h => ?_
  have h := (ident_sat e1 e2 ρ).mp h
  have e : u = v := by
    by_cases o : order a = 0
    · have i := order_zero wa o
      subst i
      exact ram_separates h
    · exact (h (fun w => w = u) (fun k => absurd k (by show ¬ order a + 1 ≤ 1; omega)) rfl).symm
  subst e
  rw [sat_open, sat_open, e1, e2]; exact id
/-- **∗13·101 for all expressions, with order comprehension, does not give ∗12·1.** -/
theorem subs_not_reducibility {y n : Nat} (hy : G y = some (one .ind n)) (hn : 2 ≤ n) : ¬ RTrace G (Or' (ThA G) (SubE G)) (pm121 .ind y) := fun d => by
  obtain ⟨σ, m, e⟩ := mon_assign (𝒜 := points) (g := low) (0 : Nat) hy (v := fun x : Nat => x = 0) fun k => absurd k (by show ¬ n ≤ 1; omega)
  have h := r_sound (S := Ram) (fun u h => h.elim (fun h => mon_base u (thA_iff.mp h)) (ram_subE u)) d σ m (fun _ => none)
  obtain ⟨φ, _, e', f, hf, k⟩ := (red_sat m hy _).mp h
  rw [e] at e'
  have eφ := eq_of_heq (Sigma.mk.inj (Option.some.inj e')).2
  subst eφ
  obtain ⟨L, hL, i⟩ := hf (Nat.le_refl 1)
  obtain ⟨N, c⟩ := points_miss L hL
  let f' : Nat → Prop := f
  have at0 : f' 0 := (k (0 : Nat) trivial).mp rfl
  have s : f' 0 = f' (N+1) := i.1 (0 : Nat) (N+1 : Nat) (c N (Nat.le_refl N))
  rw [s] at at0
  exact absurd ((k (N+1 : Nat) trivial).mpr at0 : N + 1 = 0) (by omega)

end M3

#print axioms M3.tru_away
#print axioms M3.tru_imp
#print axioms M3.tru_conj
#print axioms M3.tru_identT
#print axioms M3.same_refl
#print axioms M3.pb_ident
#print axioms M3.pb_rat
#print axioms M3.to_h
#print axioms M3.of_h
#print axioms M3.h_valid
#print axioms M3.none_closed
#print axioms M3.h_none
#print axioms M3.six
#print axioms M3.seven
#print axioms M3.seven_back
#print axioms M3.symm_sem
#print axioms M3.subs_sem
#print axioms M3.twelve
#print axioms M3.twelve_back
#print axioms M3.subs_two_sem
#print axioms M3.twelve_two
#print axioms M3.subs_of_comp
#print axioms M3.symm_of_comp
#print axioms M3.pa_one
#print axioms M3.comp_one
#print axioms M3.strict_symm
#print axioms M3.order_symm
#print axioms M3.expressions_subs
#print axioms M3.expressions_symm
#print axioms M3.letters_subs
#print axioms M3.letters_not_symm
#print axioms M3.twin_low
#print axioms M3.twin_red
#print axioms M3.letters_not_subs
#print axioms M3.ram_subE
#print axioms M3.subs_not_reducibility
