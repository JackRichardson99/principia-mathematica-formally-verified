import Research.M3.Star14Necessity
/-
CC-106 · ∗14·3 and the hierarchy of propositions.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

∗14·3 begins "p ≡ q .⊃_{p,q}. f(p) ≡ f(q)". PM add (p. 194) that propositions cannot be
apparent variables "without the explicit introduction of the hierarchy of propositions
with a reducibility-axiom such as ∗12·1". `star14_3` therefore was a schema over
truth-functions. But the types of M3 contain that hierarchy: a function of *no*
arguments, `.pred .nil n`, is a proposition of order n, it can be a variable, and ∗12·1
for no arguments is "(∃p) . p ≡ X". Two readings of "f(p)" are then possible.

1. f is a formula with a place for a proposition (`put`). Then PM's hypothesis is
   *derivable* for every f, quantifiers included (`ext_put`), and ∗14·3 holds for every
   such f without it (`star14_3_put`). This is stronger than `star14_3`.
2. f is a function letter F, of propositions. A formula X is not a term, so f{X} needs an
   interpretation; the one PM uses for classes is "(∃p) . p ≡ X . F(p)" (`holdsF`). With
   it the scope is indifferent, again without the hypothesis (`star14_3_letter`). The
   hypothesis is needed, and is not derivable whatever is assumed of comprehension and
   reducibility (`extP_not_derivable`), for F(r) and F{r} to agree (`holds_var`). And
   "(∃p) . p ≡ X" (`prop_reducible`), the axiom PM mention, is what makes the
   existential and the universal reading of F{X} agree (`holds_all`).

The second is our reconstruction. PM do not say how f{[(ιx)(φx)] . χ(ιx)(φx)} is to be
understood when f is a variable.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}

/-- Propositions of the first order. -/
abbrev Prp : RTy := .pred .nil 1
theorem prp_pred : Predicative Prp := ⟨trivial, rfl⟩

/-! ## 1. f is a formula -/

/-- X in the places of the proposition z. Only places where z is asserted are filled; as
    an argument z would remain. -/
def put (z : Nat) (X : RF) : RF → RF
  | .atom (free y) => if y = z then X else .atom (free y)
  | .atom t => .atom t
  | .neg p => .neg (put z X p)
  | .disj p q => .disj (put z X p) (put z X q)
  | .bind k a p => .bind k a (put z (rshift X) p)
theorem put_ne {z : Nat} {X : RF} {t : T} (h : ∀ y, t ≠ free y) : put z X (.atom t) = .atom t := by
  cases t with
  | free y => exact (h y rfl).elim
  | _ => rfl
theorem put_typed {z : Nat} {U : RF} : ∀ {B : RCtx} {X : RF}, QTyped Predicative G B U → QTyped Predicative G B X → QTyped Predicative G B (put z X U) := by
  induction U with
  | atom t =>
    intro B X h k
    cases t with
    | free y => show QTyped _ _ _ (if y = z then X else .atom (free y)); split <;> assumption
    | _ => exact h
  | neg _ ih => exact fun h k => ih h k
  | disj _ _ ih jh => exact fun h k => ⟨ih h.1 k, jh h.2 k⟩
  | bind _ a _ ih => exact fun h k => ⟨h.1, ih h.2 (q_shift k a)⟩
/-- X and Y agreeing, f(X) and f(Y) agree; s displaces apparent variables. -/
theorem put_agree {M : Str} {σ : Nat → M.D} {z : Nat} {U : RF} : ∀ {s : Action} {ρ ρ' : Nat → M.D} {X Y : RF}, (∀ y, s.name y = free y) → (∀ i, M.val σ ρ' (s.idx i) = ρ i) →
    (∀ i y, s.idx i ≠ free y) → (M.tru σ X ρ' ↔ M.tru σ Y ρ) → (M.tru σ (put z X (rapply s U)) ρ' ↔ M.tru σ (put z Y U) ρ) := by
  induction U with
  | atom t =>
    intro s ρ ρ' X Y n v b e
    have rep : SRep M s σ ρ' σ ρ := ⟨fun y => by rw [n y]; rfl, v⟩
    by_cases h : ∃ y, t = free y
    · obtain ⟨y, rfl⟩ := h
      show M.tru σ (put z X (.atom (s.name y))) ρ' ↔ _
      rw [n y]
      show M.tru σ (if y = z then X else .atom (free y)) ρ' ↔ M.tru σ (if y = z then Y else .atom (free y)) ρ
      split
      · exact e
      · exact .rfl
    · have h : ∀ y, t ≠ free y := fun y k => h ⟨y, k⟩
      have h' : ∀ y, act s t ≠ free y := fun y => by
        cases t with
        | free y => exact (h y rfl).elim
        | bound i => exact b i y
        | app _ _ => exact fun k => by cases k
        | all _ _ => exact fun k => by cases k
      show M.tru σ (put z X (.atom (act s t))) ρ' ↔ _
      rw [put_ne h, put_ne h']
      exact tru_apply (p := .atom t) rep
  | neg _ ih => exact fun n v b e => not_congr (ih n v b e)
  | disj _ _ ih jh => exact fun n v b e => or_congr (ih n v b e) (jh n v b e)
  | bind k a U ih =>
    intro s ρ ρ' X Y n v b e
    have go : ∀ d, M.tru σ (put z (rshift X) (rapply (under s) U)) (scons d ρ') ↔ M.tru σ (put z (rshift Y) U) (scons d ρ) := fun d =>
      ih (fun y => by show liftT (s.name y) = _; rw [n y]; rfl)
        (fun i => by cases i with | zero => rfl | succ i => exact (val_ren (fun _ => rfl)).trans (v i))
        (fun i y h => by
          cases i with
          | zero => cases h
          | succ i =>
            have h : liftT (s.idx i) = free y := h
            cases e' : s.idx i with
            | free y => exact b i y e'
            | _ => rw [e'] at h; cases h)
        ((tru_shift _ _ _ _).trans (e.trans (tru_shift _ _ _ _).symm))
    cases k with
    | univ => exact forall_congr' fun d => imp_congr .rfl (go d)
    | exist => exact exists_congr fun d => and_congr .rfl (go d)
theorem act_id' (t : T) : act ⟨free, bound⟩ t = t := by
  have : ∀ (t : T) (s : Action), (∀ z, s.name z = free z) → (∀ i, s.idx i = bound i) → act s t = t := by
    intro t
    induction t with
    | free z => exact fun s h _ => h z
    | bound i => exact fun s _ k => k i
    | app f u ih jh => intro s h k; show app _ _ = _; rw [ih s h k, jh s h k]
    | all b t ih => exact fun s h k => congrArg (T.all b) (ih _ (fun z => by show liftT (s.name z) = _; rw [h z]; rfl) fun i => by
        cases i with | zero => rfl | succ j => show liftT (s.idx j) = _; rw [k j]; rfl)
  exact this t _ (fun _ => rfl) fun _ => rfl
theorem put_same {M : Str} {σ ρ : Nat → M.D} {z : Nat} {X Y U : RF} (e : M.tru σ X ρ ↔ M.tru σ Y ρ) : M.tru σ (put z X U) ρ ↔ M.tru σ (put z Y U) ρ := by
  have k := put_agree (σ := σ) (z := z) (U := U) (s := ⟨free, bound⟩) (X := X) (Y := X) (ρ := ρ) (ρ' := ρ) (fun _ => rfl) (fun _ => rfl) (fun _ _ h => by cases h) .rfl
  exact k.symm.trans (put_agree (fun _ => rfl) (fun _ => rfl) (fun _ _ h => by cases h) e)

section Formula
variable (rich : Rich G) (cl : Closed Predicative G Ax) (z : Nat) {U X Y : RF} (hU : QTyped Predicative G rnil U)
include rich cl hU
/-- "p ≡ q .⊃. f(p) ≡ f(q)", for any formulas X and Y and every formula f. -/
theorem ext_put (hX : QTyped Predicative G rnil X) (hY : QTyped Predicative G rnil Y) : HTrace G Ax (.imp (.iff X Y) (.iff (put z X U) (put z Y U))) := by
  have t1 := put_typed (z := z) hU hX; have t2 := put_typed (z := z) hU hY
  refine d_valid (d := .base (.imp (.iff X Y) (.iff (put z X U) (put z Y U)))) rich cl (by typ) fun M v σ m ρ => ?_
  rw [d_base, tru_imp, tru_iff, tru_iff]
  exact put_same
/-- The hypothesis of ∗14·3 as it is printed, p and q being variables. -/
theorem ext_put_all : HTrace G Ax (.all Prp (.all Prp (.imp (.iff (.atom (bound 1)) (.atom (bound 0))) (.iff (put z (.atom (bound 1)) (rshift (rshift U))) (put z (.atom (bound 0)) (rshift (rshift U))))))) := by
  have tU := q_shift (q_shift hU Prp) Prp
  have t1 : QTyped Predicative G (rpush Prp (rpush Prp rnil)) (.atom (bound 1)) := ⟨1, .idx rfl⟩
  have t2 : QTyped Predicative G (rpush Prp (rpush Prp rnil)) (.atom (bound 0)) := ⟨1, .idx rfl⟩
  have k1 := put_typed (z := z) tU t1; have k2 := put_typed (z := z) tU t2
  refine d_valid (d := .base (.all Prp (.all Prp _))) rich cl ⟨prp_pred, prp_pred, by typ⟩ fun M v σ m ρ => ?_
  rw [d_base, tru_all]; intro p _; rw [tru_all]; intro q _
  rw [tru_imp, tru_iff, tru_iff]
  exact put_same
/-- **∗14·3** for every formula f with a place for a proposition. The hypothesis of the
    printed proposition is not among the premisses, being a theorem. -/
theorem star14_3_put (pa : Predicative a) {φ χ : RF} (hφ : QTyped Predicative G (rpush a rnil) φ) (hχ : QTyped Predicative G (rpush a rnil) χ) (s : HSymm G Ax a) (sχ : HSubs G Ax a χ) :
    DThm G Ax (.imp (.E a (.base φ)) (.iff (.scope a (.base φ) (.base (put z χ (rshift U)))) (.base (put z (elim (.scope a (.base φ) (.base χ))) U)))) := by
  have t := q_isThe pa hφ
  have t1 := put_typed (z := z) (q_shift hU a) hχ
  have t0 : QTyped Predicative G rnil (elim (.scope a (.base φ) (.base χ))) := ⟨pa, t, hχ⟩
  have t2 := put_typed (z := z) hU t0
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  have R := fun {u w} => @subs_sem G Ax a M rich pa _ sχ v σ m ρ u w
  rw [d_imp, d_iff, d_E]
  rintro ⟨b, hb, h⟩
  have same : ∀ c, M.S a c → (∀ x, M.S a x → (dtru M σ (.base φ) (scons x ρ) ↔ M.same a x c)) → M.same a c b := fun c hc k => (h c hc).mp ((k c hc).mpr (same_refl c))
  have key : ∀ c, M.S a c → (∀ x, M.S a x → (dtru M σ (.base φ) (scons x ρ) ↔ M.same a x c)) →
      (M.tru σ (put z χ (rshift U)) (scons c ρ) ↔ M.tru σ (put z (elim (.scope a (.base φ) (.base χ))) U) ρ) := fun c hc k => by
    refine put_agree (s := weak) (fun _ => rfl) (fun _ => rfl) (fun _ _ h => by cases h) ((Iff.intro ?_ ?_ : _ ↔ dtru M σ (.scope a (.base φ) (.base χ)) ρ).trans (elim_true σ _ ρ).symm)
    · exact fun t => ⟨c, hc, k, t⟩
    · exact fun ⟨d, hd, kd, t⟩ => R hd hc (same_trans (same d hd kd) (S hc hb (same c hc k))) t
  exact ⟨fun ⟨c, hc, k, t⟩ => (key c hc k).mp t, fun t => ⟨b, hb, h, (key b hb h).mpr t⟩⟩
end Formula

/-! ## 2. f is a letter -/

/-- "(∃p) . p ≡ X . F(p)", for F{X}. -/
abbrev holdsF (F : Nat) (d : DF) : DF := .bind .exist Prp (.conj (.iff (.base (.atom (bound 0))) (dapply weak d)) (.base (.atom (app (free F) (bound 0)))))
/-- "p ≡ q .⊃_{p,q}. F(p) ≡ F(q)". -/
abbrev extP (F : Nat) : RF := .all Prp (.all Prp (.imp (.iff (.atom (bound 1)) (.atom (bound 0))) (.iff (.atom (app (free F) (bound 1))) (.atom (app (free F) (bound 0))))))
/-- "(∃p) . p ≡ X". -/
abbrev someP0 (X : RF) : RF := .ex Prp (.iff (rshift X) (.atom (bound 0)))

theorem d_shift {M : Str} (σ ρ : Nat → M.D) (v : M.D) (d : DF) : dtru M σ (dapply weak d) (scons v ρ) ↔ dtru M σ d ρ := by
  rw [← elim_true, ← elim_true, elim_apply]; exact tru_shift _ _ _ _
theorem sem_holds {M : Str} (σ ρ : Nat → M.D) (F : Nat) (d : DF) : dtru M σ (holdsF F d) ρ ↔ ∃ p, M.S Prp p ∧ (M.tr p ↔ dtru M σ d ρ) ∧ M.tr (M.app (σ F) p) := by
  refine exists_congr fun p => and_congr .rfl ?_
  rw [d_conj, d_iff, d_shift]; exact .rfl

section Letter
variable (rich : Rich G) (cl : Closed Predicative G Ax) {F n : Nat} (hF : G F = some (one Prp n))
include rich cl hF
omit rich cl in
theorem holds_typed {B : RCtx} {d : DF} (h : DTyped G B d) : DTyped G B (holdsF F d) := by
  have t1 : DTyped G (rpush Prp B) (.base (.atom (bound 0))) := ⟨1, .idx rfl⟩
  have t2 : DTyped G (rpush Prp B) (.base (.atom (app (free F) (bound 0)))) := ⟨n, .ap (.var hF) (.idx rfl)⟩
  have t3 := dtyped_apply (weak_rmaps Prp B) h
  exact ⟨prp_pred, ⟨⟨t1, t3⟩, t3, t1⟩, t2⟩
/-- **∗14·3** for a letter: E!(ιx)(φx) .⊃: F{[(ιx)(φx)] . χ(ιx)(φx)} .≡. [(ιx)(φx)] . F{χ(ιx)(φx)},
    without "p ≡ q .⊃. F(p) ≡ F(q)" and without ∗12·1. -/
theorem star14_3_letter (pa : Predicative a) {φ χ : RF} (hφ : QTyped Predicative G (rpush a rnil) φ) (hχ : QTyped Predicative G (rpush a rnil) χ) (s : HSymm G Ax a) (sχ : HSubs G Ax a χ) :
    DThm G Ax (.imp (.E a (.base φ)) (.iff (holdsF F (.scope a (.base φ) (.base χ))) (.scope a (.base φ) (holdsF F (.base χ))))) := by
  have t1 : DTyped G rnil (.scope a (.base φ) (holdsF F (.base χ))) := ⟨pa, hφ, holds_typed hF hχ⟩
  have t2 : DTyped G rnil (holdsF F (.scope a (.base φ) (.base χ))) := holds_typed hF ⟨pa, hφ, hχ⟩
  have t3 : DTyped G rnil (.E a (.base φ)) := ⟨pa, hφ⟩
  refine d_valid rich cl ⟨t3, ⟨t2, t1⟩, t1, t2⟩ fun M v σ m ρ => ?_
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  have R := fun {u w} => @subs_sem G Ax a M rich pa _ sχ v σ m ρ u w
  rw [d_imp, d_iff, d_E, sem_holds]
  rintro ⟨b, hb, h⟩
  have same : ∀ c, M.S a c → M.the a (fun x => dtru M σ (.base φ) (scons x ρ)) c → M.same a c b := fun c hc k => (h c hc).mp ((k c hc).mpr (same_refl c))
  have key : ∀ c, M.S a c → M.the a (fun x => dtru M σ (.base φ) (scons x ρ)) c → (dtru M σ (.base χ) (scons c ρ) ↔ dtru M σ (.scope a (.base φ) (.base χ)) ρ) := fun c hc k =>
    ⟨fun t => ⟨c, hc, k, t⟩, fun ⟨d, hd, kd, t⟩ => R hd hc (same_trans (same d hd kd) (S hc hb (same c hc k))) t⟩
  constructor
  · rintro ⟨p, hp, e, q⟩
    exact ⟨b, hb, h, (sem_holds _ _ _ _).mpr ⟨p, hp, e.trans (key b hb h).symm, q⟩⟩
  · rintro ⟨c, hc, k, t⟩
    obtain ⟨p, hp, e, q⟩ := (sem_holds _ _ _ _).mp t
    exact ⟨p, hp, e.trans (key c hc k), q⟩
/-- F{r} and F(r) agree for a variable r, under the hypothesis. -/
theorem holds_var {r : Nat} (hr : G r = some Prp) : DThm G Ax (.imp (.base (extP F)) (.iff (holdsF F (.base (.atom (free r)))) (.base (.atom (app (free F) (free r)))))) := by
  have t1 : DTyped G rnil (holdsF F (.base (.atom (free r)))) := holds_typed hF ⟨1, .var hr⟩
  have t2 : DTyped G rnil (.base (.atom (app (free F) (free r)))) := ⟨n, .ap (.var hF) (.var hr)⟩
  have a1 : QTyped Predicative G (rpush Prp (rpush Prp rnil)) (.atom (bound 1)) := ⟨1, .idx rfl⟩
  have a2 : QTyped Predicative G (rpush Prp (rpush Prp rnil)) (.atom (bound 0)) := ⟨1, .idx rfl⟩
  have a3 : QTyped Predicative G (rpush Prp (rpush Prp rnil)) (.atom (app (free F) (bound 1))) := ⟨n, .ap (.var hF) (.idx rfl)⟩
  have a4 : QTyped Predicative G (rpush Prp (rpush Prp rnil)) (.atom (app (free F) (bound 0))) := ⟨n, .ap (.var hF) (.idx rfl)⟩
  have t3 : DTyped G rnil (.base (extP F)) := ⟨prp_pred, prp_pred, by typ⟩
  refine d_valid rich cl ⟨t3, ⟨t1, t2⟩, t2, t1⟩ fun M v σ m ρ => ?_
  rw [d_imp, d_iff, sem_holds]
  intro e
  have e : ∀ p, M.S Prp p → ∀ q, M.S Prp q → (M.tr p ↔ M.tr q) → (M.tr (M.app (σ F) p) ↔ M.tr (M.app (σ F) q)) := fun p hp q hq k => by
    have := e p hp q hq
    rw [tru_imp, tru_iff, tru_iff] at this
    exact this k
  exact ⟨fun ⟨p, hp, k, q⟩ => (e p hp _ (m r _ hr) k).mp q, fun q => ⟨_, m r _ hr, .rfl, q⟩⟩
/-- "(∃p) . p ≡ X . F(p)" and "p ≡ X .⊃ₚ. F(p)" agree, under the hypothesis and "(∃p) . p ≡ X". -/
theorem holds_all {X : RF} (hX : QTyped Predicative G rnil X) : HTrace G Ax (.imp (extP F) (.imp (someP0 X) (.iff (elim (holdsF F (.base X))) (.all Prp (.imp (.iff (.atom (bound 0)) (rshift X)) (.atom (app (free F) (bound 0)))))))) := by
  have b1 : QTyped Predicative G (rpush Prp rnil) (.atom (bound 0)) := ⟨1, .idx rfl⟩
  have b2 : QTyped Predicative G (rpush Prp rnil) (.atom (app (free F) (bound 0))) := ⟨n, .ap (.var hF) (.idx rfl)⟩
  have b3 := q_shift hX Prp
  have a1 : QTyped Predicative G (rpush Prp (rpush Prp rnil)) (.atom (bound 1)) := ⟨1, .idx rfl⟩
  have a2 : QTyped Predicative G (rpush Prp (rpush Prp rnil)) (.atom (bound 0)) := ⟨1, .idx rfl⟩
  have a3 : QTyped Predicative G (rpush Prp (rpush Prp rnil)) (.atom (app (free F) (bound 1))) := ⟨n, .ap (.var hF) (.idx rfl)⟩
  have a4 : QTyped Predicative G (rpush Prp (rpush Prp rnil)) (.atom (app (free F) (bound 0))) := ⟨n, .ap (.var hF) (.idx rfl)⟩
  have t1 : DTyped G rnil (holdsF F (.base X)) := holds_typed hF hX
  have t3 : DTyped G rnil (.base (extP F)) := ⟨prp_pred, prp_pred, by typ⟩
  have t4 : DTyped G rnil (.base (someP0 X)) := ⟨prp_pred, by typ⟩
  have t5 : DTyped G rnil (.base (.all Prp (.imp (.iff (.atom (bound 0)) (rshift X)) (.atom (app (free F) (bound 0)))))) := ⟨prp_pred, by typ⟩
  refine d_valid (d := .imp (.base (extP F)) (.imp (.base (someP0 X)) (.iff (holdsF F (.base X)) (.base _)))) rich cl ⟨t3, t4, ⟨t1, t5⟩, t5, t1⟩ fun M v σ m ρ => ?_
  rw [d_imp, d_imp, d_iff, sem_holds]
  intro e ⟨p, hp, k⟩
  have k := (tru_iff _ _ _ _).mp k; rw [tru_shift] at k
  have e : ∀ p, M.S Prp p → ∀ q, M.S Prp q → (M.tr p ↔ M.tr q) → (M.tr (M.app (σ F) p) ↔ M.tr (M.app (σ F) q)) := fun p hp q hq k => by
    have := e p hp q hq
    rw [tru_imp, tru_iff, tru_iff] at this
    exact this k
  show _ ↔ ∀ q, M.S Prp q → M.tru σ _ (scons q ρ)
  constructor
  · rintro ⟨q, hq, l, f⟩ r hr
    rw [tru_imp, tru_iff, tru_shift]
    exact fun t => (e q hq r hr (l.trans t.symm)).mp f
  · intro h
    have := h p hp
    rw [tru_imp, tru_iff, tru_shift] at this
    exact ⟨p, hp, k.symm, this k.symm⟩
end Letter

/-- **∗12·1 for propositions**, "(∃p) . p ≡ X": the axiom scheme for no arguments. -/
theorem prop_reducible {c : CompMode} {ks : List Nat} (k : 0 ∈ ks) {X : RF} (hX : QTyped Predicative G rnil X) : HTrace G (Hist G c .expressions ks) (someP0 X) := by
  have h := qtyped_predicative.mp hX
  exact .ax (.inr ⟨0, k, .mk (as := .nil) rfl trivial h.1 h.2⟩)
/-- **The hypothesis is not derivable for a letter F**, with comprehension and
    reducibility in any of the forms considered: in `Tagged` there are two true
    propositions with different marks. -/
theorem extP_not_derivable {F n : Nat} (hF : G F = some (one Prp n)) (c : CompMode) (r : RedMode) (ks : List Nat) : ¬ HTrace G (Hist G c r ks) (extP F) := fun d => by
  have base : Tagged.Mod G fun i => match G i with | some a => ⟨a, td_default a⟩ | none => ⟨.ind, true⟩ := fun i a e => ⟨td_default a, by simp [e]⟩
  let e : TA (.cons Prp .nil) := fun p : Bool × Prop => (p.1 = true : Prop)
  let FF : TObj := ⟨one Prp n, (false, e)⟩
  have m := mod_update base hF ⟨_, (rfl : FF = _)⟩
  have h := s_sound (tagged_all c r ks) (qtrace_predicative.mpr d) _ m (fun _ => ⟨.ind, true⟩)
  let p : TObj := ⟨Prp, ((true, True) : Bool × Prop)⟩
  let q : TObj := ⟨Prp, ((false, True) : Bool × Prop)⟩
  have h := h p ⟨_, rfl⟩ q ⟨_, rfl⟩
  rw [tru_imp, tru_iff, tru_iff] at h
  have h := (h ⟨fun _ => trivial, fun _ => trivial⟩).mp
  have a1 : Tagged.app FF p = ⟨.pred .nil n, (false, (true = true : Prop))⟩ := tagApp_eq (a := Prp) (r := .nil) false e _
  have a2 : Tagged.app FF q = ⟨.pred .nil n, (false, (false = true : Prop))⟩ := tagApp_eq (a := Prp) (r := .nil) false e _
  have h : Tagged.tr (Tagged.app (if F = F then FF else _) p) → Tagged.tr (Tagged.app (if F = F then FF else _) q) := h
  simp only [↓reduceIte] at h
  rw [a1, a2] at h
  exact Bool.false_ne_true (h rfl)
end M3

#print axioms M3.prp_pred
#print axioms M3.put_ne
#print axioms M3.put_typed
#print axioms M3.put_agree
#print axioms M3.act_id'
#print axioms M3.put_same
#print axioms M3.ext_put
#print axioms M3.ext_put_all
#print axioms M3.star14_3_put
#print axioms M3.d_shift
#print axioms M3.sem_holds
#print axioms M3.holds_typed
#print axioms M3.star14_3_letter
#print axioms M3.holds_var
#print axioms M3.holds_all
#print axioms M3.prop_reducible
#print axioms M3.extP_not_derivable
