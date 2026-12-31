import Research.M3.Star14Strength
/-
CC-102 · What ∗14·123, ·124, ·26 and ·3 need.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

`Star14Strength` left the necessity of the premisses of these four open. Here:

* ·26, ·123 and ·122: an instance gives "y = x .⊃. px ⊃ py" outright
  (`need_26`, `need_123`, `need_122`), and all of these together give ∗13·16 and
  ∗13·101 (`of_rsub`). So the premisses are necessary, ∗13·16 included, which
  `need_subs` had taken for granted.
* ·124: ∗13·16 from one instance (`need_124_symm`), ∗13·101 from another, given
  ∗13·16 (`need_124_subs`).
* ·3, ·32, ·331 and ·332 need *less* than was said: "x = y . y = x .⊃. px ⊃ py" suffices
  (`star14_3_mutual`, `scope_mutual`), and is given back (`need_3`, `need_scope`).
  This corrects `need_subs`, which is right but assumes ∗13·16. ∗13·16 is not needed:
  in a structure where identity is not symmetrical they hold (`three_not_symm`).

These are statements about the schemata in this calculus: "necessary" means that a
closed theory containing the instances contains the premiss.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}

/-- y = x .⊃. px ⊃ py: ∗13·101 with the identity written the other way. -/
abbrev rsub (a : RTy) (p : RF) (x y : Nat) : RF := .imp (ident' a y x) (.imp (rat x p) (rat y p))
/-- x = y . y = x .⊃. px ⊃ py. -/
abbrev mut101 (a : RTy) (p : RF) (x y : Nat) : RF := .imp (.conj (ident' a x y) (ident' a y x)) (.imp (rat x p) (rat y p))

section
variable (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a)
include rich cl pa
/-- The converse form at "x = ẑ" is ∗13·16; with it, the converse form is ∗13·101. -/
theorem of_rsub (h : ∀ p, QTyped Predicative G (rpush a rnil) p → ∀ {x y}, G x = some a → G y = some a → HTrace G Ax (rsub a p x y)) :
    HSymm G Ax a ∧ ∀ p, QTyped Predicative G (rpush a rnil) p → HSubs G Ax a p := by
  have s : HSymm G Ax a := fun {x y} hx hy => by
    refine d_valid (d := .base (symF a x y)) rich cl (by typ) fun M v σ m ρ => ?_
    have e := v _ (h (identT a (free y) (bound 0)) (by typ) hy hx) σ m ρ
    have r := @same_refl a M
    simp only [d_base, ↓tru_imp, ↓tru_identT, tru_open, v0, vf] at e ⊢
    exact fun k => e k (r _)
  refine ⟨s, fun p hp {x y} hx hy => ?_⟩
  refine d_valid (d := .base (sub101 a p x y)) rich cl (by typ) fun M v σ m ρ => ?_
  have e := v _ (h p hp hx hy) σ m ρ
  have k := v _ (s hx hy) σ m ρ
  simp only [d_base, ↓tru_imp, ↓tru_identT, tru_open, vf] at e k ⊢
  exact fun h => e (k h)

variable {p : RF} (hp : QTyped Predicative G (rpush a rnil) p) {x y : Nat} (hx : G x = some a) (hy : G y = some a)
include hp hx hy
/-- **∗14·122** at "pẑ . ẑ = x". -/
theorem need_122 (d : DThm G Ax (.base (.iff (isN a (.conj p (eqz a x)) x) (.conj (onlyN a (.conj p (eqz a x)) x) (rat x (.conj p (eqz a x))))))) : HTrace G Ax (rsub a p x y) := by
  refine d_valid (d := .base (rsub a p x y)) rich cl (by typ) fun M v σ m ρ => ?_
  have e := (elim_true σ _ ρ).mp (v _ d σ m ρ); have y' := m y _ hy; have r := @same_refl a M
  simp only [d_base, ↓tru_imp, ↓tru_conj, tru_all, ↓tru_identT, tru_open, v0, vf] at e ⊢
  exact fun h q => ((e.2 ⟨fun _ _ k => k.2, q, r _⟩ _ y').2 h).1
/-- **∗14·26**, whole, at "ẑ = x" and p. -/
theorem need_26 (d : DThm G Ax (.imp (.E a (.base (eqz a x))) (.conj (.iff (.base (.ex a (.conj (eqz a x) p))) (.scope a (.base (eqz a x)) (.base p))) (.iff (.scope a (.base (eqz a x)) (.base p)) (.base (.all a (.imp (eqz a x) p))))))) :
    HTrace G Ax (rsub a p x y) := by
  refine d_valid (d := .base (rsub a p x y)) rich cl (by typ) fun M v σ m ρ => ?_
  have e := (elim_true σ _ ρ).mp (v _ d σ m ρ); have x' := m x _ hx; have y' := m y _ hy
  simp only [↓d_imp, ↓d_conj, d_base, d_scope, d_E, ↓tru_imp, ↓tru_conj, tru_all, tru_ex, ↓tru_identT, tru_open, v0, vf] at e ⊢
  exact fun h q => (e ⟨_, x', fun _ _ => .rfl⟩).2.1 ⟨_, x', fun _ _ => .rfl, q⟩ _ y' h

/-- **∗14·123**, first half, at "pẑ . ẑ = x . ŵ = u". -/
theorem need_123 (_pb : Predicative b) {u : Nat} (hu : G u = some b)
    (d : DThm G Ax (.base (.iff (isN2 a b (.conj (rshift p) (at2 a b x u)) x u) (.conj (onlyN2 a b (.conj (rshift p) (at2 a b x u)) x u) (rat2 x u (.conj (rshift p) (at2 a b x u))))))) : HTrace G Ax (rsub a p x y) := by
  refine d_valid (d := .base (rsub a p x y)) rich cl (by typ) fun M v σ m ρ => ?_
  have e := (elim_true σ _ ρ).mp (v _ d σ m ρ); have x' := m x _ hx; have y' := m y _ hy; have u' := m u _ hu
  have ra := @same_refl a M; have rb := @same_refl b M
  have two : M.tru σ (rat2 x u (.conj (rshift p) (at2 a b x u))) ρ ↔ M.tru σ (.conj (rshift p) (at2 a b x u)) (scons (σ u) (scons (σ x) ρ)) := by rw [← open_swap, tru_open, tru_open]
  rw [tru_open] at two
  simp only [d_base, ↓tru_imp, ↓tru_conj, tru_all, ↓tru_identT, tru_shift, tru_open, v0, v1, vf] at e two ⊢
  rw [two] at e
  exact fun h q => ((e.2 ⟨fun _ _ _ _ k => k.2, q, ra _, rb _⟩ _ y' _ u').2 ⟨h, rb _⟩).1
/-- ∗14·124 for f, as in `star14_124`. -/
abbrev f124 (a b : RTy) (f : RF) : RF := .iff (.ex a (.ex b (.all a (.all b (.iff (rapply (under (under weak)) (rapply (under (under weak)) f)) (.conj (identT a (bound 1) (bound 3)) (identT b (bound 0) (bound 2))))))))
    (.conj (.ex a (.ex b f)) (.all a (.all b (.all a (.all b (.imp (.conj (rshift (rshift f)) (rapply (under (under weak)) (rapply (under (under weak)) f)))
      (.conj (identT a (bound 3) (bound 1)) (identT b (bound 2) (bound 0)))))))))
omit rich cl pa hp hx hy in
theorem sem_124 {M : Str} {σ ρ : Nat → M.D} {f : RF} : M.tru σ (f124 a b f) ρ ↔
    ((∃ x, M.S a x ∧ ∃ y, M.S b y ∧ ∀ z, M.S a z → ∀ w, M.S b w → (M.tru σ f (scons w (scons z ρ)) ↔ M.same a z x ∧ M.same b w y)) ↔
      (∃ x, M.S a x ∧ ∃ y, M.S b y ∧ M.tru σ f (scons y (scons x ρ))) ∧
      ∀ z, M.S a z → ∀ w, M.S b w → ∀ u, M.S a u → ∀ v, M.S b v → M.tru σ f (scons w (scons z ρ)) ∧ M.tru σ f (scons v (scons u ρ)) → M.same a z u ∧ M.same b w v) := by
  have far : ∀ u w u' w', M.tru σ (rapply (under (under weak)) (rapply (under (under weak)) f)) (scons w (scons u (scons w' (scons u' ρ)))) ↔ M.tru σ f (scons w (scons u ρ)) := fun u w u' w' =>
    (tru_apply (SRep.under (SRep.under ⟨fun _ => rfl, fun _ => rfl⟩ u) w)).trans (tru_apply (SRep.under (SRep.under ⟨fun _ => rfl, fun _ => rfl⟩ u) w))
  have v2 : ∀ (r : Nat → M.D) u w z, M.val σ (scons u (scons w (scons z r))) (bound 2) = z := fun _ _ _ _ => rfl
  have v3 : ∀ (r : Nat → M.D) u w z z', M.val σ (scons u (scons w (scons z (scons z' r)))) (bound 3) = z' := fun _ _ _ _ _ => rfl
  simp only [↓tru_imp, ↓tru_conj, tru_all, tru_ex, ↓tru_identT, tru_shift, far, v0, v1, v2, v3, iff_iff_implies_and_implies]
omit hp in
/-- **∗14·124** at "ẑ = y . ŵ = u" gives ∗13·16. -/
theorem need_124_symm {u : Nat} (hu : G u = some b) (d : HTrace G Ax (f124 a b (at2 a b y u))) : HTrace G Ax (symF a x y) := by
  refine d_valid (d := .base (symF a x y)) rich cl (by typ) fun M v σ m ρ => ?_
  have e := sem_124.mp (v _ d σ m ρ); have x' := m x _ hx; have y' := m y _ hy; have u' := m u _ hu
  have ra := @same_refl a M; have rb := @same_refl b M
  simp only [d_base, ↓tru_imp, ↓tru_conj, ↓tru_identT, v0, v1, vf] at e ⊢
  -- z = y . x = y .⊃. z = x
  exact fun h => ((e.1 ⟨_, y', _, u', fun _ _ _ _ => .rfl⟩).2 _ y' _ u' _ x' _ u' ⟨⟨ra _, rb _⟩, h, rb _⟩).1
/-- **∗14·124** at "pẑ . ẑ = x . ŵ = u" gives ∗13·101, ∗13·16 being given for both types. -/
theorem need_124_subs (pb : Predicative b) (s : HSymm G Ax a) (s' : HSymm G Ax b) {u : Nat} (hu : G u = some b) (d : HTrace G Ax (f124 a b (.conj (rshift p) (at2 a b x u)))) : HTrace G Ax (sub101 a p x y) := by
  refine d_valid (d := .base (sub101 a p x y)) rich cl (by typ) fun M v σ m ρ => ?_
  have e := sem_124.mp (v _ d σ m ρ); have x' := m x _ hx; have y' := m y _ hy; have u' := m u _ hu
  have ra := @same_refl a M; have rb := @same_refl b M; have ta := @same_trans a M; have tb := @same_trans b M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  have S' := fun {u w} => @symm_sem G Ax b M rich pb s' v σ m ρ u w
  simp only [d_base, ↓tru_imp, ↓tru_conj, ↓tru_identT, tru_shift, tru_open, v0, vf] at e ⊢
  intro h q
  obtain ⟨c, hc, w, hw, k⟩ := e.2 ⟨⟨_, x', _, u', q, ra _, rb _⟩, fun z hz w hw c hc v hv k => ⟨ta k.1.2.1 (S hc x' k.2.2.1), tb k.1.2.2 (S' hv u' k.2.2.2)⟩⟩
  have k1 := (k _ x' _ u').1 ⟨q, ra _, rb _⟩
  exact ((k _ y' _ u').2 ⟨ta (S x' y' h) k1.1, k1.2⟩).1
/-- **∗14·3** at ∼ gives the premiss of `star14_3_mutual`. -/
theorem need_3 (d : DThm G Ax (.imp (.E a (.base (eqz a x))) (.iff (.scope a (.base (eqz a x)) (.neg (.base p))) (.neg (.scope a (.base (eqz a x)) (.base p)))))) : HTrace G Ax (mut101 a p x y) := by
  refine d_valid (d := .base (mut101 a p x y)) rich cl (by typ) fun M v σ m ρ => ?_
  have e := (elim_true σ _ ρ).mp (v _ d σ m ρ); have x' := m x _ hx; have y' := m y _ hy; have t := @same_trans a M
  simp only [↓d_imp, ↓d_iff, d_base, d_neg, d_scope, d_E, ↓tru_imp, ↓tru_conj, ↓tru_identT, tru_open, v0, vf] at e ⊢
  exact fun h q => Classical.byContradiction fun n => (e ⟨_, x', fun _ _ => .rfl⟩).1 ⟨_, y', fun _ _ => ⟨fun k => t k h.1, fun k => t k h.2⟩, n⟩ ⟨_, x', fun _ _ => .rfl, q⟩
/-- ∗14·32, ·331 and ·332 give the same premiss, ∗13·16 not being assumed. -/
theorem need_scope :
    (DThm G Ax (.iff (.E a (.base (eqz a x))) (.iff (.scope a (.base (eqz a x)) (.neg (.base p))) (.neg (.scope a (.base (eqz a x)) (.base p))))) → HTrace G Ax (mut101 a p x y)) ∧
    (DThm G Ax (.imp (.E a (.base (eqz a x))) (.iff (.scope a (.base (eqz a x)) (.imp (.base p) (.base (rshift (.neg (ident' a x x)))))) (.imp (.scope a (.base (eqz a x)) (.base p)) (.base (.neg (ident' a x x)))))) → HTrace G Ax (mut101 a p x y)) ∧
    (DThm G Ax (.imp (.E a (.base (eqz a x))) (.iff (.scope a (.base (eqz a x)) (.iff (.base (rshift (.neg (ident' a x x)))) (.base p))) (.iff (.base (.neg (ident' a x x))) (.scope a (.base (eqz a x)) (.base p))))) → HTrace G Ax (mut101 a p x y)) := by
  have o : DTyped G rnil (.base (mut101 a p x y)) := by typ
  refine ⟨?_, ?_, ?_⟩ <;> intro d <;> refine d_valid (d := .base (mut101 a p x y)) rich cl o fun M v σ m ρ => ?_ <;>
    have e := (elim_true σ _ ρ).mp (v _ d σ m ρ) <;> have x' := m x _ hx <;> have y' := m y _ hy <;>
    have t := @same_trans a M <;> have r := @same_refl a M <;>
    simp only [↓d_imp, ↓d_iff, d_base, d_neg, d_scope, d_E, ↓tru_imp, ↓tru_conj, tru_neg, ↓tru_identT, tru_shift, tru_open, v0, vf] at e ⊢ <;> intro h q <;>
    refine Classical.byContradiction fun n => ?_ <;>
    have w : ∀ z, M.S a z → (M.same a z (σ x) ↔ M.same a z (σ y)) := fun _ _ => ⟨fun k => t k h.1, fun k => t k h.2⟩
  · exact (e.1 ⟨_, x', fun _ _ => .rfl⟩).1 ⟨_, y', w, n⟩ ⟨_, x', fun _ _ => .rfl, q⟩
  · exact (e ⟨_, x', fun _ _ => .rfl⟩).1 ⟨_, y', w, fun k => (n k).elim⟩ ⟨_, x', fun _ _ => .rfl, q⟩ (r _)
  · exact ((e ⟨_, x', fun _ _ => .rfl⟩).1 ⟨_, y', w, ⟨fun k => (k (r _)).elim, fun k => (n k).elim⟩⟩).2 ⟨_, x', fun _ _ => .rfl, q⟩ (r _)
end

section Three
variable (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) {φ χ : RF}
include rich cl pa
/-- **∗14·3** without ∗13·16, from "x = y . y = x .⊃. χx ⊃ χy". -/
theorem star14_3_mutual (hφ : QTyped Predicative G (rpush a rnil) φ) (hχ : QTyped Predicative G (rpush a rnil) χ)
    (sχ : ∀ {x y}, G x = some a → G y = some a → HTrace G Ax (mut101 a χ x y)) {q : Nat → RF} (hq : ∀ i, QTyped Predicative G rnil (q i)) (P : PF) :
    DThm G Ax (.imp (.E a (.base φ)) (.iff (.scope a (.base φ) (dsub (fun | 0 => .base χ | i+1 => .base (rshift (q i))) P))
      (dsub (fun | 0 => .scope a (.base φ) (.base χ) | i+1 => .base (q i)) P))) := by
  have t1 := dsub_typed (G := G) (B := rpush a rnil) (s := fun | 0 => .base χ | i+1 => .base (rshift (q i))) (fun i => by cases i with | zero => exact hχ | succ i => exact q_shift (hq i) a) P
  have t2 := dsub_typed (G := G) (B := rnil) (s := fun | 0 => .scope a (.base φ) (.base χ) | i+1 => .base (q i)) (fun i => by cases i with | zero => exact ⟨pa, hφ, hχ⟩ | succ i => exact hq i) P
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have R : ∀ {u w}, M.S a u → M.S a w → M.same a u w → M.same a w u → M.tru σ χ (scons u ρ) → M.tru σ χ (scons w ρ) := fun {u w} hu hw h k q => by
    obtain ⟨x, x1, hx⟩ := rich a (predicative_wf _ pa) (top χ)
    obtain ⟨y, y1, hy⟩ := rich a (predicative_wf _ pa) (top χ + x + 1)
    have nx : ¬ mentions x χ := top_fresh (by omega)
    have ny : ¬ mentions y χ := top_fresh (by omega)
    have xy : x ≠ y := by omega
    let τ : Nat → M.D := fun z => if z = x then u else if z = y then w else σ z
    have τx : τ x = u := by simp [τ]
    have τy : τ y = w := by simp [τ, xy.symm]
    have mτ : M.Mod G τ := fun z c hz => by
      show M.S c (if z = x then u else if z = y then w else σ z)
      split
      · next e => subst e; rw [hx] at hz; cases hz; exact hu
      · split
        · next e => subst e; rw [hy] at hz; cases hz; exact hw
        · exact m z c hz
    have e := v _ (sχ hx hy) τ mτ ρ
    simp only [↓tru_imp, ↓tru_conj, ↓tru_identT, tru_open, vf, τx, τy] at e
    have same' : ∀ ρ, M.tru τ χ ρ ↔ M.tru σ χ ρ := fun ρ => tru_away fun z hz => by
      have n1 : z ≠ x := fun e => nx (e ▸ hz)
      have n2 : z ≠ y := fun e => ny (e ▸ hz)
      simp [τ, n1, n2]
    exact (same' _).mp (e ⟨h, k⟩ ((same' _).mpr q))
  rw [d_imp, d_iff, d_E]
  rintro ⟨b, hb, h⟩
  have same : ∀ c, M.S a c → (∀ x, M.S a x → (dtru M σ (.base φ) (scons x ρ) ↔ M.same a x c)) → M.same a c b ∧ M.same a b c := fun c hc k =>
    ⟨(h c hc).mp ((k c hc).mpr (same_refl c)), (k b hb).mp ((h b hb).mpr (same_refl b))⟩
  have key : ∀ c, M.S a c → (∀ x, M.S a x → (dtru M σ (.base φ) (scons x ρ) ↔ M.same a x c)) →
      (dtru M σ (dsub (fun | 0 => .base χ | i+1 => .base (rshift (q i))) P) (scons c ρ) ↔ dtru M σ (dsub (fun | 0 => .scope a (.base φ) (.base χ) | i+1 => .base (q i)) P) ρ) := fun c hc k => dsub_iff (fun i => by
    cases i with
    | zero => exact ⟨fun t => ⟨c, hc, k, t⟩, fun ⟨d, hd, kd, t⟩ =>
        R hd hc (same_trans (same d hd kd).1 (same c hc k).2) (same_trans (same c hc k).1 (same d hd kd).2) t⟩
    | succ i => exact tru_shift _ _ _ _) P
  exact ⟨fun ⟨c, hc, k, t⟩ => (key c hc k).mp t, fun t => ⟨b, hb, h, (key b hb h).mpr t⟩⟩
/-- **∗14·32, ·331 and ·332** from the same premiss: the last two are cases of ∗14·3. -/
theorem scope_mutual {p : RF} (hφ : QTyped Predicative G (rpush a rnil) φ) (hχ : QTyped Predicative G (rpush a rnil) χ) (hp : QTyped Predicative G rnil p)
    (sχ : ∀ {x y}, G x = some a → G y = some a → HTrace G Ax (mut101 a χ x y)) :
    DThm G Ax (.iff (.E a (.base φ)) (.iff (.scope a (.base φ) (.neg (.base χ))) (.neg (.scope a (.base φ) (.base χ))))) ∧
    DThm G Ax (.imp (.E a (.base φ)) (.iff (.scope a (.base φ) (.imp (.base χ) (.base (rshift p)))) (.imp (.scope a (.base φ) (.base χ)) (.base p)))) ∧
    DThm G Ax (.imp (.E a (.base φ)) (.iff (.scope a (.base φ) (.iff (.base (rshift p)) (.base χ))) (.iff (.base p) (.scope a (.base φ) (.base χ))))) := by
  have k := fun P => star14_3_mutual rich cl pa hφ hχ sχ (q := fun _ => p) (fun _ => hp) P
  refine ⟨?_, k (.d (.n (.v 0)) (.v 1)), k (.n (.d (.n (.d (.n (.v 1)) (.v 0))) (.n (.d (.n (.v 0)) (.v 1)))))⟩
  have k := k (.n (.v 0))
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have e := (elim_true σ _ ρ).mp (v _ k σ m ρ)
  rw [d_imp] at e; rw [d_iff]
  refine ⟨e, fun h => ?_⟩
  rw [d_iff] at h
  by_cases c : dtru M σ (.scope a (.base φ) (.base χ)) ρ
  · obtain ⟨b, hb, k, _⟩ := c; exact ⟨b, hb, k⟩
  · obtain ⟨b, hb, k, _⟩ := h.2 c; exact ⟨b, hb, k⟩
end Three

/-- The instances of "x = y . y = x .⊃. px ⊃ py", for all expressions p. -/
inductive MutE (G : RCtx) : RF → Prop
  | mk {a p x y} : WF a → G x = some a → G y = some a → RTyped G (rpush a rnil) p → MutE G (mut101 a p x y)
/-- Two objects; a function is true of everything, or of the second object only. So the
    first is "identical" with the second and not conversely. -/
def Ahead : Str := ⟨Bool, fun f x => f || x, fun d => d = true, fun _ _ => True, false⟩
theorem up_same {a : RTy} {u w : Bool} : Ahead.same a u w ↔ (u = true → w = true) :=
  ⟨fun h k => by have := h false trivial (show (false || u) = true by simp [k]); simpa [Ahead] using this, fun h f _ k => by
    have k : (f || u) = true := k
    show (f || w) = true
    cases f <;> cases u <;> cases w <;> simp_all⟩
theorem up_mutual {u : RF} (h : MutE G u) : Ahead.Valid G u := by
  cases h with
  | mk _ _ _ _ =>
    intro σ _ ρ
    simp only [↓tru_imp, ↓tru_conj, ↓tru_identT, tru_open, vf]
    rintro ⟨h, k⟩ q
    have h := up_same.mp h; have k := up_same.mp k
    have e : ∀ u w : Bool, (u = true → w = true) → (w = true → u = true) → u = w := by decide
    exact (e _ _ h k) ▸ q
/-- **∗14·3 without ∗13·16**: the theory `MutE` has the premiss of `star14_3_mutual` at
    every expression and does not have ∗13·16. -/
theorem three_not_symm {x y : Nat} (_ : G x = some a) (_ : G y = some a) (ne : x ≠ y) : ¬ HTrace G (MutE G) (symF a x y) := fun d => by
  have key : ∀ σ ρ : Nat → Ahead.D, Ahead.tru σ (symF a x y) ρ ↔ (Ahead.same a (σ x) (σ y) → Ahead.same a (σ y) (σ x)) := fun σ ρ => by
    simp only [↓tru_imp, ↓tru_identT, vf]
  have h := (key (fun z => decide (z = y)) (fun _ => false)).mp (s_sound (fun _ => up_mutual) (qtrace_predicative.mpr d) _ (fun _ _ _ => trivial) _)
  exact ne (of_decide_eq_true (up_same.mp (h (up_same.mpr fun _ => decide_eq_true rfl)) (decide_eq_true rfl)))
end M3

#print axioms M3.of_rsub
#print axioms M3.need_122
#print axioms M3.need_26
#print axioms M3.need_123
#print axioms M3.sem_124
#print axioms M3.need_124_symm
#print axioms M3.need_124_subs
#print axioms M3.need_3
#print axioms M3.need_scope
#print axioms M3.star14_3_mutual
#print axioms M3.scope_mutual
#print axioms M3.up_same
#print axioms M3.up_mutual
#print axioms M3.three_not_symm
