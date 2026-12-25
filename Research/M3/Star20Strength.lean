import Research.M3.Membership
import Research.M3.Hierarchy
/-
CC-111, CC-113, CC-115 · What ∗20 and ∗21 need of ∗12, ∗20·2 and ∗20·3 above all.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

* In the historical calculus with ∗12·1 for expressions every premiss of ∗20 holds, and
  with ∗12·1 and ∗12·11 every premiss of ∗21 (`premisses_1`, `premisses_2`). With strict
  comprehension ∗12·11 suffices for both.
* ∗20·2 for a function letter is ∗12·1 for it, so it is not derivable without ∗12·1; and
  ∗21·2 is not derivable from ∗12·1 without ∗12·11 (`reflexivity_not_free`).
* The same for ∗20·3 and ∗21·3, for ψ or for ∼ψ (`membership_not_free`).
* ∗20·14 needs something as well: with neither comprehension nor reducibility two functions
  may be identical and not coextensive (`identity_not_extensional`).
These are results about the reconstructed calculus.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {M : Str} {a b : RTy}
local notation "TY" => QTyped Predicative

/-! ## 1. The premisses in the historical calculus -/

theorem premisses_1 (hG : WFC G) (rich : Rich G) (pa : Predicative a) {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) :
    (∀ ψ, TY G (rpush a rnil) ψ → RedAt G (Hist G c .expressions ks) (A1 a) ψ) ∧ Mem G (Hist G c .expressions ks) (A1 a) ∧ Leib G (Hist G c .expressions ks) (A1 a) :=
  have m := mem_expressions_1 hG rich pa k
  ⟨fun _ h => red_expressions (as := A1 a) (pa1 pa) h k, m, leib_of_mem rich (hist_closed hG _ _ _) (pa1 pa) m⟩
theorem premisses_2 (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) (k2 : 2 ∈ ks) :
    (∀ ψ, TY G (rpush b (rpush a rnil)) ψ → RedAt G (Hist G c .expressions ks) (A2 a b) ψ) ∧ Mem G (Hist G c .expressions ks) (A2 a b) ∧ Leib G (Hist G c .expressions ks) (A2 a b) :=
  have m := mem_expressions_2 hG rich pa pb k
  ⟨fun _ h => red_expressions (as := A2 a b) (pa2 pa pb) h k2, m, leib_of_mem rich (hist_closed hG _ _ _) (pa2 pa pb) m⟩
/-- With strict comprehension the relations need ∗12·11 alone. -/
theorem premisses_2_strict (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) {ks : List Nat} (k2 : 2 ∈ ks) :
    (∀ ψ, TY G (rpush b (rpush a rnil)) ψ → RedAt G (Hist G .strict .expressions ks) (A2 a b) ψ) ∧ Mem G (Hist G .strict .expressions ks) (A2 a b) ∧ Leib G (Hist G .strict .expressions ks) (A2 a b) :=
  have m := mem_strict_2 hG rich pa pb
  ⟨fun _ h => red_expressions (as := A2 a b) (pa2 pa pb) h k2, m, leib_of_mem rich (hist_closed hG _ _ _) (pa2 pa pb) m⟩
/-- For function letters: ∗12·1 as printed gives ∗20·3 at letters of every order. -/
theorem star20_3_letters (hG : WFC G) (rich : Rich G) {as : Args} (pa : PredicativeA as) {y n : Nat} (hy : G y = some (.pred as n)) {c : CompMode} {ks : List Nat} (k : lenA as ∈ ks) :
    HTrace G (Hist G c .letters ks) (allN as (.iff (inC as (.atom (sp (lenA as) (free y)))) (.atom (sp (lenA as) (free y))))) :=
  m_3 rich (hist_closed hG _ _ _) pa ⟨_, sp_has as (.var hy)⟩ (red_letter pa hy k)

/-! ## 2. ∗20·2 and ∗20·3 are not free -/

abbrev lettN (as : Args) (y : Nat) : RF := .atom (sp (lenA as) (free y))
theorem red_lett (as : Args) (y : Nat) : RedAt G Ax as (lettN as y) ↔ HTrace G Ax (redN as y) := by
  rw [redN_eq, ← comp_closed (t := free y) trivial]
/-- **∗20·2 (∗21·2, …) for a letter of order 2 or more, with reducibility for fewer
    arguments only.** For k = 0 there is no reducibility for classes, and ∗20·2 fails;
    for k = 1 there is ∗12·1, and ∗21·2 fails. -/
theorem reflexivity_not_free (hG : WFC G) (rich : Rich G) {c : CompMode} {r : RedMode} {ks : List Nat} {k : Nat} (l : ∀ i ∈ ks, i ≤ k) {y n : Nat}
    (hy : G y = some (.pred (inds (k+1)) n)) (hn : 2 ≤ n) : ¬ CThm G (Hist G c r ks) (eqC (inds (k+1)) (lettN (inds (k+1)) y) (lettN (inds (k+1)) y)) := fun d =>
  arity_survives hG rich l hy hn <| (red_lett _ _).mp <|
    (g_2 rich (hist_closed hG _ _ _) (predicative_inds _).1 (show TY G _ (.atom _) from ⟨_, sp_has _ (.var hy)⟩)).mp d
/-- From a predicative equivalent of ∼ψ to one of ψ, given that predicative functions have
    predicative negations. -/
theorem neg_sem (rich : Rich G) {as : Args} (pa : PredicativeA as) {ψ : RF} (n : ∀ z, G z = some (cl as) → RedAt G Ax as (.neg (lettN as z)))
    (v : ∀ w, HTrace G Ax w → M.Valid G w) {σ : Nat → M.D} (m : M.Mod G σ) (ρ : Nat → M.D) :
    (∃ g, M.S (cl as) g ∧ M.agS as (M.tru σ (.neg ψ)) g ρ) → ∃ g, M.S (cl as) g ∧ M.agS as (M.tru σ ψ) g ρ := by
  rintro ⟨g, sg, k⟩
  obtain ⟨z, _, hz⟩ := rich _ (predicative_wf _ (cl_pred pa)) 0
  obtain ⟨u, su, l⟩ := red_sem (n z hz) v (mod_update m hz sg) ρ
  refine ⟨u, su, (agS_list as u ρ).mpr fun x hx => ?_⟩
  have k := (agS_list as g ρ).mp k x hx
  have l := (agS_list as u ρ).mp l x hx
  have e := (agS_list as g ρ).mp ((agS_sp (M := M) (σ := fun i => if i = z then g else σ i) as (still_free _ ρ _ z)).mpr (by simp only [↓reduceIte]; exact co_refl _ _)) x hx
  have k' : ¬ M.tru σ ψ (pushL x ρ) ↔ M.tr (M.apL g x) := k
  exact Classical.not_not.symm.trans ((not_congr (k'.trans e.symm)).trans l)
/-- **∗20·3 (∗21·3, …) likewise**: it fails for the letter or for its negation. -/
theorem membership_not_free (hG : WFC G) (rich : Rich G) {c : CompMode} {r : RedMode} {ks : List Nat} {k : Nat} (l : ∀ i ∈ ks, i ≤ k) {y n : Nat}
    (hy : G y = some (.pred (inds (k+1)) n)) (hn : 2 ≤ n) :
    ¬ (HTrace G (Hist G c r ks) (allN (inds (k+1)) (.iff (inC (inds (k+1)) (lettN (inds (k+1)) y)) (lettN (inds (k+1)) y))) ∧
       HTrace G (Hist G c r ks) (allN (inds (k+1)) (.iff (inC (inds (k+1)) (.neg (lettN (inds (k+1)) y))) (.neg (lettN (inds (k+1)) y))))) := by
  rintro ⟨d, e⟩
  have up : ∀ w, Hist G c r ks w → HTrace G (Hist G .order r ks) w := fun w h => by
    rcases h with h | h
    · cases c with
      | off => exact h.elim
      | strict => exact .ax (.inl (hmat_order h))
      | order => exact .ax (.inl h)
    · exact .ax (.inr h)
  have cc := hist_closed (G := G) hG .order r ks
  have pa : PredicativeA (inds (k+1)) := (predicative_inds _).1
  have t : TY G (pushN (inds (k+1)) rnil) (lettN (inds (k+1)) y) := ⟨_, sp_has _ (.var hy)⟩
  have d := (m_3_iff rich cc pa t).mp (d.mono up)
  have e := (m_3_iff rich cc pa (ψ := .neg (lettN (inds (k+1)) y)) t).mp (e.mono up)
  have neg : ∀ z, G z = some (cl (inds (k+1))) → RedAt G (Hist G .order r ks) (inds (k+1)) (.neg (lettN (inds (k+1)) z)) := fun z hz => by
    have o : ordT G (pushN (inds (k+1)) rnil) (free z) ≤ maxOrder (inds (k+1)) + 1 := by show look G z ≤ _; simp only [look, hz]; exact Nat.le_refl _
    exact     .ax (.inl (hmat_order (.mk ⟨⟨predicativeA_wf _ pa, Nat.lt_succ_self _⟩, ⟨_, sp_has _ (.var hz)⟩, sp_ord _ (Nat.le_succ _) o⟩ pa trivial)))
  refine arity_survives (c := .order) (r := r) hG rich l hy hn ((red_lett _ _).mp ?_)
  have o : CTyped G rnil (.base (compN (inds (k+1)) (maxOrder (inds (k+1)) + 1) (lettN (inds (k+1)) y))) := by
    have c := cv_typed (G := G) (inds (k+1)) rnil; have l := q_lN (as := inds (k+1)) t (cl (inds (k+1)))
    exact ⟨cl_pred pa, allN_q pa ⟨⟨l, c⟩, c, l⟩⟩
  refine c_valid (c := .base (compN (inds (k+1)) (maxOrder (inds (k+1)) + 1) (lettN (inds (k+1)) y))) rich cc o fun M v σ m ρ => (tru_compN σ ρ).mpr ?_
  by_cases x : ∃ l, M.Ls (inds (k+1)) l ∧ ¬ M.tru σ (lettN (inds (k+1)) y) (pushL l ρ)
  · exact neg_sem rich pa neg v m ρ ((tru_compN σ ρ).mp ((tru_imp _ _ _ _).mp (v _ e σ m ρ) ((tru_exN _ ρ).mpr x)))
  · by_cases w : ∃ l, M.Ls (inds (k+1)) l
    · obtain ⟨l, h⟩ := w
      exact (tru_compN σ ρ).mp ((tru_imp _ _ _ _).mp (v _ d σ m ρ) ((tru_exN _ ρ).mpr ⟨l, h, Classical.byContradiction fun n => x ⟨l, h, n⟩⟩))
    · obtain ⟨z, _, hz⟩ := rich _ (predicative_wf _ (cl_pred pa)) 0
      exact ⟨_, m z _ hz, (agS_list _ _ ρ).mpr fun l h => (w ⟨l, h⟩).elim⟩

/-! ## 3. Identical functions that are not coextensive -/

/-- The individuals are 0 and 1; 2 is the function that is true of 1 alone; 3 is true of
    everything, and is the only function of functions. -/
def Blind : Str where
  D := Nat
  app f x := if f = 2 then x else 1
  tr n := n = 1
  S c n := match c with
    | .ind => n < 2
    | .pred (.cons .ind .nil) 1 => n = 2 ∨ n = 3
    | _ => n = 3
  junk := 0
/-- **∗20·14 with neither comprehension nor reducibility**: ẑ(f!z) = ẑ(g!z) does not give
    f!x ≡ₓ g!x. -/
theorem identity_not_extensional {f g : Nat} (hf : G f = some (one .ind 1)) (hg : G g = some (one .ind 1)) (ne : f ≠ g) {r : RedMode} :
    ¬ CThm G (Hist G .off r []) (.imp (eqC (A1 .ind) (lettN (A1 .ind) f) (lettN (A1 .ind) g)) (.base (allN (A1 .ind) (.iff (lettN (A1 .ind) f) (lettN (A1 .ind) g))))) := fun d => by
  have d : ∀ (σ : Nat → Blind.D), Blind.Mod G σ → ∀ ρ, _ := fun σ m ρ => c_sound (M := Blind) d (fun w h => h.elim False.elim fun ⟨_, h, _⟩ => by cases h) m ρ
  let τ : Nat → Nat := fun i => if i = f then 2 else match G i with
    | some .ind => 0
    | _ => 3
  let σ : Nat → Blind.D := τ
  have m : Blind.Mod G σ := fun i c h => by
    by_cases e : i = f
    · subst e; rw [hf] at h; cases h
      have : τ i = 2 := by simp [τ]
      exact .inl this
    · cases c with
      | ind =>
        have : τ i = 0 := by simp [τ, e, h]
        show τ i < 2
        omega
      | pred as n =>
        have t : τ i = 3 := by simp [τ, e, h]
        show Blind.S (.pred as n) (τ i)
        rw [t]
        unfold Blind; dsimp only
        split
        · contradiction
        · exact .inr rfl
        · rfl
  have ef : σ f = (2 : Nat) := by show τ f = 2; simp [τ]
  have eg : σ g = (3 : Nat) := by show τ g = 3; simp [τ, Ne.symm ne, hg]
  have k := (c_imp _ _ _ _).mp (d σ m fun _ => (0 : Nat))
  have k := k ((sem_eqC (M := Blind) (A1 .ind) σ _ _ _).mpr ⟨σ f, m f _ hf, (agS_sp (A1 .ind) (still_free σ _ _ f)).mpr (co_refl _ _), σ g, m g _ hg, (agS_sp (A1 .ind) (still_free σ _ _ g)).mpr (co_refl _ _), fun F hF _ => by
    have hF : F = (3 : Nat) := hF
    subst hF; rfl⟩)
  have k := (tru_co (M := Blind) (A1 .ind) _ _ _).mp k (0 : Nat) (Nat.zero_lt_succ _)
  have k : Blind.tr (Blind.app (σ f) (0 : Nat)) ↔ Blind.tr (Blind.app (σ g) (0 : Nat)) := k
  rw [ef, eg] at k
  exact absurd (k.mpr rfl) (by show ¬ (0 : Nat) = 1; decide)
end M3

#print axioms M3.premisses_1
#print axioms M3.premisses_2
#print axioms M3.premisses_2_strict
#print axioms M3.star20_3_letters
#print axioms M3.red_lett
#print axioms M3.reflexivity_not_free
#print axioms M3.neg_sem
#print axioms M3.membership_not_free
#print axioms M3.identity_not_extensional
