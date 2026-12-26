import Research.M3.HistoricalStar13
import Research.M3.Intensional
/-
CC-082, CC-083, CC-084 · Descriptions as incomplete symbols.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

PM ∗14·01 defines not "(ιx)(φx)" but propositions in which it occurs, and the
definition speaks of a *scope*. So here there is no term for a description. `DF`
extends the formulas by two forms:

  scope a φ ψ   [(ιx)(φx)] . ψ(ιx)(φx)     φ and ψ each bind one variable;
                                           in ψ it marks the place of the description
  exists! a φ   E!(ιx)(φx)                 (`DF.E`)

The scope is part of the formula, so no convention is needed to read one; PM's
convention (the smallest proposition) is a way of writing. φ and ψ may themselves
contain descriptions. `elim` replaces both forms by their definientia:

  ∗14·01  (∃b) : φx .≡ₓ. x = b : ψb        ∗14·02  (∃b) : φx .≡ₓ. x = b .

Proved of it: it respects types and predicative apparent variables
(`elim_typed`); it commutes with substitution, so it captures nothing
(`elim_apply`); it is true exactly when the description form is, by a clause given
independently (`elim_true`). Nothing is added to the calculus: no operator from
functions to individuals, no choice, no assumption that anything is described.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {M : Str}

/-! ## 1. Formulas with descriptions, and their elimination -/

inductive DF where
  | base (p : RF)
  | neg (d : DF)
  | disj (d e : DF)
  | bind (k : Q) (a : RTy) (d : DF)
  | scope (a : RTy) (φ ψ : DF)
  | E (a : RTy) (φ : DF)
abbrev DF.imp (d e : DF) : DF := .disj (.neg d) e
abbrev DF.conj (d e : DF) : DF := .neg (.disj (.neg d) (.neg e))
abbrev DF.iff (d e : DF) : DF := .conj (.imp d e) (.imp e d)
abbrev DF.all (a : RTy) (d : DF) : DF := .bind .univ a d
abbrev DF.ex (a : RTy) (d : DF) : DF := .bind .exist a d

/-- A new variable between the first and the others. -/
abbrev lift1 (p : RF) : RF := rapply (under weak) p
/-- φx .≡ₓ. x = b, with b the loose variable. -/
abbrev isThe (a : RTy) (p : RF) : RF := .all a (.iff (lift1 p) (identT a (bound 0) (bound 1)))
def elim : DF → RF
  | .base p => p
  | .neg d => .neg (elim d)
  | .disj d e => .disj (elim d) (elim e)
  | .bind k a d => .bind k a (elim d)
  | .scope a φ ψ => .ex a (.conj (isThe a (elim φ)) (elim ψ))
  | .E a φ => .ex a (isThe a (elim φ))
/-- Substitution in formulas with descriptions. -/
def dapply (s : Action) : DF → DF
  | .base p => .base (rapply s p)
  | .neg d => .neg (dapply s d)
  | .disj d e => .disj (dapply s d) (dapply s e)
  | .bind k a d => .bind k a (dapply (under s) d)
  | .scope a φ ψ => .scope a (dapply (under s) φ) (dapply (under s) ψ)
  | .E a φ => .E a (dapply (under s) φ)

/-- ∗14·01 and ∗14·02, as identities. -/
theorem star14_01 (a : RTy) (φ ψ : DF) : elim (.scope a φ ψ) = .ex a (.conj (isThe a (elim φ)) (elim ψ)) := rfl
theorem star14_02 (a : RTy) (φ : DF) : elim (.E a φ) = .ex a (isThe a (elim φ)) := rfl

theorem lift1_apply (s : Action) (p : RF) : rapply (under (under s)) (lift1 p) = lift1 (rapply (under s) p) := by
  let e : Action := ⟨fun z => liftT (s.name z), fun i => liftT (s.idx i)⟩
  have h : Then weak (under s) e := ⟨fun _ => rfl, fun _ => rfl⟩
  have k : Then s weak e := ⟨fun _ => act_weak' _, fun _ => act_weak' _⟩
  exact (rapply_then (then_under h)).trans (rapply_then (then_under k)).symm
theorem identT_apply (a : RTy) (s : Action) (t u : T) : rapply s (identT a t u) = identT a (act s t) (act s u) := by
  have h : ∀ t, act (under s) (liftT t) = liftT (act s t) := fun t => weaken_act s t
  show RF.all _ (.imp (.atom (app (bound 0) (act (under s) (liftT t)))) (.atom (app (bound 0) (act (under s) (liftT u))))) = _
  rw [h, h]
/-- **Elimination commutes with substitution**: no variable is captured. -/
theorem elim_apply : ∀ (d : DF) (s : Action), elim (dapply s d) = rapply s (elim d)
  | .base _, _ => rfl
  | .neg d, s => congrArg RF.neg (elim_apply d s)
  | .disj d e, s => by show RF.disj _ _ = RF.disj _ _; rw [elim_apply d s, elim_apply e s]
  | .bind k a d, s => congrArg (RF.bind k a) (elim_apply d (under s))
  | .scope a φ ψ, s => by
    have h : rapply (under s) (isThe a (elim φ)) = isThe a (rapply (under s) (elim φ)) := by
      show RF.all a (.iff (rapply (under (under s)) (lift1 (elim φ))) (rapply (under (under s)) (identT a (bound 0) (bound 1)))) = _
      rw [lift1_apply, identT_apply]; rfl
    show RF.ex a (.conj (isThe a (elim (dapply (under s) φ))) (elim (dapply (under s) ψ))) = .ex a (.conj (rapply (under s) (isThe a (elim φ))) (rapply (under s) (elim ψ)))
    rw [elim_apply φ, elim_apply ψ, h]
  | .E a φ, s => by
    have h : rapply (under s) (isThe a (elim φ)) = isThe a (rapply (under s) (elim φ)) := by
      show RF.all a (.iff (rapply (under (under s)) (lift1 (elim φ))) (rapply (under (under s)) (identT a (bound 0) (bound 1)))) = _
      rw [lift1_apply, identT_apply]; rfl
    show RF.ex a (isThe a (elim (dapply (under s) φ))) = .ex a (rapply (under s) (isThe a (elim φ)))
    rw [elim_apply φ, h]

/-! ## 2. Types -/

/-- A formula with descriptions is significant if φ and ψ are, for a variable of
    the type described. Whether anything is described does not matter. -/
def DTyped (G : RCtx) : RCtx → DF → Prop
  | B, .base p => QTyped Predicative G B p
  | B, .neg d => DTyped G B d
  | B, .disj d e => DTyped G B d ∧ DTyped G B e
  | B, .bind _ a d => Predicative a ∧ DTyped G (rpush a B) d
  | B, .scope a φ ψ => Predicative a ∧ DTyped G (rpush a B) φ ∧ DTyped G (rpush a B) ψ
  | B, .E a φ => Predicative a ∧ DTyped G (rpush a B) φ
theorem q_ident {a : RTy} (pa : Predicative a) {B : RCtx} {t u : T} (ht : RHas G B t a) (hu : RHas G B u a) : QTyped Predicative G B (identT a t u) :=
  qtyped_predicative.mpr ⟨identT_ok (predicative_wf a pa) ht hu, pb_ident pa t u⟩
theorem q_isThe {a : RTy} (pa : Predicative a) {B : RCtx} {p : RF} (h : QTyped Predicative G (rpush a B) p) : QTyped Predicative G (rpush a B) (isThe a p) :=
  have l : QTyped Predicative G (rpush a (rpush a B)) (lift1 p) := qtyped_apply (rmaps_under (weak_rmaps a B) a) h
  have i := q_ident (G := G) pa (B := rpush a (rpush a B)) (t := bound 0) (u := bound 1) (.idx rfl) (.idx rfl)
  ⟨pa, ⟨l, i⟩, i, l⟩
/-- **Elimination yields formulas of the historical calculus.** -/
theorem elim_typed {d : DF} : ∀ {B : RCtx}, DTyped G B d → QTyped Predicative G B (elim d) := by
  induction d with
  | base _ => exact id
  | neg _ ih => exact fun h => ih h
  | disj _ _ ih jh => exact fun h => ⟨ih h.1, jh h.2⟩
  | bind _ _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | scope _ _ _ ih jh => exact fun h => ⟨h.1, q_isThe h.1 (ih h.2.1), jh h.2.2⟩
  | E _ _ ih => exact fun h => ⟨h.1, q_isThe h.1 (ih h.2)⟩
theorem dtyped_apply {d : DF} : ∀ {s : Action} {B D : RCtx}, RMaps s G B D → DTyped G B d → DTyped G D (dapply s d) := by
  induction d with
  | base _ => exact fun m h => qtyped_apply m h
  | neg _ ih => exact fun m h => ih m h
  | disj _ _ ih jh => exact fun m h => ⟨ih m h.1, jh m h.2⟩
  | bind _ a _ ih => exact fun m h => ⟨h.1, ih (rmaps_under m a) h.2⟩
  | scope a _ _ ih jh => exact fun m h => ⟨h.1, ih (rmaps_under m a) h.2.1, jh (rmaps_under m a) h.2.2⟩
  | E a _ ih => exact fun m h => ⟨h.1, ih (rmaps_under m a) h.2⟩

/-! ## 3. Truth -/

/-- b has φ, and whatever has φ is the same as b. -/
def Str.the (M : Str) (a : RTy) (P : M.D → Prop) (b : M.D) : Prop := ∀ x, M.S a x → (P x ↔ M.same a x b)
/-- Truth of formulas with descriptions, stated without the elimination. -/
def dtru (M : Str) (σ : Nat → M.D) : DF → (Nat → M.D) → Prop
  | .base p, ρ => M.tru σ p ρ
  | .neg d, ρ => ¬ dtru M σ d ρ
  | .disj d e, ρ => dtru M σ d ρ ∨ dtru M σ e ρ
  | .bind .univ a d, ρ => ∀ v, M.S a v → dtru M σ d (scons v ρ)
  | .bind .exist a d, ρ => ∃ v, M.S a v ∧ dtru M σ d (scons v ρ)
  | .scope a φ ψ, ρ => ∃ b, M.S a b ∧ M.the a (fun x => dtru M σ φ (scons x ρ)) b ∧ dtru M σ ψ (scons b ρ)
  | .E a φ, ρ => ∃ b, M.S a b ∧ M.the a (fun x => dtru M σ φ (scons x ρ)) b
theorem tru_lift1 (σ ρ : Nat → M.D) (v w : M.D) (p : RF) : M.tru σ (lift1 p) (scons w (scons v ρ)) ↔ M.tru σ p (scons w ρ) :=
  tru_apply (SRep.under ⟨fun _ => rfl, fun _ => rfl⟩ w)
theorem tru_isThe (σ ρ : Nat → M.D) (a : RTy) (p : RF) (b : M.D) : M.tru σ (isThe a p) (scons b ρ) ↔ M.the a (fun x => M.tru σ p (scons x ρ)) b :=
  forall_congr' fun x => imp_congr .rfl (by rw [tru_iff, tru_lift1, tru_identT]; exact .rfl)
/-- **The elimination is correct**: the eliminated formula is true exactly when the
    formula with descriptions is, in every structure. -/
theorem elim_true (σ : Nat → M.D) : ∀ (d : DF) (ρ : Nat → M.D), M.tru σ (elim d) ρ ↔ dtru M σ d ρ
  | .base _, _ => .rfl
  | .neg d, ρ => not_congr (elim_true σ d ρ)
  | .disj d e, ρ => or_congr (elim_true σ d ρ) (elim_true σ e ρ)
  | .bind .univ _ d, _ => forall_congr' fun _ => imp_congr .rfl (elim_true σ d _)
  | .bind .exist _ d, _ => exists_congr fun _ => and_congr .rfl (elim_true σ d _)
  | .scope a φ ψ, ρ => exists_congr fun b => and_congr .rfl <| (tru_conj _ _ _ _).trans <| and_congr
      ((tru_isThe σ ρ a _ b).trans (forall_congr' fun _ => imp_congr .rfl (iff_congr (elim_true σ φ _) .rfl))) (elim_true σ ψ _)
  | .E a φ, ρ => exists_congr fun b => and_congr .rfl <|
      (tru_isThe σ ρ a _ b).trans (forall_congr' fun _ => imp_congr .rfl (iff_congr (elim_true σ φ _) .rfl))

theorem d_imp (σ ρ : Nat → M.D) (d e : DF) : dtru M σ (.imp d e) ρ ↔ (dtru M σ d ρ → dtru M σ e ρ) := by
  show ¬ dtru M σ d ρ ∨ dtru M σ e ρ ↔ _
  by_cases h : dtru M σ d ρ <;> simp [h]
theorem d_conj (σ ρ : Nat → M.D) (d e : DF) : dtru M σ (.conj d e) ρ ↔ (dtru M σ d ρ ∧ dtru M σ e ρ) := by
  show ¬ (¬ dtru M σ d ρ ∨ ¬ dtru M σ e ρ) ↔ _
  by_cases h : dtru M σ d ρ <;> by_cases k : dtru M σ e ρ <;> simp [h, k]
theorem d_iff (σ ρ : Nat → M.D) (d e : DF) : dtru M σ (.iff d e) ρ ↔ (dtru M σ d ρ ↔ dtru M σ e ρ) := by
  rw [d_conj, d_imp, d_imp]; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- A theorem about descriptions is a theorem of the calculus after elimination. -/
abbrev DThm (G : RCtx) (Ax : RF → Prop) (d : DF) : Prop := HTrace G Ax (elim d)
/-- Derivability from truth in all structures of a closed theory. -/
theorem d_valid (rich : Rich G) (cl : Closed Predicative G Ax) {d : DF} (o : DTyped G rnil d)
    (v : ∀ M : Str, (∀ w, HTrace G Ax w → M.Valid G w) → ∀ σ, M.Mod G σ → ∀ ρ, dtru M σ d ρ) : DThm G Ax d :=
  have q := qtyped_predicative.mp (elim_typed o)
  h_valid rich cl q.1 q.2 fun M h σ m ρ => (elim_true σ d ρ).mpr (v M h σ m ρ)
theorem d_sound {d : DF} (h : DThm G Ax d) (v : ∀ w, Ax w → M.Valid G w) {σ : Nat → M.D} (m : M.Mod G σ) (ρ : Nat → M.D) : dtru M σ d ρ :=
  (elim_true σ d ρ).mp (s_sound v (qtrace_predicative.mpr h) σ m ρ)

/-! ## 4. Primary and secondary occurrence -/

/-- [(ιx)(φx)] . ∼χ(ιx)(φx)  and  ∼{[(ιx)(φx)] . χ(ιx)(φx)}. -/
abbrev primNeg (a : RTy) (φ χ : RF) : DF := .scope a (.base φ) (.neg (.base χ))
abbrev secNeg (a : RTy) (φ χ : RF) : DF := .neg (.scope a (.base φ) (.base χ))

/-- In the structure `Tagged` there are two individuals; every condition is a
    function, and sameness of individuals is identity. -/
theorem tagged_same {a : RTy} {u v : TObj} (hu : Tagged.S a u) (hv : Tagged.S a v) : Tagged.same a u v ↔ u = v := by
  constructor
  · intro h
    obtain ⟨u, rfl⟩ := hu; obtain ⟨v, rfl⟩ := hv
    let e : TA (.cons a .nil) := fun w => (w = u : Prop)
    have := h ⟨one a (order a + 1), (false, e)⟩ ⟨_, rfl⟩
    have r1 : ∀ w, Tagged.app ⟨one a (order a + 1), (false, e)⟩ ⟨a, w⟩ = ⟨.pred .nil (order a + 1), (false, (w = u : Prop))⟩ := fun w => tagApp_eq (r := .nil) false e w
    have this : Tagged.tr (Tagged.app ⟨one a (order a + 1), (false, e)⟩ ⟨a, u⟩) → Tagged.tr (Tagged.app ⟨one a (order a + 1), (false, e)⟩ ⟨a, v⟩) := this
    rw [r1, r1] at this
    exact congrArg _ (this rfl : v = u).symm
  · rintro rfl; exact fun _ _ => id
theorem tagged_inds : Tagged.S .ind ⟨.ind, true⟩ ∧ Tagged.S .ind ⟨.ind, false⟩ ∧ (⟨.ind, true⟩ : TObj) ≠ ⟨.ind, false⟩ :=
  ⟨⟨true, rfl⟩, ⟨false, rfl⟩, fun h => by have := eq_of_heq (Sigma.mk.inj h).2; cases this⟩

/-- An assignment in which the function names f and g have given extensions. -/
theorem tagged_assign {f g : Nat} (hf : G f = some (one .ind 1)) (hg : G g = some (one .ind 1)) (ne : f ≠ g) (P R : Bool → Prop) :
    ∃ σ : Nat → TObj, Tagged.Mod G σ ∧ ∀ ρ : Nat → TObj, ∀ x : Bool, (Tagged.tru σ (.atom (app (free f) (bound 0))) (scons ⟨.ind, x⟩ ρ) ↔ P x) ∧
      (Tagged.tru σ (.atom (app (free g) (bound 0))) (scons ⟨.ind, x⟩ ρ) ↔ R x) := by
  have base : Tagged.Mod G fun i => match G i with | some a => ⟨a, td_default a⟩ | none => ⟨.ind, true⟩ := fun i a e => ⟨td_default a, by simp [e]⟩
  let e1 : TA (.cons .ind .nil) := P
  let e2 : TA (.cons .ind .nil) := R
  let ff : TObj := ⟨one .ind 1, (false, e1)⟩
  let gg : TObj := ⟨one .ind 1, (false, e2)⟩
  refine ⟨_, mod_update (mod_update base hf ⟨_, (rfl : ff = _)⟩) hg ⟨_, (rfl : gg = _)⟩, fun ρ x => ⟨?_, ?_⟩⟩
  · show Tagged.tr (Tagged.app (ite _ _ _) _) ↔ _
    simp only [ne]
    show Tagged.tr (Tagged.app ff ⟨.ind, x⟩) ↔ _
    rw [show Tagged.app ff ⟨.ind, x⟩ = ⟨.pred .nil 1, (false, P x)⟩ from tagApp_eq (a := .ind) (r := .nil) false e1 x]; exact .rfl
  · show Tagged.tr (Tagged.app (ite _ _ _) _) ↔ _
    simp only
    show Tagged.tr (Tagged.app gg ⟨.ind, x⟩) ↔ _
    rw [show Tagged.app gg ⟨.ind, x⟩ = ⟨.pred .nil 1, (false, R x)⟩ from tagApp_eq (a := .ind) (r := .nil) false e2 x]; exact .rfl

section Failure
variable {f g : Nat} (hf : G f = some (one .ind 1)) (hg : G g = some (one .ind 1)) (ne : f ≠ g) (c : CompMode) (r : RedMode) (ks : List Nat)
include hf hg ne

/-- If φ does not hold of exactly one individual, "∼χ(ιx)(φx)" is false with the
    description primary and true with it secondary. -/
theorem primary_secondary_differ (P R : Bool → Prop) (n : ¬ ∃ b, ∀ x, P x ↔ x = b) :
    ¬ DThm G (Hist G c r ks) (.imp (secNeg .ind (.atom (app (free f) (bound 0))) (.atom (app (free g) (bound 0)))) (primNeg .ind (.atom (app (free f) (bound 0))) (.atom (app (free g) (bound 0))))) := fun d => by
  obtain ⟨σ, m, h⟩ := tagged_assign hf hg ne P R
  let ρ : Nat → TObj := fun _ => ⟨.ind, true⟩
  have no : ∀ b, Tagged.S .ind b → ¬ Tagged.the .ind (fun x => Tagged.tru σ (.atom (app (free f) (bound 0))) (scons x ρ)) b := by
    rintro _ ⟨b, rfl⟩ k
    refine n ⟨b, fun x => ?_⟩
    have := k ⟨.ind, x⟩ ⟨x, rfl⟩
    rw [tagged_same (a := .ind) ⟨x, rfl⟩ ⟨b, rfl⟩] at this
    exact (h ρ x).1.symm.trans (this.trans ⟨fun e => eq_of_heq (Sigma.mk.inj e).2, fun e => e ▸ rfl⟩)
  obtain ⟨b, sb, k, _⟩ := (d_imp _ _ _ _).mp (d_sound d (tagged_all c r ks) m ρ) fun ⟨b, sb, k, _⟩ => no b sb k
  exact no b sb k
/-- The present King of France: nothing has φ. -/
theorem nonexistence : ¬ DThm G (Hist G c r ks) (.imp (secNeg .ind (.atom (app (free f) (bound 0))) (.atom (app (free g) (bound 0)))) (primNeg .ind (.atom (app (free f) (bound 0))) (.atom (app (free g) (bound 0))))) :=
  primary_secondary_differ hf hg ne c r ks (fun _ => False) (fun _ => True) fun ⟨b, h⟩ => (h b).mpr rfl
/-- Two things have φ. -/
theorem nonuniqueness : ¬ DThm G (Hist G c r ks) (.imp (secNeg .ind (.atom (app (free f) (bound 0))) (.atom (app (free g) (bound 0)))) (primNeg .ind (.atom (app (free f) (bound 0))) (.atom (app (free g) (bound 0))))) :=
  primary_secondary_differ hf hg ne c r ks (fun _ => True) (fun _ => True) fun ⟨b, h⟩ => by
    have := (h (!b)).mp trivial; cases b <;> cases this
/-- Nor is "χ or not χ" of the description a theorem with the larger scope: PM
    p. 182, "the present King of France is neither bald nor not bald". -/
theorem no_excluded_middle : ¬ DThm G (Hist G c r ks) (.scope .ind (.base (.atom (app (free f) (bound 0)))) (.disj (.base (.atom (app (free g) (bound 0)))) (.neg (.base (.atom (app (free g) (bound 0))))))) := fun d => by
  obtain ⟨σ, m, h⟩ := tagged_assign hf hg ne (fun _ => False) (fun _ => True)
  obtain ⟨_, ⟨b, rfl⟩, k, _⟩ := d_sound d (tagged_all c r ks) m fun _ => ⟨.ind, true⟩
  have := (k ⟨.ind, b⟩ ⟨b, rfl⟩).mpr (same_refl _)
  exact (h _ b).1.mp this
end Failure

end M3

#print axioms M3.star14_01
#print axioms M3.star14_02
#print axioms M3.lift1_apply
#print axioms M3.identT_apply
#print axioms M3.elim_apply
#print axioms M3.q_ident
#print axioms M3.q_isThe
#print axioms M3.elim_typed
#print axioms M3.dtyped_apply
#print axioms M3.tru_lift1
#print axioms M3.tru_isThe
#print axioms M3.elim_true
#print axioms M3.d_imp
#print axioms M3.d_conj
#print axioms M3.d_iff
#print axioms M3.d_valid
#print axioms M3.d_sound
#print axioms M3.tagged_same
#print axioms M3.tagged_inds
#print axioms M3.tagged_assign
#print axioms M3.primary_secondary_differ
#print axioms M3.nonexistence
#print axioms M3.nonuniqueness
#print axioms M3.no_excluded_middle
