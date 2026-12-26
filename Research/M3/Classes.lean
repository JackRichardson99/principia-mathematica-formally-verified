import Research.M3.DescriptionMeta
import Research.M3.PrintedLines
/-
CC-109, CC-110, CC-114 · Classes and relations as incomplete symbols.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

There is no term for a class. `CF` extends the formulas by the forms of ∗14 and by one more:

  cls as ψ f     f{ẑ(ψz)}  if as = [a]          f{x̂ŷψ(x,y)}  if as = [a, b]

ψ binds the arguments; f binds one variable, which marks the place of the class. The
scope is part of the formula. The definition, ∗20·01 and ∗21·01, is `celim`:

  f{ẑ(ψz)} .=: (∃φ) : φ!x .≡ₓ. ψx : f{φ!ẑ}

φ is of the *predicative* type of functions of those arguments, `cl as`. So the difference
between ∗12·1 (one argument) and ∗12·11 (two) stays visible as the list `as`. Greek and
capital letters used as apparent variables are not a new kind of variable either:
`allC`, `exC` are ∗20·07·071 and ∗21·07·071.

What is *not* here: class objects, comprehension for sets, power sets, or an axiom of
extensionality. Nothing is added to the calculus; every theorem on classes is a theorem
of `HTrace` about its elimination (`CThm`).

Proved: elimination removes every class (it ends in `DF`, then in `RF`), keeps types
(`celim_typed`), commutes with substitution, so nothing is captured (`celim_apply`), and is
true exactly when the class form is, by an independent clause (`celim_true`).
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {M : Str}

/-- The type of the predicative functions of arguments as. -/
abbrev cl (as : Args) : RTy := .pred as (maxOrder as + 1)
theorem cl_pred {as : Args} (h : PredicativeA as) : Predicative (cl as) := ⟨h, rfl⟩

/-! ## 1. Formulas with classes, relations and descriptions -/

inductive CF where
  | base (p : RF)
  | neg (d : CF)
  | disj (d e : CF)
  | bind (k : Q) (a : RTy) (d : CF)
  | scope (a : RTy) (φ ψ : CF)
  | E (a : RTy) (φ : CF)
  | cls (as : Args) (ψ f : CF)
abbrev CF.imp (d e : CF) : CF := .disj (.neg d) e
abbrev CF.conj (d e : CF) : CF := .neg (.disj (.neg d) (.neg e))
abbrev CF.iff (d e : CF) : CF := .conj (.imp d e) (.imp e d)
abbrev CF.all (a : RTy) (d : CF) : CF := .bind .univ a d
abbrev CF.ex (a : RTy) (d : CF) : CF := .bind .exist a d

def allD : Args → DF → DF
  | .nil, d => d
  | .cons a r, d => .bind .univ a (allD r d)
/-- "φ!(x, …)", φ being the variable next beyond the arguments. -/
abbrev cv (as : Args) : RF := .atom (sp (lenA as) (bound (lenA as)))
/-- ∗20·01 and ∗21·01, everywhere; descriptions are left. -/
def celim : CF → DF
  | .base p => .base p
  | .neg d => .neg (celim d)
  | .disj d e => .disj (celim d) (celim e)
  | .bind k a d => .bind k a (celim d)
  | .scope a φ ψ => .scope a (celim φ) (celim ψ)
  | .E a φ => .E a (celim φ)
  | .cls as ψ f => .bind .exist (cl as) (.conj (allD as (.iff (.base (cv as)) (dapply (undN (lenA as) weak) (celim ψ)))) (celim f))
/-- The formula of the calculus that is abbreviated. -/
abbrev cel (c : CF) : RF := elim (celim c)
def capply (s : Action) : CF → CF
  | .base p => .base (rapply s p)
  | .neg d => .neg (capply s d)
  | .disj d e => .disj (capply s d) (capply s e)
  | .bind k a d => .bind k a (capply (under s) d)
  | .scope a φ ψ => .scope a (capply (under s) φ) (capply (under s) ψ)
  | .E a φ => .E a (capply (under s) φ)
  | .cls as ψ f => .cls as (capply (undN (lenA as) s) ψ) (capply (under s) f)

/-- ∗20·01 for one argument and ∗21·01 for two, as identities. -/
theorem star20_01 (a : RTy) (ψ f : RF) : cel (.cls (.cons a .nil) (.base ψ) (.base f)) =
    .ex (cl (.cons a .nil)) (.conj (.all a (.iff (.atom (app (bound 1) (bound 0))) (lift1 ψ))) f) := rfl
theorem star21_01 (a b : RTy) (ψ f : RF) : cel (.cls (.cons a (.cons b .nil)) (.base ψ) (.base f)) =
    .ex (cl (.cons a (.cons b .nil))) (.conj (.all a (.all b (.iff (.atom (app (app (bound 2) (bound 1)) (bound 0))) (lift2 ψ)))) f) := rfl

/-! ## 2. Substitution -/

theorem dapply_then : ∀ (d : DF) {s t e : Action}, Then s t e → dapply t (dapply s d) = dapply e d
  | .base _, _, _, _, h => congrArg DF.base (rapply_then h)
  | .neg d, _, _, _, h => congrArg DF.neg (dapply_then d h)
  | .disj d e, _, _, _, h => by show DF.disj _ _ = DF.disj _ _; rw [dapply_then d h, dapply_then e h]
  | .bind k a d, _, _, _, h => congrArg (DF.bind k a) (dapply_then d (then_under h))
  | .scope a φ ψ, _, _, _, h => by show DF.scope a _ _ = DF.scope a _ _; rw [dapply_then φ (then_under h), dapply_then ψ (then_under h)]
  | .E a φ, _, _, _, h => congrArg (DF.E a) (dapply_then φ (then_under h))
theorem then_undN : ∀ (k : Nat) {s t e : Action}, Then s t e → Then (undN k s) (undN k t) (undN k e)
  | 0, _, _, _, h => h
  | k+1, _, _, _, h => then_undN k (then_under h)
theorem dapply_allD : ∀ (as : Args) (s : Action) (d : DF), dapply s (allD as d) = allD as (dapply (undN (lenA as) s) d)
  | .nil, _, _ => rfl
  | .cons a r, s, d => congrArg (DF.bind .univ a) (dapply_allD r (under s) d)
theorem elim_allD : ∀ (as : Args) (d : DF), elim (allD as d) = allN as (elim d)
  | .nil, _ => rfl
  | .cons a r, d => congrArg (RF.bind .univ a) (elim_allD r d)
theorem past (k : Nat) (s : Action) (d : DF) : dapply (undN k (under s)) (dapply (undN k weak) d) = dapply (undN k weak) (dapply (undN k s) d) := by
  let e : Action := ⟨fun z => liftT (s.name z), fun i => liftT (s.idx i)⟩
  have h : Then weak (under s) e := ⟨fun _ => rfl, fun _ => rfl⟩
  have j : Then s weak e := ⟨fun _ => act_weak' _, fun _ => act_weak' _⟩
  exact (dapply_then d (then_undN k h)).trans (dapply_then d (then_undN k j)).symm
/-- **Elimination of classes commutes with substitution**: no variable is captured. -/
theorem celim_apply : ∀ (c : CF) (s : Action), celim (capply s c) = dapply s (celim c)
  | .base _, _ => rfl
  | .neg d, s => congrArg DF.neg (celim_apply d s)
  | .disj d e, s => by show DF.disj _ _ = DF.disj _ _; rw [celim_apply d s, celim_apply e s]
  | .bind k a d, s => congrArg (DF.bind k a) (celim_apply d (under s))
  | .scope a φ ψ, s => by show DF.scope a _ _ = DF.scope a _ _; rw [celim_apply φ, celim_apply ψ]
  | .E a φ, s => congrArg (DF.E a) (celim_apply φ (under s))
  | .cls as ψ f, s => by
    have v : act (undN (lenA as) (under s)) (sp (lenA as) (bound (lenA as))) = sp (lenA as) (bound (lenA as)) := by
      rw [act_sp _ _ _ fun _ h => undN_lt _ h]
      exact congrArg (sp _) (undN_bound (lenA as) (under s) 0 0 rfl)
    have h : dapply (under s) (allD as (.iff (.base (cv as)) (dapply (undN (lenA as) weak) (celim ψ)))) = allD as (.iff (.base (cv as)) (dapply (undN (lenA as) weak) (celim (capply (undN (lenA as) s) ψ)))) := by
      rw [dapply_allD]
      show allD as (.iff (.base (.atom (act _ _))) (dapply _ _)) = _
      rw [v, past, celim_apply ψ]
    show DF.bind .exist (cl as) (.conj _ (celim (capply (under s) f))) = .bind .exist (cl as) (.conj (dapply (under s) _) (dapply (under s) (celim f)))
    rw [h, celim_apply f]
theorem cel_apply (c : CF) (s : Action) : cel (capply s c) = rapply s (cel c) := by
  show elim _ = _; rw [celim_apply, elim_apply]
/-- Only the abbreviated formulas matter: classes inside ψ or f may be eliminated first. -/
theorem cel_inside (as : Args) (ψ f : CF) : cel (.cls as ψ f) = cel (.cls as (.base (cel ψ)) (.base (cel f))) := by
  show RF.ex (cl as) (.conj (elim (allD as _)) _) = RF.ex (cl as) (.conj (elim (allD as _)) _)
  rw [elim_allD, elim_allD]
  show RF.ex (cl as) (.conj (allN as (.iff _ (elim (dapply _ _)))) _) = _
  rw [elim_apply]; rfl

/-! ## 3. Types -/

/-- f{ẑ(ψz)} is significant if ψ is, for the arguments, and f is, for predicative
    functions of them. -/
def CTyped (G : RCtx) : RCtx → CF → Prop
  | B, .base p => QTyped Predicative G B p
  | B, .neg d => CTyped G B d
  | B, .disj d e => CTyped G B d ∧ CTyped G B e
  | B, .bind _ a d => Predicative a ∧ CTyped G (rpush a B) d
  | B, .scope a φ ψ => Predicative a ∧ CTyped G (rpush a B) φ ∧ CTyped G (rpush a B) ψ
  | B, .E a φ => Predicative a ∧ CTyped G (rpush a B) φ
  | B, .cls as ψ f => PredicativeA as ∧ CTyped G (pushN as B) ψ ∧ CTyped G (rpush (cl as) B) f
theorem maps_undN : ∀ (as : Args) {s : Action} {B D : RCtx}, RMaps s G B D → RMaps (undN (lenA as) s) G (pushN as B) (pushN as D)
  | .nil, _, _, _, h => h
  | .cons b r, _, _, _, h => maps_undN r (rmaps_under h b)
theorem allD_typed : ∀ {as : Args} {B : RCtx} {d : DF}, PredicativeA as → DTyped G (pushN as B) d → DTyped G B (allD as d)
  | .nil, _, _, _, h => h
  | .cons _ _, _, _, w, h => ⟨w.1, allD_typed w.2 h⟩
theorem allN_q : ∀ {as : Args} {B : RCtx} {p : RF}, PredicativeA as → QTyped Predicative G (pushN as B) p → QTyped Predicative G B (allN as p)
  | .nil, _, _, _, h => h
  | .cons _ _, _, _, w, h => ⟨w.1, allN_q w.2 h⟩
theorem cv_typed (as : Args) (B : RCtx) : QTyped Predicative G (pushN as (rpush (cl as) B)) (cv as) :=
  ⟨_, sp_has as (.idx (pushN_at as _ 0))⟩
/-- **Elimination yields significant formulas**, with apparent variables of predicative type. -/
theorem celim_typed : ∀ {c : CF} {B : RCtx}, CTyped G B c → DTyped G B (celim c) := by
  intro c
  induction c with
  | base _ => exact id
  | neg _ ih => exact fun h => ih h
  | disj _ _ ih jh => exact fun h => ⟨ih h.1, jh h.2⟩
  | bind _ _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | scope _ _ _ ih jh => exact fun h => ⟨h.1, ih h.2.1, jh h.2.2⟩
  | E _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | cls as ψ f ih jh =>
    intro B h
    have k : DTyped G (pushN as (rpush (cl as) B)) (dapply (undN (lenA as) weak) (celim ψ)) := dtyped_apply (maps_undN as (weak_rmaps (cl as) B)) (ih h.2.1)
    exact ⟨cl_pred h.1, allD_typed h.1 ⟨⟨cv_typed as B, k⟩, k, cv_typed as B⟩, jh h.2.2⟩
theorem cel_typed {c : CF} {B : RCtx} (h : CTyped G B c) : QTyped Predicative G B (cel c) := elim_typed (celim_typed h)
theorem ctyped_apply {c : CF} : ∀ {s : Action} {B D : RCtx}, RMaps s G B D → CTyped G B c → CTyped G D (capply s c) := by
  induction c with
  | base _ => exact fun m h => qtyped_apply m h
  | neg _ ih => exact fun m h => ih m h
  | disj _ _ ih jh => exact fun m h => ⟨ih m h.1, jh m h.2⟩
  | bind _ a _ ih => exact fun m h => ⟨h.1, ih (rmaps_under m a) h.2⟩
  | scope a _ _ ih jh => exact fun m h => ⟨h.1, ih (rmaps_under m a) h.2.1, jh (rmaps_under m a) h.2.2⟩
  | E a _ ih => exact fun m h => ⟨h.1, ih (rmaps_under m a) h.2⟩
  | cls as _ _ ih jh => exact fun m h => ⟨h.1, ih (maps_undN as m) h.2.1, jh (rmaps_under m _) h.2.2⟩

/-! ## 4. Truth -/

/-- Truth of formulas with classes, stated without elimination: there is a predicative
    function with the extension of ψ, of which f is true. -/
def ctru (M : Str) (σ : Nat → M.D) : CF → (Nat → M.D) → Prop
  | .base p, ρ => M.tru σ p ρ
  | .neg d, ρ => ¬ ctru M σ d ρ
  | .disj d e, ρ => ctru M σ d ρ ∨ ctru M σ e ρ
  | .bind .univ a d, ρ => ∀ v, M.S a v → ctru M σ d (scons v ρ)
  | .bind .exist a d, ρ => ∃ v, M.S a v ∧ ctru M σ d (scons v ρ)
  | .scope a φ ψ, ρ => ∃ b, M.S a b ∧ M.the a (fun x => ctru M σ φ (scons x ρ)) b ∧ ctru M σ ψ (scons b ρ)
  | .E a φ, ρ => ∃ b, M.S a b ∧ M.the a (fun x => ctru M σ φ (scons x ρ)) b
  | .cls as ψ f, ρ => ∃ g, M.S (cl as) g ∧ M.agS as (ctru M σ ψ) g ρ ∧ ctru M σ f (scons g ρ)
theorem allN_comm {σ : Nat → M.D} {p q : RF} : ∀ (as : Args) (ρ : Nat → M.D), M.tru σ (allN as (.iff p q)) ρ ↔ M.tru σ (allN as (.iff q p)) ρ
  | .nil, _ => (tru_iff _ _ _ _).trans (Iff.comm.trans (tru_iff _ _ _ _).symm)
  | .cons _ r, _ => forall_congr' fun _ => imp_congr .rfl (allN_comm r _)
theorem agS_congr {P Q : (Nat → M.D) → Prop} (h : ∀ ρ, P ρ ↔ Q ρ) : ∀ (as : Args) (f : M.D) (ρ : Nat → M.D), M.agS as P f ρ ↔ M.agS as Q f ρ
  | .nil, _, _ => iff_congr (h _) .rfl
  | .cons _ r, _, _ => forall_congr' fun _ => imp_congr .rfl (agS_congr h r _ _)
/-- **The elimination is correct.** -/
theorem celim_true (σ : Nat → M.D) : ∀ (c : CF) (ρ : Nat → M.D), dtru M σ (celim c) ρ ↔ ctru M σ c ρ
  | .base _, _ => .rfl
  | .neg d, ρ => not_congr (celim_true σ d ρ)
  | .disj d e, ρ => or_congr (celim_true σ d ρ) (celim_true σ e ρ)
  | .bind .univ _ d, _ => forall_congr' fun _ => imp_congr .rfl (celim_true σ d _)
  | .bind .exist _ d, _ => exists_congr fun _ => and_congr .rfl (celim_true σ d _)
  | .scope a φ ψ, ρ => exists_congr fun _ => and_congr .rfl <| and_congr (forall_congr' fun _ => imp_congr .rfl (iff_congr (celim_true σ φ _) .rfl)) (celim_true σ ψ _)
  | .E a φ, ρ => exists_congr fun _ => and_congr .rfl <| forall_congr' fun _ => imp_congr .rfl (iff_congr (celim_true σ φ _) .rfl)
  | .cls as ψ f, ρ => exists_congr fun g => and_congr .rfl <| (d_conj _ _ _ _).trans <| and_congr (by
      rw [← elim_true, elim_allD]
      show M.tru σ (allN as (.iff (cv as) (elim (dapply _ _)))) _ ↔ _
      rw [elim_apply, allN_comm]
      exact (tru_agS as ⟨fun _ => rfl, fun _ => rfl⟩ (still_bound σ ρ (lenA as) g)).trans (agS_congr (fun ρ => (elim_true σ _ ρ).trans (celim_true σ ψ ρ)) as g ρ)) (celim_true σ f _)
theorem cel_true (σ ρ : Nat → M.D) (c : CF) : M.tru σ (cel c) ρ ↔ ctru M σ c ρ := (elim_true σ _ ρ).trans (celim_true σ c ρ)

theorem c_imp (σ ρ : Nat → M.D) (d e : CF) : ctru M σ (.imp d e) ρ ↔ (ctru M σ d ρ → ctru M σ e ρ) := by
  show ¬ ctru M σ d ρ ∨ ctru M σ e ρ ↔ _
  by_cases h : ctru M σ d ρ <;> simp [h]
theorem c_conj (σ ρ : Nat → M.D) (d e : CF) : ctru M σ (.conj d e) ρ ↔ (ctru M σ d ρ ∧ ctru M σ e ρ) := by
  show ¬ (¬ ctru M σ d ρ ∨ ¬ ctru M σ e ρ) ↔ _
  by_cases h : ctru M σ d ρ <;> by_cases k : ctru M σ e ρ <;> simp [h, k]
theorem c_iff (σ ρ : Nat → M.D) (d e : CF) : ctru M σ (.iff d e) ρ ↔ (ctru M σ d ρ ↔ ctru M σ e ρ) := by
  rw [c_conj, c_imp, c_imp]; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- A theorem on classes is a theorem of the calculus after elimination. -/
abbrev CThm (G : RCtx) (Ax : RF → Prop) (c : CF) : Prop := HTrace G Ax (cel c)
theorem c_valid (rich : Rich G) (cc : Closed Predicative G Ax) {c : CF} (o : CTyped G rnil c)
    (v : ∀ M : Str, (∀ w, HTrace G Ax w → M.Valid G w) → ∀ σ, M.Mod G σ → ∀ ρ, ctru M σ c ρ) : CThm G Ax c :=
  d_valid rich cc (celim_typed o) fun M h σ m ρ => (celim_true σ c ρ).mpr (v M h σ m ρ)
theorem c_sound {c : CF} (h : CThm G Ax c) (v : ∀ w, Ax w → M.Valid G w) {σ : Nat → M.D} (m : M.Mod G σ) (ρ : Nat → M.D) : ctru M σ c ρ :=
  (celim_true σ c ρ).mp (d_sound h v m ρ)

/-! ## 5. Variable classes, and classes of classes -/

/-- f{ẑ(φ!z)}, φ and the place of the class being each the loose variable of f. -/
abbrev clv (as : Args) (f : CF) : CF := .cls as (.base (cv as)) (capply (under weak) f)
/-- ∗20·07, ∗21·07 and ∗20·071, ∗21·071. -/
abbrev allC (as : Args) (f : CF) : CF := .bind .univ (cl as) (clv as f)
abbrev exC (as : Args) (f : CF) : CF := .bind .exist (cl as) (clv as f)
/-- ψ with one new variable next beyond the arguments. -/
abbrev lN (as : Args) (ψ : RF) : RF := rapply (undN (lenA as) weak) ψ
/-- ẑ(ψz) = ẑ(χz), the first with the larger scope; for two arguments, of relations. -/
abbrev eqC (as : Args) (ψ χ : RF) : CF := .cls as (.base ψ) (.cls as (.base (lN as χ)) (.base (identT (cl as) (bound 1) (bound 0))))
/-- ∗20·072, ∗21·072: [(ια)(fα)] . h(ια)(fα). -/
abbrev iotaC (as : Args) (f : CF) (h : CF) : CF := .ex (cl as) (.conj (.all (cl as) (.iff (clv as (capply (under weak) f)) (eqC as (cv as) (rapply (undN (lenA as) weak) (cv as))))) h)
/-- ∗20·08, ∗21·082: f{α̂(χα)}, a class of classes or of relations. -/
abbrev cls2 (as : Args) (χ : RF) (f : CF) : CF := .ex (P1 (cl as)) (.conj (.all (cl as) (.iff (clv as (.base (lift1 χ))) (.cls as (.base (cv as)) (.base (.atom (app (bound 2) (bound 0))))))) f)

theorem agS_cv (as : Args) (σ ρ : Nat → M.D) (f g : M.D) : M.agS as (M.tru σ (cv as)) g (scons f ρ) ↔ M.coS as f g :=
  agS_sp as (still_bound σ ρ (lenA as) f)
theorem agS_lN (as : Args) (σ ρ : Nat → M.D) (v g : M.D) (ψ : RF) : M.agS as (M.tru σ (lN as ψ)) g (scons v ρ) ↔ M.agS as (M.tru σ ψ) g ρ :=
  agS_lift as ⟨fun _ => rfl, fun _ => rfl⟩
theorem c_lift1 (σ ρ : Nat → M.D) (v w : M.D) (c : CF) : ctru M σ (capply (under weak) c) (scons w (scons v ρ)) ↔ ctru M σ c (scons w ρ) := by
  rw [← cel_true, ← cel_true, cel_apply]; exact tru_lift1 _ _ _ _ _
theorem sem_clv (as : Args) (σ ρ : Nat → M.D) (g : M.D) (f : CF) : ctru M σ (clv as f) (scons g ρ) ↔ ∃ h, M.S (cl as) h ∧ M.coS as g h ∧ ctru M σ f (scons h ρ) :=
  exists_congr fun h => and_congr .rfl (and_congr (agS_cv as σ ρ g h) (c_lift1 σ ρ g h f))
theorem sem_eqC (as : Args) (σ ρ : Nat → M.D) (ψ χ : RF) : ctru M σ (eqC as ψ χ) ρ ↔
    ∃ g, M.S (cl as) g ∧ M.agS as (M.tru σ ψ) g ρ ∧ ∃ h, M.S (cl as) h ∧ M.agS as (M.tru σ χ) h ρ ∧ M.same (cl as) g h :=
  exists_congr fun g => and_congr .rfl <| and_congr .rfl <| exists_congr fun h => and_congr .rfl <| and_congr (agS_lN as σ ρ g h χ) (tru_identT _ _ _ _)

/-! ## 6. The scope of a class matters -/

/-- There are functions with the same extension and different properties: so
    "f{ẑ(ψz)}" and "∼f{ẑ(ψz)}" may both be true with the class of the larger scope. PM
    (p. 197) adopt for classes "the same conventions" on scope as for descriptions, and
    say that the condition corresponding to E! always holds by ∗12·1. That is not
    enough for the scope to be indifferent: f must be extensional. This is no theorem of
    any of the historical theories, all forms of comprehension and reducibility included. -/
theorem class_scope_matters {F g : Nat} (hF : G F = some (one (cl (.cons .ind .nil)) 2)) (hg : G g = some (one .ind 1)) (c : CompMode) (r : RedMode) (ks : List Nat) :
    let ψ : CF := .base (.atom (app (free g) (bound 0)))
    let f : CF := .base (.atom (app (free F) (bound 0)))
    ¬ CThm G (Hist G c r ks) (.imp (.cls (.cons .ind .nil) ψ (.neg f)) (.neg (.cls (.cons .ind .nil) ψ f))) := by
  intro ψ f d
  have base : Tagged.Mod G fun i => match G i with | some a => ⟨a, td_default a⟩ | none => ⟨.ind, true⟩ := fun i a e => ⟨td_default a, by simp [e]⟩
  let e : TA (.cons (cl (.cons .ind .nil)) .nil) := fun p : Bool × (Bool → Prop) => (p.1 = true : Prop)
  let FF : TObj := ⟨one (cl (.cons .ind .nil)) 2, (false, e)⟩
  have ex : ∃ σ, Tagged.Mod G σ ∧ σ F = FF := ⟨_, mod_update base hF ⟨_, (rfl : FF = _)⟩, ite_eq_left rfl⟩
  obtain ⟨σ, m, F0⟩ := ex
  have h := (c_imp _ _ _ _).mp (c_sound (M := Tagged) d (tagged_all c r ks) m (fun _ => ⟨.ind, true⟩))
  obtain ⟨⟨s, u⟩, hu⟩ := m g _ hg
  have val : ∀ b : Bool, Tagged.app FF ⟨cl (.cons .ind .nil), (b, u)⟩ = ⟨.pred .nil 2, (false, (b = true : Prop))⟩ := fun b => tagApp_eq (a := cl (.cons .ind .nil)) (r := .nil) false e _
  have ext : ∀ b : Bool, Tagged.agS (.cons .ind .nil) (ctru Tagged σ ψ) ⟨cl (.cons .ind .nil), (b, u)⟩ (fun _ => ⟨.ind, true⟩) := fun b => by
    rintro _ ⟨x, rfl⟩
    show Tagged.tr (Tagged.app (σ g) _) ↔ Tagged.tr (Tagged.app _ _)
    rw [hu]
    have e1 : Tagged.app ⟨one .ind 1, (s, u)⟩ ⟨.ind, x⟩ = ⟨.pred .nil 1, (s, u x)⟩ := tagApp_eq (a := .ind) (r := .nil) s u x
    have e2 : Tagged.app ⟨cl (.cons .ind .nil), (b, u)⟩ ⟨.ind, x⟩ = ⟨.pred .nil 1, (b, u x)⟩ := tagApp_eq (a := .ind) (r := .nil) b u x
    show Tagged.tr (Tagged.app _ ⟨.ind, x⟩) ↔ _
    rw [e1, e2]; exact .rfl
  refine h ⟨_, ⟨(false, u), rfl⟩, ext false, fun t => ?_⟩ ⟨_, ⟨(true, u), rfl⟩, ext true, ?_⟩
  · have t : Tagged.tr (Tagged.app (σ F) _) := t
    rw [F0] at t
    have t : Tagged.tr (Tagged.app FF ⟨cl (.cons .ind .nil), (false, u)⟩) := t
    rw [val] at t; exact Bool.false_ne_true t
  · show Tagged.tr (Tagged.app (σ F) _)
    rw [F0]
    show Tagged.tr (Tagged.app FF ⟨cl (.cons .ind .nil), (true, u)⟩)
    rw [val]; exact (rfl : true = true)
end M3

#print axioms M3.cl_pred
#print axioms M3.star20_01
#print axioms M3.star21_01
#print axioms M3.dapply_then
#print axioms M3.then_undN
#print axioms M3.dapply_allD
#print axioms M3.elim_allD
#print axioms M3.past
#print axioms M3.celim_apply
#print axioms M3.cel_apply
#print axioms M3.cel_inside
#print axioms M3.maps_undN
#print axioms M3.allD_typed
#print axioms M3.allN_q
#print axioms M3.cv_typed
#print axioms M3.celim_typed
#print axioms M3.cel_typed
#print axioms M3.ctyped_apply
#print axioms M3.allN_comm
#print axioms M3.agS_congr
#print axioms M3.celim_true
#print axioms M3.cel_true
#print axioms M3.c_imp
#print axioms M3.c_conj
#print axioms M3.c_iff
#print axioms M3.c_valid
#print axioms M3.c_sound
#print axioms M3.agS_cv
#print axioms M3.agS_lN
#print axioms M3.c_lift1
#print axioms M3.sem_clv
#print axioms M3.sem_eqC
#print axioms M3.class_scope_matters
