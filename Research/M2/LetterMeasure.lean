import Research.M2.PracticeLeast

/-
CC-156, second round · The repetition of ∗9 counted as on p. 135, by apparent variables in the propositions put for the letters.
Experimental, AI-drafted, pending review by Codex. No earlier calculus is changed.

What the authors say (1910, p. 135): what holds of propositions with n apparent variables is shown to hold of those with n+1, by the
same proof, so that ten variables take ten applications. They do not list the functions at which ∗9·1 is to be used at a later application.

The formal choice made here. `TF n` : truth-functions of propositions that have at most n apparent variables each.
`Fn n` : the functions of the print with `TF n` in place of "elementary": those in `TF n`, (∃y). α(x) ∨ β(y) as in line (3) of ∗9·21, and
         (∃y). ∼(α(x) ∨ β(y)) ∨ γ as in ∗9·3.
`Lin1 n` : ∗9·1 at `Fn n`, ∗9·11 elementary.   `Own n` : ∗9·11 also at functions with at most n apparent variables.
The primitive propositions ∗1·2 to ∗1·6 and ∗2·1 are assumed for elementary propositions alone, at every stage.

`own_zero`  : `Own 0` is `LeftC`, the calculus of the printed functions.
`own_linear`, `own_taut` : `Own n` proves the analogues of ∗1·2 to ∗1·6 and ∗2·1 for one letter with n+1 variables and the others with n.
`own_921`, `own_922` : and ∗9·21 and ∗9·22 for φ and ψ with n variables each.
`own_chain`, `own_exact` : it does not prove p ⊃ p for every p with n+2 variables. So k+1 variables take the stages 0 to k, that is k+1 applications,
              and k do not suffice: ten for ten.
`fn_every`  : every function is one of `Fn n` for some n.   `own_valid` : only valid formulas are proved.
`own_joint` : ∗1·6 with one variable in each of its three letters is not at stage 0, but at stage 1.
Not shown   : what holds at stage n for several letters with n+1 variables at once, apart from that. At stage n+1 all the analogues hold.
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X S11B S11 Multi

variable {G : Ctx} {A : F → Prop} {p q r u v w a b : F} {x y z c n m : Nat} {k : Ty}

/-! ## The functions of a stage -/

/-- A truth-function of propositions with at most n apparent variables each. -/
def TF (n : Nat) : F → Prop
  | .atom t => PlainTerm t
  | .neg p => TF n p
  | .disj p r => TF n p ∧ TF n r
  | .bind _ _ p => Adm p ∧ GenX.qc p + 1 ≤ n
def Fn (n : Nat) (u : F) : Prop := TF n u ∨
  (∃ (k : Ty) (a b : F), u = .bind exist k (disj a b) ∧ TF n a ∧ TF n b ∧ ¬ GenX.Uses 0 a ∧ ¬ GenX.Uses 1 b) ∨
  ∃ (k : Ty) (a b c : F), u = .bind exist k (disj (.neg (disj a b)) c) ∧ TF n a ∧ TF n b ∧ TF n c ∧
    ¬ GenX.Uses 0 a ∧ ¬ GenX.Uses 1 b ∧ ¬ GenX.Uses 0 c ∧ ¬ GenX.Uses 1 c
theorem tf_apply {s : Action} (h : TF n p) (pl : PlainAct s) : TF n (applyF s p) := by
  induction p generalizing s with
  | atom t => exact plain_act h pl
  | neg p ih => exact ih h pl
  | disj p r ih jh => exact ⟨ih h.1 pl, jh h.2 pl⟩
  | bind c k p _ => exact ⟨adm_apply h.1 (plainAct_under pl), by rw [qc_apply]; exact h.2⟩
theorem tf_qc (a : Adm p) (h : GenX.qc p ≤ n) : TF n p := by
  induction p with
  | atom => exact a
  | neg p ih => exact ih a h
  | disj p r ih jh => simp only [GenX.qc] at h; exact ⟨ih a.1 (by omega), jh a.2 (by omega)⟩
  | bind => exact ⟨a, h⟩
theorem tf_zero : TF 0 p ↔ Plain p := by
  induction p with
  | atom => exact Iff.rfl
  | neg p ih => exact ih
  | disj p r ih jh => exact and_congr ih jh
  | bind => exact ⟨fun h => absurd h.2 (Nat.not_succ_le_zero _), fun h => h.elim⟩
theorem tf_mono (h : n ≤ m) (t : TF n p) : TF m p := by
  induction p with
  | atom => exact t
  | neg p ih => exact ih t
  | disj p r ih jh => exact ⟨ih t.1, jh t.2⟩
  | bind => exact ⟨t.1, Nat.le_trans t.2 h⟩
theorem tf_dep (t : TF n p) : dep p ≤ n := by
  induction p with
  | atom => exact Nat.zero_le _
  | neg p ih => exact ih t
  | disj p r ih jh => exact Nat.max_le.mpr ⟨ih t.1, jh t.2⟩
  | bind _ _ p => exact Nat.le_trans (Nat.succ_le_succ (dep_qc p)) t.2
theorem fn_mono (h : n ≤ m) : Fn n u → Fn m u
  | .inl t => .inl (tf_mono h t)
  | .inr (.inl ⟨k, a, b, e, ta, tb, r⟩) => .inr (.inl ⟨k, a, b, e, tf_mono h ta, tf_mono h tb, r⟩)
  | .inr (.inr ⟨k, a, b, c, e, ta, tb, tc, r⟩) => .inr (.inr ⟨k, a, b, c, e, tf_mono h ta, tf_mono h tb, tf_mono h tc, r⟩)
theorem fn_zero : Fn 0 u ↔ Two u ∨ Thr u := by
  simp only [Fn, tf_zero, Two, Thr, or_assoc]
theorem tf_plug {ρ : Nat → Bool → F} : ∀ (pol : Bool) (S : Skel), (∀ i b, occ i b pol S = true → TF n (ρ i b)) → TF n (plug ρ pol S)
  | pol, .var i, h => h i pol (by show (Nat.beq i i && (pol == pol)) = true; rw [beq_self]; cases pol <;> rfl)
  | pol, .neg S, h => tf_plug (!pol) S h
  | pol, .disj S R, h => ⟨tf_plug pol S fun i b o => h i b (by show (_ || _) = true; rw [o]; rfl),
      tf_plug pol R fun i b o => h i b (by show (_ || _) = true; rw [o]; cases occ i b pol S <;> rfl)⟩

/-- ∗9·1 at the functions of stage n. -/
abbrev Lin1 (n : Nat) (G : Ctx) : F → Prop := HTrace XAtStep (Fn n) G
/-- **∗9 applied n+1 times, by the measure of p. 135.** -/
inductive Own (n : Nat) (G : Ctx) : F → Prop
  | base {p : F} : Lin1 n G p → Own n G p
  -- With the conditions of `GTrace`. The elementary ∗9·11 is in the base.
  | pm911 {u : F} {x y : Nat} : GenX.qc u ≤ n → BodyAt G .ind u → Good (ex u) → G x = some .ind → G y = some .ind → x ≠ y → ¬ Occurs x u → ¬ Occurs y u →
      Own n G (disj (at' x u) (at' y u) ⇒ ex u)
  | detach {u w : F} : Own n G u → Own n G (u ⇒ w) → Own n G w
  | context {u w : F} : XAtStep u w → Own n G w → Own n G u
  | unfoldDef {u w : F} : XAtStep u w → Ready G u → Own n G u → Own n G w
  | generalize {u : F} {y : Nat} {k : Ty} : G y = some k → Occurs y u → Own n G u → Own n G (generalizeF y k u)

theorem of_stepsH (s : XSteps u w) (d : PT A G w) : PT A G u := by
  induction s with
  | refl => exact d
  | step e _ ih => exact .context e (ih d)
theorem of_stepsO (s : XSteps u w) (d : Own n G w) : Own n G u := by
  induction s with
  | refl => exact d
  | step e _ ih => exact .context e (ih d)

/-! ## One application: the propositions with one occurrence of each sign

The three steps and the induction are those of `GenP.schema` (CL-074), which are for ∗9·1 at every function. Here the functions are counted. -/

/-- A letter occurring at both polarities: two pulls, ∗9·1, ∗9·13. -/
theorem step_bothH {S : Skel} (lin : Lin true S) {σ : Nat → F} {i : Nat} {q : Q} {W : F}
    {z : Nat} (bU : Bool) (hU : effK true bU q = univ) (hE : effK true (!bU) q = exist)
    (oU : occ i bU true S = true) (oE : occ i (!bU) true S = true)
    (hz : G z = some .ind) (fW : ¬ Occurs z W)
    (fσ : ∀ j c, occ j c true S = true → Nat.beq j i = false → ¬ Occurs z (σ j))
    (rσ : ∀ j c, occ j c true S = true → Nat.beq j i = false → Ready G (σ j))
    (tW : TF n W) (tσ : ∀ j c, occ j c true S = true → Nat.beq j i = false → TF n (σ j))
    (uses : GenX.Uses 0 W) (hW : BodyAt G .ind W)
    (ih : Lin1 n G (plug (dg (setσ σ i (instantiateF (free z) W))) true S)) :
    Lin1 n G (plug (dg (setσ σ i (.bind q .ind W))) true S) := by
  let Wz := instantiateF (free z) W
  have rz : Ready G Wz := pm915_open hW (Has.var hz) True.intro
  let ρ0 := dg (setσ σ i (.bind q .ind W))
  let ρ1 := upd ρ0 i bU W
  let ρ2 := upd ρ1 i (!bU) (insertOuter W)
  -- the extraction
  have c1 := GenP.pull (ρ := ρ0) (show ρ0 i bU = _ from cond_self i _ _) true S oU lin
  rw [hU] at c1
  have h1 : ρ1 i (!bU) = .bind q .ind (insertOuter W) := by
    show upd ρ0 i bU W i (!bU) = _
    rw [upd_at_other (bne_not bU)]
    show shift (cond (Nat.beq i i) _ _) = _
    rw [cond_self]; rfl
  have c2 := GenP.pull h1 true S oE lin
  rw [hE] at c2
  have chain := xs_trans c1 (xs_binder univ .ind c2)
  -- ∗9·1
  let ρb : Nat → Bool → F := fun j c =>
    cond (Nat.beq j i) (cond (c == !bU) W (shift Wz)) (shift (σ j))
  have hb : BodyAt G .ind (plug ρb true S) := ready_plug true S (fun j c o => by
    show Typed _ _ (cond _ _ _) ∧ Scope _ (cond _ _ _)
    cases e : Nat.beq j i with
    | false =>
      have r := rσ j c o e
      exact ⟨apply_ty (weak_maps G emptyB _) r.1, apply_scope (weak_fits 0) r.2⟩
    | true =>
      cases c == !bU with
      | true => exact ⟨hW.1, hW.2⟩
      | false => exact ⟨apply_ty (weak_maps G emptyB _) rz.1, apply_scope (weak_fits 0) rz.2⟩)
  have eo : instantiateF (free z) (plug ρb true S) = plug (dg (setσ σ i Wz)) true S := by
    show applyF (openA (free z)) (plug ρb true S) = _
    rw [apply_plug]
    refine plug_congr true S (fun j c _ => ?_)
    show applyF (openA (free z)) (cond _ _ _) = cond _ _ _
    cases e : Nat.beq j i with
    | false => exact open_shift _ _
    | true =>
      cases c == !bU with
      | true => rfl
      | false => exact open_shift _ _
  have tb : TF n (plug ρb true S) := tf_plug true S fun j c o => by
    show TF n (cond _ _ _)
    cases e : Nat.beq j i with
    | false => exact tf_apply (tσ j c o e) plainAct_weak
    | true =>
      cases c == !bU with
      | true => exact tW
      | false => exact tf_apply (tf_apply tW (plainAct_open z)) plainAct_weak
  have l2 : Lin1 n G _ := .pm91 (.inl tb) hz hb
  rw [eo] at l2
  have l3 := HTrace.detach ih l2
  -- ∗9·13
  have occ0 : Occurs z (ex (plug ρb true S)) := by
    refine occurs_plug true S i bU oU ?_
    show Occurs z (cond (Nat.beq i i) (cond (bU == !bU) W (shift Wz)) _)
    rw [cond_self, bne_not' bU]
    exact (kept (weak_tracks z) Wz).mpr (occurs_open uses z)
  have l4 := HTrace.generalize hz occ0 l3
  have ea : abstractF z (ex (plug ρb true S)) = ex (plug ρ2 true S) := by
    show F.bind exist .ind (applyF (under (closeA z)) (plug ρb true S)) = _
    rw [apply_plug]
    refine congrArg (F.bind exist .ind) (plug_congr true S (fun j c o => ?_))
    show applyF (under (closeA z)) (cond _ _ _) = upd ρ1 i (!bU) (insertOuter W) j c
    cases e : Nat.beq j i with
    | false =>
      rw [upd_off e]
      show applyF (under (closeA z)) (applyF weak (σ j)) = shift (upd ρ0 i bU W j c)
      rw [upd_off e, close_shift_under, close_fresh0 (fσ j c o e)]
      show shift (shift (σ j)) = shift (shift (cond (Nat.beq j i) _ _))
      rw [e]; rfl
    | true =>
      have hj : j = i := beq_ok e
      subst hj
      cases c with
      | true =>
        cases bU with
        | true =>
          show applyF (under (closeA z)) (applyF weak Wz) = upd ρ1 j false (insertOuter W) j true
          rw [upd_at_other rfl, close_shift_under]
          show shift (abstractF z (instantiateF (free z) W)) = _
          rw [close_open_fresh fW]
          show shift W = shift (upd ρ0 j true W j true)
          rw [GenP.upd_self]
        | false =>
          show applyF (under (closeA z)) W = upd ρ1 j true (insertOuter W) j true
          rw [GenP.upd_self, close_fresh_under fW]
      | false =>
        cases bU with
        | true =>
          show applyF (under (closeA z)) W = upd ρ1 j false (insertOuter W) j false
          rw [GenP.upd_self, close_fresh_under fW]
        | false =>
          show applyF (under (closeA z)) (applyF weak Wz) = upd ρ1 j true (insertOuter W) j false
          rw [upd_at_other rfl, close_shift_under]
          show shift (abstractF z (instantiateF (free z) W)) = _
          rw [close_open_fresh fW]
          show shift W = shift (upd ρ0 j false W j false)
          rw [GenP.upd_self]
  change Lin1 n G (every (abstractF z (ex (plug ρb true S)))) at l4
  rw [ea] at l4
  exact of_stepsH chain l4

/-- A letter occurring only where its head is universal: one pull, ∗9·13. -/
theorem step_onlyUH {S : Skel} (lin : Lin true S) {σ : Nat → F} {i : Nat} {q : Q} {W : F}
    {z : Nat} (bU : Bool) (hU : effK true bU q = univ)
    (oU : occ i bU true S = true) (nE : occ i (!bU) true S = false)
    (hz : G z = some .ind) (fW : ¬ Occurs z W)
    (fσ : ∀ j c, occ j c true S = true → Nat.beq j i = false → ¬ Occurs z (σ j))
    (uses : GenX.Uses 0 W)
    (ih : Lin1 n G (plug (dg (setσ σ i (instantiateF (free z) W))) true S)) :
    Lin1 n G (plug (dg (setσ σ i (.bind q .ind W))) true S) := by
  let ρ0 := dg (setσ σ i (.bind q .ind W))
  have c1 := GenP.pull (ρ := ρ0) (show ρ0 i bU = _ from cond_self i _ _) true S oU lin
  rw [hU] at c1
  have occ0 : Occurs z (plug (dg (setσ σ i (instantiateF (free z) W))) true S) := by
    refine occurs_plug true S i bU oU ?_
    show Occurs z (cond (Nat.beq i i) _ _)
    rw [cond_self]; exact occurs_open uses z
  have l2 := HTrace.generalize hz occ0 ih
  have ea : abstractF z (plug (dg (setσ σ i (instantiateF (free z) W))) true S) =
      plug (upd ρ0 i bU W) true S := by
    show applyF (closeA z) _ = _
    rw [apply_plug]
    refine plug_congr true S (fun j c o => ?_)
    show applyF (closeA z) (cond _ _ _) = _
    cases e : Nat.beq j i with
    | false =>
      rw [upd_off e]
      show applyF (closeA z) (σ j) = shift (cond (Nat.beq j i) _ _)
      rw [close_fresh0 (fσ j c o e), e]; rfl
    | true =>
      have hj : j = i := beq_ok e
      subst hj
      cases hc : (c == bU) with
      | false =>
        exfalso
        have : c = !bU := by cases c <;> cases bU <;> first | rfl | exact Bool.noConfusion hc
        subst this
        rw [o] at nE; exact Bool.noConfusion nE
      | true =>
        have : c = bU := by cases c <;> cases bU <;> first | rfl | exact Bool.noConfusion hc
        subst this
        rw [GenP.upd_self]
        exact close_open_fresh fW
  change Lin1 n G (every (abstractF z _)) at l2
  rw [ea] at l2
  exact of_stepsH c1 l2

/-- A letter occurring only where its head is existential: one pull, ∗9·1. -/
theorem step_onlyEH {S : Skel} (lin : Lin true S) {σ : Nat → F} {i : Nat} {q : Q} {W : F}
    {z : Nat} (bE : Bool) (hE : effK true bE q = exist)
    (oE : occ i bE true S = true) (nU : occ i (!bE) true S = false)
    (hz : G z = some .ind)
    (rσ : ∀ j c, occ j c true S = true → Nat.beq j i = false → Ready G (σ j))
    (tW : TF n W) (tσ : ∀ j c, occ j c true S = true → Nat.beq j i = false → TF n (σ j))
    (hW : BodyAt G .ind W)
    (ih : Lin1 n G (plug (dg (setσ σ i (instantiateF (free z) W))) true S)) :
    Lin1 n G (plug (dg (setσ σ i (.bind q .ind W))) true S) := by
  let ρ0 := dg (setσ σ i (.bind q .ind W))
  let ρ1 := upd ρ0 i bE W
  have c1 := GenP.pull (ρ := ρ0) (show ρ0 i bE = _ from cond_self i _ _) true S oE lin
  rw [hE] at c1
  have hb : BodyAt G .ind (plug ρ1 true S) := ready_plug true S (fun j c o => by
    cases e : Nat.beq j i with
    | false =>
      rw [show ρ1 j c = shift (ρ0 j c) from upd_off e]
      show Typed _ _ (shift (cond (Nat.beq j i) _ _)) ∧ Scope _ (shift (cond (Nat.beq j i) _ _))
      rw [e]
      have r := rσ j c o e
      exact ⟨apply_ty (weak_maps G emptyB _) r.1, apply_scope (weak_fits 0) r.2⟩
    | true =>
      have hj : j = i := beq_ok e
      subst hj
      cases hc : (c == bE) with
      | true =>
        have : c = bE := by cases c <;> cases bE <;> first | rfl | exact Bool.noConfusion hc
        subst this
        rw [show ρ1 j c = W from GenP.upd_self _ _ _ _]
        exact ⟨hW.1, hW.2⟩
      | false =>
        exfalso
        have : c = !bE := by cases c <;> cases bE <;> first | rfl | exact Bool.noConfusion hc
        subst this
        rw [o] at nU; exact Bool.noConfusion nU)
  have eo : instantiateF (free z) (plug ρ1 true S) =
      plug (dg (setσ σ i (instantiateF (free z) W))) true S := by
    show applyF (openA (free z)) (plug ρ1 true S) = _
    rw [apply_plug]
    refine plug_congr true S (fun j c o => ?_)
    cases e : Nat.beq j i with
    | false =>
      rw [show ρ1 j c = shift (ρ0 j c) from upd_off e]
      show applyF (openA (free z)) (applyF weak (cond (Nat.beq j i) _ _)) = cond (Nat.beq j i) _ _
      rw [e]; exact open_shift _ _
    | true =>
      have hj : j = i := beq_ok e
      subst hj
      cases hc : (c == bE) with
      | true =>
        have : c = bE := by cases c <;> cases bE <;> first | rfl | exact Bool.noConfusion hc
        subst this
        rw [show ρ1 j c = W from GenP.upd_self _ _ _ _]
        show _ = cond (Nat.beq j j) _ _
        rw [cond_self]
      | false =>
        exfalso
        have : c = !bE := by cases c <;> cases bE <;> first | rfl | exact Bool.noConfusion hc
        subst this
        rw [o] at nU; exact Bool.noConfusion nU
  have tb : TF n (plug ρ1 true S) := tf_plug true S fun j c o => by
    cases e : Nat.beq j i with
    | false =>
      rw [show ρ1 j c = shift (ρ0 j c) from upd_off e]
      refine tf_apply ?_ plainAct_weak
      show TF n (cond (Nat.beq j i) _ _)
      rw [e]; exact tσ j c o e
    | true =>
      cases hc : (c == bE) with
      | true => rw [show ρ1 j c = W by show cond (Nat.beq j i && (c == bE)) _ _ = W; rw [e, hc]; rfl]; exact tW
      | false =>
        have hj : j = i := beq_ok e
        subst hj
        have : c = !bE := by cases c <;> cases bE <;> first | rfl | exact Bool.noConfusion hc
        subst this
        rw [o] at nU; exact Bool.noConfusion nU
  have l2 : Lin1 n G _ := .pm91 (.inl tb) hz hb
  rw [eo] at l2
  exact of_stepsH c1 (.detach ih l2)


/-- One letter has at most n+1 apparent variables, the others at most n. -/
def One1 (n : Nat) (S : Skel) (σ : Nat → F) : Prop := ∃ i, ∀ j b, occ j b true S = true → GenX.qc (σ j) ≤ n + cond (Nat.beq j i) 1 0
/-- A letter that can be taken first. -/
theorem pick {S : Skel} {σ : Nat → F} (h : One1 n S σ) (pos : 0 < GenX.qc (plug (dg σ) true S)) :
    ∃ i b, occ i b true S = true ∧ 0 < GenX.qc (σ i) ∧ GenX.qc (σ i) ≤ n + 1 ∧ ∀ j c, occ j c true S = true → Nat.beq j i = false → GenX.qc (σ j) ≤ n := by
  obtain ⟨i, h⟩ := h
  by_cases e : ∃ b, occ i b true S = true ∧ GenX.qc (σ i) = n + 1
  · obtain ⟨b, o, e⟩ := e
    exact ⟨i, b, o, by omega, by omega, fun j c oj ne => by have := h j c oj; rw [ne] at this; exact this⟩
  · have all : ∀ j c, occ j c true S = true → GenX.qc (σ j) ≤ n := fun j c oj => by
      have := h j c oj
      cases q : Nat.beq j i with
      | false => rw [q] at this; exact this
      | true =>
        have hj : j = i := beq_ok q
        subst hj
        rw [q] at this
        have ne : GenX.qc (σ j) ≠ n + 1 := fun k => e ⟨c, oj, k⟩
        have this : GenX.qc (σ j) ≤ n + 1 := this
        omega
    obtain ⟨j, b, o, p⟩ := qc_pos (ρ := dg σ) true S pos
    exact ⟨j, b, o, p, Nat.le_succ_of_le (all j b o), fun j c oj _ => all j c oj⟩

/-- **One more apparent variable in one letter.** -/
theorem schemaH (sup : Supply G) (S : Skel) (lin : Lin true S) (base : ∀ σ : Nat → F,
    (∀ i b, occ i b true S = true → Plain (σ i) ∧ Ready G (σ i)) → Lin1 n G (plug (dg σ) true S)) :
    ∀ m (σ : Nat → F), qc (plug (dg σ) true S) ≤ m → One1 n S σ →
      (∀ i b, occ i b true S = true → Ready G (σ i) ∧ Good (σ i)) →
      Lin1 n G (plug (dg σ) true S) := by
  intro m
  induction m with
  | zero =>
    intro σ h0 _ hσ
    refine base σ (fun i b o => ⟨plain_of ?_ (hσ i b o).2.adm, (hσ i b o).1⟩)
    exact Nat.le_zero.mp (Nat.le_trans (qc_occ_le (ρ := dg σ) true S i b o) h0)
  | succ m ih =>
    intro σ hn hq hσ
    cases Nat.eq_zero_or_pos (qc (plug (dg σ) true S)) with
    | inl h0 =>
      refine base σ (fun i b o => ⟨plain_of ?_ (hσ i b o).2.adm, (hσ i b o).1⟩)
      exact Nat.le_zero.mp (h0 ▸ qc_occ_le (ρ := dg σ) true S i b o)
    | inr pos =>
      obtain ⟨i, b, o, p, qi, qo⟩ := pick hq pos
      obtain ⟨q, a, W, st⟩ := extract (σ i) p
      obtain ⟨rB, gB, qB⟩ := esteps_all st (hσ i b o).1 (hσ i b o).2
      have lift := lift_all (ρ := dg σ) (i := i) st.toX true S (fun _ _ => rfl)
      refine of_stepsH lift ?_
      have ha : a = .ind := gB.ind.1
      subst ha
      change Lin1 n G (plug (dg (setσ σ i (.bind q .ind W))) true S)
      have hW : BodyAt G .ind W := ⟨rB.1, rB.2⟩
      obtain ⟨z, hz, fz⟩ := sup (plug (dg (setσ σ i (.bind q .ind W))) true S)
      have fW : ¬ Occurs z W := fun k => fz (occurs_plug true S i b o (by
        show Occurs z (cond (Nat.beq i i) _ _); rw [cond_self]; exact k))
      have fσ : ∀ j c, occ j c true S = true → Nat.beq j i = false → ¬ Occurs z (σ j) :=
        fun j c oj e k => fz (occurs_plug true S j c oj (by
          show Occurs z (cond (Nat.beq j i) _ _); rw [e]; exact k))
      have rσ : ∀ j c, occ j c true S = true → Nat.beq j i = false → Ready G (σ j) :=
        fun j c oj _ => (hσ j c oj).1
      -- the induction hypothesis at the fresh instance
      let τ := setσ σ i (instantiateF (free z) W)
      have rz : Ready G (instantiateF (free z) W) := pm915_open hW (Has.var hz) True.intro
      have hτ : ∀ j c, occ j c true S = true → Ready G (τ j) ∧ Good (τ j) := fun j c oj => by
        show Ready G (cond (Nat.beq j i) _ _) ∧ Good (cond (Nat.beq j i) _ _)
        cases e : Nat.beq j i with
        | false => exact hσ j c oj
        | true => exact ⟨rz, good_open gB z⟩
      have qτ : qc (plug (dg τ) true S) ≤ m := by
        have lt : qc (plug (dg τ) true S) < qc (plug (dg σ) true S) := by
          refine qc_lt (ρ := dg σ) (ρ' := dg τ) true S o ?_ (fun j c _ => ?_)
          · show qc (cond (Nat.beq i i) _ _) < qc (σ i)
            rw [cond_self, qc_apply]
            have e : qc W + 1 = qc (σ i) := qB
            rw [← e]; exact Nat.lt_succ_self _
          · show qc (cond (Nat.beq j i) _ _) ≤ qc (σ j)
            cases e : Nat.beq j i with
            | false => exact Nat.le_refl _
            | true =>
              have hj : j = i := beq_ok e
              subst hj
              show qc (applyF (openA (free z)) W) ≤ qc (σ j)
              rw [qc_apply]
              have e' : qc W + 1 = qc (σ j) := qB
              rw [← e']; exact Nat.le_succ _
        exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt hn)
      have qW : qc W ≤ n := by have e : qc W + 1 = qc (σ i) := qB; omega
      have tσ : ∀ j c, occ j c true S = true → Nat.beq j i = false → TF n (σ j) := fun j c oj e => tf_qc (hσ j c oj).2.adm (qo j c oj e)
      have ihτ := ih τ qτ ⟨i, fun j c oj => by
        show qc (cond (Nat.beq j i) _ _) ≤ _
        cases e : Nat.beq j i with
        | false => exact Nat.le_trans (qo j c oj e) (Nat.le_add_right _ _)
        | true => show qc (applyF _ W) ≤ _; rw [qc_apply]; exact Nat.le_trans qW (Nat.le_add_right _ _)⟩ hτ
      -- the polarity at which the head is universal
      let bU : Bool := match q with | univ => true | exist => false
      have hU : effK true bU q = univ := by cases q <;> rfl
      have hE : effK true (!bU) q = exist := by cases q <;> rfl
      cases oU : occ i bU true S with
      | true =>
        cases oE : occ i (!bU) true S with
        | true => exact step_bothH lin bU hU hE oU oE hz fW fσ rσ (tf_qc gB.adm qW) tσ gB.nonvac.1 hW ihτ
        | false => exact step_onlyUH lin bU hU oU oE hz fW fσ gB.nonvac.1 ihτ
      | false =>
        have oE : occ i (!bU) true S = true := other_pol o oU
        have nU : occ i (!(!bU)) true S = false := by rw [not_not' bU]; exact oU
        exact step_onlyEH lin (!bU) hE oE nU hz rσ (tf_qc gB.adm qW) tσ hW ihτ


/-! ## One application: ∗1·2

The proofs are those of CL-092 in `GTrace`. -/

abbrev ConO (n : Nat) (G : Ctx) (Z : F) := Own n G (impliesF (disj Z Z) Z)

theorem con_univO {W : F} {z : Nat} (hz : G z = some .ind) (fresh : ¬ Occurs z W)
    (uses : GenX.Uses 0 W) (tW : TF n W) (hW : BodyAt G .ind W) (ih : ConO n G (instantiateF (free z) W)) :
    ConO n G (every W) := by
  let Wz := instantiateF (free z) W
  have tw : TF n (shift Wz) := tf_apply (tf_apply tW (plainAct_open z)) plainAct_weak
  have rz : Ready G Wz := pm915_open hW (Has.var hz) True.intro
  let c2 := disj (.neg (disj (shift Wz) W)) (shift Wz)
  have hc2 : BodyAt G .ind c2 :=
    ⟨⟨⟨apply_ty (weak_maps G emptyB _) rz.1, hW.1⟩, apply_ty (weak_maps G emptyB _) rz.1⟩,
      ⟨apply_scope (weak_fits 0) rz.2, hW.2⟩, apply_scope (weak_fits 0) rz.2⟩
  have t2 : TF n c2 := ⟨⟨tw, tW⟩, tw⟩
  have l2 : Lin1 n G _ := .pm91 (.inl t2) hz hc2
  change Lin1 n G (impliesF (disj (.neg (disj (instantiateF (free z) (shift Wz)) Wz))
    (instantiateF (free z) (shift Wz))) (ex c2)) at l2
  rw [open_shift] at l2
  have l3 := Own.detach ih (.base l2)
  let c1 := ex (disj (.neg (disj (shift W) (insertOuter W))) (shift (shift Wz)))
  have hc1 : BodyAt G .ind c1 :=
    ⟨⟨⟨apply_ty (weak_maps G _ _) hW.1, apply_ty (maps_under (weak_maps G emptyB _) _) hW.1⟩,
        apply_ty (weak_maps G _ _) (apply_ty (weak_maps G emptyB _) rz.1)⟩,
      ⟨apply_scope (weak_fits 1) hW.2, apply_scope (fits_under (weak_fits 0)) hW.2⟩,
        apply_scope (weak_fits 1) (apply_scope (weak_fits 0) rz.2)⟩
  have l4 : Lin1 n G _ := .pm91 (.inr (.inr ⟨.ind, shift W, insertOuter W, shift (shift Wz), rfl, tf_apply tW plainAct_weak, tf_apply tW (plainAct_under plainAct_weak),
    tf_apply tw plainAct_weak, not_uses_shift _, not_one_ins _, not_uses_shift _, not_one_ss _⟩)) hz hc1
  change Lin1 n G (impliesF (ex (disj (.neg (disj (applyF (under (openA (free z))) (shift W))
      (applyF (under (openA (free z))) (insertOuter W))))
    (applyF (under (openA (free z))) (shift (shift Wz))))) (ex c1)) at l4
  rw [shift_comm, shift_comm, open_insert,
    show applyF (openA (free z)) (shift Wz) = Wz from open_shift _ _] at l4
  have l5 := Own.detach l3 (.base l4)
  have occ : Occurs z (ex c1) :=
    .inr ((kept (weak_tracks z) _).mpr ((kept (weak_tracks z) _).mpr (occurs_open uses z)))
  have l6 := Own.generalize hz occ l5
  have e : abstractF z (ex c1) = ex (ex (matCon W)) := by
    show F.bind exist .ind (F.bind exist .ind (disj
      (.neg (disj (applyF (under (under (closeA z))) (shift W))
        (applyF (under (under (closeA z))) (insertOuter W))))
      (applyF (under (under (closeA z))) (shift (shift Wz))))) = _
    rw [shift_comm, insert_comm, shift_comm, shift_comm, close_fresh_under fresh]
    show F.bind exist .ind (F.bind exist .ind (disj _ (shift (shift (abstractF z Wz))))) = _
    rw [close_open_fresh fresh]
  change Own n G (every (abstractF z (ex c1))) at l6
  rw [e] at l6
  exact of_stepsO (chainCon W) l6

theorem con_existO {W : F} {a b : Nat} (qW : GenX.qc W ≤ n) (hW : BodyAt G .ind W) (gE : Good (ex W))
    (ha : G a = some .ind) (hb : G b = some .ind) (ne : a ≠ b)
    (fa : ¬ Occurs a W) (fb : ¬ Occurs b W) : ConO n G (ex W) := by
  let Wa := instantiateF (free a) W
  let Wb := instantiateF (free b) W
  have uses : GenX.Uses 0 W := gE.nonvac.1
  have l1 : Own n G (impliesF (disj Wa Wb) (ex W)) := .pm911 qW hW gE ha hb ne fa fb
  have fbWa : ¬ Occurs b Wa := fun o => fb ((kept (open_tracks ne) W).mp o)
  have occb : Occurs b (impliesF (disj Wa Wb) (ex W)) := .inl (.inr (occurs_open uses b))
  have l2 := Own.generalize hb occb l1
  have e2 : abstractF b (impliesF (disj Wa Wb) (ex W)) =
      impliesF (disj (shift Wa) W) (shift (ex W)) := by
    show disj (.neg (disj (applyF (closeA b) Wa) (abstractF b Wb))) (applyF (closeA b) (ex W)) = _
    rw [close_fresh0 fbWa, close_open_fresh fb, close_fresh0 (p := ex W) fb]
  change Own n G (every (abstractF b (impliesF (disj Wa Wb) (ex W)))) at l2
  rw [e2] at l2
  have occa : Occurs a (every (impliesF (disj (shift Wa) W) (shift (ex W)))) :=
    .inl (.inl ((kept (weak_tracks a) Wa).mpr (occurs_open uses a)))
  have l3 := Own.generalize ha occa l2
  have e3 : abstractF a (every (impliesF (disj (shift Wa) W) (shift (ex W)))) =
      every (matConE W) := by
    show F.bind univ .ind (disj (.neg (disj (applyF (under (closeA a)) (applyF weak Wa))
      (applyF (under (closeA a)) W))) (applyF (under (closeA a)) (applyF weak (ex W)))) = _
    rw [shift_comm, shift_comm, close_fresh_under fa, close_fresh0 (p := ex W) fa]
    show F.bind univ .ind (disj (.neg (disj (shift (abstractF a Wa)) _)) _) = _
    rw [close_open_fresh fa]
  change Own n G (every (abstractF a (every (impliesF (disj (shift Wa) W) (shift (ex W)))))) at l3
  rw [e3] at l3
  exact of_stepsO (chainConE W) l3

/-- ∗1·2 at a formula with at most n+1 apparent variables. -/
theorem con_generalO (sup : Supply G) :
    ∀ m (Z : F), qc Z ≤ m → qc Z ≤ n + 1 → Ready G Z → Good Z → ConO n G Z := by
  intro m
  induction m with
  | zero =>
    intro Z h0 _ hr hg
    exact .base (.pm12 (plain_of (Nat.le_zero.mp h0) hg.adm) hr)
  | succ m ih =>
    intro Z hn hq hr hg
    cases Nat.eq_zero_or_pos (qc Z) with
    | inl h0 => exact .base (.pm12 (plain_of h0 hg.adm) hr)
    | inr hpos =>
      obtain ⟨q, a, W, s⟩ := extract Z hpos
      obtain ⟨rB, gB, qB⟩ := esteps_all s hr hg
      refine of_stepsO (ESteps.con s) ?_
      have ha : a = .ind := gB.ind.1
      subst ha
      have hW : BodyAt G .ind W := ⟨rB.1, rB.2⟩
      have qW : qc W ≤ n := by have e : qc W + 1 = qc Z := qB; omega
      cases q with
      | univ =>
        obtain ⟨z, hz, fresh⟩ := sup W
        have rz : Ready G (instantiateF (free z) W) := pm915_open hW (Has.var hz) True.intro
        have qz : qc (instantiateF (free z) W) ≤ m := by
          rw [qc_apply]
          have : qc W + 1 ≤ m + 1 := by
            have e : qc W + 1 = qc Z := qB
            rw [e]; exact hn
          exact Nat.le_of_succ_le_succ this
        exact con_univO hz fresh gB.nonvac.1 (tf_qc gB.adm qW) hW (ih _ qz (by rw [qc_apply]; exact Nat.le_succ_of_le qW) rz (good_open gB z))
      | exist =>
        obtain ⟨x, y, hx, hy, ne, fx, fy⟩ := two_fresh sup W
        exact con_existO qW hW gB hx hy ne fx fy


/-! ## The analogues of ∗1·2 to ∗1·6 and ∗2·1 -/

/-- Of three propositions one has at most n+1 apparent variables, the other two at most n. -/
def Near (n : Nat) (u v w : F) : Prop := (GenX.qc u ≤ n + 1 ∧ GenX.qc v ≤ n ∧ GenX.qc w ≤ n) ∨ (GenX.qc u ≤ n ∧ GenX.qc v ≤ n + 1 ∧ GenX.qc w ≤ n) ∨
  (GenX.qc u ≤ n ∧ GenX.qc v ≤ n ∧ GenX.qc w ≤ n + 1)
theorem near_one {S : Skel} (three : ∀ j b, occ (j+3) b true S = false) (h : Near n u v w) : One1 n S (v3 u v w) := by
  rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact ⟨0, fun | 0, _, _ => a | 1, _, _ => b | _+2, _, _ => c⟩
  · exact ⟨1, fun | 0, _, _ => a | 1, _, _ => b | _+2, _, _ => c⟩
  · exact ⟨2, fun | 0, _, _ => a | 1, _, _ => b | 2, _, _ => c | j+3, b, o => by rw [three] at o; cases o⟩
theorem runH {S : Skel} (sup : GenX.Supply G) (lin : linB true S = true) (base : ∀ σ : Nat → F, (∀ i b, occ i b true S = true → Plain (σ i) ∧ Ready G (σ i)) → Lin1 n G (plug (dg σ) true S))
    (hu : Fine G u) (hv : Fine G v) (hw : Fine G w) (o : One1 n S (v3 u v w)) : Lin1 n G (plug (dg (v3 u v w)) true S) :=
  schemaH sup S (linB_ok lin) base _ _ (Nat.le_refl _) o fun i _ _ => v3_ok (P := fun x => Ready G x ∧ Good x) ⟨hu.ready, hu.good⟩ ⟨hv.ready, hv.good⟩ ⟨hw.ready, hw.good⟩ i
/-- **∗2·1, ∗1·3, ∗1·4, ∗1·5 and ∗1·6 with one more apparent variable in one of the letters.** -/
theorem own_linear (sup : GenX.Supply G) (hp : Fine G p) (hq : Fine G q) (hr : Fine G r) :
    (GenX.qc p ≤ n + 1 → Own n G (p ⇒ p)) ∧
    ((GenX.qc p ≤ n + 1 ∧ GenX.qc q ≤ n) ∨ (GenX.qc p ≤ n ∧ GenX.qc q ≤ n + 1) → Own n G (q ⇒ disj p q) ∧ Own n G (disj p q ⇒ disj q p)) ∧
    (Near n p q r → Own n G (disj p (disj q r) ⇒ disj q (disj p r)) ∧ Own n G ((q ⇒ r) ⇒ disj p q ⇒ disj p r)) := by
  refine ⟨fun h => .base ?_, fun h => ?_, fun h => ⟨.base ?_, .base ?_⟩⟩
  · exact runH (u := p) (v := p) (w := p) sup (S := S21) rfl (fun _ h => .pm21 (h 0 true rfl).1 (h 0 true rfl).2) hp hp hp
      ⟨0, fun | 0, _, _ => h | 1, b, o => by cases b <;> cases o | j+2, b, o => by cases b <;> cases o⟩
  · have o : One1 n S13 (v3 p q p) ∧ One1 n S14 (v3 p q p) := by
      rcases h with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨⟨0, fun | 0, _, _ => a | 1, _, _ => b | j+2, b, o => by cases b <;> cases o⟩, ⟨0, fun | 0, _, _ => a | 1, _, _ => b | j+2, b, o => by cases b <;> cases o⟩⟩
      · exact ⟨⟨1, fun | 0, _, _ => a | 1, _, _ => b | j+2, b, o => by cases b <;> cases o⟩, ⟨1, fun | 0, _, _ => a | 1, _, _ => b | j+2, b, o => by cases b <;> cases o⟩⟩
    exact ⟨.base (runH (u := p) (v := q) (w := p) sup (S := S13) rfl (fun _ h => .pm13 (h 0 true rfl).1 (h 1 true rfl).1 (h 0 true rfl).2 (h 1 true rfl).2) hp hq hp o.1),
      .base (runH (u := p) (v := q) (w := p) sup (S := S14) rfl (fun _ h => .pm14 (h 0 false rfl).1 (h 1 false rfl).1 (h 0 false rfl).2 (h 1 false rfl).2) hp hq hp o.2)⟩
  · exact runH sup (S := S15) rfl (fun _ h => .pm15 (h 0 false rfl).1 (h 1 false rfl).1 (h 2 false rfl).1 (h 0 false rfl).2 (h 1 false rfl).2 (h 2 false rfl).2) hp hq hr (near_one (fun _ b => by cases b <;> rfl) h)
  · exact runH sup (S := S16) rfl (fun _ h => .pm16 (h 0 true rfl).1 (h 1 true rfl).1 (h 2 true rfl).1 (h 0 true rfl).2 (h 1 true rfl).2 (h 2 true rfl).2) hp hq hr (near_one (fun _ b => by cases b <;> rfl) h)
/-- **∗1·2 with one more.** For p = (x).φx and (∃x).φx these are ∗9·3 and ∗9·31. -/
theorem own_taut (sup : GenX.Supply G) (hp : Fine G p) (h : GenX.qc p ≤ n + 1) : Own n G (disj p p ⇒ p) := con_generalO sup _ p (Nat.le_refl _) h hp.ready hp.good
/-- **∗9·21 and ∗9·22 for φ and ψ with n apparent variables each**, by the printed steps. -/
theorem own_921 (sup : GenX.Supply G) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (qu : GenX.qc u ≤ n) (qv : GenX.qc v ≤ n) :
    Lin1 n G (every (u ⇒ v) ⇒ every u ⇒ every v) ∧ Lin1 n G (every (u ⇒ v) ⇒ ex u ⇒ ex v) := by
  have tu := tf_qc hu.good.adm qu
  have tv := tf_qc hv.good.adm qv
  have ti : ∀ {w : F}, TF n w → ∀ z, TF n (at' z w) := fun t z => tf_apply t (plainAct_open z)
  have ts : ∀ {w : F}, TF n w → TF n (shift w) := fun t => tf_apply t plainAct_weak
  have tn : ∀ {a b : F}, TF n a → TF n b → TF n (disj a b) := fun a b => ⟨a, b⟩
  have nt : ∀ {a : F}, TF n a → TF n (.neg a) := fun a => a
  have two : ∀ {a b : F}, TF n a → TF n b → Fn n (ex (disj (shift a) (insertOuter b))) := fun {a b} ta tb =>
    .inr (.inl ⟨.ind, _, _, rfl, ts ta, tf_apply tb (plainAct_under plainAct_weak), not_uses_shift a, not_one_ins b⟩)
  have id : ∀ z, G z = some .ind → Lin1 n G ((at' z u ⇒ at' z v) ⇒ (at' z u ⇒ at' z v)) := fun z hz => by
    refine runH (u := at' z u) (v := at' z v) (w := at' z u) sup (S := .disj (.neg (.disj (.neg (.var 0)) (.var 1))) (.disj (.neg (.var 0)) (.var 1))) rfl
      (fun _ h => .pm21 ⟨(h 0 true rfl).1, (h 1 true rfl).1⟩ ⟨⟨(h 0 true rfl).2.1, (h 1 true rfl).2.1⟩, (h 0 true rfl).2.2, (h 1 true rfl).2.2⟩) (hu.at' hz) (hv.at' hz) (hu.at' hz) ⟨0, ?_⟩
    have qu' : GenX.qc (at' z u) ≤ n := by rw [qc_apply]; exact qu
    have qv' : GenX.qc (at' z v) ≤ n := by rw [qc_apply]; exact qv
    exact fun | 0, _, _ => Nat.le_succ_of_le qu' | 1, _, _ => qv' | j+2, b, o => by cases b <;> cases o
  exact ⟨route_921 sup hu hv ou ov (fun z _ => .inl (tn (ts (nt (tn (nt (ti tu z)) (ti tv z)))) (tn (nt tu) (ts (ti tv z)))))
      (fun z _ => two (a := .neg (u ⇒ v)) (b := disj (.neg u) (shift (at' z v))) (nt (tn (nt tu) tv)) (tn (nt tu) (ts (ti tv z)))) id,
    route_922 sup hu hv ou ov (fun z _ => .inl (tn (ts (nt (tn (nt (ti tu z)) (ti tv z)))) (tn (ts (nt (ti tu z))) tv)))
      (fun z _ => two (a := .neg (u ⇒ v)) (b := disj (shift (.neg (at' z u))) v) (nt (tn (nt tu) tv)) (tn (ts (nt (ti tu z))) tv)) id⟩

/-! ## The stages -/

theorem fn_every (a : Adm u) : Fn (GenX.qc u) u := .inl (tf_qc a (Nat.le_refl _))
theorem own_mono (h : n ≤ m) (d : Own n G p) : Own m G p := by
  induction d with
  | base d => exact .base (d.mono id (fn_mono h))
  | pm911 q a b c d e f g => exact .pm911 (Nat.le_trans q h) a b c d e f g
  | detach _ _ ih jh => exact .detach ih jh
  | context s _ ih => exact .context s ih
  | unfoldDef s r _ ih => exact .unfoldDef s r ih
  | generalize a b _ ih => exact .generalize a b ih
/-- **The first application is the calculus of the printed functions.** -/
theorem own_zero : Own 0 G p ↔ LeftC G p := by
  refine ⟨fun d => ?_, fun d => .base (d.mono id fn_zero.mpr)⟩
  induction d with
  | base d => exact d.mono id fn_zero.mp
  | pm911 q b g hx hy _ _ _ => exact .pm911 ⟨hx, hy, plain_of (Nat.le_zero.mp q) g.adm, b, rfl, rfl⟩
  | detach _ _ ih jh => exact .detach ih jh
  | context s _ ih => exact .context s ih
  | unfoldDef s r _ ih => exact .unfoldDef s r ih
  | generalize a b _ ih => exact .generalize a b ih
theorem own_valid (d : Own n G p) : Valid G p := by
  induction d with
  | base d => exact free_valid d
  | pm911 _ b g hx hy ne fx fy => exact gtrace_valid (.g911 b g hx hy ne fx fy)
  | detach _ _ ih jh => exact ih.mp jh
  | context s _ ih => exact (Valid.step s).mpr ih
  | unfoldDef s _ _ ih => exact (Valid.step s).mp ih
  | generalize a _ _ ih => exact ih.gen a

/-! ## Fewer applications do not suffice -/

theorem chain_plain (h : Plain p) : chain p = (0, 0) := by
  have := chain_dep p; have := tf_dep (tf_zero.mpr h); exact Prod.ext (by show _ = 0; omega) (by show _ = 0; omega)
/-- An instance of ∗9·1 at stage n has at most n+1 ∃ one inside the other. -/
theorem chain_91 (h : Fn n u) : (chain (inner (at' y u ⇒ .bind exist k u))).1 ≤ n + 1 := by
  have sb : ∀ {c : Q} {j : Ty} {b : F}, ¬ GenX.Uses 1 b → ¬ GenX.Uses 0 (sink c j (inner b)) := fun {c j b} o h => o ((inner_uses (.bind c j b) 0).mp h)
  have low : ∀ {p : F}, TF n p → (chain (inner p)).1 ≤ n ∧ (chain (inner p)).2 ≤ n := fun {p} t => by
    have := chain_dep p; have := chain_inner p; have := tf_dep t; omega
  have cu : ∀ p : F, chain (un p) = chain p := fun p => chain_apply p _
  show (chain (disj (.neg (inner (at' y u))) (sink exist k (inner u)))).1 ≤ n + 1
  rw [inner_apply]
  rcases h with t | ⟨j, a, b, rfl, ta, tb, oa, ob⟩ | ⟨j, a, b, d, rfl, ta, tb, td, oa, ob, od, od'⟩
  · have := low t; have := chain_sink (k := k) (inner u); simp only [chain, chain_apply]; omega
  · have e : inner (.bind exist j (disj a b)) = disj (un (inner a)) (sink exist j (inner b)) := sinkR _ fun h => oa ((inner_uses a 0).mp h)
    have la := low ta; have lb := low tb
    have s1 := chain_sink (k := j) (inner b); have s2 := chain_sink (k := k) (un (inner a))
    rw [cu] at s2
    rw [e, sinkL _ (sb ob)]; simp only [chain, chain_apply, cu]; omega
  · have e : inner (.bind exist j (disj (.neg (disj a b)) d)) = disj (.neg (disj (un (inner a)) (sink univ j (inner b)))) (un (inner d)) := by
      show sink exist j (disj (.neg (disj (inner a) (inner b))) (inner d)) = _
      rw [sinkL _ fun h => od ((inner_uses d 0).mp h), sink_neg]; exact congrArg (fun q => disj (.neg q) _) (sinkR _ fun h => oa ((inner_uses a 0).mp h))
    have la := low ta; have lb := low tb; have ld := low td
    have s1 := chain_sink (k := j) (inner b); have s2 := chain_sink (k := k) (un (inner a))
    rw [cu] at s2
    rw [e, sinkL _ (un_not fun h => od' ((inner_uses d 1).mp h)), sink_neg, show flipQ exist = univ from rfl, sinkL _ (sb ob)]
    simp only [chain, chain_apply, cu]; omega
/-- **A theorem of stage n has at most n+1 ∃ one inside the other**, once its quantifiers are pushed in. -/
theorem own_chain (h : Own n G p) : (chain (inner p)).1 ≤ n + 1 := by
  have np : ∀ {p}, Plain p → (chain (inner p)).1 ≤ n + 1 := fun h => by rw [inner_plain h, chain_plain h]; exact Nat.zero_le _
  have gen : ∀ {p : F} {y k}, (chain (inner p)).1 ≤ n + 1 → (chain (inner (generalizeF y k p))).1 ≤ n + 1 := fun h => by
    refine Nat.le_trans (chain_sink (inner (abstractF _ _))).2.1 ?_
    rw [inner_apply, chain_apply]; exact h
  have lin : ∀ {p}, Lin1 n G p → (chain (inner p)).1 ≤ n + 1 := fun h => by
    induction h with
    | pm12 a _ => exact np ⟨⟨a, a⟩, a⟩
    | pm13 a b _ _ => exact np ⟨b, a, b⟩
    | pm14 a b _ _ => exact np ⟨⟨a, b⟩, b, a⟩
    | pm15 a b d _ _ _ => exact np ⟨⟨a, b, d⟩, b, a, d⟩
    | pm16 a b d _ _ _ => exact np ⟨⟨b, d⟩, ⟨a, b⟩, a, d⟩
    | pm21 a _ => exact np ⟨a, a⟩
    | pm91 a _ _ => exact chain_91 a
    | @pm911 _ _ k u _ _ f =>
      have := chain_sink (k := k) u
      simp only [f.leftEq, f.rightEq, inner, chain, inner_apply, chain_apply, inner_plain f.elementary, chain_plain f.elementary] at this ⊢; omega
    | detach _ _ _ jh => exact Nat.le_trans (Nat.le_max_right _ _) jh
    | context s _ ih => rw [inner_step s]; exact ih
    | unfoldDef s _ _ ih => rw [← inner_step s]; exact ih
    | generalize _ _ _ ih => exact gen ih
  induction h with
  | base d => exact lin d
  | @pm911 u _ _ q _ _ _ _ _ _ _ =>
    have := chain_dep u; have := chain_inner u; have := chain_sink (k := .ind) (inner u); have := dep_qc u
    simp only [inner, chain, inner_apply, chain_apply]; omega
  | detach _ _ _ jh => exact Nat.le_trans (Nat.le_max_right _ _) jh
  | context s _ ih => rw [inner_step s]; exact ih
  | unfoldDef s _ _ ih => rw [← inner_step s]; exact ih
  | generalize _ _ _ ih => exact gen ih

/-- A(x, x) ∨ (∃y). A(x, y) ∨ (A(y, y) ∨ (∃z). A(y, z) ∨ …), with m quantifiers, none of which can be pushed further in. -/
def nest : Nat → F
  | 0 => Obs.A (bound 0) (bound 0)
  | m+1 => disj (Obs.A (bound 0) (bound 0)) (ex (disj (Obs.A (bound 1) (bound 0)) (nest m)))
theorem nest_uses : ∀ m, GenX.Uses 0 (nest m) ∧ ∀ j, ¬ GenX.Uses (j + 1) (nest m)
  | 0 => ⟨.inr rfl, fun j h => by rcases h with (h | h) | h <;> cases h⟩
  | m+1 => ⟨.inl (.inr rfl), fun j h => by
      rcases h with ((h | h) | h) | ((h | h) | h) | h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · exact (nest_uses m).2 _ h⟩
theorem nest_spec : ∀ m, GenX.qc (nest m) = m ∧ inner (nest m) = nest m ∧ (chain (nest m)).1 = m ∧ Good (nest m) ∧
    (∀ B : Ctx, Typed Obs.ctxO (push .ind B) (nest m)) ∧ ∀ d, Scope (d + 1) (nest m)
  | 0 => ⟨rfl, rfl, rfl, goodB_ok rfl, fun _ => .ap (.ap (.var rfl) (.idx rfl)) (.idx rfl), fun d => ⟨⟨trivial, Nat.succ_pos d⟩, Nat.succ_pos d⟩⟩
  | m+1 => by
    obtain ⟨a, b, c, g, t, s⟩ := nest_spec m
    have o := (nest_uses m).1
    have o1 : GenX.Uses 0 (Obs.A (bound 1) (bound 0)) := .inr rfl
    refine ⟨?_, ?_, ?_, ⟨⟨(goodB_ok rfl : Good (Obs.A (bound 0) (bound 0))).adm, (goodB_ok rfl : Good (Obs.A (bound 1) (bound 0))).adm, g.adm⟩, ⟨trivial, .inl o1, trivial, g.nonvac⟩, trivial, rfl, trivial, g.ind⟩,
      fun B => ⟨.ap (.ap (.var rfl) (.idx rfl)) (.idx rfl), .ap (.ap (.var rfl) (.idx rfl)) (.idx rfl), t _⟩,
      fun d => ⟨⟨⟨trivial, Nat.succ_pos d⟩, Nat.succ_pos d⟩, ⟨⟨trivial, Nat.succ_lt_succ (Nat.succ_pos d)⟩, Nat.succ_pos _⟩, s _⟩⟩
    · simp only [nest, GenX.qc, a]; omega
    · have u : GenX.Uses 0 (disj (Obs.A (bound 1) (bound 0)) (nest m)) := .inl o1
      simp only [nest, inner, b, sink, u, ite_true, go, o1, o]
    · simp only [nest, chain, c]; omega
/-- **k+1 applications are needed and suffice for k+1 apparent variables.** Every p with at most n+1 of them has p ⊃ p at stage n, and for
    each n some p with n+1 has it at no earlier stage. -/
theorem own_exact (n : Nat) : (∀ p, Fine Obs.ctxO p → GenX.qc p ≤ n + 1 → Own n Obs.ctxO (p ⇒ p)) ∧
    ∃ p, GenX.qc p = n + 1 ∧ Own n Obs.ctxO (p ⇒ p) ∧ ∀ m, m < n → ¬ Own m Obs.ctxO (p ⇒ p) := by
  have all := fun p (h : Fine Obs.ctxO p) => (own_linear (n := n) supplyO h h h).1
  obtain ⟨a, b, c, g, t, s⟩ := nest_spec n
  have f : Fine Obs.ctxO (ex (nest n)) := Fine.bind exist ⟨⟨t _, s 0⟩, g⟩ (nest_uses n).1
  have q : GenX.qc (ex (nest n)) = n + 1 := by simp only [GenX.qc, a]
  refine ⟨all, _, q, all _ f (Nat.le_of_eq q), fun m l d => ?_⟩
  have e : inner (ex (nest n)) = ex (nest n) := by
    have o := (nest_uses n).1
    simp only [inner, b, sink, o, ite_true]
    cases n with
    | zero => rfl
    | succ n =>
      have o1 : GenX.Uses 0 (Obs.A (bound 0) (bound 0)) := .inr rfl
      have o2 : GenX.Uses 0 (ex (disj (Obs.A (bound 1) (bound 0)) (nest n))) := .inl (.inl (.inr rfl))
      simp only [nest, go, o1, o2, ite_true]
  have := own_chain d
  have h : (chain (inner (ex (nest n)))).1 = n + 1 := by rw [e]; simp only [chain, c]
  simp only [inner, chain] at this h; omega
/-- **This measure and the count of quantifiers in the function part at once:** ∗9·21 for φ and ψ with n variables is at stage n here, and at no stage of
    `Count` before 2n+1. -/
theorem own_count (sup : GenX.Supply G) (hu : Body G u) (ou : GenX.Uses 0 u) (h : GenX.qc u = n) :
    Own n G (every (u ⇒ u) ⇒ every u ⇒ every u) ∧ ∀ m, m ≤ 2 * n → ¬ Count m G (every (u ⇒ u) ⇒ every u ⇒ every u) :=
  ⟨.base (own_921 sup hu hu ou ou (Nat.le_of_eq h) (Nat.le_of_eq h)).1, fun m l d => by have := letters_921 d; omega⟩
/-- **Three letters at once take a second application.** ∗1·6 with one apparent variable in each of its three letters is not at stage 0; it is at stage 1. -/
theorem own_joint (sup : GenX.Supply G) (hu : Body G u) (hv : Body G v) (hw : Body G w) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w)
    (lu : Plain u) (lv : Plain v) (lw : Plain w) :
    ¬ Own 0 G ((every v ⇒ every w) ⇒ disj (every u) (every v) ⇒ disj (every u) (every w)) ∧
      Own 1 G ((every v ⇒ every w) ⇒ disj (every u) (every v) ⇒ disj (every u) (every w)) := by
  refine ⟨fun d => ?_, ((own_linear sup (Fine.bind univ hu ou) (Fine.bind univ hv ov) (Fine.bind univ hw ow)).2.2 (.inl ?_)).2⟩
  · have := count_cnt (left_count (own_zero.mp d)); simp only [cnt] at this; omega
  · have z : ∀ {q : F}, Plain q → GenX.qc q = 0 := fun {q} l => by have := cnt_qc q; rw [cnt_plain l] at this; exact this.symm
    simp only [GenX.qc, z lu, z lv, z lw]; omega
end M2.SectionB.Hist

#print axioms M2.SectionB.Hist.tf_apply
#print axioms M2.SectionB.Hist.tf_qc
#print axioms M2.SectionB.Hist.tf_zero
#print axioms M2.SectionB.Hist.tf_mono
#print axioms M2.SectionB.Hist.tf_dep
#print axioms M2.SectionB.Hist.fn_mono
#print axioms M2.SectionB.Hist.fn_zero
#print axioms M2.SectionB.Hist.tf_plug
#print axioms M2.SectionB.Hist.of_stepsH
#print axioms M2.SectionB.Hist.of_stepsO
#print axioms M2.SectionB.Hist.step_bothH
#print axioms M2.SectionB.Hist.step_onlyUH
#print axioms M2.SectionB.Hist.step_onlyEH
#print axioms M2.SectionB.Hist.pick
#print axioms M2.SectionB.Hist.schemaH
#print axioms M2.SectionB.Hist.con_univO
#print axioms M2.SectionB.Hist.con_existO
#print axioms M2.SectionB.Hist.con_generalO
#print axioms M2.SectionB.Hist.near_one
#print axioms M2.SectionB.Hist.runH
#print axioms M2.SectionB.Hist.own_linear
#print axioms M2.SectionB.Hist.own_taut
#print axioms M2.SectionB.Hist.own_921
#print axioms M2.SectionB.Hist.fn_every
#print axioms M2.SectionB.Hist.own_mono
#print axioms M2.SectionB.Hist.own_zero
#print axioms M2.SectionB.Hist.own_valid
#print axioms M2.SectionB.Hist.chain_plain
#print axioms M2.SectionB.Hist.chain_91
#print axioms M2.SectionB.Hist.own_chain
#print axioms M2.SectionB.Hist.nest_uses
#print axioms M2.SectionB.Hist.nest_spec
#print axioms M2.SectionB.Hist.own_exact
#print axioms M2.SectionB.Hist.own_count
#print axioms M2.SectionB.Hist.own_joint
