import Research.M2.RepeatMeasures

/-
CC-152, second round · There is no least calculus for ∗9·21, ∗9·22, ∗9·3 and ∗9·31.
Experimental, AI-drafted, pending review by Codex. No earlier calculus is changed.

All the calculi here are `HistX` with ∗9·1 at a class of functions, and all have ∗9·31, which `HistX` proves.

`LeftC`  : ∗9·1 at the functions of the print, where the variable of the first premiss is taken last: (∃y). α(x) ∨ β(y), as in
           line (3), and (∃y). ∼(α(x) ∨ β(y)) ∨ γ for ∗9·3.
`RightC` : the same with the two variables taken in the other order.
`left_four`, `right_four` : each proves all four propositions.
`both_small` : their theorems have at most two ∃, so both are properly contained in `Prac`.
`no_least` : a calculus of this kind that is contained in both proves none of ∗9·21, ∗9·22 and ∗9·3. So no calculus of this kind
           that proves the four is contained in every other one. The class is only asked to consist of functions that contain their variable.
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X S11B S11 Multi

variable {G : Ctx} {A : F → Prop} {E : F → F → Prop} {p q r u v w a b : F} {x y z c n : Nat} {k : Ty}

/-! ## The two calculi -/

/-- (∃y). ∼(α(x) ∨ β(y)) ∨ γ. -/
def Thr (u : F) : Prop := ∃ (k : Ty) (a b c : F), u = .bind exist k (disj (.neg (disj a b)) c) ∧ Plain a ∧ Plain b ∧ Plain c ∧
  ¬ GenX.Uses 0 a ∧ ¬ GenX.Uses 1 b ∧ ¬ GenX.Uses 0 c ∧ ¬ GenX.Uses 1 c
/-- (∃x). α(x) ∨ β(y), as a function of y. -/
def TwoR (u : F) : Prop := Plain u ∨ ∃ (k : Ty) (a b : F), u = .bind exist k (disj a b) ∧ Plain a ∧ Plain b ∧ ¬ GenX.Uses 1 a ∧ ¬ GenX.Uses 0 b
/-- (∃x). ∼(α(x) ∨ β(y)) ∨ γ, as a function of y. -/
def ThrR (u : F) : Prop := ∃ (k : Ty) (a b c : F), u = .bind exist k (disj (.neg (disj a b)) c) ∧ Plain a ∧ Plain b ∧ Plain c ∧
  ¬ GenX.Uses 1 a ∧ ¬ GenX.Uses 0 b ∧ ¬ GenX.Uses 0 c ∧ ¬ GenX.Uses 1 c
abbrev LeftC (G : Ctx) : F → Prop := HTrace XAtStep (fun u => Two u ∨ Thr u) G
abbrev RightC (G : Ctx) : F → Prop := HTrace XAtStep (fun u => TwoR u ∨ ThrR u) G

/-! ## Each proves the four -/

theorem not_one_ins (b : F) : ¬ GenX.Uses 1 (insertOuter b) := fun h => by
  obtain ⟨i, _, h⟩ := (usesF_act (fun y => by exact fun h => h)).mp h
  cases i with
  | zero => exact nomatch (h : (0 : Nat) = 1)
  | succ i => have h : i + 1 + 1 = 1 := h; omega
/-- The two uses of ∗9·1 in the other order. -/
theorem route_pairR (ha : Body G a) (hb : Body G b) (hy : G y = some .ind) (hc : G c = some .ind)
    (A1 : A (disj a (shift (at' c b)))) (A2 : A (ex (disj (insertOuter a) (shift b)))) (oa : GenX.Uses 0 a)
    (h : PT A G (disj (at' y a) (at' c b))) : PT A G (disj (ex a) (ex b)) := by
  have e1 : at' y (disj a (shift (at' c b))) = disj (at' y a) (at' c b) := congrArg (disj _) (open_shift _ _)
  have e2 : at' c (ex (disj (insertOuter a) (shift b))) = ex (disj a (shift (at' c b))) := by
    show ex (disj (applyF (under (openA (free c))) (insertOuter a)) (applyF (under (openA (free c))) (shift b))) = _
    rw [open_sh, open_ins]
  have h2 : PT A G (ex (disj a (shift (at' c b)))) := .detach (e1.symm ▸ h : PT A G (at' y (disj a (shift (at' c b))))) (.pm91 A1 hy (ha.disj (Body.shift (hb.at' hc))).body)
  have sb : Body G (disj (shift (ex a)) b) := (Body.shift (Fine.bind exist ha oa)).disj hb
  have B2 : BodyAt G .ind (ex (disj (insertOuter a) (shift b))) := xstep_ready (XAtStep.ext05 (r := b) (p := insertOuter a)) sb.body.1 sb.body.2
  have h3 : PT A G (ex (ex (disj (insertOuter a) (shift b)))) := .detach (e2.symm ▸ h2 : PT A G (at' c (ex (disj (insertOuter a) (shift b))))) (.pm91 A2 hc B2)
  exact .context .ext06 (.context (.binder .ext05) h3)
/-- The last steps of ∗9·21 and ∗9·22: ∗9·13 and the definitions. -/
theorem close_921 (sup : GenX.Supply G) (ov : GenX.Uses 0 v)
    (h : ∀ z, G z = some .ind → PT A G (disj (ex (.neg (u ⇒ v))) (ex (disj (.neg u) (shift (at' z v)))))) : PT A G (every (u ⇒ v) ⇒ every u ⇒ every v) := by
  obtain ⟨z, hz, f⟩ := sup (disj (shift (ex (.neg (u ⇒ v)))) (disj (shift (ex (.neg u))) v))
  have g : PT A G (every (disj (shift (ex (.neg (u ⇒ v)))) (disj (shift (ex (.neg u))) v))) := by
    refine gen_every hz f (.inr (.inr ov)) ?_
    show PT A G (disj (at' z (shift (ex (.neg (u ⇒ v))))) (disj (at' z (shift (ex (.neg u)))) (at' z v)))
    rw [show at' z (shift (ex (.neg (u ⇒ v)))) = _ from open_shift _ _, show at' z (shift (ex (.neg u))) = _ from open_shift _ _]
    exact .context (.right .ext05) (h z hz)
  exact .context (.left (.base (.root .d01))) (.context (.right (.left (.base (.root .d01)))) (.context (.right .ext04) (.context .ext04 g)))
theorem close_922 (sup : GenX.Supply G) (ou : GenX.Uses 0 u)
    (h : ∀ y, G y = some .ind → PT A G (disj (ex (.neg (u ⇒ v))) (ex (disj (shift (.neg (at' y u))) v)))) : PT A G (every (u ⇒ v) ⇒ ex u ⇒ ex v) := by
  obtain ⟨y, hy, f⟩ := sup (disj (shift (ex (.neg (u ⇒ v)))) (disj (.neg u) (shift (ex v))))
  have g : PT A G (every (disj (shift (ex (.neg (u ⇒ v)))) (disj (.neg u) (shift (ex v))))) := by
    refine gen_every hy f (.inr (.inl ou)) ?_
    show PT A G (disj (at' y (shift (ex (.neg (u ⇒ v))))) (disj (.neg (at' y u)) (at' y (shift (ex v)))))
    rw [show at' y (shift (ex (.neg (u ⇒ v)))) = _ from open_shift _ _, show at' y (shift (ex v)) = _ from open_shift _ _]
    exact .context (.right .ext06) (h y hy)
  exact .context (.left (.base (.root .d01))) (.context (.right (.left (.base (.root .d02)))) (.context (.right .ext03) (.context .ext04 g)))
/-- ∗9·13 and the definitions for ∗9·3. -/
theorem close_93 (sup : GenX.Supply G) (ou : GenX.Uses 0 u) (h : ∀ z, G z = some .ind → PT A G (disj (.neg (disj (every u) (every u))) (at' z u))) :
    PT A G (disj (every u) (every u) ⇒ every u) := by
  obtain ⟨z, hz, f⟩ := sup (disj (shift (.neg (disj (every u) (every u)))) u)
  refine .context .ext04 (gen_every hz f (.inr ou) ?_)
  show PT A G (disj (at' z (shift (.neg (disj (every u) (every u))))) (at' z u))
  rw [show at' z (shift (.neg (disj (every u) (every u)))) = _ from open_shift _ _]
  exact h z hz

theorem two_ofR (ha : Plain a) (hb : Plain b) : TwoR (ex (disj (insertOuter a) (shift b))) :=
  .inr ⟨.ind, _, _, rfl, plain_ins ha, plain_shift hb, not_one_ins a, not_uses_shift b⟩
theorem not_one_ss (p : F) : ¬ GenX.Uses 1 (shift (shift p)) := fun h => not_uses_shift p ((uses_shift _).mp h)

/-- Both variables of ∗9·3, in either order: the pieces that both routes need. -/
theorem nine3 (hu : Body G u) (ou : GenX.Uses 0 u) (hz : G z = some .ind) (b : Bool)
    (A1 : A (disj (.neg (disj (shift (at' z u)) u)) (shift (at' z u))) ∧ A (disj (.neg (disj u (shift (at' z u)))) (shift (at' z u))))
    (A2 : A (ex (disj (.neg (if b then disj (shift u) (insertOuter u) else disj (insertOuter u) (shift u))) (shift (shift (at' z u))))))
    (t : PT A G (disj (.neg (disj (at' z u) (at' z u))) (at' z u))) : PT A G (disj (.neg (disj (every u) (every u))) (at' z u)) := by
  have C := hu.at' hz
  have E : Fine G (every u) := Fine.bind univ hu ou
  have o : at' z (shift (at' z u)) = at' z u := open_shift _ _
  cases b with
  | true =>
    have h1 : PT A G (ex (disj (.neg (disj (shift (at' z u)) u)) (shift (at' z u)))) := by
      refine .detach ?_ (.pm91 A1.1 hz (((Body.shift C).disj hu).neg.disj (Body.shift C)).body)
      show PT A G (disj (.neg (disj (at' z (shift (at' z u))) (at' z u))) (at' z (shift (at' z u)))); rw [o]; exact t
    have e : at' z (ex (disj (.neg (disj (shift u) (insertOuter u))) (shift (shift (at' z u))))) = ex (disj (.neg (disj (shift (at' z u)) u)) (shift (at' z u))) := by
      show ex (disj (.neg (disj (applyF (under (openA (free z))) (shift u)) (applyF (under (openA (free z))) (insertOuter u)))) (applyF (under (openA (free z))) (shift (shift (at' z u))))) = _
      rw [open_sh, open_ins, open_sh]; exact congrArg (fun q => ex (disj _ (shift q))) o
    have s0 : Body G (disj (.neg (disj u (shift (every u)))) (shift (at' z u))) := (hu.disj (Body.shift E)).neg.disj (Body.shift C)
    have s1 := xstep_ready (XAtStep.left (.negative .ext04) : XAtStep (disj (.neg (disj u (every (insertOuter u)))) (shift (at' z u))) _) s0.body.1 s0.body.2
    have s2 := xstep_ready (XAtStep.left (.base (.root .d01)) : XAtStep (disj (.neg (every (disj (shift u) (insertOuter u)))) (shift (at' z u))) _) s1.1 s1.2
    have B := xstep_ready XAtStep.ext05 s2.1 s2.2
    have h2 := HTrace.detach (e.symm ▸ h1) (.pm91 A2 hz B)
    exact .context (.left (.negative .ext03)) (.context (.left (.base (.root .d01))) (.context .ext05 (.context (.binder (.left (.negative .ext04)))
      (.context (.binder (.left (.base (.root .d01)))) (.context (.binder .ext05) h2)))))
  | false =>
    have h1 : PT A G (ex (disj (.neg (disj u (shift (at' z u)))) (shift (at' z u)))) := by
      refine .detach ?_ (.pm91 A1.2 hz ((hu.disj (Body.shift C)).neg.disj (Body.shift C)).body)
      show PT A G (disj (.neg (disj (at' z u) (at' z (shift (at' z u))))) (at' z (shift (at' z u)))); rw [o]; exact t
    have e : at' z (ex (disj (.neg (disj (insertOuter u) (shift u))) (shift (shift (at' z u))))) = ex (disj (.neg (disj u (shift (at' z u)))) (shift (at' z u))) := by
      show ex (disj (.neg (disj (applyF (under (openA (free z))) (insertOuter u)) (applyF (under (openA (free z))) (shift u)))) (applyF (under (openA (free z))) (shift (shift (at' z u))))) = _
      rw [open_sh, open_ins, open_sh]; exact congrArg (fun q => ex (disj _ (shift q))) o
    have s0 : Body G (disj (.neg (disj (shift (every u)) u)) (shift (at' z u))) := ((Body.shift E).disj hu).neg.disj (Body.shift C)
    have s1 := xstep_ready (XAtStep.left (.negative .ext03) : XAtStep (disj (.neg (disj (every (insertOuter u)) u)) (shift (at' z u))) _) s0.body.1 s0.body.2
    have s2 := xstep_ready (XAtStep.left (.base (.root .d01)) : XAtStep (disj (.neg (every (disj (insertOuter u) (shift u)))) (shift (at' z u))) _) s1.1 s1.2
    have B := xstep_ready XAtStep.ext05 s2.1 s2.2
    have h2 := HTrace.detach (e.symm ▸ h1) (.pm91 A2 hz B)
    exact .context (.left (.negative .ext04)) (.context (.left (.base (.root .d01))) (.context .ext05 (.context (.binder (.left (.negative .ext03)))
      (.context (.binder (.left (.base (.root .d01)))) (.context (.binder .ext05) h2)))))

/-- **`LeftC` proves the four propositions.** -/
theorem left_four (sup : GenX.Supply G) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) :
    LeftC G (every (u ⇒ v) ⇒ every u ⇒ every v) ∧ LeftC G (every (u ⇒ v) ⇒ ex u ⇒ ex v) ∧ LeftC G (disj (every u) (every u) ⇒ every u) ∧
      LeftC G (disj (ex u) (ex u) ⇒ ex u) := by
  refine ⟨(line3_921 sup hu hv ou ov lu lv).mono id .inl, (line3_922 sup hu hv ou ov lu lv).mono id .inl, close_93 sup ou fun z hz => ?_,
    (histX_931 sup hu ou lu).2.2.2.mono id fun h => .inl (.inl h)⟩
  have lz := inst_plain lu z
  have sz := plain_shift lz
  exact nine3 hu ou hz true ⟨.inl (.inl ⟨⟨sz, lu⟩, sz⟩), .inl (.inl ⟨⟨lu, sz⟩, sz⟩)⟩
    (.inr ⟨.ind, _, _, _, rfl, plain_shift lu, plain_ins lu, plain_shift sz, not_uses_shift _, not_one_ins _, not_uses_shift _, not_one_ss _⟩)
    (.pm12 lz (hu.at' hz).ready)
/-- **So does `RightC`.** -/
theorem right_four (sup : GenX.Supply G) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) :
    RightC G (every (u ⇒ v) ⇒ every u ⇒ every v) ∧ RightC G (every (u ⇒ v) ⇒ ex u ⇒ ex v) ∧ RightC G (disj (every u) (every u) ⇒ every u) ∧
      RightC G (disj (ex u) (ex u) ⇒ ex u) := by
  have id : ∀ z, G z = some .ind → RightC G ((at' z u ⇒ at' z v) ⇒ (at' z u ⇒ at' z v)) := fun z hz =>
    .pm21 ⟨inst_plain lu _, inst_plain lv _⟩ ((hu.at' hz).neg.disj (hv.at' hz)).ready
  refine ⟨close_921 sup ov fun z hz => ?_, close_922 sup ou fun z hz => ?_, close_93 sup ou fun z hz => ?_, (histX_931 sup hu ou lu).2.2.2.mono (fun h => h) fun h => .inl (.inl h)⟩
  · have lz := inst_plain lv z
    refine route_pairR (a := .neg (u ⇒ v)) (b := disj (.neg u) (shift (at' z v))) (hu.neg.disj hv).neg (hu.neg.disj (Body.shift (hv.at' hz))) hz hz
      (.inl (.inl ⟨⟨lu, lv⟩, plain_shift ⟨inst_plain lu z, inst_plain (plain_shift lz) z⟩⟩))
      (.inl (two_ofR (a := .neg (u ⇒ v)) (b := disj (.neg u) (shift (at' z v))) ⟨lu, lv⟩ ⟨lu, plain_shift lz⟩)) (.inl ou) ?_
    show RightC G (disj (.neg (at' z u ⇒ at' z v)) (disj (.neg (at' z u)) (at' z (shift (at' z v)))))
    rw [show at' z (shift (at' z v)) = at' z v from open_shift _ _]; exact id z hz
  · have lz : Plain (.neg (at' z u)) := inst_plain lu z
    refine route_pairR (a := .neg (u ⇒ v)) (b := disj (shift (.neg (at' z u))) v) (hu.neg.disj hv).neg ((Body.shift (hu.at' hz).neg).disj hv) hz hz
      (.inl (.inl ⟨⟨lu, lv⟩, plain_shift ⟨inst_plain (plain_shift lz) z, inst_plain lv z⟩⟩))
      (.inl (two_ofR (a := .neg (u ⇒ v)) (b := disj (shift (.neg (at' z u))) v) ⟨lu, lv⟩ ⟨plain_shift lz, lv⟩)) (.inl ou) ?_
    show RightC G (disj (.neg (at' z u ⇒ at' z v)) (disj (at' z (shift (.neg (at' z u)))) (at' z v)))
    rw [show at' z (shift (.neg (at' z u))) = .neg (at' z u) from open_shift _ _]; exact id z hz
  · have lz := inst_plain lu z
    have sz := plain_shift lz
    exact nine3 hu ou hz false ⟨.inl (.inl ⟨⟨sz, lu⟩, sz⟩), .inl (.inl ⟨⟨lu, sz⟩, sz⟩)⟩
      (.inr ⟨.ind, _, _, _, rfl, plain_ins lu, plain_shift lu, plain_shift sz, not_one_ins _, not_uses_shift _, not_uses_shift _, not_one_ss _⟩)
      (.pm12 lz (hu.at' hz).ready)

/-! ## Where the ∃ of a function stands -/

/-- Behind the first quantifiers of a disjunction: how many quantifiers come out as ∃ in its first part, and in its second. -/
def lE : F → Nat
  | .bind _ _ p => lE p
  | .disj a _ => (cnt a).1
  | _ => 0
def rE : F → Nat
  | .bind _ _ p => rE p
  | .disj _ b => (cnt b).1
  | _ => 0
/-- The same for ∀. -/
def lA : F → Nat
  | .bind _ _ p => lA p
  | .disj a _ => (cnt a).2
  | _ => 0
def rA : F → Nat
  | .bind _ _ p => rA p
  | .disj _ b => (cnt b).2
  | _ => 0
/-- The same for α and β in ∼(α ∨ β) ∨ γ. -/
def lN : F → Nat
  | .bind _ _ p => lN p
  | .disj (.neg p) _ => lA p
  | _ => 0
def rN : F → Nat
  | .bind _ _ p => rN p
  | .disj (.neg p) _ => rA p
  | _ => 0
theorem side_apply (p : F) : ∀ s, lE (applyF s p) = lE p ∧ rE (applyF s p) = rE p ∧ lA (applyF s p) = lA p ∧ rA (applyF s p) = rA p := by
  induction p with
  | atom | neg => exact fun _ => ⟨rfl, rfl, rfl, rfl⟩
  | disj a b => exact fun s => by simp only [applyF, lE, rE, lA, rA, cnt_apply, and_self]
  | bind _ _ p ih => exact fun s => ih _
theorem sideN_apply (p : F) : ∀ s, lN (applyF s p) = lN p ∧ rN (applyF s p) = rN p := by
  induction p with
  | atom | neg => exact fun _ => ⟨rfl, rfl⟩
  | disj a b =>
    intro s
    cases a with
    | neg a => exact ⟨(side_apply a s).2.2.1, (side_apply a s).2.2.2⟩
    | atom | disj | bind => exact ⟨rfl, rfl⟩
  | bind _ _ p ih => exact fun s => ih _
theorem side_go (p : F) : (lE p ≤ lE (go exist k p) ∧ rE p ≤ rE (go exist k p)) ∧ (lA p ≤ lA (go univ k p) ∧ rA p ≤ rA (go univ k p)) ∧
    rE (go univ k p) = rE p := by
  cases p with
  | atom | neg | bind => exact ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, ⟨Nat.le_refl _, Nat.le_refl _⟩, rfl⟩
  | disj a b =>
    by_cases ha : GenX.Uses 0 a
    · by_cases hb : GenX.Uses 0 b
      · simp only [go, ha, hb, ite_true, lE, rE, lA, rA]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> first | trivial | omega
      · simp only [go, ha, hb, ite_true, ite_false, lE, rE, lA, rA, un, cnt_apply, (cnt_go a).1, (cnt_go a).2]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> first | trivial | omega
    · simp only [go, ha, ite_false, lE, rE, lA, rA, un, cnt_apply, (cnt_go b).1, (cnt_go b).2]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> first | trivial | omega
theorem sideN_go (p : F) : lN p ≤ lN (go exist k p) ∧ rN p ≤ rN (go exist k p) := by
  cases p with
  | atom | neg | bind => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | disj a b =>
    cases a with
    | atom | disj | bind => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | neg a =>
      have g := (side_go (k := k) a).2.1
      by_cases ha : GenX.Uses 0 (.neg a)
      · by_cases hb : GenX.Uses 0 b
        · simp only [go, ha, hb, ite_true]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        · simp only [go, ha, hb, ite_true, ite_false, flipQ]; exact g
      · simp only [go, ha, ite_false]
        exact ⟨Nat.le_of_eq (side_apply a _).2.2.1.symm, Nat.le_of_eq (side_apply a _).2.2.2.symm⟩

/-- How an instance ∼P ∨ Q of ∗9·1 in `LeftC` looks, if it has two ∃. -/
def EL (P Q : F) : Prop := 1 ≤ rE P ∨ (1 ≤ rN P ∧ rE Q = 0)
/-- And in `RightC`. -/
def ER (P Q : F) : Prop := (1 ≤ lE P ∧ 1 ≤ rE Q) ∨ (1 ≤ lN P ∧ rE Q = 0)
structure Keeps (E : F → F → Prop) : Prop where
  left : ∀ {P Q : F} {s : Action}, E P Q → E (applyF s P) Q
  right : ∀ {P Q : F} {s : Action}, E P Q → E P (applyF s Q)
  goL : ∀ {P Q : F} {k : Ty}, E P Q → E (go exist k P) Q
  goR : ∀ {P Q : F} {k : Ty}, E P Q → E P (go univ k Q)
theorem keeps_EL : Keeps EL where
  left {P Q s} h := by unfold EL at *; rw [(side_apply P s).2.1, (sideN_apply P s).2]; exact h
  right {P Q s} h := by unfold EL at *; rw [(side_apply Q s).2.1]; exact h
  goL {P Q k} h := h.imp (fun h => Nat.le_trans h (side_go P).1.2) fun h => ⟨Nat.le_trans h.1 (sideN_go P).2, h.2⟩
  goR {P Q k} h := by unfold EL at *; rw [(side_go Q).2.2]; exact h
theorem keeps_ER : Keeps ER where
  left {P Q s} h := by unfold ER at *; rw [(side_apply P s).1, (sideN_apply P s).1]; exact h
  right {P Q s} h := by unfold ER at *; rw [(side_apply Q s).2.1]; exact h
  goL {P Q k} h := h.imp (fun h => ⟨Nat.le_trans h.1 (side_go P).1.1, h.2⟩) fun h => ⟨Nat.le_trans h.1 (sideN_go P).1, h.2⟩
  goR {P Q k} h := by unfold ER at *; rw [(side_go Q).2.2]; exact h

/-- Behind universal quantifiers, a disjunction with at most one ∃ in its second part. -/
def Low : F → Prop
  | .disj _ b => (cnt b).1 ≤ 1
  | .bind .univ _ p => Low p
  | _ => False
/-- Behind universal quantifiers, ∼P ∨ Q with P and Q as E asks. -/
def Imp (E : F → F → Prop) : F → Prop
  | .disj (.neg P) Q => E P Q ∧ ((cnt Q).1 ≤ 1 ∨ Low Q)
  | .bind .univ _ p => Imp E p
  | _ => False
theorem low_apply (p : F) : ∀ s, Low p → Low (applyF s p) := by
  induction p with
  | atom | neg => exact fun _ h => h.elim
  | disj a b => exact fun s h => by simpa only [applyF, Low, cnt_apply] using h
  | bind c _ p ih =>
    cases c with
    | univ => exact fun s h => ih _ h
    | exist => exact fun _ h => h.elim
theorem low_go (p : F) (h : Low p) : Low (go univ k p) := by
  match p, h with
  | .bind .univ _ p, h => exact h
  | .disj a b, h =>
    by_cases ha : GenX.Uses 0 a
    · by_cases hb : GenX.Uses 0 b
      · simp only [go, ha, hb, ite_true]; exact h
      · simp only [go, ha, hb, ite_true, ite_false, Low, un, cnt_apply]; exact h
    · simp only [go, ha, ite_false, Low, (cnt_go b).2]; exact h
theorem imp_apply (K : Keeps E) (p : F) : ∀ s, Imp E p → Imp E (applyF s p) := by
  induction p with
  | atom | neg => exact fun _ h => h.elim
  | disj a b =>
    intro s h
    cases a with
    | neg P => exact ⟨K.right (K.left h.1), h.2.imp (fun h => by rw [cnt_apply]; exact h) (low_apply _ _)⟩
    | atom | disj | bind => exact h.elim
  | bind c _ p ih =>
    cases c with
    | univ => exact fun s h => ih _ h
    | exist => exact fun _ h => h.elim
theorem imp_go (K : Keeps E) (p : F) (h : Imp E p) : Imp E (go univ k p) := by
  match p, h with
  | .bind .univ _ p, h => exact h
  | .disj (.neg P) Q, h =>
    by_cases ha : GenX.Uses 0 (.neg P)
    · by_cases hb : GenX.Uses 0 Q
      · simp only [go, ha, hb, ite_true]; exact h
      · simp only [go, ha, hb, ite_true, ite_false, flipQ]
        exact ⟨K.goL (K.right h.1), h.2.imp (fun h => by rw [un, cnt_apply]; exact h) (low_apply _ _)⟩
    · simp only [go, ha, ite_false]
      exact ⟨K.left (K.goR h.1), h.2.imp (fun h => by rw [(cnt_go Q).2]; exact h) (low_go _)⟩
def Look (E : F → F → Prop) (p : F) : Prop := (cnt p).1 ≤ 1 ∨ Imp E p ∨ Low p
theorem look_apply (K : Keeps E) {s : Action} (h : Look E p) : Look E (applyF s p) :=
  h.imp (fun h => by rw [cnt_apply]; exact h) (Or.imp (imp_apply K _ _) (low_apply _ _))
theorem look_sink (K : Keeps E) (h : Look E p) : Look E (sink univ k p) := by
  unfold sink; split
  · exact h.imp (fun h => by rw [(cnt_go p).2]; exact h) (Or.imp (imp_go K _) (low_go _))
  · exact look_apply K h
/-- **What the theorems of a calculus are like**, if the instances of ∗9·1 are like that. -/
theorem look_all (K : Keeps E) (hA : ∀ u y k, A u → Look E (inner (at' y u ⇒ .bind exist k u))) (h : PT A G p) : Look E (inner p) := by
  have np : ∀ {p}, Plain p → Look E (inner p) := fun h => .inl (by rw [inner_plain h, cnt_plain h]; exact Nat.zero_le _)
  induction h with
  | pm12 a _ => exact np ⟨⟨a, a⟩, a⟩
  | pm13 a b _ _ => exact np ⟨b, a, b⟩
  | pm14 a b _ _ => exact np ⟨⟨a, b⟩, b, a⟩
  | pm15 a b d _ _ _ => exact np ⟨⟨a, b, d⟩, b, a, d⟩
  | pm16 a b d _ _ _ => exact np ⟨⟨b, d⟩, ⟨a, b⟩, a, d⟩
  | pm21 a _ => exact np ⟨a, a⟩
  | pm91 a _ _ => exact hA _ _ _ a
  | @pm911 i j k u l r f =>
    have a := f.elementary
    refine .inl ?_
    have := (cnt_sink (k := k) u).1
    simp only [f.leftEq, f.rightEq, inner, inner_apply, inner_plain a, cnt, cnt_apply, cnt_plain a] at this ⊢; omega
  | detach _ _ _ jh =>
    rcases jh with h | h | h
    · exact .inl (Nat.le_trans (Nat.le_add_left _ _) h)
    · exact h.2.imp id .inr
    · exact .inl h
  | context s _ ih => rw [inner_step s]; exact ih
  | unfoldDef s _ _ ih => rw [← inner_step s]; exact ih
  | generalize _ _ _ ih => show Look E (sink univ _ (inner (abstractF _ _))); rw [inner_apply]; exact look_sink K (look_apply K ih)

theorem sinkL (c : Q) {p r : F} (h : ¬ GenX.Uses 0 r) : sink c k (disj p r) = disj (sink c k p) (un r) := by
  have := sink_left (k := k) c p (un r); rwa [shift_eq h] at this
theorem sinkR (c : Q) {p r : F} (h : ¬ GenX.Uses 0 p) : sink c k (disj p r) = disj (un p) (sink c k r) := by
  have := sink_right (k := k) c r (un p); rwa [shift_eq h] at this
/-- A second variable that is not there is not there after the first has gone. -/
theorem sink_not {c : Q} (l : Plain p) (h : ¬ GenX.Uses 1 p) : ¬ GenX.Uses 0 (sink c k p) := fun o =>
  h ((inner_uses (.bind c k p) 0).mp (by simpa only [inner, inner_plain l] using o))
theorem un_not (h : ¬ GenX.Uses 1 p) : ¬ GenX.Uses 0 (un p) := fun o => by
  obtain ⟨i, hi, ho⟩ := (usesF_act (fun y => by exact fun h => h)).mp o
  cases i with
  | zero => exact ho
  | succ i => have e : i = 0 := ho; subst e; exact h hi
theorem cnt_sinkA (p : F) : (cnt (sink univ k p)).2 ≤ (cnt p).2 + 1 ∧ (cnt (sink exist k p)).2 ≤ (cnt p).2 := by
  unfold sink; split
  · rw [(cnt_go p).1, (cnt_go p).2]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · rw [un, cnt_apply]; exact ⟨Nat.le_succ _, Nat.le_refl _⟩
theorem cnt_un (p : F) : cnt (un p) = cnt p := cnt_apply _ _
theorem look_plain {E : F → F → Prop} (l : Plain u) (y : Nat) (k : Ty) : Look E (inner (at' y u ⇒ .bind exist k u)) := by
  refine .inl ?_
  have := (cnt_sink (k := k) u).1
  simp only [inner, inner_apply, inner_plain l, cnt, cnt_apply, cnt_plain l] at this ⊢; omega

theorem left_look (h : LeftC G p) : Look EL (inner p) := by
  refine look_all keeps_EL (fun u y k h => ?_) h
  rcases h with (h | ⟨j, a, b, rfl, la, lb, oa, ob⟩) | ⟨j, a, b, d, rfl, la, lb, ld, oa, ob, od, od'⟩
  · exact look_plain h y k
  · have ca := cnt_plain la; have cb := cnt_plain lb
    have e : inner (.bind exist j (disj a b)) = disj (un a) (sink exist j b) := by simp only [inner, inner_plain la, inner_plain lb]; exact sinkR _ oa
    have c1 := cnt_sink (k := j) b; have c1' := cnt_sinkA (k := j) b; have c2 := cnt_sink (k := k) (un a)
    rw [cb] at c1 c1'; rw [cnt_un, ca] at c2
    simp only [show inner (at' y (.bind exist j (disj a b)) ⇒ .bind exist k (.bind exist j (disj a b))) =
      disj (.neg (at' y (inner (.bind exist j (disj a b))))) (sink exist k (inner (.bind exist j (disj a b)))) by simp only [inner, inner_apply], e]
    rw [sinkL _ (sink_not lb ob)]
    by_cases z : 1 ≤ (cnt (sink exist j b)).1
    · exact .inr (.inl ⟨keeps_EL.left (.inl z), .inr (by show (cnt (un _)).1 ≤ 1; rw [cnt_un]; exact c1.1)⟩)
    · refine .inl ?_
      simp only [cnt, cnt_apply, cnt_un, ca] at *; omega
  · have ca := cnt_plain la; have cb := cnt_plain lb; have cd := cnt_plain ld
    have e : inner (.bind exist j (disj (.neg (disj a b)) d)) = disj (.neg (disj (un a) (sink univ j b))) (un d) := by
      simp only [inner, inner_plain la, inner_plain lb, inner_plain ld]; rw [sinkL _ od, sink_neg]; exact congrArg (fun q => disj (.neg q) _) (sinkR _ oa)
    have c1 := cnt_sink (k := j) b; have c1' := cnt_sinkA (k := j) b; have c2 := cnt_sinkA (k := k) (un a); have c2' := cnt_sink (k := k) (un a)
    rw [cb] at c1 c1'; rw [cnt_un, ca] at c2 c2'
    simp only [show inner (at' y (.bind exist j (disj (.neg (disj a b)) d)) ⇒ .bind exist k (.bind exist j (disj (.neg (disj a b)) d))) =
      disj (.neg (at' y (inner (.bind exist j (disj (.neg (disj a b)) d))))) (sink exist k (inner (.bind exist j (disj (.neg (disj a b)) d)))) by simp only [inner, inner_apply], e]
    rw [sinkL _ (un_not od'), sink_neg, show flipQ exist = univ from rfl, sinkL _ (sink_not lb ob)]
    have zd : (cnt (un (un d))).1 = 0 := by rw [cnt_un, cnt_un, cd]
    by_cases z : 1 ≤ (cnt (sink univ j b)).2
    · exact .inr (.inl ⟨keeps_EL.left (.inr ⟨z, zd⟩), .inr (by show (cnt (un (un d))).1 ≤ 1; rw [zd]; decide)⟩)
    · refine .inl ?_
      simp only [cnt, cnt_apply, cnt_un, ca, cd] at *; omega
theorem right_look (h : RightC G p) : Look ER (inner p) := by
  refine look_all keeps_ER (fun u y k h => ?_) h
  rcases h with (h | ⟨j, a, b, rfl, la, lb, oa, ob⟩) | ⟨j, a, b, d, rfl, la, lb, ld, oa, ob, od, od'⟩
  · exact look_plain h y k
  · have ca := cnt_plain la; have cb := cnt_plain lb
    have e : inner (.bind exist j (disj a b)) = disj (sink exist j a) (un b) := by simp only [inner, inner_plain la, inner_plain lb]; exact sinkL _ ob
    have c1 := cnt_sink (k := j) a; have c1' := cnt_sinkA (k := j) a; have c2 := cnt_sink (k := k) (un b)
    rw [ca] at c1 c1'; rw [cnt_un, cb] at c2
    simp only [show inner (at' y (.bind exist j (disj a b)) ⇒ .bind exist k (.bind exist j (disj a b))) =
      disj (.neg (at' y (inner (.bind exist j (disj a b))))) (sink exist k (inner (.bind exist j (disj a b)))) by simp only [inner, inner_apply], e]
    rw [sinkR _ (sink_not la oa)]
    by_cases z : 1 ≤ (cnt (sink exist j a)).1 ∧ 1 ≤ (cnt (sink exist k (un b))).1
    · exact .inr (.inl ⟨keeps_ER.left (.inl z), .inr c2.1⟩)
    · refine .inl ?_
      simp only [cnt, cnt_apply, cnt_un, cb] at *; omega
  · have ca := cnt_plain la; have cb := cnt_plain lb; have cd := cnt_plain ld
    have e : inner (.bind exist j (disj (.neg (disj a b)) d)) = disj (.neg (disj (sink univ j a) (un b))) (un d) := by
      simp only [inner, inner_plain la, inner_plain lb, inner_plain ld]; rw [sinkL _ od, sink_neg]; exact congrArg (fun q => disj (.neg q) _) (sinkL _ ob)
    have c1 := cnt_sink (k := j) a; have c1' := cnt_sinkA (k := j) a; have c2 := cnt_sinkA (k := k) (un b); have c2' := cnt_sink (k := k) (un b)
    rw [ca] at c1 c1'; rw [cnt_un, cb] at c2 c2'
    simp only [show inner (at' y (.bind exist j (disj (.neg (disj a b)) d)) ⇒ .bind exist k (.bind exist j (disj (.neg (disj a b)) d))) =
      disj (.neg (at' y (inner (.bind exist j (disj (.neg (disj a b)) d))))) (sink exist k (inner (.bind exist j (disj (.neg (disj a b)) d)))) by simp only [inner, inner_apply], e]
    rw [sinkL _ (un_not od'), sink_neg, show flipQ exist = univ from rfl, sinkR _ (sink_not la oa)]
    have zd : (cnt (un (un d))).1 = 0 := by rw [cnt_un, cnt_un, cd]
    by_cases z : 1 ≤ (cnt (sink univ j a)).2
    · exact .inr (.inl ⟨keeps_ER.left (.inr ⟨z, zd⟩), .inr (by show (cnt (un (un d))).1 ≤ 1; rw [zd]; decide)⟩)
    · refine .inl ?_
      simp only [cnt, cnt_apply, cnt_un, cb, cd] at *; omega

/-! ## No calculus below both -/

theorem side_cnt (p : F) : lE p + rE p ≤ (cnt p).1 ∧ lA p + rA p ≤ (cnt p).2 := by
  induction p with
  | atom | neg => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | disj a b => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | bind c k p ih => cases c <;> simp only [lE, rE, lA, rA, cnt] <;> omega
theorem sideN_cnt (p : F) : lN p + rN p ≤ (cnt p).1 ∧ lN p + rE p ≤ (cnt p).1 := by
  induction p with
  | atom | neg => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | disj a b =>
    cases a with
    | atom | disj | bind => simp only [lN, rN, rE, cnt]; omega
    | neg a => have := (side_cnt a).2; simp only [lN, rN, rE, cnt]; omega
  | bind c k p ih => cases c <;> simp only [rE, lN, rN, cnt] <;> omega
theorem left_count (h : LeftC G p) : Count 1 G p := by
  have z : ∀ {q : F}, Plain q → GenX.qc q = 0 := fun {q} l => by have := cnt_qc q; rw [cnt_plain l] at this; exact this.symm
  refine h.mono id fun a => ?_
  rcases a with (a | ⟨_, a, b, rfl, la, lb, _⟩) | ⟨_, a, b, d, rfl, la, lb, ld, _⟩
  · rw [z a]; exact Nat.zero_le _
  · show GenX.qc a + GenX.qc b + 1 ≤ 1; rw [z la, z lb]; exact Nat.le_refl _
  · show GenX.qc a + GenX.qc b + GenX.qc d + 1 ≤ 1; rw [z la, z lb, z ld]; exact Nat.le_refl _
/-- **An instance of ∗9·1 that is in both calculi has at most one free ∃ in its second part.** -/
theorem both_few (o : GenX.Uses 0 u) (l : LeftC G (at' y u ⇒ .bind exist k u)) (r : RightC G (at' y u ⇒ .bind exist k u)) :
    (fr (sink exist k (inner u))).1 ≤ 1 := by
  refine Nat.le_of_not_lt fun two => ?_
  have m := Nat.lt_of_lt_of_le two (fr_cnt _).1
  have t := Nat.le_trans (cnt_inner_le _).1 (count_cnt (left_count l))
  have e : cnt (sink exist k (inner u)) = ((cnt (inner u)).1 + 1, (cnt (inner u)).2) := by
    rw [sink, ite_eq_left ((inner_uses u 0).mpr o), (cnt_go _).1]
  have L := left_look l; have R := right_look r
  have f : inner (at' y u ⇒ .bind exist k u) = disj (.neg (at' y (inner u))) (sink exist k (inner u)) := by simp only [inner, inner_apply]
  rw [f] at L R t
  have s := side_cnt (at' y (inner u)); have s' := sideN_cnt (at' y (inner u))
  simp only [cnt, cnt_apply] at t s s'
  rw [e] at m
  have lo : ¬ Low (disj (.neg (at' y (inner u))) (sink exist k (inner u))) := fun h => by simp only [Low, e] at h; omega
  have c1 : ¬ (cnt (disj (.neg (at' y (inner u))) (sink exist k (inner u)))).1 ≤ 1 := fun h => by simp only [cnt, e] at h; omega
  have L1 := (L.resolve_left c1).resolve_right lo |>.1
  have R1 := (R.resolve_left c1).resolve_right lo |>.1
  rw [e] at t
  unfold EL at L1; unfold ER at R1
  omega
/-- The form of `allU_form`, for any functions whose instances have at most one free ∃ in the second part. -/
theorem few_form (hA : ∀ {u y k}, A u → PT A G (at' y u ⇒ .bind exist k u) → (fr (sink exist k (inner u))).1 ≤ 1) (h : PT A G p) :
    (fr (inner p)).1 ≤ 1 ∨ Inst (inner p) := by
  have np : ∀ {p}, Plain p → (fr (inner p)).1 ≤ 1 ∨ Inst (inner p) := fun h => by
    rw [inner_plain h]; exact .inl (Nat.le_trans (fr_cnt _).1 (by rw [cnt_plain h]; exact Nat.zero_le _))
  induction h with
  | pm12 a _ => exact np ⟨⟨a, a⟩, a⟩
  | pm13 a b _ _ => exact np ⟨b, a, b⟩
  | pm14 a b _ _ => exact np ⟨⟨a, b⟩, b, a⟩
  | pm15 a b d _ _ _ => exact np ⟨⟨a, b, d⟩, b, a, d⟩
  | pm16 a b d _ _ _ => exact np ⟨⟨b, d⟩, ⟨a, b⟩, a, d⟩
  | pm21 a _ => exact np ⟨a, a⟩
  | @pm91 u y k a hy b =>
    have few := hA a (.pm91 a hy b)
    refine .inr ?_
    simp only [inner, inner_apply]
    refine ⟨by rw [sk_apply, sk_sink], few, fun h => ?_⟩
    obtain ⟨j, q, e⟩ := root_apply h
    rw [e]; unfold sink; split
    · exact ⟨_, _, _, rfl⟩
    · exact ⟨_, _, _, rfl⟩
  | @pm911 i j k u l r f =>
    have a := f.elementary
    refine .inl (Nat.le_trans (fr_cnt _).1 ?_)
    have := (cnt_sink (k := k) u).1
    simp only [f.leftEq, f.rightEq, inner, inner_apply, inner_plain a, cnt, cnt_apply, cnt_plain a] at this ⊢; omega
  | detach _ _ _ jh => exact .inl (jh.elim (fun h => Nat.le_trans (Nat.le_add_left _ _) h) fun h => h.2.1)
  | context s _ ih => rw [inner_step s]; exact ih
  | unfoldDef s _ _ ih => rw [← inner_step s]; exact ih
  | generalize _ _ _ ih =>
    show (fr (sink univ _ (inner (abstractF _ _)))).1 ≤ 1 ∨ Inst (sink univ _ (inner (abstractF _ _)))
    rw [inner_apply]
    exact ih.imp (fun h => Nat.le_trans (fr_sink _) (by rw [fr_apply]; exact h)) fun h => inst_sink (inst_apply _ _ h)
/-- What has that form is none of ∗9·21, ∗9·22 and ∗9·3. -/
theorem form_none (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) (hp : p = (every (u ⇒ v) ⇒ every u ⇒ every v) ∨
    p = (every (u ⇒ v) ⇒ ex u ⇒ ex v) ∨ p = (disj (every u) (every u) ⇒ every u)) : ¬ ((fr (inner p)).1 ≤ 1 ∨ Inst (inner p)) := by
  have d : GenX.Uses 0 (u ⇒ v) := .inl ou
  have su := fr_one ou lu
  have sv := fr_one ov lv
  have sd := fr_one (u := u ⇒ v) d ⟨lu, lv⟩
  have root : ∀ {B C : F}, ¬ ((∃ k q, inner (every (u ⇒ v)) = .bind univ k q) → IsBind (disj B C)) := fun h => by
    obtain ⟨_, _, _, e⟩ := h ⟨.ind, disj (.neg u) v, by
      have n : GenX.Uses 0 (.neg u) := ou
      simp only [inner, inner_plain lu, inner_plain lv, sink, d, ite_true, go, n, ov]⟩
    cases e
  rcases hp with rfl | rfl | rfl <;> rintro (k | k)
  · simp only [inner, fr] at su sv sd k; rw [su.2, sv.2, sd.2] at k; exact absurd k (by decide)
  · exact root k.2.2
  · simp only [inner, fr] at su sv sd k; rw [su.1, sv.1, sd.2] at k; exact absurd k (by decide)
  · exact root k.2.2
  · simp only [inner, fr] at su k; rw [su.2] at k; exact absurd k (by decide)
  · have := congrArg Sk.size k.1; simp only [sk_inner, sk, Sk.size] at this; omega
/-- **There is no least calculus.** Let ∗9·1 hold at any class of functions that contain their variable. If all that follows is in `LeftC` and
    in `RightC`, none of ∗9·21, ∗9·22 and ∗9·3 follows, for any elementary φ and ψ. -/
theorem no_least (use : ∀ {u}, A u → GenX.Uses 0 u) (l : ∀ {p}, PT A G p → LeftC G p) (r : ∀ {p}, PT A G p → RightC G p)
    (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) :
    ¬ PT A G (every (u ⇒ v) ⇒ every u ⇒ every v) ∧ ¬ PT A G (every (u ⇒ v) ⇒ ex u ⇒ ex v) ∧ ¬ PT A G (disj (every u) (every u) ⇒ every u) := by
  have f := fun {p} (h : PT A G p) => few_form (fun a h => both_few (use a) (l h) (r h)) h
  exact ⟨fun h => form_none ou ov lu lv (.inl rfl) (f h), fun h => form_none ou ov lu lv (.inr (.inl rfl)) (f h), fun h => form_none ou ov lu lv (.inr (.inr rfl)) (f h)⟩

/-! ## Below `Prac` -/

/-- **Both are in `Prac`.** -/
theorem left_prac (h : LeftC G p) : Prac G p := by
  refine h.mono id fun h => ?_
  rcases h with (h | ⟨k, a, b, rfl, la, lb, ha, hb⟩) | ⟨k, a, b, d, rfl, la, lb, ld, ha, hb, hd, hd'⟩
  · exact apt_plain h
  · refine ⟨disj (un a) (.bind exist k b), .step ?_ (.refl _), ⟨out_plain (plain_un la), hb⟩, flat_plain (plain_un la), lb⟩
    have := XAtStep.ext06 (a := k) (p := b) (r := un a); rwa [shift_eq ha] at this
  · refine ⟨disj (.neg (disj (un a) (.bind univ k b))) (un d), .step (.left (.negative (u := disj (un a) (.bind univ k b)) (w := .bind univ k (disj a b)) ?_)) (.step (.left (.base (.root .d01))) (.step ?_ (.refl _))),
      ⟨⟨out_plain (plain_un la), hb⟩, out_plain (plain_un ld)⟩, ⟨flat_plain (plain_un la), lb⟩, flat_plain (plain_un ld)⟩
    · have := XAtStep.ext04 (a := k) (p := b) (r := un a); rwa [shift_eq ha] at this
    · have := XAtStep.ext05 (a := k) (p := .neg (disj a b)) (r := un d); rwa [shift_eq hd] at this
theorem right_prac (h : RightC G p) : Prac G p := by
  refine h.mono id fun h => ?_
  rcases h with (h | ⟨k, a, b, rfl, la, lb, ha, hb⟩) | ⟨k, a, b, d, rfl, la, lb, ld, ha, hb, hd, hd'⟩
  · exact apt_plain h
  · refine ⟨disj (.bind exist k a) (un b), .step ?_ (.refl _), ⟨ha, out_plain (plain_un lb)⟩, la, flat_plain (plain_un lb)⟩
    have := XAtStep.ext05 (a := k) (p := a) (r := un b); rwa [shift_eq hb] at this
  · refine ⟨disj (.neg (disj (.bind univ k a) (un b))) (un d), .step (.left (.negative (u := disj (.bind univ k a) (un b)) (w := .bind univ k (disj a b)) ?_)) (.step (.left (.base (.root .d01))) (.step ?_ (.refl _))),
      ⟨⟨ha, out_plain (plain_un lb)⟩, out_plain (plain_un ld)⟩, ⟨la, flat_plain (plain_un lb)⟩, flat_plain (plain_un ld)⟩
    · have := XAtStep.ext03 (a := k) (p := a) (r := un b); rwa [shift_eq hb] at this
    · have := XAtStep.ext05 (a := k) (p := .neg (disj a b)) (r := un d); rwa [shift_eq hd] at this
theorem right_count (h : RightC G p) : Count 1 G p := by
  have z : ∀ {q : F}, Plain q → GenX.qc q = 0 := fun {q} l => by have := cnt_qc q; rw [cnt_plain l] at this; exact this.symm
  refine h.mono id fun a => ?_
  rcases a with (a | ⟨_, a, b, rfl, la, lb, _⟩) | ⟨_, a, b, d, rfl, la, lb, ld, _⟩
  · rw [z a]; exact Nat.zero_le _
  · show GenX.qc a + GenX.qc b + 1 ≤ 1; rw [z la, z lb]; exact Nat.le_refl _
  · show GenX.qc a + GenX.qc b + GenX.qc d + 1 ≤ 1; rw [z la, z lb, z ld]; exact Nat.le_refl _
/-- **`Prac` is not least:** it has a theorem that both calculi lack, though each of them proves the four. -/
theorem both_small : ∃ p, Prac Obs.ctxO p ∧ ¬ LeftC Obs.ctxO p ∧ ¬ RightC Obs.ctxO p := by
  obtain ⟨a, b, _⟩ := many_spec 2
  obtain ⟨y, hy, _⟩ := supplyO (.atom (free 0))
  have e : (cnt (at' y (many 2) ⇒ ex (many 2))).1 = 3 := by have := cnt_qc (many 2); simp only [cnt, cnt_apply]; omega
  have few : ¬ Count 1 Obs.ctxO (at' y (many 2) ⇒ ex (many 2)) := fun d => by have : (cnt (at' y (many 2) ⇒ ex (many 2))).1 ≤ 1 + 1 := count_cnt d; omega
  exact ⟨_, .pm91 (many_apt 2) hy b.body, fun d => few (left_count d), fun d => few (right_count d)⟩
/-- The four propositions, for all elementary φ and ψ. -/
def Four (T : F → Prop) (G : Ctx) : Prop := ∀ u v, Body G u → Body G v → GenX.Uses 0 u → GenX.Uses 0 v → Plain u → Plain v →
  T (every (u ⇒ v) ⇒ every u ⇒ every v) ∧ T (every (u ⇒ v) ⇒ ex u ⇒ ex v) ∧ T (disj (every u) (every u) ⇒ every u) ∧ T (disj (ex u) (ex u) ⇒ ex u)
/-- The same in one sentence. -/
theorem none_least (sup : GenX.Supply G) (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) :
    ¬ ∃ A : F → Prop, (∀ {u}, A u → GenX.Uses 0 u) ∧ Four (PT A G) G ∧ ∀ B : F → Prop, Four (PT B G) G → ∀ p, PT A G p → PT B G p := by
  rintro ⟨A, use, four, least⟩
  have l := least _ fun _ _ hu hv ou ov lu lv => left_four sup hu hv ou ov lu lv
  have r := least _ fun _ _ hu hv ou ov lu lv => right_four sup hu hv ou ov lu lv
  exact (no_least use (l _) (r _) ou ou lu lu).1 (four u u hu hu ou ou lu lu).1
end M2.SectionB.Hist

#print axioms M2.SectionB.Hist.not_one_ins
#print axioms M2.SectionB.Hist.route_pairR
#print axioms M2.SectionB.Hist.close_921
#print axioms M2.SectionB.Hist.close_922
#print axioms M2.SectionB.Hist.close_93
#print axioms M2.SectionB.Hist.two_ofR
#print axioms M2.SectionB.Hist.not_one_ss
#print axioms M2.SectionB.Hist.nine3
#print axioms M2.SectionB.Hist.left_four
#print axioms M2.SectionB.Hist.right_four
#print axioms M2.SectionB.Hist.side_apply
#print axioms M2.SectionB.Hist.sideN_apply
#print axioms M2.SectionB.Hist.side_go
#print axioms M2.SectionB.Hist.sideN_go
#print axioms M2.SectionB.Hist.keeps_EL
#print axioms M2.SectionB.Hist.keeps_ER
#print axioms M2.SectionB.Hist.low_apply
#print axioms M2.SectionB.Hist.low_go
#print axioms M2.SectionB.Hist.imp_apply
#print axioms M2.SectionB.Hist.imp_go
#print axioms M2.SectionB.Hist.look_apply
#print axioms M2.SectionB.Hist.look_sink
#print axioms M2.SectionB.Hist.look_all
#print axioms M2.SectionB.Hist.sinkL
#print axioms M2.SectionB.Hist.sinkR
#print axioms M2.SectionB.Hist.sink_not
#print axioms M2.SectionB.Hist.un_not
#print axioms M2.SectionB.Hist.cnt_sinkA
#print axioms M2.SectionB.Hist.cnt_un
#print axioms M2.SectionB.Hist.look_plain
#print axioms M2.SectionB.Hist.left_look
#print axioms M2.SectionB.Hist.right_look
#print axioms M2.SectionB.Hist.side_cnt
#print axioms M2.SectionB.Hist.sideN_cnt
#print axioms M2.SectionB.Hist.left_count
#print axioms M2.SectionB.Hist.both_few
#print axioms M2.SectionB.Hist.few_form
#print axioms M2.SectionB.Hist.form_none
#print axioms M2.SectionB.Hist.no_least
#print axioms M2.SectionB.Hist.left_prac
#print axioms M2.SectionB.Hist.right_prac
#print axioms M2.SectionB.Hist.both_small
#print axioms M2.SectionB.Hist.right_count
#print axioms M2.SectionB.Hist.none_least
