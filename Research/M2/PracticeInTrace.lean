import Research.M2.CalculiCompare
import Research.M2.StrengthLimits

/-
CC-189 · The practice calculus lies in `Trace`.
Experimental, AI-drafted, pending review by Codex. No calculus is changed.

`trace_ca`   : in a context with enough names (`GenX.Supply G`), `Trace` proves every valid admissible formula in whose pushed-in form (`inner`) the variable of an ∃ is in the
               scope of no other quantifier, and what stands under an ∃ has one level of quantifiers at most (`Ca`).
`prac_trace` : in such a context every admissible (`Fine G p`) theorem of `Prac` is of that kind (`prac_ap`, `prac_two`), so it is a
               theorem of `Trace`, and so of `XTrace` and `GTrace`. Nothing is claimed without these two hypotheses. This closes point 1 of handover/cc-155/COMPARISON.md, §3.
`trace_not_prac` : the formula that shows `Ap` not to be sufficient for `Prac` is a theorem of `Trace`.
`candidate_trace` : so is the formula left open for `Prac` in handover/cc-177/STRENGTH-LIMITS.md.

The proof is that of `trace_near`, with one thing added. Under an ∃ there may now be parts (∃t).σt and (t).σt that do not contain its
variable. By `reorder` there is a name y with (∃t).σt ⊃ σy, or with σy ⊃ (t).σt, and y does not depend on the variable of the ∃. With
these hypotheses (`Hy`) the part has the value of the elementary σy (`settle`), and the variable of the ∃ can be chosen as before.
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X

variable {G : Ctx} {p q r u v w a b m E X : F} {x y z n : Nat} {k : Ty} {V : T → Prop} {D : Ty → T → Prop} {s : Action}

/-! ## The formulas -/

mutual
/-- The variable of a quantifier that comes out as ∃ is in the scope of no other quantifier, and every quantifier under it stands before an elementary matrix. -/
def Ca : F → Prop
  | .atom _ => True
  | .neg p => Ca' p
  | .disj p r => Ca p ∧ Ca r
  | .bind .exist _ p => Out 0 p ∧ Flat p
  | .bind .univ _ p => Ca p
/-- The same for the negation of the formula. -/
def Ca' : F → Prop
  | .atom _ => True
  | .neg p => Ca p
  | .disj p r => Ca' p ∧ Ca' r
  | .bind .univ _ p => Out 0 p ∧ Flat p
  | .bind .exist _ p => Ca' p
end
theorem ca_flat : ∀ {p : F}, Flat p → Ca p ∧ Ca' p
  | .atom _, _ => ⟨trivial, trivial⟩
  | .neg p, h => ⟨(ca_flat (p := p) h).2, (ca_flat (p := p) h).1⟩
  | .disj _ _, h => ⟨⟨(ca_flat h.1).1, (ca_flat h.2).1⟩, (ca_flat h.1).2, (ca_flat h.2).2⟩
  | .bind c _ p, h => by
    have a : Out 0 p ∧ Flat p := ⟨out_plain h, flat_plain h⟩
    have e := ca_flat (flat_plain (p := p) h)
    cases c with
    | univ => exact ⟨e.1, a⟩
    | exist => exact ⟨a, e.2⟩
theorem ca_fl (p : F) : (Fl p → Ca p) ∧ (Fl' p → Ca' p) := by
  induction p with
  | atom => exact ⟨id, id⟩
  | neg p ih => exact ⟨ih.2, ih.1⟩
  | disj p r ih jh => exact ⟨And.imp ih.1 jh.1, And.imp ih.2 jh.2⟩
  | bind c k p ih =>
    have a : Plain p → Out 0 p ∧ Flat p := fun h => ⟨out_plain h, flat_plain h⟩
    cases c with
    | univ => exact ⟨ih.1, a⟩
    | exist => exact ⟨a, ih.2⟩
theorem ca_apply (p : F) : ∀ {s : Action}, PlainAct s → (Ca p → Ca (applyF s p)) ∧ (Ca' p → Ca' (applyF s p)) := by
  induction p with
  | atom => exact fun _ => ⟨id, id⟩
  | neg p ih => exact fun h => ⟨(ih h).2, (ih h).1⟩
  | disj p r ih jh => exact fun h => ⟨And.imp (ih h).1 (jh h).1, And.imp (ih h).2 (jh h).2⟩
  | bind c k p ih =>
    intro s h
    have a : Out 0 p ∧ Flat p → Out 0 (applyF (under s) p) ∧ Flat (applyF (under s) p) := fun e => ⟨(out_under s p).mpr e.1, flat_apply (plainAct_under h) e.2⟩
    cases c with
    | univ => exact ⟨(ih (plainAct_under h)).1, a⟩
    | exist => exact ⟨a, (ih (plainAct_under h)).2⟩
/-- Pushing a quantifier in and taking it away keeps the formula of this kind. -/
theorem ca_ungo (p : F) : (∀ c, Ca (go c k p) → Ca p) ∧ (∀ c, Ca' (go c k p) → Ca' p) := by
  have up : ∀ {r : F}, ¬ GenX.Uses 0 r → (Ca (un r) → Ca r) ∧ (Ca' (un r) → Ca' r) := fun {r} h => by
    have := ca_apply (un r) plainAct_weak
    rwa [show applyF weak (un r) = r from shift_eq h] at this
  have leaf : ∀ {r : F}, (∀ c, Ca (.bind c k r) → Ca r) ∧ (∀ c, Ca' (.bind c k r) → Ca' r) := fun {r} =>
    ⟨fun c h => by cases c with
      | univ => exact h
      | exist => exact (ca_flat h.2).1, fun c h => by cases c with
      | univ => exact (ca_flat h.2).2
      | exist => exact h⟩
  induction p with
  | atom | bind => exact leaf
  | neg p ih => exact ⟨fun c => ih.2 (flipQ c), fun c => ih.1 (flipQ c)⟩
  | disj p r ih jh =>
    by_cases hp : GenX.Uses 0 p
    · by_cases hr : GenX.Uses 0 r
      · simp only [go, hp, hr, ite_true]; exact leaf
      · simp only [go, hp, hr, ite_true, ite_false]
        exact ⟨fun c h => ⟨ih.1 c h.1, (up hr).1 h.2⟩, fun c h => ⟨ih.2 c h.1, (up hr).2 h.2⟩⟩
    · simp only [go, hp, ite_false]
      exact ⟨fun c h => ⟨(up hp).1 h.1, jh.1 c h.2⟩, fun c h => ⟨(up hp).2 h.1, jh.2 c h.2⟩⟩
theorem flat_of_dep : ∀ {p : F}, Adm p → dep p ≤ 1 → Flat p := by
  have pl : ∀ {p : F}, Adm p → dep p = 0 → Plain p := by
    intro p
    induction p with
    | atom => exact fun h _ => h
    | neg p ih => exact ih
    | disj p r ih jh => exact fun h e => ⟨ih h.1 (by simp only [dep] at e; omega), jh h.2 (by simp only [dep] at e; omega)⟩
    | bind => exact fun _ e => absurd e (Nat.succ_ne_zero _)
  intro p
  induction p with
  | atom => exact fun _ _ => trivial
  | neg p ih => exact ih
  | disj p r ih jh => exact fun h e => ⟨ih h.1 (by simp only [dep] at e; omega), jh h.2 (by simp only [dep] at e; omega)⟩
  | bind c k p _ => exact fun h e => pl (p := p) h (by simp only [dep] at e; omega)
/-- What `prac_ap` and `prac_two` say of a theorem of `Prac` makes it a formula of this kind. -/
theorem ca_of (p : F) (h : Adm p) : (Ap p → (lev p).1 ≤ 2 → Ca p) ∧ (Ap' p → (lev p).2 ≤ 2 → Ca' p) := by
  induction p with
  | atom => exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  | neg p ih => exact ⟨(ih h).2, (ih h).1⟩
  | disj p r ih jh =>
    exact ⟨fun a l => ⟨(ih h.1).1 a.1 (by simp only [lev] at l; omega), (jh h.2).1 a.2 (by simp only [lev] at l; omega)⟩,
      fun a l => ⟨(ih h.1).2 a.1 (by simp only [lev] at l; omega), (jh h.2).2 a.2 (by simp only [lev] at l; omega)⟩⟩
  | bind c k p ih =>
    cases c with
    | univ => exact ⟨(ih h).1, fun a l => ⟨a.1, flat_of_dep h (by simp only [lev] at l; omega)⟩⟩
    | exist => exact ⟨fun a l => ⟨a.1, flat_of_dep h (by simp only [lev] at l; omega)⟩, (ih h).2⟩

/-! ## Hypotheses brought in by `reorder` -/

/-- X and the names of the hypotheses: what a new name must not occur in. -/
def ctx (X : F) : List (F × Nat) → F
  | [] => X
  | (m, y) :: L => disj (miss y m) (ctx X L)
/-- Each hypothesis is (t).σt ⊃ σy, σ elementary, y new. -/
def Ch (G : Ctx) (X : F) : List (F × Nat) → Prop
  | [] => True
  | (m, y) :: L => (Body G m ∧ GenX.Uses 0 m ∧ Plain m) ∧ G y = some .ind ∧ ¬ Occurs y (disj m (ctx X L)) ∧ Ch G X L
/-- The hypotheses are true. -/
def Hy (V : T → Prop) (D : Ty → T → Prop) (s : Action) (L : List (F × Nat)) : Prop := ∀ c ∈ L, ev V D s (at' c.2 (below c.1))
/-- r under the hypotheses. -/
def wth (r : F) : List (F × Nat) → F
  | [] => r
  | (m, y) :: L => disj (.neg (at' y (below m))) (wth r L)
/-- The same for the matrix w of a quantifier. -/
def wthB (w : F) : List (F × Nat) → F
  | [] => w
  | (m, y) :: L => disj (shift (.neg (at' y (below m)))) (wthB w L)
/-- The elementary parts of the hypotheses, before E. -/
def eL (E : F) : List (F × Nat) → F
  | [] => E
  | (m, y) :: L => disj (miss y m) (eL E L)
theorem at_wthB (z : Nat) (w : F) : ∀ L, at' z (wthB w L) = wth (at' z w) L
  | [] => rfl
  | (m, y) :: L => by
    show disj (at' z (shift _)) (at' z (wthB w L)) = _
    rw [at_sh, at_wthB z w L]; rfl
theorem ev_wth (r : F) : ∀ L, ev V D s (wth r L) ↔ (Hy V D s L → ev V D s r)
  | [] => ⟨fun h _ => h, fun h => h fun _ m => absurd m List.not_mem_nil⟩
  | (m, y) :: L => by
    show (¬ _ ∨ ev V D s (wth r L)) ↔ _
    rw [ev_wth r L]
    refine ⟨fun h k => h.elim (fun n => absurd (k _ (.head _)) n) fun h => h fun c i => k c (.tail _ i), fun h => ?_⟩
    by_cases e : ev V D s (at' y (below m))
    · exact .inr fun k => h fun c i => by cases i with
        | head => exact e
        | tail _ i => exact k c i
    · exact .inl e
theorem hy_append {L M : List (F × Nat)} (h : Hy V D s (M ++ L)) : Hy V D s L := fun c i => h c (List.mem_append_right _ i)
theorem ch_body : ∀ {L}, Ch G X L → Body G w → Body G (wthB w L)
  | [], _, h => h
  | _ :: L, c, h => (Body.shift ((body2' .univ c.1.1 c.1.1.neg c.1.2.1).at' c.2.1).neg).disj (ch_body (L := L) c.2.2.2 h)
theorem wthB_uses : ∀ {L : List (F × Nat)}, GenX.Uses 0 w → GenX.Uses 0 (wthB w L)
  | [], h => h
  | _ :: L, h => .inr (wthB_uses (L := L) h)
theorem ch_eL : ∀ {L}, Ch G X L → Body G E → GenX.Uses 0 E → Plain E → Body G (eL E L) ∧ GenX.Uses 0 (eL E L) ∧ Plain (eL E L)
  | [], _, a, b, c => ⟨a, b, c⟩
  | _ :: L, h, a, b, c => by
    obtain ⟨a, b, c⟩ := ch_eL (L := L) h.2.2.2 a b c
    obtain ⟨d, e, f⟩ := miss_ok h.1.1 h.1.2.1 h.1.2.2 h.2.1
    exact ⟨d.disj a, .inr b, f, c⟩
theorem occ_below (h : Occurs y (at' z (below m))) : Occurs y (miss z m) := by rw [at_below] at h; exact h
theorem occ_wthB : ∀ {L}, Occurs y (wthB w L) → Occurs y (ctx w L)
  | [], h => h
  | _ :: L, h => h.elim (fun h => .inl (occ_below (occ_sh.mp h))) fun h => .inr (occ_wthB (L := L) h)
theorem occ_eL : ∀ {L}, Occurs y (disj (eL E L) r) → Occurs y (ctx (disj E r) L)
  | [], h => h
  | _ :: L, h => h.elim (fun h => h.elim .inl fun h => .inr (occ_eL (L := L) (.inl h))) fun h => .inr (occ_eL (L := L) (.inr h))

/-- **A matrix whose quantified parts do not contain its variable is as good as an elementary one**, under further hypotheses of the same kind. -/
theorem settle (sup : GenX.Supply G) (X : F) (r : F) : Out 0 r → Flat r → Body G r → ∀ L, Ch G X L → ∃ M m, Ch G X (M ++ L) ∧ Body G m ∧ (GenX.Uses 0 r → GenX.Uses 0 m) ∧
    Plain m ∧ ∀ (V : T → Prop) (D : Ty → T → Prop) (s : Action), (∀ y k, G y = some k → D k (s.name y)) → Hy V D s (M ++ L) → ∀ t, ev V D (cons t s) r ↔ ev V D (cons t s) m := by
  induction r with
  | atom t => exact fun _ _ h L c => ⟨[], .atom t, c, h, id, h.good.adm, fun _ _ _ _ _ _ => Iff.rfl⟩
  | neg r ih =>
    intro o f h L c
    obtain ⟨M, m, a, b, d, l, e⟩ := ih o f ⟨h.body, h.good.adm, h.good.nonvac, h.good.ind⟩ L c
    exact ⟨M, .neg m, a, b.neg, d, l, fun V D s g k t => not_congr (e V D s g k t)⟩
  | disj p r ih jh =>
    intro o f h L c
    obtain ⟨M, m, a, b, d, l, e⟩ := ih o.1 f.1 ⟨⟨h.body.1.1, h.body.2.1⟩, h.good.adm.1, h.good.nonvac.1, h.good.ind.1⟩ L c
    obtain ⟨M', m', a', b', d', l', e'⟩ := jh o.2 f.2 ⟨⟨h.body.1.2, h.body.2.2⟩, h.good.adm.2, h.good.nonvac.2, h.good.ind.2⟩ _ a
    rw [← List.append_assoc] at a' e'
    refine ⟨M' ++ M, disj m m', a', b.disj b', Or.imp d d', ⟨l, l'⟩, fun V D s g k t => or_congr (e V D s g ?_ t) (e' V D s g k t)⟩
    rw [List.append_assoc] at k; exact hy_append k
  | bind c k q _ =>
    intro o f h L ch
    have hk : k = .ind := h.good.ind.1
    subst hk
    have nu : ¬ GenX.Uses 0 (.bind c .ind q) := o
    let σ : F := applyF (under (openA (free 0))) q
    have eb : shift (.bind c .ind σ) = .bind c .ind q := shift_eq nu
    obtain ⟨y0, hy0, _⟩ := sup q
    have fb : Fine G (.bind c .ind σ) := by
      have := h.at' hy0
      rwa [← eb, at_sh] at this
    have ⟨bσ, oσ⟩ := body_of fb
    have lσ : Plain σ := plain_sh (plainAct_under (plainAct_open 0)) f
    obtain ⟨y, hy, fy⟩ := sup (disj σ (ctx X L))
    refine ⟨[(match c with | .exist => σ | .univ => .neg σ, y)], shift (at' y σ), ?_, Body.shift (bσ.at' hy), fun u => absurd u nu, plain_sh plainAct_weak (inst_plain lσ y), ?_⟩
    · cases c with
      | exist => exact ⟨⟨bσ, oσ, lσ⟩, hy, fy, ch⟩
      | univ => exact ⟨⟨bσ.neg, oσ, lσ⟩, hy, fy, ch⟩
    · intro V D s g h t
      rw [← eb, ev_shift, ev_shift, ev_at]
      have h := ev_below.mp (h _ (.head _))
      cases c with
      | exist => exact ⟨fun ⟨d, hd, k⟩ => h d hd k, fun k => ⟨_, g _ _ hy, k⟩⟩
      | univ => exact ⟨fun k => k _ (g _ _ hy), fun k d hd => Classical.byContradiction fun n => h d hd n k⟩

/-- **The elementary formula that the variable of such an ∃ works through**, as in `grow`, under further hypotheses. -/
theorem grow2 (sup : GenX.Supply G) (X r : F) (o : GenX.Uses 0 r) : ∀ L, Ch G X L →
    (Fine G (go exist .ind r) → Ca (go exist .ind r) → ∃ M m, Ch G X (M ++ L) ∧ Body G m ∧ GenX.Uses 0 m ∧ Plain m ∧
      ∀ (V : T → Prop) (D : Ty → T → Prop) (s : Action), (∀ y k, G y = some k → D k (s.name y)) → Hy V D s (M ++ L) →
        ∀ t t', (ev V D (cons t' s) m → ev V D (cons t s) m) → ev V D (cons t' s) r → ev V D (cons t s) r) ∧
    (Fine G (go univ .ind r) → Ca' (go univ .ind r) → ∃ M m, Ch G X (M ++ L) ∧ Body G m ∧ GenX.Uses 0 m ∧ Plain m ∧
      ∀ (V : T → Prop) (D : Ty → T → Prop) (s : Action), (∀ y k, G y = some k → D k (s.name y)) → Hy V D s (M ++ L) →
        ∀ t t', (ev V D (cons t' s) m → ev V D (cons t s) m) → ev V D (cons t s) r → ev V D (cons t' s) r) := by
  intro L c
  have leaf : ∀ {r}, GenX.Uses 0 r → (∀ c, go c .ind r = .bind c .ind r) →
      (Fine G (go exist .ind r) → Ca (go exist .ind r) → ∃ M m, Ch G X (M ++ L) ∧ Body G m ∧ GenX.Uses 0 m ∧ Plain m ∧
        ∀ (V : T → Prop) (D : Ty → T → Prop) (s : Action), (∀ y k, G y = some k → D k (s.name y)) → Hy V D s (M ++ L) →
          ∀ t t', (ev V D (cons t' s) m → ev V D (cons t s) m) → ev V D (cons t' s) r → ev V D (cons t s) r) ∧
      (Fine G (go univ .ind r) → Ca' (go univ .ind r) → ∃ M m, Ch G X (M ++ L) ∧ Body G m ∧ GenX.Uses 0 m ∧ Plain m ∧
        ∀ (V : T → Prop) (D : Ty → T → Prop) (s : Action), (∀ y k, G y = some k → D k (s.name y)) → Hy V D s (M ++ L) →
          ∀ t t', (ev V D (cons t' s) m → ev V D (cons t s) m) → ev V D (cons t s) r → ev V D (cons t' s) r) := by
    intro r o e
    rw [e, e]
    refine ⟨fun h f => ?_, fun h f => ?_⟩
    · obtain ⟨M, m, a, b, d, l, i⟩ := settle sup X r f.1 f.2 (body_of h).1 L c
      exact ⟨M, m, a, b, d o, l, fun V D s g k t t' j n => (i V D s g k t).mpr (j ((i V D s g k t').mp n))⟩
    · obtain ⟨M, m, a, b, d, l, i⟩ := settle sup X r f.1 f.2 (body_of h).1 L c
      exact ⟨M, .neg m, a, b.neg, d o, l, fun V D s g k t t' j n => (i V D s g k t').mpr (Classical.byContradiction fun n' => j n' ((i V D s g k t).mp n))⟩
  induction r with
  | atom | bind => exact leaf o fun _ => rfl
  | neg r ih =>
    refine ⟨fun h f => ?_, fun h f => ?_⟩
    · obtain ⟨M, m, c, b, om, l, i⟩ := (ih o).2 ⟨h.ready, h.good.adm, h.good.nonvac, h.good.ind⟩ f
      exact ⟨M, m, c, b, om, l, fun V D s g y t t' j k n => k (i V D s g y t t' j n)⟩
    · obtain ⟨M, m, c, b, om, l, i⟩ := (ih o).1 ⟨h.ready, h.good.adm, h.good.nonvac, h.good.ind⟩ f
      exact ⟨M, m, c, b, om, l, fun V D s g y t t' j k n => k (i V D s g y t t' j n)⟩
  | disj a b ih jh =>
    by_cases ha : GenX.Uses 0 a
    · by_cases hb : GenX.Uses 0 b
      · exact leaf o fun c => by simp only [go, ha, hb, ite_true]
      · simp only [go, ha, hb, ite_true, ite_false]
        refine ⟨fun h f => ?_, fun h f => ?_⟩
        · obtain ⟨M, m, c, bm, om, l, i⟩ := (ih ha).1 (fine_l h) f.1
          exact ⟨M, m, c, bm, om, l, fun V D s g y t t' j k => k.imp (i V D s g y t t' j) (ev_un hb _ _).mp⟩
        · obtain ⟨M, m, c, bm, om, l, i⟩ := (ih ha).2 (fine_l h) f.1
          exact ⟨M, m, c, bm, om, l, fun V D s g y t t' j k => k.imp (i V D s g y t t' j) (ev_un hb _ _).mp⟩
    · simp only [go, ha, ite_false]
      have hb := o.resolve_left ha
      refine ⟨fun h f => ?_, fun h f => ?_⟩
      · obtain ⟨M, m, c, bm, om, l, i⟩ := (jh hb).1 (fine_r h) f.2
        exact ⟨M, m, c, bm, om, l, fun V D s g y t t' j k => k.imp (ev_un ha _ _).mp (i V D s g y t t' j)⟩
      · obtain ⟨M, m, c, bm, om, l, i⟩ := (jh hb).2 (fine_r h) f.2
        exact ⟨M, m, c, bm, om, l, fun V D s g y t t' j k => k.imp (ev_un ha _ _).mp (i V D s g y t t' j)⟩

/-! ## The induction -/

/-- What the induction carries: n quantifiers at most come out as ∀, and the formula is of the kind `Ca`. -/
structure Calm (G : Ctx) (n : Nat) (p : F) : Prop where
  fine : Fine G p
  num : (cnt p).2 ≤ n
  ca : Ca (inner p)
theorem Calm.steps (h : Calm G n p) (s : ASteps p w) (g : Fine G w) : Calm G n w :=
  ⟨g, by rw [← cnt_asteps s]; exact h.num, by rw [← inner_asteps s]; exact h.ca⟩
theorem Calm.open (h : Calm G n (.bind c .ind w)) (hz : G z = some .ind) : Fine G (at' z w) ∧ Ca (inner (at' z w)) ∧ (cnt (at' z w)).2 = (cnt w).2 := by
  have ⟨hw, ow⟩ := body_of h.fine
  refine ⟨hw.at' hz, ?_, by rw [at', instantiateF, cnt_apply]⟩
  rw [show inner (at' z w) = _ from inner_apply _ _]
  refine (ca_apply _ (plainAct_open z)).1 ((ca_ungo (k := .ind) (inner w)).1 c ?_)
  have f : Ca (sink c .ind (inner w)) := h.ca
  rwa [sink, ite_eq_left ((inner_uses w 0).mpr ow)] at f
theorem Calm.hyp (h : Calm G n r) (hm : Body G m) (om : GenX.Uses 0 m) (l : Plain m) (hz : G z = some .ind) :
    Calm G n (disj (.neg (at' z (below m))) r) := by
  obtain ⟨b, o, lb⟩ := miss_ok hm om l hz
  have hB : Body G (below m) := body2' .univ hm hm.neg om
  refine ⟨(hB.at' hz).neg.disj h.fine, ?_, ?_, h.ca⟩
  · rw [at_below]
    show (cnt (disj (shift (at' z m)) (.neg m))).1 + (cnt r).2 ≤ n
    rw [cnt_plain (show Plain (disj (shift (at' z m)) (.neg m)) from lb)]
    show 0 + _ ≤ _
    rw [Nat.zero_add]; exact h.num
  · refine (ca_fl _).1 ?_
    rw [at_below]
    show Fl (.neg (sink univ .ind (inner _)))
    rw [inner_plain (show Plain (disj (shift (at' z m)) (.neg m)) from lb), show F.neg (sink univ .ind (disj (shift (at' z m)) (.neg m))) = sink exist .ind (.neg (disj (shift (at' z m)) (.neg m))) from (sink_neg (c := exist) _).symm]
    rw [sink, ite_eq_left (show GenX.Uses 0 (.neg (disj (shift (at' z m)) (.neg m))) from o)]
    exact (fl_push lb).1
theorem Calm.plain (h : Calm G n r) (k : PF G p) : Calm G n (disj p r) :=
  ⟨k.1.disj h.fine, by show (cnt p).2 + (cnt r).2 ≤ n; rw [cnt_plain k.2]; show 0 + _ ≤ _; rw [Nat.zero_add]; exact h.num,
    by show Ca (inner p); rw [inner_plain k.2]; exact (ca_flat (flat_plain k.2)).1, h.ca⟩
theorem Calm.wth (h : Calm G n r) : ∀ {L}, Ch G X L → Calm G n (wth r L)
  | [], _ => h
  | _ :: L, c => (Calm.wth h (L := L) c.2.2.2).hyp c.1.1 c.1.2.1 c.1.2.2 c.2.1
/-- For the variable of the first ∃ there is an elementary σ, as in `grow2`. -/
theorem Calm.drink (sup : GenX.Supply G) (h : Calm G n (ex w)) (X : F) {L} (c : Ch G X L) : ∃ M m, Ch G X (M ++ L) ∧ Body G m ∧ GenX.Uses 0 m ∧ Plain m ∧
    ∀ (V : T → Prop) (D : Ty → T → Prop), (∀ k, ∃ d, D k d) → ∀ s, (∀ y k, G y = some k → D k (s.name y)) → Hy V D s (M ++ L) →
      ∀ t t', (ev V D (cons t' s) m → ev V D (cons t s) m) → ev V D (cons t' s) w → ev V D (cons t s) w := by
  have ⟨hw, ow⟩ := body_of h.fine
  obtain ⟨y, hy, _⟩ := sup w
  have ie : inner (ex w) = go exist .ind (inner w) := by show sink _ _ _ = _; rw [sink, ite_eq_left ((inner_uses w 0).mpr ow)]
  obtain ⟨M, m, c, hm, om, l, i⟩ := (grow2 sup X (inner w) ((inner_uses w 0).mpr ow) L c).1 (ie ▸ (inner_fine hy h.fine).1) (ie ▸ h.ca)
  exact ⟨M, m, c, hm, om, l, fun V D ne s g y t t' j k =>
    have back := ev_xsteps (V := V) ne (inner_back w hw.good.nonvac)
    (back _).mp (i V D s g y t t' j ((back _).mpr k))⟩

/-- **A hypothesis may be brought in** before a formula (∃b).Eb ∨ r whose first quantifier, after b, comes out as ∃. The step is the one of `trace_near`. -/
theorem absorb (sup : GenX.Supply G) (hE : Body G E) (lE : Plain E) (fr : Fine G r) (s : ASteps r (ex w)) (fw : Fine G (ex w))
    (hm : Body G m) (om : GenX.Uses 0 m) (l : Plain m) (hz : G z = some .ind) (f1 : ¬ Occurs z m) (f2 : ¬ Occurs z (disj E r))
    (d2 : Tr G (ex (disj (disj (miss z m) E) (shift r)))) : Tr G (ex (disj E (shift r))) := by
  have hN : Body G (disj E (shift r)) := hE.disj (Body.shift fr)
  have at_N : ∀ {y E}, at' y (disj E (shift r)) = disj (at' y E) r := fun {y E} => congrArg (F.disj (at' y E)) (at_sh y r)
  have ⟨bw, ow⟩ := body_of fw
  obtain ⟨hM, oM, lM⟩ := miss_ok hm om l hz
  let M : F := miss z m
  have hMr : Body G (disj (disj M E) (shift r)) := (hM.disj hE).disj (Body.shift fr)
  have hMr' : Body G (disj M (disj E (shift r))) := hM.disj hN
  have d3 : Tr G (ex (disj M (disj E (shift r)))) := by
    obtain ⟨y, hy, fy⟩ := sup (disj (disj (disj M E) (shift r)) (disj M (disj E (shift r))))
    refine .detach d2 (mono_ex hy (fun o => fy (.inl o)) (fun o => fy (.inr o)) hMr hMr' (.inl (.inl oM)) ?_)
    rw [at_N, show at' y (disj M (disj E (shift r))) = disj (at' y M) (disj (at' y E) r) from congrArg (F.disj _) at_N]
    have p1 := pf_at hM lM hy; have p2 := pf_at hE lE hy
    exact pair sup (E := .here) (C := .neg (.right (at' y (disj M E)) .here)) (D := .right (at' y M) (.right (at' y E) .here)) trivial ⟨p1.disj p2, trivial⟩ ⟨p1, p2, trivial⟩
      (fun _ => rfl) (fun q => by cases q <;> rfl) (fun p hp => ptaut [at' y M, at' y E, p] p1
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p1, p2, hp⟩)
        (.disj (.neg (.disj (.disj (.var 0) (.var 1)) (.var 2))) (.disj (.var 0) (.disj (.var 1) (.var 2)))) (by table)) _ r (Nat.le_refl _) fr
  have fzb : ¬ Occurs z (below m) := fun o => o.elim (fun o => f1 (occ_sh.mp o)) fun o => f1 (occ_ins.mp o)
  have fzN : ¬ Occurs z (disj E (shift r)) := fun o => o.elim (fun o => f2 (.inl o)) fun o => f2 (.inr (occ_sh.mp o))
  refine .detach (reorder sup hm om l) (neg_ex (all_ex hz (a := .neg (below m)) (b := disj E (shift r)) fzb fzN (.inl (uses_sh (n := 0) om)) ?_))
  have fB : Fine G (at' z (.neg (below m))) := (body2' .univ hm hm.neg om).neg.at' hz
  obtain ⟨y, hy, fy⟩ := sup (disj (disj M (disj E (shift r))) (disj (shift (at' z (.neg (below m)))) (disj E (shift r))))
  refine .detach d3 (mono_ex hy (fun o => fy (.inl o)) (fun o => fy (.inr o)) hMr' ((Body.shift fB).disj hN) (.inl oM) ?_)
  have pe := pf_at hE lE hy
  rw [show at' y (disj (shift (at' z (.neg (below m)))) (disj E (shift r))) = disj (.neg (at' z (below m))) (disj (at' y E) r) from (congrArg (F.disj · _) (at_sh y _)).trans (congrArg (F.disj _) at_N),
    show at' y (disj M (disj E (shift r))) = disj (at' y M) (disj (at' y E) r) from congrArg (F.disj _) at_N, at_below]
  exact .context (.right (.left (.root .d01))) (weaken sup hy hM lM ((s.map .right).trans (.step (.root (.d06 pe.2)) (.refl _)))
    (Fine.bind exist ((Body.shift pe.1).disj bw) (.inr ow)))
theorem absorbs (sup : GenX.Supply G) (hE : Body G E) (oE : GenX.Uses 0 E) (lE : Plain E) (fr : Fine G r) (s : ASteps r (ex w)) (fw : Fine G (ex w)) :
    ∀ L, Ch G (disj E r) L → Tr G (ex (disj (eL E L) (shift r))) → Tr G (ex (disj E (shift r)))
  | [], _, d => d
  | (m, y) :: L, c, d => by
    obtain ⟨a, _, l⟩ := ch_eL c.2.2.2 hE oE lE
    exact absorbs sup hE oE lE fr s fw L c.2.2.2 (absorb sup a l fr s fw c.1.1 c.1.2.1 c.1.2.2 c.2.1 (fun o => c.2.2.1 (.inl o)) (fun o => c.2.2.1 (.inr (occ_eL o))) d)
/-- The same before a formula that begins with an ∃. -/
theorem absorbs_ex (sup : GenX.Supply G) (hw : Body G w) (ow : GenX.Uses 0 w) : ∀ L, Ch G w L → Tr G (ex (wthB w L)) → Tr G (ex w)
  | [], _, d => d
  | (m, y) :: L, c, d => by
    refine absorbs_ex sup hw ow L c.2.2.2 (.detach (reorder sup c.1.1 c.1.2.1 c.1.2.2) (neg_ex (all_ex c.2.1 (a := .neg (below m)) (b := wthB w L)
      (fun o => c.2.2.1 (.inl (o.elim (fun o => occ_sh.mp o) fun o => occ_ins.mp o))) (fun o => c.2.2.1 (.inr (occ_wthB o))) (.inl (uses_sh (n := 0) c.1.2.1)) d)))
/-- (∃b).Eb ∨ r with the hypotheses inside is (∃b).Eb ∨ r under the hypotheses. -/
theorem hy_eL (r : Prop) : ∀ L, (Hy V D s L → ∃ d, D .ind d ∧ (ev V D (cons d s) E ∨ r)) → (∃ d, D .ind d) → ∃ d, D .ind d ∧ (ev V D (cons d s) (eL E L) ∨ r)
  | [], h, _ => h fun _ m => absurd m List.not_mem_nil
  | (m, y) :: L, h, o => by
    by_cases e : ev V D s (at' y (below m))
    · obtain ⟨d, hd, k⟩ := hy_eL r L (fun k => h fun c i => by cases i with
        | head => exact e
        | tail _ i => exact k c i) o
      exact ⟨d, hd, k.imp .inr id⟩
    · obtain ⟨d, hd, k⟩ : ∃ d, D .ind d ∧ ¬ (ev V D (cons d s) m → ev V D (cons (s.name y) s) m) := Classical.byContradiction fun n =>
        e (ev_below.mpr fun d hd k => Classical.byContradiction fun j => n ⟨d, hd, fun i => j (i k)⟩)
      refine ⟨d, hd, .inl (.inl fun o => k fun k => ?_)⟩
      exact o.elim (fun o => (ev_at y).mp ((ev_shift d).mp o)) (absurd k)

/-- **`Trace` proves every valid admissible formula of the kind `Ca`**, with the number of ∀ as the measure. -/
theorem trace_calm (sup : GenX.Supply G) : ∀ n p, Calm G n p → Valid G p → Tr G p := by
  intro n
  induction n with
  | zero => exact fun p h v => trace_complete sup _ p (Nat.le_refl _) h.fine (by rw [pre_exist p (Nat.le_zero.mp h.num)]; exact ae_rep _) v
  | succ n ih =>
    -- a ∀ in front is opened at a new name
    have peel : ∀ p l, pre p = univ :: l → Calm G (n+1) p → Valid G p → Tr G p := by
      intro p l m h v
      obtain ⟨q, w, s, fw, _⟩ := fine_first h.fine (by rw [← pre_length, m]; exact Nat.succ_pos _)
      have k1 : univ :: l = q :: pre w := m.symm.trans (asteps_keep s).1
      injection k1 with k1 _
      subst k1
      have hw := h.steps s fw
      refine s.fold ?_
      obtain ⟨z, hz, fz⟩ := sup w
      obtain ⟨a1, a2, a3⟩ := hw.open hz
      have num : (cnt w).2 + 1 ≤ n + 1 := hw.num
      exact gen hz fz (body_of fw).2 (ih _ ⟨a1, by omega, a2⟩ fun V D ne s' k => (ev_at z).mpr (NearCa.valid s v V D ne s' k _ (k z _ hz)))
    -- the hypotheses for the other ∃ in front are brought in one after the other
    have more : ∀ m r E, GenX.qc r ≤ m → Calm G (n+1) r → Body G E → GenX.Uses 0 E → Plain E → Valid G (ex (disj E (shift r))) → Tr G (ex (disj E (shift r))) := by
      intro m
      induction m with
      | zero =>
        intro r E c h hE oE lE v
        have q := cnt_qc r
        have fN : Fine G (ex (disj E (shift r))) := Fine.bind exist (hE.disj (Body.shift h.fine)) (.inl oE)
        refine trace_complete sup _ _ (Nat.le_refl _) fN ?_ v
        have : pre (ex (disj E (shift r))) = exist :: mix (pre E) (pre (shift r)) := rfl
        rw [this, pre_plain lE, show pre (shift r) = pre r from pre_apply _ _, List.length_eq_zero_iff.mp ((pre_length r).trans (Nat.le_zero.mp c))]; rfl
      | succ m jh =>
        intro r E c h hE oE lE v
        by_cases q0 : GenX.qc r = 0
        · exact jh r E (by omega) h hE oE lE v
        have at_N : ∀ {y E}, at' y (disj E (shift r)) = disj (at' y E) r := fun {y E} => congrArg (F.disj (at' y E)) (at_sh y r)
        obtain ⟨q, w, s, fw, qw⟩ := fine_first h.fine (by omega)
        cases q with
        | univ =>
          have hN : Body G (disj E (shift r)) := hE.disj (Body.shift h.fine)
          obtain ⟨y, hy, fy⟩ := sup (disj (below E) (disj E (shift r)))
          refine .detach (reorder sup hE oE lE) (mono_ex hy (fun o => fy (.inl o)) (fun o => fy (.inr o)) (body2' .univ hE hE.neg oE) hN (.inl (uses_sh (n := 0) oE)) ?_)
          rw [at_N]
          have pe := pf_at hE lE hy
          obtain ⟨l', e⟩ := pre_hyp (z := y) (r := disj (at' y E) r) lE (show mix (pre (at' y E)) (pre r) = univ :: pre w by
            rw [pre_plain pe.2, (asteps_keep s).1]; rfl)
          refine peel _ l' e ((h.plain pe).hyp hE oE lE hy) fun V D ne s' g => ?_
          by_cases hb : ev V D s' (at' y (below E))
          · obtain ⟨t, ht, k⟩ := v V D ne s' g
            exact .inr (k.imp (fun k => (ev_at y).mpr (ev_below.mp hb t ht k)) (ev_shift t).mp)
          · exact .inl hb
        | exist =>
          have hw := h.steps s fw
          have ⟨bw, ow⟩ := body_of fw
          obtain ⟨L, σ, ch, hm, om, l, i⟩ := hw.drink sup (disj E r) (L := []) trivial
          rw [List.append_nil] at ch i
          obtain ⟨z, hz, fz⟩ := sup (disj σ (ctx (disj E r) L))
          have ch' : Ch G (disj E r) ((σ, z) :: L) := ⟨⟨hm, om, l⟩, hz, fz, ch⟩
          obtain ⟨hME, oM, lM⟩ := ch_eL ch' hE oE lE
          obtain ⟨a1, a2, a3⟩ := hw.open hz
          have d1 := jh (at' z w) (eL E ((σ, z) :: L)) (by rw [at', instantiateF, GenX.qc_apply]; omega) ⟨a1, by rw [a3]; exact hw.num, a2⟩ hME oM lM fun V D ne s' g => by
            obtain ⟨t, ht, k⟩ := hy_eL (V := V) (D := D) (s := s') (E := E) (ev V D s' (at' z w)) ((σ, z) :: L) (fun y => by
              obtain ⟨t, ht, k⟩ := v V D ne s' g
              refine ⟨t, ht, k.imp id fun k => ?_⟩
              obtain ⟨t', ht', k⟩ := ((asteps_keep s).2.2 V D ne s').mp ((ev_shift t).mp k)
              exact (ev_at z).mpr (i V D ne s' g (fun c m => y c (.tail _ m)) _ t' (ev_below.mp (y _ (.head _)) t' ht') k)) (ne _)
            exact ⟨t, ht, k.imp id (ev_shift t).mpr⟩
          refine absorbs sup hE oE lE h.fine s fw _ ch' ?_
          obtain ⟨y, hy, fy⟩ := sup (disj (disj (eL E ((σ, z) :: L)) (shift (at' z w))) (disj (eL E ((σ, z) :: L)) (shift r)))
          refine .detach d1 (mono_ex hy (fun o => fy (.inl o)) (fun o => fy (.inr o)) (hME.disj (Body.shift a1)) (hME.disj (Body.shift h.fine)) (.inl oM) ?_)
          have pe := pf_at hME lM hy
          rw [at_N, show at' y (disj (eL E ((σ, z) :: L)) (shift (at' z w))) = disj (at' y (eL E ((σ, z) :: L))) (at' z w) from congrArg (F.disj _) (at_sh y _)]
          refine (s.map (f := fun c => disj (at' y (eL E ((σ, z) :: L))) (at' z w) ⇒ disj (at' y (eL E ((σ, z) :: L))) c) fun h => .right (.right h)).fold ?_
          have := Trace.pm91 (G := G) (u := disj (shift (at' y (eL E ((σ, z) :: L)))) w) hz ((Body.shift pe.1).disj bw).body
          rw [show instantiateF (free z) (disj (shift (at' y (eL E ((σ, z) :: L)))) w) = disj (at' y (eL E ((σ, z) :: L))) (at' z w) from congrArg (F.disj · (at' z w)) (at_sh z _)] at this
          exact .context (.right (.root (.d06 pe.2))) this
    intro p h v
    by_cases low : (cnt p).2 ≤ n
    · exact ih p ⟨h.fine, low, h.ca⟩ v
    obtain ⟨q, w, s, fw, _⟩ := fine_first h.fine (by rw [← cnt_qc]; omega)
    cases q with
    | univ => exact peel p _ (asteps_keep s).1 h v
    | exist =>
      have hw := h.steps s fw
      have ⟨bw, ow⟩ := body_of fw
      obtain ⟨L, σ, ch, hm, om, l, i⟩ := hw.drink sup w (L := []) trivial
      rw [List.append_nil] at ch i
      refine s.fold (absorbs_ex sup bw ow L ch ?_)
      have hB : Body G (below σ) := body2' .univ hm hm.neg om
      obtain ⟨z, hz, fz⟩ := sup (disj σ (ctx w L))
      refine .detach (reorder sup hm om l) (mono_ex hz (fun o => fz (.inl (o.elim (fun o => occ_sh.mp o) fun o => occ_ins.mp o))) (fun o => fz (.inr (occ_wthB o))) hB (ch_body ch bw) (.inl (uses_sh (n := 0) om)) ?_)
      rw [at_wthB]
      obtain ⟨a1, a2, a3⟩ := hw.open hz
      have hz' : Calm G (n+1) (wth (at' z w) L) := Calm.wth ⟨a1, by rw [a3]; exact hw.num, a2⟩ ch
      have vz : Valid G (disj (.neg (at' z (below σ))) (wth (at' z w) L)) := fun V D ne s' g => by
        by_cases hb : ev V D s' (at' z (below σ))
        · obtain ⟨t, ht, k⟩ := NearCa.valid s v V D ne s' g
          exact .inr ((ev_wth _ L).mpr fun y => (ev_at z).mpr (i V D ne s' g y _ t (ev_below.mp hb t ht) k))
        · exact .inl hb
      have hq := hz'.hyp hm om l hz
      by_cases low : (cnt (disj (.neg (at' z (below σ))) (wth (at' z w) L))).2 ≤ n
      · exact ih _ ⟨hq.fine, low, hq.ca⟩ vz
      obtain ⟨hM, oM, lM⟩ := miss_ok hm om l hz
      have pos : 0 < GenX.qc (wth (at' z w) L) := by
        have := cnt_qc (wth (at' z w) L)
        have e : (cnt (disj (.neg (at' z (below σ))) (wth (at' z w) L))).2 = (cnt (wth (at' z w) L)).2 := by
          rw [at_below]
          show (cnt (disj (shift (at' z σ)) (.neg σ))).1 + _ = _
          rw [cnt_plain (show Plain (disj (shift (at' z σ)) (.neg σ)) from lM)]; exact Nat.zero_add _
        omega
      obtain ⟨q, u, s2, fu, _⟩ := fine_first hz'.fine pos
      cases q with
      | univ =>
        obtain ⟨l', e⟩ := pre_hyp (z := z) l (asteps_keep s2).1
        exact peel _ l' e hq vz
      | exist =>
        have e : (at' z (below σ) ⇒ wth (at' z w) L) = disj (.neg (every (disj (shift (at' z σ)) (.neg σ)))) (wth (at' z w) L) := by rw [at_below]
        have st : ASteps (at' z (below σ) ⇒ wth (at' z w) L) (ex (disj (miss z σ) (shift (ex u)))) := by
          rw [e]
          exact .step (.left (.root .d01)) ((s2.map .right).trans (.step .bothExist (.refl _)))
        exact st.fold (more _ (ex u) (miss z σ) (Nat.le_refl _) (hz'.steps s2 fu) hM oM lM (NearCa.valid st vz))

/-- **Where the pushed-in form is of the kind `Ca`, `Trace`, `XTrace` and `GTrace` prove the same**: what is valid. -/
theorem trace_ca (sup : GenX.Supply G) (h : Fine G p) (c : Ca (inner p)) : (Tr G p ↔ Valid G p) ∧ (XTrace G p ↔ Tr G p) ∧ (GTrace G p ↔ Tr G p) := by
  have t : Valid G p → Tr G p := trace_calm sup _ p ⟨h, Nat.le_refl _, c⟩
  exact ⟨⟨fun d => gtrace_valid (.base d), t⟩, ⟨fun d => t (gtrace_valid (.ofX d)), .base⟩, ⟨fun d => t (gtrace_valid d), .base⟩⟩

/-- The formula of `prac_two` and `prac_ap`: with enough names, every admissible theorem of `Prac` is of the kind `Ca`. -/
theorem prac_ca (sup : GenX.Supply G) (h : Fine G p) (d : Prac G p) : Ca (inner p) := by
  obtain ⟨y, hy, _⟩ := sup p
  exact (ca_of _ (inner_fine hy h).1.good.adm).1 (prac_ap d) (prac_two d).1

/-- **`Prac` is contained in `Trace`**, and so in `XTrace` and `GTrace`, for admissible formulas in a context with enough names. -/
theorem prac_trace (sup : GenX.Supply G) (h : Fine G p) (d : Prac G p) : Tr G p := (trace_ca sup h (prac_ca sup h d)).1.mpr (free_valid d)

/-- **The inclusion is proper even among the formulas of this kind**: `Trace` has one that `Prac` has not. -/
theorem trace_not_prac : ∃ p, Fine Obs.ctxO p ∧ Ca (inner p) ∧ Tr Obs.ctxO p ∧ ¬ Prac Obs.ctxO p := by
  have f : Fine Obs.ctxO (ex stuck) := Fine.bind exist stuck_body stuck_uses
  have g := f.disj f
  have t := pm21_general supplyO g.ready g.good
  have e := stuck_inner.2
  simp only [inner] at e
  have c : Ca (inner (disj (.neg (disj (ex stuck) (ex stuck))) (disj (ex stuck) (ex stuck)))) := by
    have z : ¬ GenX.Uses 1 (Obs.A (bound 0) (bound 0)) := by rintro ((h | h) | h) <;> cases h
    simp only [inner, e, Ca, Ca', Out, Flat, Plain, and_true, true_and]
    exact ⟨⟨z, ⟨trivial, trivial⟩, trivial⟩, z, ⟨trivial, trivial⟩, trivial⟩
  refine ⟨_, g.neg.disj g, c, (trace_ca supplyO (g.neg.disj g) c).1.mpr (gtrace_valid (.ofX t)), fun h => ?_⟩
  have := (prac_two h).2
  simp only [inner, e] at this
  simp [hv, dep] at this

/-- **The formula left open for `Prac` in handover/cc-177 is a theorem of `Trace`**: M(y) ∨ M(z) .⊃. (∃x).M(x), M being `stuck`. Nothing is said here on `Prac`. -/
theorem candidate_trace (hy : Obs.ctxO y = some .ind) (hz : Obs.ctxO z = some .ind) : Tr Obs.ctxO (disj (at' y stuck) (at' z stuck) ⇒ ex stuck) := by
  have f : Fine Obs.ctxO (ex stuck) := Fine.bind exist stuck_body stuck_uses
  have g := ((stuck_body.at' hy).disj (stuck_body.at' hz)).neg.disj f
  have ca : Ca (inner (ex stuck)) := by
    have z : ¬ GenX.Uses 1 (Obs.A (bound 0) (bound 0)) := by rintro ((h | h) | h) <;> cases h
    rw [stuck_inner.2]
    have l : Plain (Obs.A (bound 0) (bound 0)) := ⟨⟨trivial, trivial⟩, trivial⟩
    exact ⟨⟨trivial, trivial, z⟩, trivial, trivial, l⟩
  have one : ∀ y, Ca' (inner (at' y stuck)) := fun y => by
    rw [show inner (at' y stuck) = at' y (inner stuck) from inner_apply _ _, stuck_inner.1]
    simp [stuck, at', instantiateF, applyF, Ca, Ca']
  refine (trace_ca supplyO g ⟨⟨one y, one z⟩, ca⟩).1.mpr fun V D ne s h => ?_
  by_cases k : ev V D s (disj (at' y stuck) (at' z stuck))
  · exact .inr (k.elim (fun k => ⟨_, h y _ hy, (ev_at y).mp k⟩) fun k => ⟨_, h z _ hz, (ev_at z).mp k⟩)
  · exact .inl k

end M2.SectionB.Hist

#print axioms M2.SectionB.Hist.ca_flat
#print axioms M2.SectionB.Hist.ca_fl
#print axioms M2.SectionB.Hist.ca_apply
#print axioms M2.SectionB.Hist.ca_ungo
#print axioms M2.SectionB.Hist.flat_of_dep
#print axioms M2.SectionB.Hist.ca_of
#print axioms M2.SectionB.Hist.at_wthB
#print axioms M2.SectionB.Hist.ev_wth
#print axioms M2.SectionB.Hist.hy_append
#print axioms M2.SectionB.Hist.ch_body
#print axioms M2.SectionB.Hist.wthB_uses
#print axioms M2.SectionB.Hist.ch_eL
#print axioms M2.SectionB.Hist.occ_below
#print axioms M2.SectionB.Hist.occ_wthB
#print axioms M2.SectionB.Hist.occ_eL
#print axioms M2.SectionB.Hist.settle
#print axioms M2.SectionB.Hist.grow2
#print axioms M2.SectionB.Hist.Calm.steps
#print axioms M2.SectionB.Hist.Calm.open
#print axioms M2.SectionB.Hist.Calm.hyp
#print axioms M2.SectionB.Hist.Calm.plain
#print axioms M2.SectionB.Hist.Calm.wth
#print axioms M2.SectionB.Hist.Calm.drink
#print axioms M2.SectionB.Hist.absorb
#print axioms M2.SectionB.Hist.absorbs
#print axioms M2.SectionB.Hist.absorbs_ex
#print axioms M2.SectionB.Hist.hy_eL
#print axioms M2.SectionB.Hist.trace_calm
#print axioms M2.SectionB.Hist.trace_ca
#print axioms M2.SectionB.Hist.prac_ca
#print axioms M2.SectionB.Hist.prac_trace
#print axioms M2.SectionB.Hist.trace_not_prac
#print axioms M2.SectionB.Hist.candidate_trace
