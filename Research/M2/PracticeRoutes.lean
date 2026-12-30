import Research.M2.PracticeTable

/-
CC-154 · The printed demonstrations of ∗9·21, ∗9·22, ∗9·3 and ∗9·31 in the calculus of the printed practice.
Experimental, AI-drafted, pending review by Codex. No earlier calculus is changed.

`route_921`, `route_922` : the printed steps for any functions, in any calculus that has ∗9·1 at the two functions
                that lines (2) and (3) use. Definitions are taken one at a time, so that the lines (5) to (7) of
                the print fall together.
`line3_921`, `line3_922` : so both are theorems of `Line3`, for all elementary φ and ψ.
`print_921`, `print_922` : the numbered lines as printed, for atoms.
`print_93`    : lines (1) to (5) of ∗9·3. Line (5) uses ∗9·21 at φx̂ .∨. (y).φy, by the printed steps again. Line (1) of
                those steps is then ∗2·08 at a proposition with a quantifier: `HistX` proves it, but the print
                gives no reference for it.
`print_931`   : ∗9·31. ∗9·1 is not used in it.
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X S11B S11 Multi

variable {G : Ctx} {A : F → Prop} {p q r u v w a b : F} {x y z c n : Nat}

abbrev PT (A : F → Prop) (G : Ctx) : F → Prop := HTrace XAtStep A G

/-- ∗9·13 with the bound variable given. -/
theorem gen_every (hz : G z = some .ind) (f : ¬ Occurs z w) (o : GenX.Uses 0 w) (h : PT A G (at' z w)) : PT A G (every w) := by
  have := HTrace.generalize hz (occurs_open o z) h
  rwa [show generalizeF z .ind (at' z w) = every w from congrArg (F.bind univ .ind) (close_open_fresh f)] at this
/-- **Lines (1) to (3):** ∗9·1 twice, first at a function of the second variable, then at one with a quantifier. -/
theorem route_pair (ha : Body G a) (hb : Body G b) (hy : G y = some .ind) (hc : G c = some .ind)
    (A1 : A (disj (shift (at' y a)) b)) (A2 : A (ex (disj (shift a) (insertOuter b)))) (ob : GenX.Uses 0 b)
    (h : PT A G (disj (at' y a) (at' c b))) :
    PT A G (ex (disj (shift (at' y a)) b)) ∧ PT A G (ex (ex (disj (shift a) (insertOuter b)))) ∧ PT A G (disj (ex a) (ex b)) := by
  have e1 : at' c (disj (shift (at' y a)) b) = disj (at' y a) (at' c b) := congrArg (disj · _) (open_shift _ _)
  have e2 : at' y (ex (disj (shift a) (insertOuter b))) = ex (disj (shift (at' y a)) b) := by
    show ex (disj (applyF (under (openA (free y))) (shift a)) (applyF (under (openA (free y))) (insertOuter b))) = _
    rw [open_sh, open_ins]
  have h2 : PT A G (ex (disj (shift (at' y a)) b)) := .detach (e1.symm ▸ h : PT A G (at' c (disj (shift (at' y a)) b))) (.pm91 A1 hc ((Body.shift (ha.at' hy)).disj hb).body)
  have sb : Body G (disj a (shift (ex b))) := ha.disj (Body.shift (Fine.bind exist hb ob))
  have B2 : BodyAt G .ind (ex (disj (shift a) (insertOuter b))) := xstep_ready (XAtStep.ext06 (r := a) (p := insertOuter b)) sb.body.1 sb.body.2
  have h3 : PT A G (ex (ex (disj (shift a) (insertOuter b)))) := .detach (e2.symm ▸ h2 : PT A G (at' y (ex (disj (shift a) (insertOuter b))))) (.pm91 A2 hy B2)
  exact ⟨h2, h3, .context .ext05 (.context (.binder .ext06) h3)⟩

/-- **∗9·21 by its printed steps.** -/
theorem route_921 (sup : GenX.Supply G) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v)
    (A1 : ∀ z, G z = some .ind → A (disj (shift (.neg (at' z u ⇒ at' z v))) (disj (.neg u) (shift (at' z v)))))
    (A2 : ∀ z, G z = some .ind → A (ex (disj (shift (.neg (u ⇒ v))) (insertOuter (disj (.neg u) (shift (at' z v)))))))
    (id : ∀ z, G z = some .ind → PT A G ((at' z u ⇒ at' z v) ⇒ (at' z u ⇒ at' z v))) :
    PT A G (every (u ⇒ v) ⇒ every u ⇒ every v) := by
  obtain ⟨z, hz, f⟩ := sup (disj (disj u v) (disj (.neg u) v))
  have hzv := hv.at' hz
  have three := (route_pair (a := .neg (u ⇒ v)) (b := disj (.neg u) (shift (at' z v))) (hu.neg.disj hv).neg (hu.neg.disj (Body.shift hzv)) hz hz
    (A1 z hz) (A2 z hz) (.inl ou) (by
      show PT A G (disj (.neg (at' z u ⇒ at' z v)) (disj (.neg (at' z u)) (at' z (shift (at' z v)))))
      rw [show at' z (shift (at' z v)) = at' z v from open_shift _ _]; exact id z hz)).2.2
  have g : PT A G (every (disj (shift (ex (.neg (u ⇒ v)))) (disj (shift (ex (.neg u))) v))) := by
    refine gen_every hz (fun o => o.elim (fun o => f ?_) fun o => o.elim (fun o => f ?_) fun o => f ?_) (.inr (.inr ov)) ?_
    · exact (occ_sh.mp o : Occurs z u ∨ Occurs z v).elim (.inl ∘ .inl) (.inl ∘ .inr)
    · exact .inl (.inl (show Occurs z (ex (.neg u)) from occ_sh.mp o))
    · exact .inl (.inr o)
    · show PT A G (disj (at' z (shift (ex (.neg (u ⇒ v))))) (disj (at' z (shift (ex (.neg u)))) (at' z v)))
      rw [show at' z (shift (ex (.neg (u ⇒ v)))) = _ from open_shift _ _, show at' z (shift (ex (.neg u))) = _ from open_shift _ _]
      exact .context (.right .ext05) three
  exact .context (.left (.base (.root .d01))) (.context (.right (.left (.base (.root .d01)))) (.context (.right .ext04) (.context .ext04 g)))
/-- **∗9·22 by its printed steps.** -/
theorem route_922 (sup : GenX.Supply G) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v)
    (A1 : ∀ y, G y = some .ind → A (disj (shift (.neg (at' y u ⇒ at' y v))) (disj (shift (.neg (at' y u))) v)))
    (A2 : ∀ y, G y = some .ind → A (ex (disj (shift (.neg (u ⇒ v))) (insertOuter (disj (shift (.neg (at' y u))) v)))))
    (id : ∀ y, G y = some .ind → PT A G ((at' y u ⇒ at' y v) ⇒ (at' y u ⇒ at' y v))) :
    PT A G (every (u ⇒ v) ⇒ ex u ⇒ ex v) := by
  obtain ⟨y, hy, f⟩ := sup (disj u v)
  have hyu := hu.at' hy
  have three := (route_pair (a := .neg (u ⇒ v)) (b := disj (shift (.neg (at' y u))) v) (hu.neg.disj hv).neg ((Body.shift hyu.neg).disj hv) hy hy
    (A1 y hy) (A2 y hy) (.inr ov) (by
      show PT A G (disj (.neg (at' y u ⇒ at' y v)) (disj (at' y (shift (.neg (at' y u)))) (at' y v)))
      rw [show at' y (shift (.neg (at' y u))) = .neg (at' y u) from open_shift _ _]; exact id y hy)).2.2
  have g : PT A G (every (disj (shift (ex (.neg (u ⇒ v)))) (disj (.neg u) (shift (ex v))))) := by
    refine gen_every hy (fun o => o.elim (fun o => f ?_) fun o => o.elim (fun o => f (.inl o)) fun o => f (.inr (show Occurs y (ex v) from occ_sh.mp o))) (.inr (.inl ou)) ?_
    · exact (occ_sh.mp o : Occurs y u ∨ Occurs y v)
    · show PT A G (disj (at' y (shift (ex (.neg (u ⇒ v))))) (disj (.neg (at' y u)) (at' y (shift (ex v)))))
      rw [show at' y (shift (ex (.neg (u ⇒ v)))) = _ from open_shift _ _, show at' y (shift (ex v)) = _ from open_shift _ _]
      exact .context (.right .ext06) three
  exact .context (.left (.base (.root .d01))) (.context (.right (.left (.base (.root .d02)))) (.context (.right .ext03) (.context .ext04 g)))

/-! ## With the form of the two lines (3) alone -/

theorem two_of (ha : Plain a) (hb : Plain b) : Two (ex (disj (shift a) (insertOuter b))) := by
  refine .inr ⟨.ind, _, _, rfl, plain_shift ha, plain_ins hb, not_uses_shift a, fun h => ?_⟩
  obtain ⟨i, _, h⟩ := (usesF_act (fun y => by exact fun h => h)).mp h
  cases i with
  | zero => exact nomatch (h : (0 : Nat) = 1)
  | succ i => have h : i + 1 + 1 = 1 := h; omega
/-- **`Line3` proves ∗9·21 and ∗9·22** for all elementary φ and ψ. -/
theorem line3_921 (sup : GenX.Supply G) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) :
    Line3 G (every (u ⇒ v) ⇒ every u ⇒ every v) :=
  route_921 sup hu hv ou ov (fun z _ => .inl ⟨plain_shift ⟨inst_plain lu z, inst_plain lv z⟩, lu, plain_shift (inst_plain lv z)⟩)
    (fun z _ => two_of (a := .neg (u ⇒ v)) (b := disj (.neg u) (shift (at' z v))) ⟨lu, lv⟩ ⟨lu, plain_shift (inst_plain lv z)⟩)
    (fun _ hz => .pm21 ⟨inst_plain lu _, inst_plain lv _⟩ ((hu.at' hz).neg.disj (hv.at' hz)).ready)
theorem line3_922 (sup : GenX.Supply G) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) :
    Line3 G (every (u ⇒ v) ⇒ ex u ⇒ ex v) :=
  route_922 sup hu hv ou ov (fun z _ => .inl ⟨plain_shift ⟨inst_plain lu z, inst_plain lv z⟩, plain_shift (p := .neg _) (inst_plain lu z), lv⟩)
    (fun z _ => two_of (a := .neg (u ⇒ v)) (b := disj (shift (.neg (at' z u))) v) ⟨lu, lv⟩ ⟨plain_shift (p := .neg _) (inst_plain lu z), lv⟩)
    (fun _ hz => .pm21 ⟨inst_plain lu _, inst_plain lv _⟩ ((hu.at' hz).neg.disj (hv.at' hz)).ready)

/-! ## ∗9·3 -/

theorem ins_shift (q : F) : insertOuter (shift q) = shift (shift q) :=
  (comp_formula (c := ⟨free, fun i => bound (i+2)⟩) ⟨fun _ => rfl, fun _ => rfl⟩ q).trans
    (comp_formula (c := ⟨free, fun i => bound (i+2)⟩) ⟨fun _ => rfl, fun _ => rfl⟩ q).symm
/-- The function φx̂ .∨. (y).φy of line (5). -/
abbrev Phi (u : F) : F := disj u (shift (every u))

/-- **∗9·3: lines (1), (2), (4), (5) and the proposition.** ∗9·21 is used for φx̂ .∨. (y).φy and φx̂, by its own printed
    steps. The last part is line (1) of these steps, which has a quantifier. -/
theorem print_93 (sup : GenX.Supply G) (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) :
    (∀ x, G x = some .ind → Hist G (disj (at' x u) (at' x u) ⇒ at' x u) ∧ HistX G (ex (disj (shift (at' x u)) u ⇒ shift (at' x u))) ∧
      HistX G ((at' x (Phi u) ⇒ at' x u) ⇒ at' x (Phi u) ⇒ at' x u)) ∧
    HistX G (every (Phi u ⇒ u)) ∧ Prac G (every (Phi u ⇒ u) ⇒ every (Phi u) ⇒ every u) ∧ Prac G (every (Phi u) ⇒ every u) ∧
    Prac G (disj (every u) (every u) ⇒ every u) := by
  have E : Fine G (every u) := Fine.bind univ hu ou
  have hP : Body G (Phi u) := hu.disj (Body.shift E)
  have eP : ∀ x, at' x (Phi u) = disj (at' x u) (every u) := fun x => congrArg (disj _) (open_shift _ _)
  have l1 : ∀ x, G x = some .ind → Hist G (disj (at' x u) (at' x u) ⇒ at' x u) := fun x hx => .pm12 (inst_plain lu x) (hu.at' hx).ready
  have l2 : ∀ x, G x = some .ind → HistX G (ex (disj (shift (at' x u)) u ⇒ shift (at' x u))) := fun x hx => by
    have k := hu.at' hx
    have e : at' x (disj (shift (at' x u)) u ⇒ shift (at' x u)) = (disj (at' x u) (at' x u) ⇒ at' x u) := by
      show disj (.neg (disj (at' x (shift (at' x u))) (at' x u))) (at' x (shift (at' x u))) = _
      rw [show at' x (shift (at' x u)) = at' x u from open_shift _ _]
    exact .detach (e.symm ▸ hist_histX (l1 x hx) : HistX G (at' x (disj (shift (at' x u)) u ⇒ shift (at' x u))))
      (.pm91 ⟨⟨plain_shift (inst_plain lu x), lu⟩, plain_shift (inst_plain lu x)⟩ hx (((Body.shift k).disj hu).neg.disj (Body.shift k)).body)
  have l4 : HistX G (every (Phi u ⇒ u)) := by
    obtain ⟨x, hx, f⟩ := sup u
    refine gen_every hx (fun o => o.elim (fun o => o.elim f fun o => f (show Occurs x (every u) from occ_sh.mp o)) f) (.inr ou) ?_
    show HistX G (disj (.neg (at' x (Phi u))) (at' x u))
    rw [eP]
    -- (∗9·05·01·04), read from line (4) back to line (2)
    exact .context (.left (.negative .ext04)) (.context (.left (.base (.root .d01))) (.context .ext05 (l2 x hx)))
  have id : ∀ x, G x = some .ind → HistX G ((at' x (Phi u) ⇒ at' x u) ⇒ at' x (Phi u) ⇒ at' x u) := fun x hx => by
    have fx := (hP.at' hx).neg.disj (hu.at' hx)
    have k := (free_plain (inst_plain lu x))
    have m : Free (sink univ .ind u) := (free_sink (free_plain lu).1).1
    have m' : Free (.neg (sink univ .ind u)) := by
      have := (free_sink (k := .ind) (p := .neg u) (free_plain (p := .neg u) lu).1).2 (by rw [cnt_plain (p := .neg u) lu])
      rwa [sink_neg] at this
    refine (histX_iff sup (fx.neg.disj fx)).2.1.mpr ⟨.ofX (.base (trace_id sup fx)), ?_, ?_⟩
    · rw [eP]; simp only [cnt, cnt_plain lu, cnt_plain (inst_plain lu x)]; decide
    · rw [eP]; simp only [inner, inner_plain lu, inner_plain (inst_plain lu x)]
      exact ⟨⟨⟨k.1, m⟩, k.2⟩, ⟨k.2, m'⟩, k.1⟩
  have l5 : Prac G (every (Phi u ⇒ u) ⇒ every (Phi u) ⇒ every u) := by
    refine route_921 sup hP hu (.inl ou) ou (fun z hz => ?_) (fun z hz => ?_) fun z hz => histX_prac (id z hz)
    · have o : ∀ {q}, Plain q → Out 0 q := out_plain
      refine ⟨_, .refl _, ⟨out_idle _ (not_uses_shift _), ⟨o lu, out_idle _ (not_uses_shift _)⟩, out_idle _ (not_uses_shift _)⟩, ?_⟩
      have fE : Flat (shift (every u)) := plain_ins lu
      exact ⟨flat_apply plainAct_weak (p := .neg (at' z (Phi u) ⇒ at' z u)) ⟨flat_apply (plainAct_open z) (p := Phi u) ⟨flat_plain lu, fE⟩, flat_plain (inst_plain lu z)⟩,
        ⟨flat_plain lu, fE⟩, flat_plain (plain_shift (inst_plain lu z))⟩
    · -- the definitions ∗9·01, ∗9·03, ∗9·05, ∗9·06 bring every quantified part before an elementary matrix
      let c := at' z u
      let a : F := .neg (Phi u ⇒ u)
      refine ⟨disj a (shift (disj (.neg (disj (every u) (every u))) c)), ?_, ⟨⟨⟨out_plain lu, out_idle _ (not_uses_shift _)⟩, out_plain lu⟩, out_idle _ (not_uses_shift _)⟩, ?_⟩
      · have e : ex (disj (shift a) (insertOuter (disj (.neg (Phi u)) (shift c)))) =
            ex (disj (shift a) (disj (.neg (disj (insertOuter u) (shift (shift (every u))))) (shift (shift c)))) := by
          rw [← ins_shift, ← ins_shift]; rfl
        rw [e]
        exact .step (.right (.left (.negative .ext03))) (.step (.right (.left (.base (.root .d01)))) (.step (.right .ext05) (.step .ext06 (.refl _))))
      · have fE : Flat (shift (every u)) := plain_ins lu
        exact ⟨⟨⟨flat_plain lu, fE⟩, flat_plain lu⟩, ⟨fE, fE⟩, flat_plain (plain_shift (inst_plain lu z))⟩
  have l6 : Prac G (every (Phi u) ⇒ every u) := .detach (histX_prac l4) l5
  exact ⟨fun x hx => ⟨l1 x hx, l2 x hx, id x hx⟩, l4, l5, l6, .context (.left (.negative .ext03)) l6⟩

/-! ## The lines as printed, for atoms -/

/-- **∗9·21 in `Line3`, so in `Prac`: lines (1) to (7) as printed.** Line (3) is the first that `HistX` lacks. -/
theorem print_921 (f g : Nat) (hf : G f.succ = some (.arr .ind .prop)) (hg : G g.succ = some (.arr .ind .prop)) (hz : G 0 = some .ind) :
    Hist G (line1 f g) ∧ Hist G (line2 f g) ∧ ¬ HistX G (line3 f g) ∧ Line3 G (line3 f g) ∧ Line3 G (line4 f g) ∧ Line3 G (line5 f g) ∧
      Line3 G (line6 f g) ∧ Line3 G (line7 f g) ∧ Line3 G (target f g) := by
  obtain ⟨h1, h2, n3, _⟩ := printed_921 f g hf hg hz
  have bx : BodyAt G .ind (slotX f g) := pm915_open (ready4 f g hf hg : BodyAt G .ind (ex (ex (disj (shift (lhs f g)) (impliesF (phi f 0) (psi g 2)))))) (Has.var hz) True.intro
  have h3 : Line3 G (line3 f g) := .detach (histX_line3 (hist_histX h2)) (.pm91 (u := slotX f g)
    (.inr ⟨.ind, _, _, rfl, ⟨⟨True.intro, True.intro⟩, True.intro, True.intro⟩, ⟨⟨True.intro, True.intro⟩, True.intro, True.intro⟩, (by rintro ((h | h) | (h | h)) <;> cases h), (by rintro ((h | h) | (h | h)) <;> cases h)⟩) hz bx)
  have h4 : Line3 G (line4 f g) := .generalize hz (show Occurs 0 (line3 f g) from .inr (.inr (.inr rfl))) h3
  obtain ⟨outer, inner, s7, s6, s5⟩ := steps f g
  have h5 := HTrace.context (.base s5) h4
  have h6 := HTrace.context (.base s6) h5
  have h7 := HTrace.context (.base s7) h6
  exact ⟨h1, h2, n3, h3, h4, h5, h6, h7, .context (.base outer) (.context (.base inner) h7)⟩
open Scope922 in
/-- **∗9·22 in `Line3`, so in `Prac`: lines (1) to (7) as printed.** -/
theorem print_922 (f g : Nat) (hf : G f.succ = some (.arr .ind .prop)) (hg : G g.succ = some (.arr .ind .prop)) (hy : G 0 = some .ind) :
    Hist G (atY f g ⇒ atY f g) ∧ Hist G (ex (bodyZ f g)) ∧ ¬ HistX G (ex (bodyX f g)) ∧ Line3 G (ex (bodyX f g)) ∧ Line3 G (s4 f g) ∧
      Line3 G (s5 f g) ∧ Line3 G (s6 f g) ∧ Line3 G (s7 f g) ∧ Line3 G (result f g) := by
  obtain ⟨h1, h2, n3, _⟩ := printed_922 f g hf hg hy
  have t : Ready G (result f g) := (all_ready f g hf hg).1
  obtain ⟨a1, a2, a3, a4, a5⟩ := route f g
  have i := step_ready a1 t.1 t.2
  have r7 := step_ready a2 i.1 i.2
  have r6 := step_ready a3 r7.1 r7.2
  have r5 := step_ready a4 r6.1 r6.2
  have r4 : Ready G (s4 f g) := step_ready a5 r5.1 r5.2
  have body : BodyAt G .ind (ex (ex (disj (shift (lhs f g)) (impliesF (phi f 2) (psi g 0))))) := r4
  have bx : BodyAt G .ind (bodyX f g) := pm915_open body (Has.var hy) True.intro
  have h3 : Line3 G (ex (bodyX f g)) := .detach (histX_line3 (hist_histX h2)) (.pm91 (u := bodyX f g)
    (.inr ⟨.ind, _, _, rfl, ⟨⟨True.intro, True.intro⟩, True.intro, True.intro⟩, ⟨⟨True.intro, True.intro⟩, True.intro, True.intro⟩, (by rintro ((h | h) | (h | h)) <;> cases h), (by rintro ((h | h) | (h | h)) <;> cases h)⟩) hy bx)
  have h4 : Line3 G (s4 f g) := .generalize hy (show Occurs 0 (ex (bodyX f g)) from .inr (.inl (.inr rfl))) h3
  have h5 := HTrace.context (.base a5) h4
  have h6 := HTrace.context (.base a4) h5
  have h7 := HTrace.context (.base a3) h6
  exact ⟨h1, h2, n3, h3, h4, h5, h6, h7, .context (.base a1) (.context (.base a2) h7)⟩

/-- **∗9·31 in `Prac`, by the printed lines (1) to (4)**, which `histX_931` has without ∗9·1. -/
theorem print_931 (sup : GenX.Supply G) (hu : Body G u) (ou : GenX.Uses 0 u) (l : Plain u) :
    (∀ x, G x = some .ind → Prac G (every (disj (shift (at' x u)) u ⇒ shift (ex u))) ∧ Prac G (ex (disj (shift (at' x u)) u) ⇒ ex u)) ∧
    Prac G (every (ex (disj (shift u) (insertOuter u)) ⇒ shift (ex u))) ∧
    Prac G (ex (ex (disj (shift u) (insertOuter u))) ⇒ ex u) ∧ Prac G (disj (ex u) (ex u) ⇒ ex u) := by
  obtain ⟨a, b, c, d⟩ := histX_931 sup hu ou l
  exact ⟨fun x h => ⟨histX_prac (a x h).1, histX_prac (a x h).2⟩, histX_prac b, histX_prac c, histX_prac d⟩
end M2.SectionB.Hist

#print axioms M2.SectionB.Hist.gen_every
#print axioms M2.SectionB.Hist.route_pair
#print axioms M2.SectionB.Hist.route_921
#print axioms M2.SectionB.Hist.route_922
#print axioms M2.SectionB.Hist.two_of
#print axioms M2.SectionB.Hist.line3_921
#print axioms M2.SectionB.Hist.line3_922
#print axioms M2.SectionB.Hist.ins_shift
#print axioms M2.SectionB.Hist.print_93
#print axioms M2.SectionB.Hist.print_921
#print axioms M2.SectionB.Hist.print_922
#print axioms M2.SectionB.Hist.print_931
