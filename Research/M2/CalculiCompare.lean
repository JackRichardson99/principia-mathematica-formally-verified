import Research.M2.PracticeExact

/-
CC-155 · How the calculi of ∗9 compare in strength.
Experimental, AI-drafted, pending review by Codex. No calculus is changed. `Prac` is the one of `Practice.lean`.

`trace_fl`     : where every ∃ of the pushed-in form (`inner`) stands before an elementary matrix, `Trace`, `Prac`,
                 `XTrace` and `GTrace` prove the same: what is valid.
`histX_trace`  : so every admissible theorem of `HistX` is a theorem of `Trace`.
`thru`         : a derivation in `Prac` is one in `XTrace`, rule by rule, if the definitions are read from left to right in
                 admissible formulas only.
`histX_stage`  : what `HistX` and `Stage` have in common is `Hist`.
`xtrace_free`  : `XTrace` proves every valid admissible formula with no ∀ locked under an ∃.
`blocks_xtrace`: a formula that `XTrace` proves, and of which we do not know whether `Trace` does.
`compare`      : the inclusions and the formulas that separate, in one table.

`HistX` and `Prac` have ∗9·03 to ∗9·06 with a quantified side formula, which `Trace` lacks, and `Trace` has ∗9·1 at more
functions. So neither contains the other by its rules.

The way to `trace_near`. Let every ∃ stand before an elementary σ. The matrix can only gain in truth when σ does
(`grow`). By `reorder`, from the derivation of ∗9·31 in `Trace`, there is a z with (y).σy ⊃ σz, and z will do for the ∃, whatever ∀
comes later. Its hypothesis brings an ∃ of its own, (∃y).∼(σy ⊃ σz). With several ∃ in front all these are kept in one, (∃b).Eb with E
elementary (`more`). When a ∀ is next, `reorder` for E lets (∃b) wait until that ∀ has been opened. So there is one ∀ fewer.
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X

variable {G : Ctx} {p q r u v w a b : F} {x y z n : Nat} {k : Ty}

/-- A formula that does not contain the variable does not depend on it. -/
theorem ev_un {V : T → Prop} {D : Ty → T → Prop} {s : Action} (h : ¬ GenX.Uses 0 r) (t t' : T) : ev V D (cons t s) r ↔ ev V D (cons t' s) r := by
  rw [← shift_eq h, ev_shift, ev_shift]

/-- Pushing a quantifier in and taking it away keeps every ∃ before an elementary matrix. -/
theorem fl_ungo (p : F) : (∀ c, Fl (go c k p) → Fl p) ∧ (∀ c, Fl' (go c k p) → Fl' p) := by
  have up : ∀ {r : F}, ¬ GenX.Uses 0 r → (Fl (un r) → Fl r) ∧ (Fl' (un r) → Fl' r) := fun {r} h => by
    have := fl_apply plainAct_weak (un r)
    rwa [show applyF weak (un r) = r from shift_eq h] at this
  have leaf : ∀ {r : F}, (∀ c, Fl (.bind c k r) → Fl r) ∧ (∀ c, Fl' (.bind c k r) → Fl' r) := fun {r} =>
    ⟨fun c h => by cases c with
      | univ => exact h
      | exist => exact (fe_fl r).1 (fe_plain h), fun c h => by cases c with
      | univ => exact (fe_fl r).2 (fe_plain h)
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
theorem fl_plain (h : Plain p) : Fl p ∧ Fl' p := ⟨(fe_fl p).1 (fe_plain h), (fe_fl p).2 (fe_plain h)⟩
theorem fl_push : ∀ {p : F}, Plain p → Fl (go exist k p) ∧ Fl' (go univ k p)
  | .atom _, h => ⟨h, h⟩
  | .neg p, h => ⟨(fl_push (p := p) h).2, (fl_push (p := p) h).1⟩
  | .disj p r, h => by
    by_cases hp : GenX.Uses 0 p
    · by_cases hr : GenX.Uses 0 r
      · simp only [go, hp, hr, ite_true]; exact ⟨h, h⟩
      · simp only [go, hp, hr, ite_true, ite_false]
        exact ⟨⟨(fl_push h.1).1, (fl_plain (plain_un h.2)).1⟩, (fl_push h.1).2, (fl_plain (plain_un h.2)).2⟩
    · simp only [go, hp, ite_false]
      exact ⟨⟨(fl_plain (plain_un h.1)).1, (fl_push h.2).1⟩, (fl_plain (plain_un h.1)).2, (fl_push h.2).2⟩
  | .bind _ _ _, h => h.elim

/-- **The elementary formula that the variable of such an ∃ works through**: ψx implies ψz as soon as σx
    implies σz. For a ∀ in a negated place, the other way round. -/
theorem grow (r : F) (o : GenX.Uses 0 r) :
    (Fine G (go exist .ind r) → Fl (go exist .ind r) → ∃ m, Body G m ∧ GenX.Uses 0 m ∧ Plain m ∧
      ∀ V D s t t', (ev V D (cons t' s) m → ev V D (cons t s) m) → ev V D (cons t' s) r → ev V D (cons t s) r) ∧
    (Fine G (go univ .ind r) → Fl' (go univ .ind r) → ∃ m, Body G m ∧ GenX.Uses 0 m ∧ Plain m ∧
      ∀ V D s t t', (ev V D (cons t' s) m → ev V D (cons t s) m) → ev V D (cons t s) r → ev V D (cons t' s) r) := by
  have leaf : ∀ {r}, (∀ c, go c .ind r = .bind c .ind r) →
      (Fine G (go exist .ind r) → Fl (go exist .ind r) → ∃ m, Body G m ∧ GenX.Uses 0 m ∧ Plain m ∧
        ∀ V D s t t', (ev V D (cons t' s) m → ev V D (cons t s) m) → ev V D (cons t' s) r → ev V D (cons t s) r) ∧
      (Fine G (go univ .ind r) → Fl' (go univ .ind r) → ∃ m, Body G m ∧ GenX.Uses 0 m ∧ Plain m ∧
        ∀ V D s t t', (ev V D (cons t' s) m → ev V D (cons t s) m) → ev V D (cons t s) r → ev V D (cons t' s) r) := by
    intro r e
    rw [e, e]
    exact ⟨fun h f => ⟨r, (body_of h).1, (body_of h).2, f, fun _ _ _ _ _ i => i⟩,
      fun h f => ⟨.neg r, (body_of h).1.neg, (body_of h).2, f, fun V D s t t' i k => Classical.byContradiction fun n => i n k⟩⟩
  induction r with
  | atom | bind => exact leaf fun _ => rfl
  | neg r ih =>
    refine ⟨fun h f => ?_, fun h f => ?_⟩
    · obtain ⟨m, b, om, l, i⟩ := (ih o).2 ⟨h.ready, h.good.adm, h.good.nonvac, h.good.ind⟩ f
      exact ⟨m, b, om, l, fun V D s t t' j k n => k (i V D s t t' j n)⟩
    · obtain ⟨m, b, om, l, i⟩ := (ih o).1 ⟨h.ready, h.good.adm, h.good.nonvac, h.good.ind⟩ f
      exact ⟨m, b, om, l, fun V D s t t' j k n => k (i V D s t t' j n)⟩
  | disj a b ih jh =>
    by_cases ha : GenX.Uses 0 a
    · by_cases hb : GenX.Uses 0 b
      · exact leaf fun c => by simp only [go, ha, hb, ite_true]
      · simp only [go, ha, hb, ite_true, ite_false]
        refine ⟨fun h f => ?_, fun h f => ?_⟩
        · obtain ⟨m, bm, om, l, i⟩ := (ih ha).1 (fine_l h) f.1
          exact ⟨m, bm, om, l, fun V D s t t' j k => k.imp (i V D s t t' j) (ev_un hb _ _).mp⟩
        · obtain ⟨m, bm, om, l, i⟩ := (ih ha).2 (fine_l h) f.1
          exact ⟨m, bm, om, l, fun V D s t t' j k => k.imp (i V D s t t' j) (ev_un hb _ _).mp⟩
    · simp only [go, ha, ite_false]
      have hb := o.resolve_left ha
      refine ⟨fun h f => ?_, fun h f => ?_⟩
      · obtain ⟨m, bm, om, l, i⟩ := (jh hb).1 (fine_r h) f.2
        exact ⟨m, bm, om, l, fun V D s t t' j k => k.imp (ev_un ha _ _).mp (i V D s t t' j)⟩
      · obtain ⟨m, bm, om, l, i⟩ := (jh hb).2 (fine_r h) f.2
        exact ⟨m, bm, om, l, fun V D s t t' j k => k.imp (ev_un ha _ _).mp (i V D s t t' j)⟩

theorem ev_xsteps {V : T → Prop} {D : Ty → T → Prop} (ne : ∀ k, ∃ d, D k d) (e : XSteps u w) (s : Action) : ev V D s u ↔ ev V D s w := by
  induction e with
  | refl => exact Iff.rfl
  | step e _ ih => exact (ev_xstep ne e s).trans ih
theorem inner_asteps (e : ASteps u w) : inner u = inner w := by
  induction e with
  | refl => rfl
  | step e _ ih => exact (inner_step (.base e)).trans ih
/-- Only ∀ in the prefix when no quantifier comes out as ∃. -/
theorem pre_univ (p : F) (c : (cnt p).1 = 0) : pre p = List.replicate (cnt p).2 univ := by
  have m : ∀ (c : Q) k l, c ∈ mix k l → c ∈ k ∨ c ∈ l := by
    intro c k l
    induction k, l using mix.induct <;> cases c <;> simp_all [mix, mix_nil]
  have e : ∀ p : F, ((cnt p).1 = 0 → exist ∉ pre p) ∧ ((cnt p).2 = 0 → univ ∉ pre p) := by
    intro p; induction p with
    | atom => exact ⟨fun _ => List.not_mem_nil, fun _ => List.not_mem_nil⟩
    | neg p ih =>
      refine ⟨fun h i => ?_, fun h i => ?_⟩
      · obtain ⟨q, i, e⟩ := List.mem_map.mp i
        cases q with
        | univ => exact ih.2 h i
        | exist => cases e
      · obtain ⟨q, i, e⟩ := List.mem_map.mp i
        cases q with
        | univ => cases e
        | exist => exact ih.1 h i
    | disj p r ih jh =>
      exact ⟨fun h i => (m _ _ _ i).elim (ih.1 (Nat.eq_zero_of_add_eq_zero_right h)) (jh.1 (Nat.eq_zero_of_add_eq_zero_left h)),
        fun h i => (m _ _ _ i).elim (ih.2 (Nat.eq_zero_of_add_eq_zero_right h)) (jh.2 (Nat.eq_zero_of_add_eq_zero_left h))⟩
    | bind c k p ih =>
      cases c with
      | univ => exact ⟨fun h i => (List.mem_cons.mp i).elim (fun e => by cases e) (ih.1 h), fun h => absurd h (Nat.succ_ne_zero _)⟩
      | exist => exact ⟨fun h => absurd h (Nat.succ_ne_zero _), fun h i => (List.mem_cons.mp i).elim (fun e => by cases e) (ih.2 h)⟩
  have z := (e p).1 c
  have l : (pre p).length = (cnt p).2 := by rw [pre_length, ← cnt_qc, c, Nat.zero_add]
  rw [← l]
  refine List.eq_replicate_of_mem fun q h => ?_
  cases q with
  | univ => rfl
  | exist => exact absurd h z

/-- Only ∃ in the prefix when no quantifier comes out as ∀. -/
theorem pre_exist (p : F) (c : (cnt p).2 = 0) : pre p = List.replicate (cnt p).1 exist := by
  have flip : ∀ {l : List Q} {n}, l.map flipQ = List.replicate n univ → l = List.replicate n exist := by
    intro l n h
    have k := congrArg (List.map flipQ) h
    rw [List.map_map, List.map_replicate] at k
    exact (List.map_id'' (fun q => by cases q <;> rfl) l).symm.trans k
  exact flip (pre_univ (.neg p) c)

theorem cnt_asteps (s : ASteps u w) : cnt u = cnt w := by
  induction s with
  | refl => rfl
  | step e _ ih => exact (cnt_step e).trans ih

/-- What the induction carries: n quantifiers come out as ∀, every ∃ stands before an elementary matrix. -/
structure NearCa (G : Ctx) (n : Nat) (p : F) : Prop where
  fine : Fine G p
  num : (cnt p).2 = n
  fl : Fl (inner p)
theorem NearCa.steps (h : NearCa G n p) (s : ASteps p w) (g : Fine G w) : NearCa G n w :=
  ⟨g, by rw [← cnt_asteps s]; exact h.num, by rw [← inner_asteps s]; exact h.fl⟩
theorem NearCa.valid (s : ASteps p w) (v : Valid G p) : Valid G w := fun V D ne a g => ((asteps_keep s).2.2 V D ne a).mp (v V D ne a g)
/-- Under a quantifier, opened at a name. -/
theorem NearCa.open (h : NearCa G n (.bind c .ind w)) (hz : G z = some .ind) :
    Fine G (at' z w) ∧ Fl (inner (at' z w)) ∧ (cnt (at' z w)).2 = (cnt w).2 := by
  have ⟨hw, ow⟩ := body_of h.fine
  refine ⟨hw.at' hz, ?_, by rw [at', instantiateF, cnt_apply]⟩
  rw [show inner (at' z w) = _ from inner_apply _ _]
  refine (fl_apply (plainAct_open z) _).1 ((fl_ungo (k := .ind) (inner w)).1 c ?_)
  have f : Fl (sink c .ind (inner w)) := h.fl
  rwa [sink, ite_eq_left ((inner_uses w 0).mpr ow)] at f

/-- ∼(σz ∨ ∼σb), the elementary part of the hypothesis that `reorder` brings. -/
abbrev miss (z : Nat) (m : F) : F := .neg (disj (shift (at' z m)) (.neg m))
theorem miss_ok (hm : Body G m) (om : GenX.Uses 0 m) (l : Plain m) (hz : G z = some .ind) :
    Body G (miss z m) ∧ GenX.Uses 0 (miss z m) ∧ Plain (miss z m) :=
  ⟨((Body.shift (hm.at' hz)).disj hm.neg).neg, .inr om, plain_sh plainAct_weak (inst_plain l z), l⟩
/-- That hypothesis in front of a formula of the sort. -/
theorem NearCa.hyp (h : NearCa G n r) (hm : Body G m) (om : GenX.Uses 0 m) (l : Plain m) (hz : G z = some .ind) :
    NearCa G n (disj (.neg (at' z (below m))) r) := by
  obtain ⟨b, o, lb⟩ := miss_ok hm om l hz
  have hB : Body G (below m) := body2' .univ hm hm.neg om
  refine ⟨(hB.at' hz).neg.disj h.fine, ?_, ?_, h.fl⟩
  · rw [at_below]
    show (cnt (disj (shift (at' z m)) (.neg m))).1 + (cnt r).2 = n
    rw [cnt_plain (show Plain (disj (shift (at' z m)) (.neg m)) from lb), h.num]; exact Nat.zero_add _
  · rw [at_below]
    show Fl (.neg (sink univ .ind (inner _)))
    rw [inner_plain (show Plain (disj (shift (at' z m)) (.neg m)) from lb), show F.neg (sink univ .ind (disj (shift (at' z m)) (.neg m))) = sink exist .ind (.neg (disj (shift (at' z m)) (.neg m))) from (sink_neg (c := exist) _).symm]
    rw [sink, ite_eq_left (show GenX.Uses 0 (.neg (disj (shift (at' z m)) (.neg m))) from o)]
    exact (fl_push lb).1
theorem pre_hyp (l : Plain m) (e : pre r = univ :: q') : ∃ l', pre (disj (.neg (at' z (below m))) r) = univ :: l' := by
  refine ⟨exist :: q', ?_⟩
  have : pre (at' z (below m)) = [univ] := by
    rw [at_below]; show univ :: pre _ = _
    rw [pre_plain (p := disj (shift (at' z m)) (.neg m)) ⟨plain_sh plainAct_weak (inst_plain l z), l⟩]
  show mix ((pre (at' z (below m))).map flipQ) (pre r) = _
  rw [this, e]; rfl
theorem ev_below {V : T → Prop} {D : Ty → T → Prop} {s : Action} : ev V D s (at' z (below m)) ↔
    ∀ t, D .ind t → ev V D (cons t s) m → ev V D (cons (s.name z) s) m := by
  rw [ev_at]
  show (∀ t, D .ind t → ev V D (cons t (cons (s.name z) s)) (shift m) ∨ ¬ ev V D (cons t (cons (s.name z) s)) (insertOuter m)) ↔ _
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  rw [ev_shift, ev_insert]
  exact ⟨fun h k => h.resolve_right (absurd k), fun h => (Classical.em _).elim (fun k => .inl (h k)) .inr⟩
theorem NearCa.plain (h : NearCa G n r) (k : PF G p) : NearCa G n (disj p r) :=
  ⟨k.1.disj h.fine, by show (cnt p).2 + (cnt r).2 = n; rw [cnt_plain k.2, h.num]; exact Nat.zero_add _,
    by show Fl (inner p); rw [inner_plain k.2]; exact (fl_plain k.2).1, h.fl⟩
/-- For the variable of the first ∃ there is an elementary σ, as in `grow`. -/
theorem NearCa.drink (sup : GenX.Supply G) (h : NearCa G n (ex w)) : ∃ m, Body G m ∧ GenX.Uses 0 m ∧ Plain m ∧
    ∀ (V : T → Prop) (D : Ty → T → Prop), (∀ k, ∃ d, D k d) → ∀ s t t', (ev V D (cons t' s) m → ev V D (cons t s) m) → ev V D (cons t' s) w → ev V D (cons t s) w := by
  have ⟨hw, ow⟩ := body_of h.fine
  obtain ⟨y, hy, _⟩ := sup w
  have ie : inner (ex w) = go exist .ind (inner w) := by show sink _ _ _ = _; rw [sink, ite_eq_left ((inner_uses w 0).mpr ow)]
  obtain ⟨m, hm, om, l, i⟩ := (grow (G := G) (inner w) ((inner_uses w 0).mpr ow)).1 (ie ▸ (inner_fine hy h.fine).1) (ie ▸ h.fl)
  exact ⟨m, hm, om, l, fun V D ne s t t' j k =>
    have back := ev_xsteps (V := V) ne (inner_back w hw.good.nonvac)
    (back _).mp (i V D s t t' j ((back _).mpr k))⟩

/-- From μ(y) ∨ R to (∃b).μb ∨ R inside `Trace`, when an ∃ can be brought to the front of R. -/
theorem weaken (sup : GenX.Supply G) (hy : G y = some .ind) (hm : Body G b) (l : Plain b)
    (s : ASteps r (ex v)) (fv : Fine G (ex v)) : Tr G (disj (at' y b) r ⇒ disj (ex b) r) := by
  have ⟨hv, ov⟩ := body_of fv
  have pe : PF G (at' y b) := pf_at hm l hy
  let R : F := disj (shift (at' y b)) v
  have hR : Body G R := (Body.shift pe.1).disj hv
  refine (s.map (f := fun c => disj (at' y b) c ⇒ disj (ex b) r) fun h => .left (.negative (.right h))).fold ?_
  refine (s.map (f := fun c => disj (at' y b) (ex v) ⇒ disj (ex b) c) fun h => .right (.right h)).fold ?_
  refine .context (.left (.negative (.root (.d06 pe.2)))) (neg_ex (.context (.right .bothExist) ?_))
  let N : F := disj b (shift (ex v))
  obtain ⟨x, hx, fx⟩ := sup (disj R N)
  refine all_ex hx (a := .neg R) (b := N) (fun o => fx (.inl o)) (fun o => fx (.inr o)) (.inr ov) ?_
  refine exi hy (w := disj (shift (at' x (.neg R))) N) ((Body.shift (hR.neg.at' hx)).disj (hm.disj (Body.shift fv))) ?_
  show Tr G (disj (at' y (shift (at' x (.neg R)))) (disj (at' y b) (at' y (shift (ex v)))))
  rw [at_sh, at_sh]
  exact .context (.right (.root (.d06 pe.2))) (.pm91 hx hR.body)

/-- **A valid admissible formula in which every ∃ stands before an elementary matrix is a theorem of `Trace`.** -/
theorem trace_near (sup : GenX.Supply G) : ∀ n p, NearCa G n p → Valid G p → Tr G p := by
  intro n
  induction n with
  | zero => exact fun p h v => trace_complete sup _ p (Nat.le_refl _) h.fine (by rw [pre_exist p h.num]; exact ae_rep _) v
  | succ n ih =>
    -- a ∀ in front is opened at a new name
    have peel : ∀ p l, pre p = univ :: l → NearCa G (n+1) p → Valid G p → Tr G p := by
      intro p l m h v
      obtain ⟨q, w, s, fw, _⟩ := fine_first h.fine (by rw [← pre_length, m]; exact Nat.succ_pos _)
      have k1 : univ :: l = q :: pre w := m.symm.trans (asteps_keep s).1
      injection k1 with k1 _
      subst k1
      have hw := h.steps s fw
      refine s.fold ?_
      obtain ⟨z, hz, fz⟩ := sup w
      obtain ⟨a1, a2, a3⟩ := hw.open hz
      exact gen hz fz (body_of fw).2 (ih _ ⟨a1, a3.trans (Nat.succ.inj hw.num), a2⟩ fun V D ne s' k => (ev_at z).mpr (NearCa.valid s v V D ne s' k _ (k z _ hz)))
    -- the hypotheses for the other ∃ in front are brought in one after the other
    have more : ∀ m r E, GenX.qc r ≤ m → NearCa G (n+1) r → Body G E → GenX.Uses 0 E → Plain E → Valid G (ex (disj E (shift r))) → Tr G (ex (disj E (shift r))) := by
      intro m
      induction m with
      | zero => intro r E c h; have := cnt_qc r; have := h.num; omega
      | succ m jh =>
        intro r E c h hE oE lE v
        have hN : Body G (disj E (shift r)) := hE.disj (Body.shift h.fine)
        have at_N : ∀ {y E}, at' y (disj E (shift r)) = disj (at' y E) r := fun {y E} => congrArg (F.disj (at' y E)) (at_sh y r)
        obtain ⟨q, w, s, fw, qw⟩ := fine_first h.fine (by have := cnt_qc r; have := h.num; omega)
        cases q with
        | univ =>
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
          obtain ⟨σ, hm, om, l, i⟩ := hw.drink sup
          obtain ⟨z, hz, fz⟩ := sup (disj (below σ) (disj E (shift r)))
          obtain ⟨hM, oM, lM⟩ := miss_ok hm om l hz
          let M : F := miss z σ
          have hME : Body G (disj M E) := hM.disj hE
          obtain ⟨a1, a2, a3⟩ := hw.open hz
          have d1 := jh (at' z w) (disj M E) (by rw [at', instantiateF, GenX.qc_apply]; omega) ⟨a1, a3.trans hw.num, a2⟩ hME (.inl oM) ⟨lM, lE⟩ fun V D ne s' g => by
            obtain ⟨t, ht, k⟩ := v V D ne s' g
            rcases k with k | k
            · exact ⟨t, ht, .inl (.inr k)⟩
            · obtain ⟨t', ht', k⟩ := ((asteps_keep s).2.2 V D ne s').mp ((ev_shift t).mp k)
              by_cases j : ev V D (cons t' s') σ → ev V D (cons (s'.name z) s') σ
              · exact ⟨t', ht', .inr ((ev_shift t').mpr ((ev_at z).mpr (i V D ne s' _ t' j k)))⟩
              · refine ⟨t', ht', .inl (.inl fun o => j fun k => ?_)⟩
                exact o.elim (fun o => (ev_at z).mp ((ev_shift t').mp o)) (absurd k)
          have hMr : Body G (disj (disj M E) (shift r)) := hME.disj (Body.shift h.fine)
          have d2 : Tr G (ex (disj (disj M E) (shift r))) := by
            obtain ⟨y, hy, fy⟩ := sup (disj (disj (disj M E) (shift (at' z w))) (disj (disj M E) (shift r)))
            refine .detach d1 (mono_ex hy (fun o => fy (.inl o)) (fun o => fy (.inr o)) (hME.disj (Body.shift a1)) hMr (.inl (.inl oM)) ?_)
            have pe := pf_at hME ⟨lM, lE⟩ hy
            rw [at_N, show at' y (disj (disj M E) (shift (at' z w))) = disj (at' y (disj M E)) (at' z w) from congrArg (F.disj _) (at_sh y _)]
            refine (s.map (f := fun c => disj (at' y (disj M E)) (at' z w) ⇒ disj (at' y (disj M E)) c) fun h => .right (.right h)).fold ?_
            have := Trace.pm91 (G := G) (u := disj (shift (at' y (disj M E))) w) hz ((Body.shift pe.1).disj bw).body
            rw [show instantiateF (free z) (disj (shift (at' y (disj M E))) w) = disj (at' y (disj M E)) (at' z w) from congrArg (F.disj · (at' z w)) (at_sh z _)] at this
            exact .context (.right (.root (.d06 pe.2))) this
          have hMr' : Body G (disj M (disj E (shift r))) := hM.disj hN
          have d3 : Tr G (ex (disj M (disj E (shift r)))) := by
            obtain ⟨y, hy, fy⟩ := sup (disj (disj (disj M E) (shift r)) (disj M (disj E (shift r))))
            refine .detach d2 (mono_ex hy (fun o => fy (.inl o)) (fun o => fy (.inr o)) hMr hMr' (.inl (.inl oM)) ?_)
            rw [at_N, show at' y (disj M (disj E (shift r))) = disj (at' y M) (disj (at' y E) r) from congrArg (F.disj _) at_N]
            have p1 := pf_at hM lM hy; have p2 := pf_at hE lE hy
            exact pair sup (E := .here) (C := .neg (.right (at' y (disj M E)) .here)) (D := .right (at' y M) (.right (at' y E) .here)) trivial ⟨p1.disj p2, trivial⟩ ⟨p1, p2, trivial⟩
              (fun _ => rfl) (fun q => by cases q <;> rfl) (fun p hp => ptaut [at' y M, at' y E, p] p1
                (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p1, p2, hp⟩)
                (.disj (.neg (.disj (.disj (.var 0) (.var 1)) (.var 2))) (.disj (.var 0) (.disj (.var 1) (.var 2)))) (by table)) _ r (Nat.le_refl _) h.fine
          refine .detach (reorder sup hm om l) (neg_ex (all_ex hz (a := .neg (below σ)) (b := disj E (shift r)) (fun o => fz (.inl o)) (fun o => fz (.inr o)) (.inl (uses_sh (n := 0) om)) ?_))
          have fB : Fine G (at' z (.neg (below σ))) := (body2' .univ hm hm.neg om).neg.at' hz
          obtain ⟨y, hy, fy⟩ := sup (disj (disj M (disj E (shift r))) (disj (shift (at' z (.neg (below σ)))) (disj E (shift r))))
          refine .detach d3 (mono_ex hy (fun o => fy (.inl o)) (fun o => fy (.inr o)) hMr' ((Body.shift fB).disj hN) (.inl oM) ?_)
          have pe := pf_at hE lE hy
          rw [show at' y (disj (shift (at' z (.neg (below σ)))) (disj E (shift r))) = disj (.neg (at' z (below σ))) (disj (at' y E) r) from (congrArg (F.disj · _) (at_sh y _)).trans (congrArg (F.disj _) at_N),
            show at' y (disj M (disj E (shift r))) = disj (at' y M) (disj (at' y E) r) from congrArg (F.disj _) at_N, at_below]
          exact .context (.right (.left (.root .d01))) (weaken sup hy hM lM ((s.map .right).trans (.step (.root (.d06 pe.2)) (.refl _)))
            (Fine.bind exist ((Body.shift pe.1).disj bw) (.inr ow)))
    intro p h v
    obtain ⟨q, w, s, fw, _⟩ := fine_first h.fine (by rw [← cnt_qc, h.num]; omega)
    cases q with
    | univ => exact peel p _ (asteps_keep s).1 h v
    | exist =>
      have hw := h.steps s fw
      have ⟨bw, ow⟩ := body_of fw
      obtain ⟨σ, hm, om, l, i⟩ := hw.drink sup
      refine s.fold ?_
      have hB : Body G (below σ) := body2' .univ hm hm.neg om
      obtain ⟨z, hz, fz⟩ := sup (disj (below σ) w)
      refine .detach (reorder sup hm om l) (mono_ex hz (fun o => fz (.inl o)) (fun o => fz (.inr o)) hB bw (.inl (uses_sh (n := 0) om)) ?_)
      obtain ⟨a1, a2, a3⟩ := hw.open hz
      have hz' : NearCa G (n+1) (at' z w) := ⟨a1, a3.trans hw.num, a2⟩
      have vz : Valid G (disj (.neg (at' z (below σ))) (at' z w)) := fun V D ne s' g => by
        by_cases hb : ev V D s' (at' z (below σ))
        · obtain ⟨t, ht, k⟩ := NearCa.valid s v V D ne s' g
          exact .inr ((ev_at z).mpr (i V D ne s' _ t (ev_below.mp hb t ht) k))
        · exact .inl hb
      obtain ⟨q, u, s2, fu, _⟩ := fine_first a1 (by rw [← cnt_qc, hz'.num]; omega)
      cases q with
      | univ =>
        obtain ⟨l', e⟩ := pre_hyp (z := z) l (asteps_keep s2).1
        exact peel _ l' e (hz'.hyp hm om l hz) vz
      | exist =>
        obtain ⟨hM, oM, lM⟩ := miss_ok hm om l hz
        have e : (at' z (below σ) ⇒ at' z w) = disj (.neg (every (disj (shift (at' z σ)) (.neg σ)))) (at' z w) := by rw [at_below]
        have st : ASteps (at' z (below σ) ⇒ at' z w) (ex (disj (miss z σ) (shift (ex u)))) := by
          rw [e]
          exact .step (.left (.root .d01)) ((s2.map .right).trans (.step .bothExist (.refl _)))
        exact st.fold (more _ (ex u) (miss z σ) (Nat.le_refl _) (hz'.steps s2 fu) hM oM lM (NearCa.valid st vz))

/-- **`Prac`, `Trace`, `XTrace` and `GTrace` prove the same** where every ∃ of the pushed-in form stands before an elementary matrix. -/
theorem trace_fl (sup : GenX.Supply G) (h : Fine G p) (f : Fl (inner p)) :
    (Tr G p ↔ Valid G p) ∧ (Prac G p ↔ Tr G p) ∧ (XTrace G p ↔ Tr G p) ∧ (GTrace G p ↔ Tr G p) := by
  have t : Tr G p ↔ Valid G p := ⟨fun d => gtrace_valid (.base d), trace_near sup _ p ⟨h, rfl, f⟩⟩
  obtain ⟨a, b, c⟩ := prac_iff sup h f
  exact ⟨t, a.trans t.symm, b.trans (a.trans t.symm), c.trans (a.trans t.symm)⟩

/-- One ∃ at most, with no ∀ under it, stands before an elementary matrix. -/
theorem free_fl (p : F) (h : Adm p) : (Free p → (cnt p).1 ≤ 1 → Fl p) ∧ (Free' p → (cnt p).2 ≤ 1 → Fl' p) := by
  induction p with
  | atom => exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  | neg p ih => exact ⟨(ih h).2, (ih h).1⟩
  | disj p r ih jh =>
    exact ⟨fun f c => ⟨(ih h.1).1 f.1 (Nat.le_trans (Nat.le_add_right _ _) c), (jh h.2).1 f.2 (Nat.le_trans (Nat.le_add_left _ _) c)⟩,
      fun f c => ⟨(ih h.1).2 f.1 (Nat.le_trans (Nat.le_add_right _ _) c), (jh h.2).2 f.2 (Nat.le_trans (Nat.le_add_left _ _) c)⟩⟩
  | bind c k p ih =>
    have q := cnt_qc p
    cases c with
    | univ => exact ⟨(ih h).1, fun f c => plain_of (by have := f.1; simp only [cnt] at c; omega) h⟩
    | exist => exact ⟨fun f c => plain_of (by have := f.1; simp only [cnt] at c; omega) h, (ih h).2⟩

/-- **For admissible formulas `HistX` is contained in `Trace`.** -/
theorem histX_trace (sup : GenX.Supply G) (h : Fine G p) (d : HistX G p) : Tr G p := by
  obtain ⟨v, c, f⟩ := (histX_iff sup h).1.mp d
  obtain ⟨y, hy, _⟩ := sup p
  obtain ⟨hi, ci⟩ := inner_fine hy h
  exact (trace_fl sup h ((free_fl _ hi.good.adm).1 f (by rw [ci]; exact c))).1.mpr v

/-! ## Rule by rule -/

/-- A theorem of the calculus with ∗9·1 at the functions A, when the definitions are read from left to right in admissible
    formulas only. From right to left they are read in every formula. -/
inductive Thru (A : F → Prop) (G : Ctx) : F → Prop where
  | base {p : F} : Hist G p → Thru A G p
  | pm91 {u : F} {y : Nat} {k : Ty} : A u → G y = some k → BodyAt G k u → Thru A G (at' y u ⇒ .bind exist k u)
  | detach {u w : F} : Thru A G u → Thru A G (u ⇒ w) → Thru A G w
  | context {u w : F} : XAtStep u w → Thru A G w → Thru A G u
  | unfoldDef {u w : F} : XAtStep u w → Fine G u → Thru A G u → Thru A G w
  | generalize {u : F} {y : Nat} {k : Ty} : G y = some k → Occurs y u → Thru A G u → Thru A G (generalizeF y k u)
/-- **Such a derivation in `Prac` is one in `Prac`, and becomes one in `XTrace` rule by rule**, for any functions A. -/
theorem thru (sup : GenX.Supply G) {A : F → Prop} (hA : ∀ {u}, Plain u → A u) (d : Thru A G p) : HTrace XAtStep A G p ∧ XTrace G p := by
  induction d with
  | base d => exact ⟨d.mono .base hA, .base (hist_trace d)⟩
  | pm91 a b c => exact ⟨.pm91 a b c, .base (.pm91 b c)⟩
  | detach _ _ ih jh => exact ⟨.detach ih.1 jh.1, .detach ih.2 jh.2⟩
  | context e _ ih => exact ⟨.context e ih.1, .context e ih.2⟩
  | unfoldDef e f _ ih =>
    exact ⟨.unfoldDef e f.ready ih.1, .detach ih.2 (.context (.left (.negative e)) (.base (trace_id sup (xstep_fine e f))))⟩
  | generalize a b _ ih => exact ⟨.generalize a b ih.1, .generalize a b ih.2⟩

/-! ## No ∀ under an ∃, and any number of ∃ -/

/-- **`XTrace` proves every valid admissible formula with no ∀ locked under an ∃**, whatever the number of ∃. -/
theorem xtrace_free (sup : GenX.Supply G) (h : Fine G p) (f : Free (inner p)) : XTrace G p ↔ Valid G p := by
  have main : ∀ n p, (cnt p).2 = n → Fine G p → Free p → Valid G p → XTrace G p := by
    intro n
    induction n with
    | zero =>
      exact fun p c h _ v => .base (trace_complete sup _ p (Nat.le_refl _) h (by rw [pre_exist p c]; exact ae_rep _) v)
    | succ n ih =>
      intro p c h f v
      obtain ⟨w, s, fw, _⟩ := (pull p h.good.ind).1 f (by omega)
      obtain ⟨rw', gw', a2⟩ := esteps_all s h.ready h.good
      have ⟨bw, ow⟩ := body_of (show Fine G (every w) from ⟨rw', gw'⟩)
      have keep : ∀ {u w}, XSteps u w → (Valid G u → Valid G w) ∧ (XTrace G w → XTrace G u) := fun s => by
        induction s with
        | refl => exact ⟨id, id⟩
        | step e _ ih => exact ⟨fun v => ih.1 ((Valid.step e).mp v), fun d => .context e (ih.2 d)⟩
      obtain ⟨a3, a4⟩ := keep s.toX
      obtain ⟨z, hz, nz⟩ := sup w
      have a2 : GenX.qc w + 1 = GenX.qc p := a2
      have q := cnt_qc p; have q' := cnt_qc w
      have d := ih (at' z w) (by rw [cnt_apply]; omega) (bw.at' hz) ((free_apply w _).1.mpr fw)
        fun V D ne s g => (ev_at z).mpr (a3 v V D ne s g _ (g z _ hz))
      have g : generalizeF z .ind (at' z w) = every w := congrArg (F.bind univ .ind) (close_open_fresh nz)
      exact a4 (g ▸ .generalize hz (occurs_open ow z) d)
  refine ⟨fun d => gtrace_valid (.ofX d), fun v => ?_⟩
  obtain ⟨y, hy, _⟩ := sup p
  have hi := (inner_fine hy h).1
  have keep : ∀ {u w}, XSteps u w → (Valid G w → Valid G u) ∧ (XTrace G (w ⇒ p) → XTrace G (u ⇒ p)) := fun s => by
    induction s with
    | refl => exact ⟨id, id⟩
    | step e _ ih => exact ⟨fun v => (Valid.step e).mpr (ih.1 v), fun d => .context (.left (.negative e)) (ih.2 d)⟩
  have k := keep (inner_back p h.good.nonvac)
  exact .detach (main _ _ rfl hi f (k.1 v)) (k.2 (.base (trace_id sup h)))

/-- (∃x, y) : φx ∨ (z).∼φz .∧. ψy ∨ (z).∼ψz, for φz = A(z, z) and ψz = B(z, z). -/
abbrev twice : F := ex (ex
  (disj (Obs.A (bound 1) (bound 1)) (every (.neg (Obs.A (bound 0) (bound 0)))) & disj (Obs.B (bound 0) (bound 0)) (every (.neg (Obs.B (bound 0) (bound 0))))))
theorem twice_fine : Fine Obs.ctxO twice := ⟨by rd, goodB_ok rfl⟩
/-- **A theorem of `Prac` and of `Trace`** that no prefix ∀…∀∃…∃ covers: in the order that `Trace` forces, both ∃ come first. -/
theorem twice_trace : Tr Obs.ctxO twice ∧ Prac Obs.ctxO twice ∧ pre twice = [exist, exist, univ, univ] := by
  have k := trace_fl supplyO twice_fine ?_
  · have t : Tr Obs.ctxO twice := k.1.mpr fun V D ne s _ => ?_
    · exact ⟨t, k.2.1.mpr t, rfl⟩
    · have pick : ∀ P : T → Prop, ∃ d, D .ind d ∧ (P d ∨ ∀ e, D .ind e → ¬ P e) := fun P => by
        by_cases h : ∃ d, D .ind d ∧ P d
        · obtain ⟨d, hd, h⟩ := h; exact ⟨d, hd, .inl h⟩
        · obtain ⟨d, hd⟩ := ne .ind; exact ⟨d, hd, .inr fun e he k => h ⟨e, he, k⟩⟩
      obtain ⟨c, hc, h⟩ := pick fun t => V (app (app (s.name 1) t) t)
      obtain ⟨d, hd, k⟩ := pick fun t => V (app (app (s.name 2) t) t)
      exact ⟨c, hc, d, hd, fun n => n.elim (fun n => n h) fun n => n k⟩
  · simp [inner, sink, go, GenX.Uses, UsesT, un, instantiateF, applyF, Fl, Fl', flipQ, act, openA, under, liftT, ren, Plain, PlainTerm]

/-- (∃x, y) : A(x, y) ∨ ∼A(x, y). -/
abbrev under2 : F := ex (ex (disj (Obs.A (bound 1) (bound 0)) (.neg (Obs.A (bound 1) (bound 0)))))
theorem under2_fine : Fine Obs.ctxO under2 := ⟨by rd, goodB_ok rfl⟩
/-- **`Stage` proves it and `Prac` does not**: x is in the scope of (∃y). -/
theorem under2_stage : Stage Obs.ctxO under2 ∧ ¬ Prac Obs.ctxO under2 := by
  refine ⟨(stage_iff supplyO under2_fine).mpr ⟨.base (trace_complete supplyO _ _ (Nat.le_refl _) under2_fine rfl fun V D ne s _ => ?_), rfl⟩, fun d => ?_⟩
  · obtain ⟨d, hd⟩ := ne .ind; exact ⟨d, hd, d, hd, Classical.em _⟩
  · have := prac_ap d
    simp [inner, sink, go, GenX.Uses, UsesT, Ap, Out] at this

/-- The same for two blocks of two ∃: (∃x, y, z, t) : A(x, y) ∨ (u, v).∼A(u, v) .∧. B(z, t) ∨ (u, v).∼B(u, v). -/
abbrev blocks : F := ex (ex (ex (ex
  (disj (Obs.A (bound 3) (bound 2)) (every (every (.neg (Obs.A (bound 1) (bound 0))))) & disj (Obs.B (bound 1) (bound 0)) (every (every (.neg (Obs.B (bound 1) (bound 0)))))))))
theorem blocks_fine : Fine Obs.ctxO blocks := ⟨by rd, goodB_ok rfl⟩
/-- **`XTrace` proves it. Whether `Trace` does is open.** -/
theorem blocks_xtrace : XTrace Obs.ctxO blocks := by
  refine (xtrace_free supplyO blocks_fine ?_).mpr fun V D ne s _ => ?_
  · simp [inner, sink, go, GenX.Uses, UsesT, un, instantiateF, applyF, Free, Free', cnt, flipQ, act, openA, under, liftT, ren]
  · have pick : ∀ P : T → T → Prop, ∃ d, D .ind d ∧ ∃ e, D .ind e ∧ (P d e ∨ ∀ f, D .ind f → ∀ g, D .ind g → ¬ P f g) := fun P => by
      by_cases h : ∃ d, D .ind d ∧ ∃ e, D .ind e ∧ P d e
      · obtain ⟨d, hd, e, he, h⟩ := h; exact ⟨d, hd, e, he, .inl h⟩
      · obtain ⟨d, hd⟩ := ne .ind; exact ⟨d, hd, d, hd, .inr fun f hf g hg k => h ⟨f, hf, g, hg, k⟩⟩
    obtain ⟨a, ha, b, hb, h⟩ := pick fun t u => V (app (app (s.name 1) t) u)
    obtain ⟨c, hc, d, hd, k⟩ := pick fun t u => V (app (app (s.name 2) t) u)
    exact ⟨a, ha, b, hb, c, hc, d, hd, fun n => n.elim (fun n => n h) fun n => n k⟩

/-! ## Where the calculi part -/

/-- How many ∃ a prefix has. -/
def exs : List Q → Nat
  | [] => 0
  | .univ :: l => exs l
  | .exist :: l => exs l + 1
/-- The prefix has as many ∃ as the formula. -/
theorem exs_pre (p : F) : exs (pre p) = (cnt p).1 := by
  have m : ∀ k l, exs (mix k l) = exs k + exs l := by
    intro k l
    induction k, l using mix.induct <;> simp_all [mix, exs, mix_nil] <;> omega
  have flip : ∀ l : List Q, exs (l.map flipQ) + exs l = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons q l ih => cases q <;> simp only [List.map, flipQ, exs, List.length_cons] <;> omega
  induction p with
  | atom => rfl
  | neg p ih =>
    have := flip (pre p); have e := pre_length p; have := cnt_qc p
    show exs ((pre p).map flipQ) = (cnt p).2
    omega
  | disj p r ih jh => exact (m _ _).trans (by rw [ih, jh]; rfl)
  | bind c k p ih =>
    cases c with
    | univ => exact ih
    | exist => exact congrArg (· + 1) ih
theorem low_of_low2 : ∀ {l : List Q}, low2 l = true → exs l ≤ 1 → low l = true
  | [], _, _ => rfl
  | .univ :: l, h, e => low_of_low2 (l := l) h e
  | [.exist], _, _ => rfl
  | [.exist, .exist], _, e => absurd e (by decide)

/-- **What `HistX` and `Stage` have in common is `Hist`**, for admissible formulas: neither of the two additions gives anything
    that the other gives. -/
theorem histX_stage (sup : GenX.Supply G) (h : Fine G p) : (HistX G p ∧ Stage G p) ↔ Hist G p :=
  ⟨fun ⟨d, e⟩ => (hist_iff sup h).mpr ⟨.base (stage_trace e), low_of_low2 (stage_low e) (by rw [exs_pre]; exact histX_cnt d)⟩,
    fun d => ⟨hist_histX d, hist_stage d⟩⟩

/-- The formula of ∗9·31 with one elementary function, over the letters of the examples. -/
abbrev one : F := Obs.A (bound 0) (bound 0)
theorem one_ok : Body Obs.ctxO one ∧ GenX.Uses 0 one ∧ Plain one :=
  have h : Fine Obs.ctxO (ex one) := ⟨by rd, goodB_ok rfl⟩
  ⟨(body_of h).1, (body_of h).2, by pl⟩

/-- **The table of CC-155.** Every inclusion is for enough names. Every separation is by an admissible formula. -/
theorem compare :
    (∀ p, Hist Obs.ctxO p → HistX Obs.ctxO p ∧ Stage Obs.ctxO p) ∧ (∀ p, HistX Obs.ctxO p → Prac Obs.ctxO p) ∧
    (∀ p, Fine Obs.ctxO p → HistX Obs.ctxO p → Tr Obs.ctxO p) ∧
    (∀ p, Stage Obs.ctxO p → Tr Obs.ctxO p) ∧ (∀ p, Tr Obs.ctxO p → XTrace Obs.ctxO p) ∧ (∀ p, XTrace Obs.ctxO p → GTrace Obs.ctxO p) ∧
    -- ∗9·31 is in `HistX`, so in `Prac`, and not in `Stage`, so not in `Hist`
    (Fine Obs.ctxO (disj (ex one) (ex one) ⇒ ex one) ∧ HistX Obs.ctxO (disj (ex one) (ex one) ⇒ ex one) ∧
      ¬ Stage Obs.ctxO (disj (ex one) (ex one) ⇒ ex one)) ∧
    -- ∗9·21 is in `Prac` and `Stage`, and not in `HistX`, so not in `Hist`
    (Fine Obs.ctxO (every (one ⇒ one) ⇒ every one ⇒ every one) ∧ Prac Obs.ctxO (every (one ⇒ one) ⇒ every one ⇒ every one) ∧
      Stage Obs.ctxO (every (one ⇒ one) ⇒ every one ⇒ every one) ∧ ¬ HistX Obs.ctxO (every (one ⇒ one) ⇒ every one ⇒ every one)) ∧
    -- `Stage`, and so `Trace`, has a formula that `Prac` has not
    (Fine Obs.ctxO under2 ∧ Stage Obs.ctxO under2 ∧ ¬ Prac Obs.ctxO under2) ∧
    -- and `Trace` has formulas that neither `Stage` nor `Prac` has
    (Fine Obs.ctxO three ∧ Tr Obs.ctxO three ∧ ¬ Stage Obs.ctxO three ∧ ¬ Prac Obs.ctxO three) := by
  obtain ⟨hu, ou, lu⟩ := one_ok
  have f21 : Fine Obs.ctxO (every (one ⇒ one) ⇒ every one ⇒ every one) := by fine
  have s21 := stage_921 supplyO hu hu ou ou lu lu
  refine ⟨fun _ d => ⟨hist_histX d, hist_stage d⟩, fun _ => histX_prac, fun _ h => histX_trace supplyO h, fun _ => stage_trace, fun _ => .base, fun _ => .ofX,
    ⟨by fine, (histX_931 supplyO hu ou lu).2.2.2, not_931_stage lu⟩, ⟨f21, (trace_fl supplyO f21 ?_).2.1.mpr (stage_trace s21), s21, not_921 _ _⟩,
    ⟨under2_fine, under2_stage⟩, ⟨three_fine, three_example.1, three_example.2, fun d => ?_⟩⟩
  · simp [inner, sink, go, GenX.Uses, UsesT, Fl, Fl', Plain, PlainTerm]
  · have := prac_ap d
    simp [inner, sink, go, GenX.Uses, UsesT, un, instantiateF, applyF, act, openA, flipQ, Ap, Out] at this
end M2.SectionB.Hist

#print axioms M2.SectionB.Hist.ev_un
#print axioms M2.SectionB.Hist.fl_ungo
#print axioms M2.SectionB.Hist.fl_plain
#print axioms M2.SectionB.Hist.fl_push
#print axioms M2.SectionB.Hist.grow
#print axioms M2.SectionB.Hist.ev_xsteps
#print axioms M2.SectionB.Hist.inner_asteps
#print axioms M2.SectionB.Hist.pre_univ
#print axioms M2.SectionB.Hist.pre_exist
#print axioms M2.SectionB.Hist.cnt_asteps
#print axioms M2.SectionB.Hist.NearCa.steps
#print axioms M2.SectionB.Hist.NearCa.valid
#print axioms M2.SectionB.Hist.NearCa.open
#print axioms M2.SectionB.Hist.miss_ok
#print axioms M2.SectionB.Hist.NearCa.hyp
#print axioms M2.SectionB.Hist.pre_hyp
#print axioms M2.SectionB.Hist.ev_below
#print axioms M2.SectionB.Hist.NearCa.plain
#print axioms M2.SectionB.Hist.NearCa.drink
#print axioms M2.SectionB.Hist.weaken
#print axioms M2.SectionB.Hist.trace_near
#print axioms M2.SectionB.Hist.trace_fl
#print axioms M2.SectionB.Hist.free_fl
#print axioms M2.SectionB.Hist.histX_trace
#print axioms M2.SectionB.Hist.thru
#print axioms M2.SectionB.Hist.xtrace_free
#print axioms M2.SectionB.Hist.twice_fine
#print axioms M2.SectionB.Hist.twice_trace
#print axioms M2.SectionB.Hist.under2_fine
#print axioms M2.SectionB.Hist.under2_stage
#print axioms M2.SectionB.Hist.blocks_fine
#print axioms M2.SectionB.Hist.blocks_xtrace
#print axioms M2.SectionB.Hist.exs_pre
#print axioms M2.SectionB.Hist.low_of_low2
#print axioms M2.SectionB.Hist.histX_stage
#print axioms M2.SectionB.Hist.one_ok
#print axioms M2.SectionB.Hist.compare
