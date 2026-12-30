import Research.M2.HistConservative
import Research.M2.TermSpec

/-
CC-131 to CC-133, CC-135 · What brings back ∗9·21, ∗9·22, ∗9·3 and ∗9·31.
Experimental, AI-drafted, pending review by Codex. No earlier calculus is changed.

`stage_iff`   : with ∗9·1 at (∃y).elementary as well, exactly the theorems of `GTrace` with a
                prefix ∀…∀, ∀…∀∃ or ∀…∀∃∃. So ∗9·21, ∗9·22 and ∗9·3 return, ∗9·31 does not.
`histX_931`   : ∗9·31 returns, by its printed demonstration, when ∗9·03 is read with a quantified
                side formula, as lines (2) and (4) of the print read it; ∗9·1 is not used.
                `Trace` has no such step, and there ∗9·31 needs ∗9·1 at some other quantified matrix
                (`not_931_stage`, `trace_931`).
`printed_921` : lines (1)–(7) of the printed ∗9·21, and the first line that is lost.
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X
open Principia (Formula)

variable {G : Ctx} {A : F → Prop} {p q r u v w a b : F} {x y z d : Nat} {V : T → Prop} {D : Ty → T → Prop} {s s' : Action}

/-! ## Truth and names -/

theorem act_same {t : T} : ∀ {s s' : Action}, (∀ y, FV y t → s.name y = s'.name y) → (∀ i, s.idx i = s'.idx i) → act s t = act s' t := by
  induction t with
  | free y => exact fun h _ => h y rfl
  | bound i => exact fun _ k => k i
  | app f a ih jh => exact fun h k => congrArg₂ app (ih (fun y o => h y (.inl o)) k) (jh (fun y o => h y (.inr o)) k)
  | all a t ih =>
    exact fun h k => congrArg (T.all a) (ih (fun y o => congrArg liftT (h y o)) fun i => by cases i with
      | zero => rfl
      | succ i => exact congrArg liftT (k i))
/-- Truth depends on the names in the formula only. -/
theorem ev_same : ∀ {p : F} {s s' : Action}, (∀ y, Occurs y p → s.name y = s'.name y) → (∀ i, s.idx i = s'.idx i) → (ev V D s p ↔ ev V D s' p) := by
  intro p
  induction p with
  | atom t => intro s s' h k; show V _ ↔ V _; rw [act_same h k]
  | neg p ih => exact fun h k => not_congr (ih h k)
  | disj p r ih jh => exact fun h k => or_congr (ih (fun y o => h y (.inl o)) k) (jh (fun y o => h y (.inr o)) k)
  | bind q k p ih =>
    intro s s' h e
    have c : ∀ d, ∀ i, (cons d s).idx i = (cons d s').idx i := fun d i => by cases i with
      | zero => rfl
      | succ i => exact e i
    cases q with
    | univ => exact forall_congr' fun d => imp_congr_right fun _ => ih h (c d)
    | exist => exact exists_congr fun d => and_congr_right fun _ => ih h (c d)
/-- A change of names in the atoms is a change of the assignment. -/
theorem ev_ren {ρ : Action} (hD : ∀ t, D .ind t → act ρ t = t) : ∀ {p : F}, IndOnly p → ∀ {s s' : Action}, Comp s ρ s' →
    (ev (fun t => V (act ρ t)) D s p ↔ ev V D s' p) := by
  intro p
  induction p with
  | atom t => intro _ s s' h; show V _ ↔ V _; rw [comp_term h]
  | neg p ih => exact fun i _ _ h => not_congr (ih i h)
  | disj p r ih jh => exact fun i _ _ h => or_congr (ih i.1 h) (jh i.2 h)
  | bind q k p ih =>
    intro i s s' h
    have hk : k = .ind := i.1
    subst hk
    have c : ∀ d, D .ind d → Comp (cons d s) ρ (cons d s') := fun d hd => ⟨h.names, fun i => by cases i with
      | zero => exact hD d hd
      | succ i => exact h.indices i⟩
    cases q with
    | univ => exact forall_congr' fun d => imp_congr_right fun hd => ih i.2 (c d hd)
    | exist => exact exists_congr fun d => and_congr_right fun hd => ih i.2 (c d hd)
theorem pv_ren {ρ : Action} : ∀ {p : F}, Plain p → (pv (fun t => V (act ρ t)) p ↔ pv V (applyF ρ p))
  | .atom _, _ => Iff.rfl
  | .neg p, l => not_congr (pv_ren (p := p) l)
  | .disj _ _, l => or_congr (pv_ren l.1) (pv_ren l.2)
  | .bind _ _ _, l => l.elim
theorem astep_names (e : AtStep u w) (y : Nat) : Occurs y w ↔ Occurs y u := by
  induction e with
  | root e => exact expand_names e y
  | bothUniv | bothExist => exact or_congr Iff.rfl (kept (weak_tracks y) _)
  | negative _ ih => exact ih
  | left _ ih => exact or_congr ih Iff.rfl
  | right _ ih => exact or_congr Iff.rfl ih
  | binder _ ih => exact ih
/-- Steps keep truth, prefix and names. -/
theorem asteps_keep (s : ASteps u w) : pre u = pre w ∧ (∀ y, Occurs y w ↔ Occurs y u) ∧
    ∀ (V : T → Prop) (D : Ty → T → Prop), (∀ k, ∃ d, D k d) → ∀ s, ev V D s u ↔ ev V D s w := by
  induction s with
  | refl => exact ⟨rfl, fun _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩
  | step e _ ih =>
    exact ⟨(pre_step e).trans ih.1, fun y => (ih.2.1 y).trans (astep_names e y), fun V D ne s => (ev_xstep ne (.base e) s).trans (ih.2.2 V D ne s)⟩

/-- A name that is new to a formula and a list. -/
theorem fresh_list (sup : GenX.Supply G) (L : List Nat) (p : F) : ∃ z, G z = some .ind ∧ z ∉ L ∧ ¬ Occurs z p := by
  obtain ⟨z, h, f⟩ := sup (L.foldr (fun c f => disj (.atom (free c)) f) p)
  refine ⟨z, h, ?_⟩
  clear h
  induction L with
  | nil => exact ⟨List.not_mem_nil, f⟩
  | cons c L ih =>
    have := ih fun o => f (.inr o)
    refine ⟨fun m => ?_, this.2⟩
    cases m with
    | head => exact f (.inl rfl)
    | tail _ m => exact this.1 m

theorem rng_ne (d : Nat) (L : List Nat) : ∀ k, ∃ t, rng d L k t := fun _ => ⟨free d, fun _ => ⟨d, .inl rfl, rfl⟩⟩
theorem big_valid : ∀ L : List Nat, G d = some .ind → (∀ c ∈ L, G c = some .ind) → Valid G (big u d L ⇒ ex u) := by
  have one : ∀ {c}, G c = some .ind → ∀ (V : T → Prop) (D : Ty → T → Prop) (s : Action), (∀ y k, G y = some k → D k (s.name y)) → ev V D s (at' c u) → ev V D s (ex u) :=
    fun hc V D s g h => ⟨_, g _ _ hc, (ev_at _).mp h⟩
  intro L hd hL V D ne s g
  have : ev V D s (big u d L) → ev V D s (ex u) := by
    induction L with
    | nil => exact one hd V D s g
    | cons c L ih => exact fun h => h.elim (one (hL c (.head _)) V D s g) (ih fun c m => hL c (.tail _ m))
  by_cases h : ev V D s (big u d L)
  · exact .inr (this h)
  · exact .inl h
theorem occ_at (c : Nat) (h : Occurs y u) : Occurs y (at' c u) := by
  have t : ∀ {t : T} {s : Action}, (∀ y, s.name y = free y) → FV y t → FV y (act s t) := by
    intro t
    induction t with
    | free x => intro s h o; show FV y (s.name x); rw [h x]; exact o
    | bound _ => exact fun _ o => False.elim o
    | app _ _ ih jh => exact fun h o => o.imp (ih h) (jh h)
    | all _ _ ih => exact fun h o => ih (fun y => by show liftT _ = _; rw [h y]; rfl) o
  have f : ∀ {p : F} {s : Action}, (∀ y, s.name y = free y) → Occurs y p → Occurs y (applyF s p) := by
    intro p
    induction p with
    | atom _ => exact t
    | neg _ ih => exact ih
    | disj _ _ ih jh => exact fun h o => o.imp (ih h) (jh h)
    | bind _ _ _ ih => exact fun h o => ih (fun y => by show liftT _ = _; rw [h y]; rfl) o
  exact f (fun _ => rfl) h
theorem big_names (h : Occurs y u) : ∀ L, Occurs y (big u d L)
  | [] => occ_at d h
  | c :: _ => .inl (occ_at c h)

/-- An existential formula is implied by an elementary one, to which it is equal in a finite structure. -/
theorem expand1 (sup : GenX.Supply G) (hA : ∀ {u}, Plain u → A u) (hd : G d = some .ind) {L : List Nat} (hL : ∀ c ∈ L, G c = some .ind)
    (hp : Fine G p) (e : pre p = [exist]) :
    ∃ q, PF G q ∧ (∀ y, Occurs y p → Occurs y q) ∧ HTrace AtStep A G (q ⇒ p) ∧
      ∀ V : T → Prop, ev V (rng d L) ⟨free, bound⟩ p → pv V q := by
  obtain ⟨k, v, s, fv, _⟩ := fine_first hp (by rw [← pre_length, e]; exact Nat.zero_lt_one)
  have ⟨hv, ov⟩ := body_of fv
  obtain ⟨s1, s2, s3⟩ := asteps_keep s
  have s1 : k :: pre v = [exist] := s1.symm.trans e
  injection s1 with k1 k2
  subst k1
  have l : Plain v := plain_of ((pre_length v).symm.trans (by rw [k2]; rfl)) hv.good.adm
  have pb := big_pf hv l hd hL
  refine ⟨big v d L, pb, fun y o => big_names (u := v) ((s2 y).mpr o) L, ?_, fun V h => ?_⟩
  · refine hsteps (s.map .right) (hist_complete sup hA _ (big v d L ⇒ ex v) (Nat.le_refl _) (pb.1.neg.disj fv) ?_ (big_valid L hd hL))
    show low (mix ((pre (big v d L)).map flipQ) (exist :: pre v)) = true
    rw [pre_plain pb.2, k2]; rfl
  · obtain ⟨t, ht, h⟩ := (s3 V _ (rng_ne d L) _).mp h
    obtain ⟨c, m, rfl⟩ := ht rfl
    exact (pv_big d L).mpr ⟨c, m, (ev_pv (fun _ => rfl) (inst_plain l c) fun _ _ => rfl).mp ((ev_at c).mpr h)⟩

/-- The definitions hold for the instances of a formula. -/
theorem astep_apply (h : PlainAct s) (e : AtStep u w) : AtStep (applyF s u) (applyF s w) := by
  induction e generalizing s with
  | root e =>
    refine .root ?_
    cases e with
    | d01 => exact .d01
    | d02 => exact .d02
    | d03 l => simp only [applyF, shift]; rw [shift_comm]; exact .d03 (plain_sh h l)
    | d04 l => simp only [applyF, shift]; rw [shift_comm]; exact .d04 (plain_sh h l)
    | d05 l => simp only [applyF, shift]; rw [shift_comm]; exact .d05 (plain_sh h l)
    | d06 l => simp only [applyF, shift]; rw [shift_comm]; exact .d06 (plain_sh h l)
    | d07 => simp only [applyF, shift, insertOuter]; rw [shift_comm, insert_comm]; exact .d07
    | d08 => simp only [applyF, shift, insertOuter]; rw [shift_comm, insert_comm]; exact .d08
  | bothUniv => simp only [applyF, shift]; rw [insert_comm]; exact .bothUniv
  | bothExist => simp only [applyF, shift]; rw [insert_comm]; exact .bothExist
  | negative _ ih => exact .negative (ih h)
  | left _ ih => exact .left (ih h)
  | right _ ih => exact .right (ih h)
  | binder _ ih => exact .binder (ih (plainAct_under h))
theorem plainAct_close (z : Nat) : PlainAct (closeA z) :=
  ⟨fun y => by show PlainTerm (if y = z then bound 0 else free y); split <;> trivial, fun _ => trivial⟩

/-- ∗9·1 at a matrix with the prefix ∃. -/
theorem stage_ex (hz : G z = some .ind) (hu : Body G u) (e : pre u = [exist]) (h : Stage G (at' z u)) : Stage G (ex u) := by
  obtain ⟨k, v, s, gv, _⟩ := first u hu.good (by rw [← pre_length, e]; exact Nat.zero_lt_one)
  have s1 : k :: pre v = [exist] := (asteps_keep s).1.symm.trans e
  injection s1 with k1 k2
  subst k1
  have l : Plain v := plain_of ((pre_length v).symm.trans (by rw [k2]; rfl)) gv.adm
  have ap : ∀ {u w}, ASteps u w → ASteps (at' z u) (at' z w) := fun s => by
    induction s with
    | refl => exact .refl _
    | step e _ ih => exact .step (astep_apply (plainAct_open z) e) ih
  have un : ∀ {u w}, ASteps u w → Ready G u → Stage G u → Stage G w := fun s => by
    induction s with
    | refl => exact fun _ h => h
    | step e _ ih => exact fun r h => ih (step_ready e r.1 r.2) (.unfoldDef e r h)
  have bd : BodyAt G .ind (ex v) := by
    have : ∀ {u w}, ASteps u w → BodyAt G .ind u → BodyAt G .ind w := fun s => by
      induction s with
      | refl => exact id
      | step e _ ih => exact fun r => ih (step_ready e r.1 r.2)
    exact this s hu.body
  exact hsteps (s.map (f := fun b => ex b) .binder) (.detach (un (ap s) (hu.at' hz).ready h) (.pm91 (show OneEx (ex v) from l) hz bd))

/-- From φz ⊃ ψz to (∃x).φx ⊃ (∃x).ψx, for elementary φ and ψ with the prefix ∃. -/
theorem hmono (hz : G z = some .ind) (fa : ¬ Occurs z a) (fb : ¬ Occurs z b) (ha : Body G a) (hb : Body G b) (la : Plain a) (eb : pre b = [exist])
    (oa : GenX.Uses 0 a) (h : Stage G (at' z a ⇒ at' z b)) : Stage G (ex a ⇒ ex b) := by
  refine .context (.left (.root .d02)) (.context (.root .d07) ?_)
  refine hgen hz (w := ex (disj (shift (.neg a)) (insertOuter b))) (fun o => o.elim (fa ∘ occ_sh.mp) (fb ∘ occ_ins.mp)) (.inl (uses_sh (n := 0) (p := .neg a) oa)) ?_
  show Stage G (ex (disj (applyF (under (openA (free z))) (shift (.neg a))) (applyF (under (openA (free z))) (insertOuter b))))
  rw [open_sh, open_ins]
  have l1 : Plain (shift (at' z (.neg a))) := plain_sh plainAct_weak (inst_plain (u := .neg a) la z)
  refine stage_ex hz ((Body.shift (ha.neg.at' hz)).disj hb) (by show mix (pre (shift _)) (pre b) = _; rw [pre_plain l1, eb]; rfl) ?_
  show Stage G (disj (at' z (shift (at' z (.neg a)))) (at' z b))
  rw [show at' z (shift (at' z (.neg a))) = .neg (at' z a) from open_shift _ _]; exact h

/-- A valid (∃x):(∃y).elementary is a theorem of `Stage`. -/
theorem stage_two (sup : GenX.Supply G) (hw : Body G w) (ow : GenX.Uses 0 w) (e : pre w = [exist]) (h : Valid G (ex w)) : Stage G (ex w) := by
  classical
  obtain ⟨L, hL, nL⟩ := names_of G w
  obtain ⟨d, hd, _⟩ := sup w
  obtain ⟨z, hz, fL, fw⟩ := fresh_list sup (d :: L) w
  have fd : z ≠ d := fun k => fL (k ▸ .head _)
  have fL : z ∉ L := fun k => fL (.tail _ k)
  obtain ⟨q, pq, nq, iq, tq⟩ := expand1 (A := OneEx) sup oneEx_of_plain hd hL (hw.at' hz) (by rw [pre_apply]; exact e)
  let W := abstractF z q
  have eW : at' z W = q := open_close z q
  have fW : ¬ Occurs z W := fun o => ((close_names z z q).mp o).2 rfl
  have bW : Body G W := ⟨⟨close_ty hz pq.1.ready.1, close_scope z pq.1.ready.2⟩, ⟨adm_apply pq.1.good.adm (plainAct_close z), nonvac_apply pq.1.good.nonvac _, ind_apply pq.1.good.ind _⟩⟩
  have lW : Plain W := plain_sh (plainAct_close z) pq.2
  have oW : GenX.Uses 0 W := TermSpec.uses_close (y := z) (k := 0) (ite_eq_left rfl) (nq z (occurs_open ow z))
  have t : ∀ V, pv V (big W d L) := fun V => by
    obtain ⟨t, ht, h⟩ := at_model h d L V
    obtain ⟨c, m, rfl⟩ := ht rfl
    let ρ : Action := ⟨fun x => if x = z then free c else free x, bound⟩
    have eρ : applyF ρ q = at' c W := (comp_formula (s := closeA z) (d := openA (free c)) (c := ρ) ⟨fun y => by
      show act _ (if y = z then bound 0 else free y) = if y = z then free c else free y
      split <;> rfl, fun _ => rfl⟩ q).symm
    refine (pv_big d L).mpr ⟨c, m, ?_⟩
    rw [← eρ]
    refine (pv_ren pq.2).mp (tq _ ((ev_at z).mpr ?_))
    refine (ev_ren (s' := cons (free c) ⟨fun x => if x = z then free c else free x, bound⟩) ?_ hw.good.ind ⟨fun _ => rfl, fun i => ?_⟩).mpr ?_
    · intro t ht
      obtain ⟨b, m, rfl⟩ := ht rfl
      show (if b = z then free c else free b) = free b
      split
      · next k => subst k; exact absurd m fun m => m.elim fd fL
      · rfl
    · cases i with
      | zero => show (if z = z then free c else free z) = _; rw [ite_eq_left rfl]; rfl
      | succ i => rfl
    · refine (ev_same (fun y o => ?_) fun i => by cases i <;> rfl).mp h
      have ne : y ≠ z := fun k => fw (k ▸ o)
      show (asg G d L).name y = if y = z then free c else free y
      rw [ite_eq_right ne]; exact asg_fix d (.inr (nL y o))
  have h1 : Stage G (ex W) := collapse sup oneEx_of_plain hd L hL W bW lW oW t
  exact .detach h1 (hmono hz fW fw bW hw lW e oW (by rw [eW]; exact iq))

/-- **Completeness for the prefixes with at most two ∃, all after the ∀.** -/
theorem stage_complete (sup : GenX.Supply G) : ∀ n p, GenX.qc p ≤ n → Fine G p → low2 (pre p) = true → Valid G p → Stage G p := by
  intro n
  induction n with
  | zero => exact fun p h o _ t => hist_complete sup oneEx_of_plain 0 p h o (by rw [List.length_eq_zero_iff.mp ((pre_length p).trans (Nat.le_zero.mp h))]; rfl) t
  | succ n ih =>
    intro p h o g t
    rcases Nat.eq_zero_or_pos (GenX.qc p) with e | e
    · exact ih p (by omega) o g t
    obtain ⟨q, w, s, fw, c⟩ := fine_first o e
    have ⟨hw, ow⟩ := body_of fw
    obtain ⟨k1, _, k3⟩ := asteps_keep s
    have k1 : pre p = q :: pre w := k1
    have t' : Valid G (.bind q .ind w) := fun V D ne s g => (k3 V D ne s).mp (t V D ne s g)
    rw [k1] at g
    cases q with
    | univ =>
      obtain ⟨z, hz, f⟩ := sup w
      refine hsteps s (hgen hz f ow (ih _ (by rw [GenX.qc_apply]; omega) (hw.at' hz) (by rw [pre_apply]; exact g) fun V D ne s k => ?_))
      exact (ev_at z).mpr (t' V D ne s k _ (k z _ hz))
    | exist =>
      rcases low2_ex g with e | e
      · exact hist_complete sup oneEx_of_plain _ p (Nat.le_refl _) o (by rw [k1, e]; rfl) t
      · exact hsteps s (stage_two sup hw ow e t')
/-- **With ∗9·1 at (∃y).elementary as well.** -/
theorem stage_iff (sup : GenX.Supply G) (h : Fine G p) : Stage G p ↔ GTrace G p ∧ low2 (pre p) = true :=
  ⟨fun d => ⟨.base (stage_trace d), stage_low d⟩, fun d => stage_complete sup _ p (Nat.le_refl _) h d.2 (gtrace_valid d.1)⟩

section
variable (sup : GenX.Supply G) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v)
include sup hu ou lu
include hv ov lv in
/-- ∗9·21 for elementary φ, ψ. -/
theorem stage_921 : Stage G (every (u ⇒ v) ⇒ every u ⇒ every v) :=
  (stage_iff sup (by fine)).mpr ⟨.base (trace_921 sup hu hv ou ov), by simp only [pre, pre_plain lu, pre_plain lv]; rfl⟩
include hv ov lv in
/-- ∗9·22 for elementary φ, ψ. -/
theorem stage_922 : Stage G (every (u ⇒ v) ⇒ ex u ⇒ ex v) :=
  (stage_iff sup (by fine)).mpr ⟨.base (trace_922 sup hu hv ou ov), by simp only [pre, pre_plain lu, pre_plain lv]; rfl⟩
/-- ∗9·3 for elementary φ. -/
theorem stage_93 : Stage G (disj (every u) (every u) ⇒ every u) :=
  (stage_iff sup (by fine)).mpr ⟨S9Q.pm93 sup hu ou, by simp only [pre, pre_plain lu]; rfl⟩
end

/-! ## The printed demonstrations, line by line -/

/-- **∗9·21, p. 139.** Lines (1) and (2) are theorems of the restricted calculus. Line (3) is not: there
    ∗9·1 is applied to (∃y) : φx̂ ⊃ ψx̂ .⊃. φy ⊃ ψz. With that instance the printed lines follow. -/
theorem printed_921 (f g : Nat) (hf : G f.succ = some (.arr .ind .prop)) (hg : G g.succ = some (.arr .ind .prop)) (hz : G 0 = some .ind) :
    Hist G (line1 f g) ∧ Hist G (line2 f g) ∧ ¬ HistX G (line3 f g) ∧ Stage G (line3 f g) ∧ Stage G (line4 f g) ∧ Stage G (line5 f g) ∧
      Stage G (line6 f g) ∧ Stage G (line7 f g) ∧ Stage G (target f g) := by
  have bx : BodyAt G .ind (slotX f g) := pm915_open (ready4 f g hf hg : BodyAt G .ind (ex (ex (disj (shift (lhs f g)) (impliesF (phi f 0) (psi g 2)))))) (Has.var hz) True.intro
  have byS : BodyAt G .ind (slotY f g) := pm915_open bx (Has.var hz) True.intro
  have r1 : Ready G (line1 f g) := pm915_open byS (Has.var hz) True.intro
  have pl : Plain (atZ f g) := ⟨⟨True.intro, True.intro⟩, True.intro, True.intro⟩
  have h1 : Hist G (line1 f g) := .pm21 (u := atZ f g) pl ⟨r1.1.2, r1.2.2⟩
  have h2 : Hist G (line2 f g) := .detach h1 (.pm91 (u := slotY f g) ⟨pl, ⟨True.intro, True.intro⟩, True.intro, True.intro⟩ hz byS)
  have h3 : Stage G (line3 f g) := .detach (hist_stage h2) (.pm91 (u := slotX f g)
    ⟨⟨⟨True.intro, True.intro⟩, True.intro, True.intro⟩, ⟨True.intro, True.intro⟩, True.intro, True.intro⟩ hz bx)
  have h4 : Stage G (line4 f g) := .generalize hz (show Occurs 0 (line3 f g) from .inr (.inr (.inr rfl))) h3
  obtain ⟨outer, inner, s7, s6, s5⟩ := steps f g
  have h5 := HTrace.context s5 h4
  have h6 := HTrace.context s6 h5
  have h7 := HTrace.context s7 h6
  exact ⟨h1, h2, fun h => absurd (histX_cnt h) (by simp only [cnt]; decide), h3, h4, h5, h6, h7, .context outer (.context inner h7)⟩

open Scope922 in
/-- **∗9·22, p. 139**, in the same way: line (3) is the first that is lost. -/
theorem printed_922 (f g : Nat) (hf : G f.succ = some (.arr .ind .prop)) (hg : G g.succ = some (.arr .ind .prop)) (hy : G 0 = some .ind) :
    Hist G (atY f g ⇒ atY f g) ∧ Hist G (ex (bodyZ f g)) ∧ ¬ HistX G (ex (bodyX f g)) ∧ Stage G (ex (bodyX f g)) ∧ Stage G (s4 f g) ∧
      Stage G (s5 f g) ∧ Stage G (s6 f g) ∧ Stage G (s7 f g) ∧ Stage G (result f g) := by
  have t : Ready G (result f g) := (all_ready f g hf hg).1
  obtain ⟨a1, a2, a3, a4, a5⟩ := route f g
  have i := step_ready a1 t.1 t.2
  have r7 := step_ready a2 i.1 i.2
  have r6 := step_ready a3 r7.1 r7.2
  have r5 := step_ready a4 r6.1 r6.2
  have r4 : Ready G (s4 f g) := step_ready a5 r5.1 r5.2
  have body : BodyAt G .ind (ex (ex (disj (shift (lhs f g)) (impliesF (phi f 2) (psi g 0))))) := r4
  have bx : BodyAt G .ind (bodyX f g) := pm915_open body (Has.var hy) True.intro
  have bz : BodyAt G .ind (bodyZ f g) := pm915_open bx (Has.var hy) True.intro
  have r1 : Ready G (atY f g ⇒ atY f g) := pm915_open bz (Has.var hy) True.intro
  have pl : Plain (atY f g) := ⟨⟨True.intro, True.intro⟩, True.intro, True.intro⟩
  have h1 : Hist G (atY f g ⇒ atY f g) := .pm21 (u := atY f g) pl ⟨r1.1.2, r1.2.2⟩
  have h2 : Hist G (ex (bodyZ f g)) := .detach h1 (.pm91 (u := bodyZ f g) ⟨pl, ⟨True.intro, True.intro⟩, True.intro, True.intro⟩ hy bz)
  have h3 : Stage G (ex (bodyX f g)) := .detach (hist_stage h2) (.pm91 (u := bodyX f g)
    ⟨⟨⟨True.intro, True.intro⟩, True.intro, True.intro⟩, ⟨True.intro, True.intro⟩, True.intro, True.intro⟩ hy bx)
  have h4 : Stage G (s4 f g) := .generalize hy (show Occurs 0 (ex (bodyX f g)) from .inr (.inl (.inr rfl))) h3
  have h5 := HTrace.context a5 h4
  have h6 := HTrace.context a4 h5
  have h7 := HTrace.context a3 h6
  exact ⟨h1, h2, fun h => absurd (histX_cnt h) (by simp only [cnt]; decide), h3, h4, h5, h6, h7, .context a1 (.context a2 h7)⟩

/-- **∗9·31, p. 140, by the printed lines (1) to (4) and the conclusion**, φ elementary, with ∗9·1 not used at all.
    Lines (2) and (4) cite ∗9·03 with (∃z).φz as the side formula. At (4) that is a step of `XAtStep` only. -/
theorem histX_931 (sup : GenX.Supply G) (hu : Body G u) (ou : GenX.Uses 0 u) (l : Plain u) :
    (∀ x, G x = some .ind → HistX G (every (disj (shift (at' x u)) u ⇒ shift (ex u))) ∧ HistX G (ex (disj (shift (at' x u)) u) ⇒ ex u)) ∧
    HistX G (every (ex (disj (shift u) (insertOuter u)) ⇒ shift (ex u))) ∧
    HistX G (ex (ex (disj (shift u) (insertOuter u))) ⇒ ex u) ∧ HistX G (disj (ex u) (ex u) ⇒ ex u) := by
  have gen : ∀ {z w}, G z = some .ind → ¬ Occurs z w → GenX.Uses 0 w → HistX G (at' z w) → HistX G (every w) := fun {z w} hz f o h => by
    have := HTrace.generalize hz (occurs_open o z) h
    rwa [show generalizeF z .ind (at' z w) = every w from congrArg (F.bind univ .ind) (close_open_fresh f)] at this
  have l12 : ∀ x, G x = some .ind → HistX G (every (disj (shift (at' x u)) u ⇒ shift (ex u))) ∧ HistX G (ex (disj (shift (at' x u)) u) ⇒ ex u) := fun x hx => by
    obtain ⟨y, hy, f⟩ := sup (disj (at' x u) u)
    have l1 : HistX G (every (disj (shift (at' x u)) u ⇒ shift (ex u))) := by
      refine gen hy (fun o => o.elim (fun o => o.elim (fun o => f (.inl (occ_sh.mp o))) fun o => f (.inr o)) fun o => f (.inr (show Occurs y (ex u) from occ_sh.mp o))) (.inl (.inr ou)) ?_
      show HistX G (disj (.neg (disj (at' y (shift (at' x u))) (at' y u))) (at' y (shift (ex u))))
      rw [show at' y (shift (at' x u)) = at' x u from open_shift _ _, show at' y (shift (ex u)) = ex u from open_shift _ _]
      exact .pm911 ⟨hx, hy, l, hu.body, rfl, rfl⟩
    exact ⟨l1, .context (.left (.base (.root .d02))) (.context .ext03 l1)⟩
  have l3 : HistX G (every (ex (disj (shift u) (insertOuter u)) ⇒ shift (ex u))) := by
    obtain ⟨x, hx, f⟩ := sup u
    refine gen hx (fun o => o.elim (fun o => o.elim (f ∘ occ_sh.mp) (f ∘ occ_ins.mp)) (fun o => f (show Occurs x (ex u) from occ_sh.mp o))) (.inl (.inl (uses_sh ou))) ?_
    show HistX G (disj (.neg (ex (disj (applyF (under (openA (free x))) (shift u)) (applyF (under (openA (free x))) (insertOuter u))))) (at' x (shift (ex u))))
    rw [open_sh, open_ins, show at' x (shift (ex u)) = ex u from open_shift _ _]
    exact (l12 x hx).2
  have l4 : HistX G (ex (ex (disj (shift u) (insertOuter u))) ⇒ ex u) := .context (.left (.base (.root .d02))) (.context .ext03 l3)
  exact ⟨l12, l3, l4, .context (.left (.negative .ext05)) (.context (.left (.negative (.binder .ext06))) l4)⟩
/-- ∗10·52 for elementary φ and p is a theorem of `HistX`, though not of `Stage` (`t10_52`): the
    existential quantifier can be drawn out last when the scope definitions take any side formula. -/
theorem histX_1052 (sup : GenX.Supply G) (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) (lp : Plain p) (lu : Plain u) :
    HistX G (ex u ⇒ (every (u ⇒ shift p) ⇔ p)) := by
  have gen : ∀ {z w}, G z = some .ind → ¬ Occurs z w → GenX.Uses 0 w → HistX G (at' z w) → HistX G (every w) := fun {z w} hz f o h => by
    have := HTrace.generalize hz (occurs_open o z) h
    rwa [show generalizeF z .ind (at' z w) = every w from congrArg (F.bind univ .ind) (close_open_fresh f)] at this
  have pp : PF G p := ⟨hp, lp⟩
  let L : F := .neg (disj (.neg (u ⇒ shift p)) (shift p))
  let R : F := .neg (disj (shift (.neg p)) (u ⇒ shift p))
  -- both names chosen: ∗9·1 at an elementary matrix
  have core : ∀ x y, G x = some .ind → G y = some .ind → HistX G (disj (.neg (at' x u)) (.neg (disj (every L) (at' y R)))) := fun x y hx hy => by
    have px := pf_at hu lu hx
    have py := pf_at hu lu hy
    let W : F := disj (shift (.neg (at' x u))) (.neg (disj L (shift (at' y R))))
    have pR : PF G (at' y R) := by
      show PF G (.neg (disj (at' y (shift (.neg p))) (at' y u ⇒ at' y (shift p))))
      rw [show at' y (shift (.neg p)) = .neg p from open_shift _ _, show at' y (shift p) = p from open_shift _ _]
      exact (pp.neg.disj (py.neg.disj pp)).neg
    have bp := Body.shift hp
    have bW : Body G W := (Body.shift px.neg.1).disj (((((hu.neg.disj bp).neg.disj bp).neg).disj (Body.shift pR.1)).neg)
    have lW : Plain W := ⟨plain_sh plainAct_weak px.neg.2, ⟨⟨⟨lu, plain_sh plainAct_weak lp⟩, plain_sh plainAct_weak lp⟩, plain_sh plainAct_weak pR.2⟩⟩
    have e : at' x W = disj (.neg (at' x u)) (.neg (disj (.neg (disj (.neg (at' x u ⇒ p)) p)) (.neg (disj (.neg p) (at' y u ⇒ p))))) := by
      show disj (at' x (shift (.neg (at' x u)))) (.neg (disj (.neg (disj (.neg (at' x u ⇒ at' x (shift p))) (at' x (shift p)))) (at' x (shift (at' y R))))) = _
      rw [show at' x (shift (.neg (at' x u))) = .neg (at' x u) from open_shift _ _, show at' x (shift p) = p from open_shift _ _,
        show at' x (shift (at' y R)) = at' y R from open_shift _ _]
      show disj _ (.neg (disj _ (.neg (disj (at' y (shift (.neg p))) (at' y u ⇒ at' y (shift p)))))) = _
      rw [show at' y (shift (.neg p)) = .neg p from open_shift _ _, show at' y (shift p) = p from open_shift _ _]
    have t : HistX G (at' x W) := hist_histX (taut (pf_at bW lW hx) fun V => by rw [e]; simp only [pv]; exact Classical.byContradiction (by grind))
    exact .context (.right (.negative .ext03)) (.context (.right (.base (.root .d01))) (.context .ext06 (.detach t (.pm91 lW hx bW.body))))
  have second : ∀ y, G y = some .ind → HistX G (disj (every (.neg u)) (.neg (disj (every L) (at' y R)))) := fun y hy => by
    obtain ⟨x, hx, f⟩ := sup (disj (.neg u) (shift (.neg (disj (every L) (at' y R)))))
    refine .context .ext03 (gen hx f (.inl ou) ?_)
    show HistX G (disj (.neg (at' x u)) (at' x (shift (.neg (disj (every L) (at' y R))))))
    rw [show at' x (shift (.neg (disj (every L) (at' y R)))) = _ from open_shift _ _]
    exact core x y hx hy
  obtain ⟨y, hy, f⟩ := sup (disj (shift (every (.neg u))) (.neg (disj (shift (every L)) R)))
  have all : HistX G (disj (every (.neg u)) (every (.neg (disj (shift (every L)) R)))) := by
    refine .context .ext04 (gen hy f (.inr (.inr (.inr (.inl ou)))) ?_)
    show HistX G (disj (at' y (shift (every (.neg u)))) (.neg (disj (at' y (shift (every L))) (at' y R))))
    rw [show at' y (shift (every (.neg u))) = _ from open_shift _ _, show at' y (shift (every L)) = _ from open_shift _ _]
    exact second y hy
  -- the definitions, from the statement inwards
  refine .context (.left (.base (.root .d02))) ?_
  refine .context (.right (.negative (.left (.negative (.left (.base (.root .d01))))))) ?_
  refine .context (.right (.negative (.left (.negative .ext05)))) ?_
  refine .context (.right (.negative (.left (.base (.root .d02))))) ?_
  refine .context (.right (.negative (.right (.negative .ext04)))) ?_
  refine .context (.right (.negative (.right (.base (.root .d01))))) ?_
  refine .context (.right (.negative .ext06)) ?_
  exact .context (.right (.base (.root .d02))) all
end M2.SectionB.Hist

#print axioms M2.SectionB.Hist.act_same
#print axioms M2.SectionB.Hist.ev_same
#print axioms M2.SectionB.Hist.ev_ren
#print axioms M2.SectionB.Hist.pv_ren
#print axioms M2.SectionB.Hist.astep_names
#print axioms M2.SectionB.Hist.asteps_keep
#print axioms M2.SectionB.Hist.fresh_list
#print axioms M2.SectionB.Hist.rng_ne
#print axioms M2.SectionB.Hist.big_valid
#print axioms M2.SectionB.Hist.occ_at
#print axioms M2.SectionB.Hist.big_names
#print axioms M2.SectionB.Hist.expand1
#print axioms M2.SectionB.Hist.astep_apply
#print axioms M2.SectionB.Hist.plainAct_close
#print axioms M2.SectionB.Hist.stage_ex
#print axioms M2.SectionB.Hist.hmono
#print axioms M2.SectionB.Hist.stage_two
#print axioms M2.SectionB.Hist.stage_complete
#print axioms M2.SectionB.Hist.stage_iff
#print axioms M2.SectionB.Hist.stage_921
#print axioms M2.SectionB.Hist.stage_922
#print axioms M2.SectionB.Hist.stage_93
#print axioms M2.SectionB.Hist.printed_921
#print axioms M2.SectionB.Hist.printed_922
#print axioms M2.SectionB.Hist.histX_931
#print axioms M2.SectionB.Hist.histX_1052
