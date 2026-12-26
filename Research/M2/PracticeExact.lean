import Research.M2.Practice

/-
CC-151, CC-157 · What `Prac` proves.
Experimental, AI-drafted, pending review by Codex. No calculus is changed.

`prac_iff` : an admissible formula in whose pushed-in form every quantifier that comes out as ∃ stands before an
elementary matrix is a theorem of `Prac` iff it is valid. Together with `prac_ap` this decides every entry of
the table of ∗9 to ∗11. Between the two conditions a gap is left: an ∃ over a part with a quantifier of its own.

The proof replaces the last ∃ by a finite disjunction of instances (`Rel`), and leads back by ∗9·1, with the
other ∃ kept as first-order parts of the function (`rel_prac`).
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X

variable {G : Ctx} {A : F → Prop} {p q r u v w a b l : F} {x y z n d : Nat} {k : Ty} {s : Action} {c : Q} {L : List Nat} {t : Bool}

/-- Every quantifier comes out as ∃ (as ∀, for t = false) and stands before an elementary matrix. -/
def FE : Bool → F → Prop
  | _, .atom _ => True
  | t, .neg p => FE (!t) p
  | t, .disj p r => FE t p ∧ FE t r
  | true, .bind .exist _ p => Plain p
  | false, .bind .univ _ p => Plain p
  | _, .bind _ _ _ => False
theorem fe_plain : ∀ {p : F} {t}, Plain p → FE t p
  | .atom _, _, _ => trivial
  | .neg p, _, h => fe_plain (p := p) h
  | .disj _ _, _, h => ⟨fe_plain h.1, fe_plain h.2⟩
  | .bind _ _ _, _, h => h.elim
theorem fe_flat : ∀ {p : F} {t}, FE t p → Flat p
  | .atom _, _, _ => trivial
  | .neg p, _, h => fe_flat (p := p) h
  | .disj _ _, _, h => ⟨fe_flat h.1, fe_flat h.2⟩
  | .bind .exist _ _, true, h => h
  | .bind .univ _ _, false, h => h
  | .bind .exist _ _, false, h => h.elim
  | .bind .univ _ _, true, h => h.elim
theorem fe_apply {s : Action} (hs : PlainAct s) : ∀ {p : F} {t}, FE t p → FE t (applyF s p)
  | .atom _, _, _ => trivial
  | .neg p, _, h => fe_apply hs (p := p) h
  | .disj _ _, _, h => ⟨fe_apply hs h.1, fe_apply hs h.2⟩
  | .bind .exist _ _, true, h => plain_sh (plainAct_under hs) h
  | .bind .univ _ _, false, h => plain_sh (plainAct_under hs) h
  | .bind .exist _ _, false, h => h.elim
  | .bind .univ _ _, true, h => h.elim

/-- The quantifier that the polarity t asks for. -/
def qu : Bool → Q | true => .exist | false => .univ
theorem e_neg (a : F) (h : ESteps p (.bind (qu t) k a)) : ESteps (.neg p) (.bind (qu (!t)) k (.neg a)) := by
  cases t with
  | true => exact h.neg.tail .d02
  | false => exact h.neg.tail .d01
theorem e_left (r : F) (h : ESteps p (.bind (qu t) k a)) : ESteps (disj p r) (.bind (qu t) k (disj a (shift r))) := by
  cases t with
  | true => exact (h.left _).tail .e05
  | false => exact (h.left _).tail .e03
theorem e_right (r : F) (h : ESteps p (.bind (qu t) k a)) : ESteps (disj r p) (.bind (qu t) k (disj (shift r) a)) := by
  cases t with
  | true => exact (h.right _).tail .e06
  | false => exact (h.right _).tail .e04

theorem at_sh (z : Nat) (r : F) : at' z (shift r) = r := open_shift _ _
/-- A quantifier of such a formula can be brought to the front, and its variable stays outside the others. -/
theorem fe_pull : ∀ {p : F} {t}, FE t p → IndOnly p → 0 < GenX.qc p → ∃ w, ESteps p (.bind (qu t) .ind w) ∧ Out 0 w ∧ FE t w
  | .atom _, _, _, _, h => absurd h (Nat.lt_irrefl 0)
  | .neg p, t, f, i, h => by
    obtain ⟨w, e, o, g⟩ := fe_pull (p := p) f i h
    refine ⟨.neg w, ?_, o, by cases t <;> exact g⟩
    have := e_neg _ e
    rwa [Bool.not_not] at this
  | .disj p r, t, f, i, h => by
    by_cases k : 0 < GenX.qc p
    · obtain ⟨w, e, o, g⟩ := fe_pull f.1 i.1 k
      exact ⟨_, e_left r e, ⟨o, out_idle _ (not_uses_shift r)⟩, g, fe_apply plainAct_weak f.2⟩
    · obtain ⟨w, e, o, g⟩ := fe_pull f.2 i.2 (by simp only [GenX.qc] at h; omega)
      exact ⟨_, e_right p e, ⟨out_idle _ (not_uses_shift p), o⟩, fe_apply plainAct_weak f.1, g⟩
  | .bind .exist _ p, true, f, i, _ => by cases i.1; exact ⟨p, .refl _, out_plain f, fe_plain f⟩
  | .bind .univ _ p, false, f, i, _ => by cases i.1; exact ⟨p, .refl _, out_plain f, fe_plain f⟩
  | .bind .exist _ _, false, f, _, _ => f.elim
  | .bind .univ _ _, true, f, _, _ => f.elim

/-- a comes from b when the last quantifier is replaced by its instances at the names of a list. -/
inductive Rel (d : Nat) (L : List Nat) : Bool → F → F → Prop where
  | ex {u : F} : Plain u → Rel d L true (big u d L) (ex u)
  | all {u : F} : Plain u → Rel d L false (.neg (big (.neg u) d L)) (every u)
  | neg {t : Bool} {a b : F} : Rel d L (!t) a b → Rel d L t (.neg a) (.neg b)
  | left {t : Bool} {a b r : F} : Plain r → Rel d L t a b → Rel d L t (disj a r) (disj b r)
  | right {t : Bool} {a b l : F} : FE t l → Rel d L t a b → Rel d L t (disj l a) (disj l b)

theorem big_plain (h : Plain u) : ∀ L, Plain (big u d L)
  | [] => inst_plain h d
  | c :: L => ⟨inst_plain h c, big_plain h L⟩
theorem qc_plain : ∀ {p : F}, Plain p → GenX.qc p = 0
  | .atom _, _ => rfl
  | .neg p, h => qc_plain (p := p) h
  | .disj p r, h => by show GenX.qc p + GenX.qc r = 0; rw [qc_plain h.1, qc_plain h.2]
  | .bind _ _ _, h => h.elim
theorem rel_spec (h : Rel d L t a b) : FE t a ∧ FE t b ∧ GenX.qc b = GenX.qc a + 1 := by
  induction h with
  | ex h => exact ⟨fe_plain (big_plain h L), h, by rw [qc_plain (big_plain h L)]; show GenX.qc _ + 1 = _; rw [qc_plain h]⟩
  | @all u h =>
    have l : Plain (big (.neg u) d L) := big_plain (u := .neg u) h L
    exact ⟨fe_plain (p := .neg (big (.neg u) d L)) l, h, by show GenX.qc u + 1 = GenX.qc (big (.neg u) d L) + 1; rw [qc_plain h, qc_plain l]⟩
  | neg _ ih => exact ih
  | left h _ ih => exact ⟨⟨ih.1, fe_plain h⟩, ⟨ih.2.1, fe_plain h⟩, by simp only [GenX.qc]; omega⟩
  | right h _ ih => exact ⟨⟨h, ih.1⟩, ⟨h, ih.2.1⟩, by simp only [GenX.qc]; omega⟩
theorem fine_l (o : Fine G (disj p r)) : Fine G p := ⟨⟨o.ready.1.1, o.ready.2.1⟩, o.good.adm.1, o.good.nonvac.1, o.good.ind.1⟩
theorem fine_r (o : Fine G (disj p r)) : Fine G r := ⟨⟨o.ready.1.2, o.ready.2.2⟩, o.good.adm.2, o.good.nonvac.2, o.good.ind.2⟩
theorem rel_fine (hd : G d = some .ind) (hL : ∀ c ∈ L, G c = some .ind) (h : Rel d L t a b) (o : Fine G b) : Fine G a := by
  induction h with
  | ex h => exact (big_pf (body_of o).1 h hd hL).1
  | @all u h => exact (big_pf (u := .neg u) (body_of o).1.neg h hd hL).1.neg
  | neg _ ih => exact (ih ⟨o.ready, o.good.adm, o.good.nonvac, o.good.ind⟩).neg
  | left _ _ ih =>
    have o1 := fine_l o; have o2 := fine_r o
    exact (ih o1).disj o2
  | right _ _ ih =>
    have o1 := fine_l o; have o2 := fine_r o
    exact o1.disj (ih o2)
/-- There is such an a, whenever there is a quantifier. -/
theorem rel_exists (d : Nat) (L : List Nat) : ∀ {b : F} {t}, FE t b → Good b → 0 < GenX.qc b → ∃ a, Rel d L t a b
  | .atom _, _, _, _, h => absurd h (Nat.lt_irrefl 0)
  | .neg p, _, f, m, h => by obtain ⟨a, r⟩ := rel_exists d L (b := p) f ⟨m.adm, m.nonvac, m.ind⟩ h; exact ⟨_, .neg r⟩
  | .disj p r, t, f, m, h => by
    by_cases k : 0 < GenX.qc r
    · obtain ⟨a, r⟩ := rel_exists d L f.2 ⟨m.adm.2, m.nonvac.2, m.ind.2⟩ k; exact ⟨_, .right f.1 r⟩
    · obtain ⟨a, r⟩ := rel_exists d L f.1 ⟨m.adm.1, m.nonvac.1, m.ind.1⟩ (by simp only [GenX.qc] at h; omega)
      exact ⟨_, .left (plain_of (by omega) m.adm.2) r⟩
  | .bind .exist k p, true, f, m, _ => by cases m.ind.1; exact ⟨_, .ex f⟩
  | .bind .univ k p, false, f, m, _ => by cases m.ind.1; exact ⟨_, .all f⟩
  | .bind .exist _ _, false, f, _, _ => f.elim
  | .bind .univ _ _, true, f, _, _ => f.elim

/-! ## Truth -/

variable {V : T → Prop} {D D' : Ty → T → Prop}
theorem ev_big : ∀ L, ev V D s (big u d L) ↔ ∃ c, (c = d ∨ c ∈ L) ∧ ev V D (cons (s.name c) s) u
  | [] => (ev_at d).trans ⟨fun h => ⟨d, .inl rfl, h⟩, fun ⟨c, m, h⟩ => by
      rcases m with rfl | m
      · exact h
      · exact absurd m List.not_mem_nil⟩
  | c :: L => by
    refine (or_congr (ev_at c) (ev_big L)).trans ⟨?_, ?_⟩
    · rintro (h | ⟨e, m, h⟩)
      · exact ⟨c, .inr (.head _), h⟩
      · exact ⟨e, m.imp_right (.tail _), h⟩
    · rintro ⟨e, m | m, h⟩
      · exact .inr ⟨e, .inl m, h⟩
      · cases m with
        | head => exact .inl h
        | tail _ m => exact .inr ⟨e, .inr m, h⟩
/-- A larger range keeps what is ∃, and a smaller one what is ∀. -/
theorem fe_mono (sub : ∀ k e, D' k e → D k e) : ∀ {p : F} {t}, FE t p → ∀ s, (t = true → ev V D' s p → ev V D s p) ∧ (t = false → ev V D s p → ev V D' s p)
  | .atom _, _, _, _ => ⟨fun _ => id, fun _ => id⟩
  | .neg p, t, f, s => by
    have := fe_mono sub (p := p) f s
    cases t with
    | true => exact ⟨fun _ h k => h (this.2 rfl k), fun e => by cases e⟩
    | false => exact ⟨fun e => (by cases e), fun _ h k => h (this.1 rfl k)⟩
  | .disj p r, _, f, s => ⟨fun e h => h.imp ((fe_mono sub f.1 s).1 e) ((fe_mono sub f.2 s).1 e), fun e h => h.imp ((fe_mono sub f.1 s).2 e) ((fe_mono sub f.2 s).2 e)⟩
  | .bind .exist _ p, true, f, s => ⟨fun _ ⟨e, m, h⟩ => ⟨e, sub _ _ m, (fe_mono sub (fe_plain (t := true) f) _).1 rfl h⟩, fun e => by cases e⟩
  | .bind .univ _ p, false, f, s => ⟨fun e => (by cases e), fun _ h e m => (fe_mono sub (fe_plain (t := false) f) _).2 rfl (h e (sub _ _ m))⟩
  | .bind .exist _ _, false, f, _ => f.elim
  | .bind .univ _ _, true, f, _ => f.elim
/-- The instances imply the quantified formula. -/
theorem rel_up (h : Rel d L t a b) (m : ∀ c, (c = d ∨ c ∈ L) → D .ind (s.name c)) : (t = true → ev V D s a → ev V D s b) ∧ (t = false → ev V D s b → ev V D s a) := by
  induction h with
  | ex _ =>
    refine ⟨fun _ h => ?_, fun e => by cases e⟩
    obtain ⟨c, i, h⟩ := (ev_big L).mp h
    exact ⟨_, m c i, h⟩
  | all _ =>
    refine ⟨fun e => (by cases e), fun _ h k => ?_⟩
    obtain ⟨c, i, n⟩ := (ev_big L).mp k
    exact n (h _ (m c i))
  | @neg t _ _ _ ih =>
    cases t with
    | true => exact ⟨fun _ h k => h (ih.2 rfl k), fun e => by cases e⟩
    | false => exact ⟨fun e => (by cases e), fun _ h k => h (ih.1 rfl k)⟩
  | left _ _ ih => exact ⟨fun e => Or.imp_left (ih.1 e), fun e => Or.imp_left (ih.2 e)⟩
  | right _ _ ih => exact ⟨fun e => Or.imp_right (ih.1 e), fun e => Or.imp_right (ih.2 e)⟩
/-- Where the names of the list are the whole range, the quantified formula implies the instances. -/
theorem rel_down (sub : ∀ k e, D' k e → D k e) (all : ∀ e, D' .ind e → ∃ c, (c = d ∨ c ∈ L) ∧ e = s.name c) (h : Rel d L t a b) :
    (t = true → ev V D' s b → ev V D s a) ∧ (t = false → ev V D s a → ev V D' s b) := by
  induction h with
  | ex l =>
    refine ⟨fun _ ⟨e, i, h⟩ => ?_, fun e => by cases e⟩
    obtain ⟨c, j, rfl⟩ := all e i
    exact (ev_big L).mpr ⟨c, j, (fe_mono sub (fe_plain (t := true) l) _).1 rfl h⟩
  | all l =>
    refine ⟨fun e => (by cases e), fun _ h e i => ?_⟩
    obtain ⟨c, j, rfl⟩ := all e i
    exact (fe_mono sub (fe_plain (t := false) l) _).2 rfl (Classical.byContradiction fun n => h ((ev_big L).mpr ⟨c, j, n⟩))
  | @neg t _ _ _ ih =>
    cases t with
    | true => exact ⟨fun _ h k => h (ih.2 rfl k), fun e => by cases e⟩
    | false => exact ⟨fun e => (by cases e), fun _ h k => h (ih.1 rfl k)⟩
  | left l _ ih => exact ⟨fun e => Or.imp (ih.1 e) ((fe_mono sub (fe_plain l) _).1 e), fun e => Or.imp (ih.2 e) ((fe_mono sub (fe_plain l) _).2 e)⟩
  | right l _ ih => exact ⟨fun e => Or.imp ((fe_mono sub l _).1 e) (ih.1 e), fun e => Or.imp ((fe_mono sub l _).2 e) (ih.2 e)⟩
/-- **If the formula is valid, so are the instances at its own names and one more.** -/
theorem rel_valid (hd : G d = some .ind) (nL : ∀ c, Occurs c b → G c = some .ind → c ∈ L)
    (h : Rel d L true a b) (v : Valid G b) : Valid G a := by
  classical
  intro V D ne s g
  let s' : Action := ⟨fun y => if G y = some .ind ∧ ¬ (y = d ∨ y ∈ L) then s.name d else s.name y, s.idx⟩
  let D' : Ty → T → Prop := fun k e => D k e ∧ (k = .ind → ∃ c, (c = d ∨ c ∈ L) ∧ e = s.name c)
  have n1 : ∀ {y}, G y = some .ind ∧ ¬ (y = d ∨ y ∈ L) → s'.name y = s.name d := fun c => ite_eq_left c
  have n2 : ∀ {y}, ¬ (G y = some .ind ∧ ¬ (y = d ∨ y ∈ L)) → s'.name y = s.name y := fun c => ite_eq_right c
  have g' : ∀ y k, G y = some k → D' k (s'.name y) := fun y k hy => by
    by_cases c : G y = some .ind ∧ ¬ (y = d ∨ y ∈ L)
    · have e : k = .ind := Option.some.inj (hy.symm.trans c.1)
      subst e
      rw [n1 c]; exact ⟨g d _ hd, fun _ => ⟨d, .inl rfl, rfl⟩⟩
    · rw [n2 c]; exact ⟨g y _ hy, fun e => ⟨y, Classical.byContradiction fun n => c ⟨e ▸ hy, n⟩, rfl⟩⟩
  have ne' : ∀ k, ∃ e, D' k e := fun k => by
    by_cases e : k = .ind
    · subst e; exact ⟨_, g d _ hd, fun _ => ⟨d, .inl rfl, rfl⟩⟩
    · obtain ⟨x, h⟩ := ne k; exact ⟨x, h, fun i => absurd i e⟩
  have t : ev V D' s b := (ev_same (fun y o => n2 fun c => c.2 (.inr (nL y o c.1))) fun _ => rfl).mp (v V D' ne' s' g')
  exact (rel_down (fun _ _ h => h.1) (fun e h => h.2 rfl) h).1 rfl t

/-! ## Back to the quantified formula -/

/-- The first quantifier of both comes to the front of both. -/
theorem rel_pull (h : Rel d L t a b) (i : IndOnly b) (c : 0 < GenX.qc a) (ia : IndOnly a) :
    ∃ a' b', ESteps a (.bind (qu t) .ind a') ∧ ESteps b (.bind (qu t) .ind b') ∧ Out 0 b' ∧ Flat b' ∧ ∀ z, Rel d L t (at' z a') (at' z b') := by
  induction h with
  | ex h => exact absurd c (by rw [qc_plain (big_plain h L)]; exact Nat.lt_irrefl 0)
  | @all u h =>
    have : GenX.qc (big (.neg u) d L) = 0 := qc_plain (big_plain (u := .neg u) h L)
    exact absurd c (by show ¬ 0 < GenX.qc (big (.neg u) d L); omega)
  | @neg t _ _ _ ih =>
    obtain ⟨a', b', e1, e2, o, fb, r⟩ := ih i c ia
    refine ⟨.neg a', .neg b', ?_, ?_, o, fb, fun z => .neg (r z)⟩
    · have := e_neg _ e1; rwa [Bool.not_not] at this
    · have := e_neg _ e2; rwa [Bool.not_not] at this
  | @left t a b r l _ ih =>
    obtain ⟨a', b', e1, e2, o, fb, k⟩ := ih i.1 (by have := qc_plain l; simp only [GenX.qc] at c; omega) ia.1
    refine ⟨_, _, e_left r e1, e_left r e2, ⟨o, out_idle _ (not_uses_shift r)⟩, ⟨fb, flat_apply plainAct_weak (flat_plain l)⟩, fun z => ?_⟩
    show Rel d L t (disj (at' z a') (at' z (shift r))) (disj (at' z b') (at' z (shift r)))
    rw [at_sh]; exact .left l (k z)
  | @right t a b l f h ih =>
    by_cases k : 0 < GenX.qc l
    · obtain ⟨w, e, o, g⟩ := fe_pull f i.1 k
      refine ⟨_, _, e_left a e, e_left b e, ⟨o, out_idle _ (not_uses_shift b)⟩, ⟨fe_flat g, flat_apply plainAct_weak (fe_flat (rel_spec h).2.1)⟩, fun z => ?_⟩
      show Rel d L t (disj (at' z w) (at' z (shift a))) (disj (at' z w) (at' z (shift b)))
      rw [at_sh, at_sh]; exact .right (fe_apply (plainAct_open z) g) h
    · obtain ⟨a', b', e1, e2, o, fb, r⟩ := ih i.2 (by simp only [GenX.qc] at c; omega) ia.2
      refine ⟨_, _, e_right l e1, e_right l e2, ⟨out_idle _ (not_uses_shift l), o⟩, ⟨flat_apply plainAct_weak (fe_flat f), fb⟩, fun z => ?_⟩
      show Rel d L t (disj (at' z (shift l)) (at' z a')) (disj (at' z (shift l)) (at' z b'))
      rw [at_sh]; exact .right f (r z)

theorem fe_free : ∀ {p : F} {t}, FE t p → (t = true → Free p ∧ (cnt p).2 = 0) ∧ (t = false → Free' p ∧ (cnt p).1 = 0)
  | .atom _, _, _ => ⟨fun _ => ⟨trivial, rfl⟩, fun _ => ⟨trivial, rfl⟩⟩
  | .neg p, t, f => by
    have := fe_free (p := p) f
    cases t with
    | true => exact ⟨fun _ => this.2 rfl, fun e => by cases e⟩
    | false => exact ⟨fun e => (by cases e), fun _ => this.1 rfl⟩
  | .disj _ _, _, f => ⟨fun e => ⟨⟨((fe_free f.1).1 e).1, ((fe_free f.2).1 e).1⟩, by simp only [cnt, ((fe_free f.1).1 e).2, ((fe_free f.2).1 e).2]⟩,
      fun e => ⟨⟨((fe_free f.1).2 e).1, ((fe_free f.2).2 e).1⟩, by simp only [cnt, ((fe_free f.1).2 e).2, ((fe_free f.2).2 e).2]⟩⟩
  | .bind .exist _ _, true, f => ⟨fun _ => by simp only [Free, cnt, cnt_plain f]; exact ⟨⟨trivial, (free_plain f).1⟩, trivial⟩, fun e => by cases e⟩
  | .bind .univ _ _, false, f => ⟨fun e => (by cases e), fun _ => by simp only [Free', cnt, cnt_plain f]; exact ⟨⟨trivial, (free_plain f).2⟩, trivial⟩⟩
  | .bind .exist _ _, false, f => f.elim
  | .bind .univ _ _, true, f => f.elim
/-- A theorem of `Prac` and of `XTrace`. -/
structure PX (G : Ctx) (p : F) : Prop where
  prac : Prac G p
  x : XTrace G p
theorem PX.context (e : XAtStep u w) (h : PX G w) : PX G u := ⟨.context e h.1, .context e h.2⟩
theorem PX.detach (h : PX G u) (k : PX G (u ⇒ w)) : PX G w := ⟨.detach h.1 k.1, .detach h.2 k.2⟩
theorem PX.generalize (hz : G z = some k) (o : Occurs z u) (h : PX G u) : PX G (generalizeF z k u) := ⟨.generalize hz o h.1, .generalize hz o h.2⟩
theorem prac_steps (s : XSteps u w) (h : PX G w) : PX G u := by
  induction s with
  | refl => exact h
  | step e _ ih => exact .context e (ih h)
theorem xsteps_map {f : F → F} (hf : ∀ {u w}, XAtStep u w → XAtStep (f u) (f w)) (s : XSteps u w) : XSteps (f u) (f w) := by
  induction s with
  | refl => exact .refl _
  | step e _ ih => exact .step (hf e) ih

/-- **The instances imply the quantified formula in `Prac`.** One use of ∗9·1 for each other quantifier. -/
theorem rel_prac (sup : GenX.Supply G) (hd : G d = some .ind) (hL : ∀ c ∈ L, G c = some .ind) :
    ∀ n a b, GenX.qc a ≤ n → Rel d L true a b → Fine G a → Fine G b → PX G (a ⇒ b) := by
  intro n
  induction n with
  | zero =>
    intro a b h r oa ob
    obtain ⟨fa, fb, e⟩ := rel_spec r
    have la := plain_of (Nat.le_zero.mp h) oa.good.adm
    have c := cnt_qc b
    have kb := (fe_free fb).1 rfl
    refine (fun h => (⟨histX_prac h.1, h.2⟩ : PX G _)) (histX_of_free sup _ _ (Nat.le_refl _) (oa.neg.disj ob) ?_ ⟨(free_plain la).2, kb.1⟩ fun V D ne s g => ?_)
    · simp only [cnt, cnt_plain la]; omega
    · by_cases k : ev V D s a
      · exact .inr ((rel_up r (fun c m => g c _ (m.elim (· ▸ hd) (hL c)))).1 rfl k)
      · exact .inl k
  | succ n ih =>
    intro a b h r oa ob
    by_cases c : 0 < GenX.qc a
    · obtain ⟨a', b', e1, e2, o, fl, k⟩ := rel_pull r ob.good.ind c oa.good.ind
      have e1 : ESteps a (ex a') := e1
      have e2 : ESteps b (ex b') := e2
      obtain ⟨ra, ga, qa⟩ := esteps_all e1 oa.ready oa.good
      obtain ⟨rb, gb, _⟩ := esteps_all e2 ob.ready ob.good
      have qa : GenX.qc a' + 1 = GenX.qc a := qa
      have ⟨ba, ua⟩ := body_of (⟨ra, ga⟩ : Fine G (ex a'))
      have ⟨bb, ub⟩ := body_of (⟨rb, gb⟩ : Fine G (ex b'))
      obtain ⟨z, hz, nz⟩ := sup (a' ⇒ shift (ex b'))
      have d1 := ih _ _ (by rw [GenX.qc_apply]; omega) (k z) (ba.at' hz) (bb.at' hz)
      -- ∗9·1 at a'z ⊃ b'x̂
      let U : F := shift (at' z a') ⇒ b'
      have eU : at' z U = (at' z a' ⇒ at' z b') := by
        show disj (.neg (at' z (shift (at' z a')))) (at' z b') = _; rw [at_sh]
      have aU : Apt U := ⟨U, .refl _, ⟨out_idle _ (not_uses_shift (at' z a')), o⟩, flat_apply plainAct_weak (fe_flat (rel_spec (k z)).1), fl⟩
      have bU : BodyAt G .ind U := ((Body.shift (ba.at' hz)).neg.disj bb).body
      have d1 : PX G (at' z U) := by rw [eU]; exact d1
      have d2 : PX G (ex U) := d1.detach ⟨.pm91 aU hz bU, .base (.pm91 hz bU)⟩
      have d3 : PX G (at' z (a' ⇒ shift (ex b'))) := by
        show PX G (disj (.neg (at' z a')) (at' z (shift (ex b'))))
        rw [at_sh]; exact .context (.ext06 (r := .neg (at' z a'))) d2
      have d4 := PX.generalize hz (occurs_open (W := a' ⇒ shift (ex b')) (.inl ua) z) d3
      rw [show generalizeF z .ind (at' z (a' ⇒ shift (ex b'))) = every (a' ⇒ shift (ex b')) from congrArg (F.bind univ .ind) (close_open_fresh nz)] at d4
      have d5 : PX G (ex a' ⇒ ex b') := .context (.left (.base (.root .d02))) (.context .ext03 d4)
      exact prac_steps (xsteps_map (f := fun q => disj (.neg q) b) (fun e => .left (.negative e)) e1.toX)
        (prac_steps (xsteps_map (f := fun q => disj (.neg (ex a')) q) .right e2.toX) d5)
    · exact ih a b (by omega) r oa ob

/-! ## Formulas with ∀ too -/

mutual
/-- Every quantifier that comes out as ∃ stands before an elementary matrix. -/
def Fl : F → Prop
  | .atom _ => True
  | .neg p => Fl' p
  | .disj p r => Fl p ∧ Fl r
  | .bind .exist _ p => Plain p
  | .bind .univ _ p => Fl p
/-- The same for the negation of the formula. -/
def Fl' : F → Prop
  | .atom _ => True
  | .neg p => Fl p
  | .disj p r => Fl' p ∧ Fl' r
  | .bind .univ _ p => Plain p
  | .bind .exist _ p => Fl' p
end
theorem fl_apply {s : Action} (hs : PlainAct s) (p : F) : (Fl p → Fl (applyF s p)) ∧ (Fl' p → Fl' (applyF s p)) := by
  induction p generalizing s with
  | atom => exact ⟨id, id⟩
  | neg p ih => exact ⟨(ih hs).2, (ih hs).1⟩
  | disj p r ih jh => exact ⟨And.imp (ih hs).1 (jh hs).1, And.imp (ih hs).2 (jh hs).2⟩
  | bind c k p ih =>
    cases c with
    | univ => exact ⟨(ih (plainAct_under hs)).1, plain_sh (plainAct_under hs)⟩
    | exist => exact ⟨plain_sh (plainAct_under hs), (ih (plainAct_under hs)).2⟩
theorem fl_fe (p : F) : (Fl p → (cnt p).2 = 0 → FE true p) ∧ (Fl' p → (cnt p).1 = 0 → FE false p) := by
  induction p with
  | atom => exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  | neg p ih => exact ⟨ih.2, ih.1⟩
  | disj p r ih jh =>
    exact ⟨fun h c => ⟨ih.1 h.1 (by simp only [cnt] at c; omega), jh.1 h.2 (by simp only [cnt] at c; omega)⟩,
      fun h c => ⟨ih.2 h.1 (by simp only [cnt] at c; omega), jh.2 h.2 (by simp only [cnt] at c; omega)⟩⟩
  | bind c k p _ =>
    cases c with
    | univ => exact ⟨fun _ c => absurd c (Nat.succ_ne_zero _), fun h _ => h⟩
    | exist => exact ⟨fun h _ => h, fun _ c => absurd c (Nat.succ_ne_zero _)⟩
theorem fl_pull (p : F) (i : IndOnly p) : (Fl p → 0 < (cnt p).2 → ∃ w, ESteps p (every w) ∧ Fl w) ∧ (Fl' p → 0 < (cnt p).1 → ∃ w, ESteps p (ex w) ∧ Fl' w) := by
  induction p with
  | atom => exact ⟨fun _ h => absurd h (Nat.lt_irrefl 0), fun _ h => absurd h (Nat.lt_irrefl 0)⟩
  | neg p ih =>
    refine ⟨fun h c => ?_, fun h c => ?_⟩
    · obtain ⟨w, s, f⟩ := (ih i).2 h c; exact ⟨.neg w, s.neg.tail .d02, f⟩
    · obtain ⟨w, s, f⟩ := (ih i).1 h c; exact ⟨.neg w, s.neg.tail .d01, f⟩
  | disj p r ih jh =>
    have up := fun q => fl_apply plainAct_weak q
    refine ⟨fun h c => ?_, fun h c => ?_⟩
    · by_cases k : 0 < (cnt p).2
      · obtain ⟨w, s, f⟩ := (ih i.1).1 h.1 k; exact ⟨_, (s.left _).tail .e03, f, (up r).1 h.2⟩
      · obtain ⟨w, s, f⟩ := (jh i.2).1 h.2 (by simp only [cnt] at c; omega); exact ⟨_, (s.right _).tail .e04, (up p).1 h.1, f⟩
    · by_cases k : 0 < (cnt p).1
      · obtain ⟨w, s, f⟩ := (ih i.1).2 h.1 k; exact ⟨_, (s.left _).tail .e05, f, (up r).2 h.2⟩
      · obtain ⟨w, s, f⟩ := (jh i.2).2 h.2 (by simp only [cnt] at c; omega); exact ⟨_, (s.right _).tail .e06, (up p).2 h.1, f⟩
  | bind c k p _ =>
    cases i.1
    cases c with
    | univ => exact ⟨fun h _ => ⟨p, .refl _, h⟩, fun h c => absurd c (by have := cnt_plain (show Plain p from h); simp only [cnt, this]; exact Nat.lt_irrefl 0)⟩
    | exist => exact ⟨fun h c => absurd c (by have := cnt_plain (show Plain p from h); simp only [cnt, this]; exact Nat.lt_irrefl 0), fun h _ => ⟨p, .refl _, h⟩⟩

theorem fe_fl (p : F) : (FE true p → Fl p) ∧ (FE false p → Fl' p) := by
  induction p with
  | atom => exact ⟨id, id⟩
  | neg p ih => exact ⟨ih.2, ih.1⟩
  | disj p r ih jh => exact ⟨And.imp ih.1 jh.1, And.imp ih.2 jh.2⟩
  | bind c => cases c with
    | univ => exact ⟨False.elim, id⟩
    | exist => exact ⟨id, False.elim⟩
/-- **A valid admissible formula in which every ∃ stands before an elementary matrix is a theorem of `Prac`.** -/
theorem prac_complete (sup : GenX.Supply G) : ∀ n p, GenX.qc p ≤ n → Fine G p → Fl p → Valid G p → PX G p := by
  intro n
  induction n with
  | zero =>
    intro p h o _ v
    have d := hist_complete sup id 0 p h o (by rw [List.length_eq_zero_iff.mp ((pre_length p).trans (Nat.le_zero.mp h))]; rfl) v
    exact ⟨histX_prac (hist_histX d), .base (hist_trace d)⟩
  | succ n ih =>
    intro p h o f v
    rcases Nat.eq_zero_or_pos (GenX.qc p) with q | q
    · exact ih p (by omega) o f v
    by_cases e : 0 < (cnt p).2
    · obtain ⟨w, s, fw⟩ := (fl_pull p o.good.ind).1 f e
      obtain ⟨rw', gw', a2⟩ := esteps_all s o.ready o.good
      have ⟨bw, ow⟩ := body_of (⟨rw', gw'⟩ : Fine G (every w))
      have keep : ∀ {u w}, XSteps u w → Valid G u → Valid G w := fun s => by
        induction s with
        | refl => exact id
        | step e _ ih => exact fun v => ih ((Valid.step e).mp v)
      obtain ⟨z, hz, nz⟩ := sup w
      have a2 : GenX.qc w + 1 = GenX.qc p := a2
      have d := ih (at' z w) (by rw [GenX.qc_apply]; omega) (bw.at' hz) ((fl_apply (plainAct_open z) w).1 fw)
        fun V D ne s' g => (ev_at z).mpr (keep s.toX v V D ne s' g _ (g z _ hz))
      have g : generalizeF z .ind (at' z w) = every w := congrArg (F.bind univ .ind) (close_open_fresh nz)
      exact prac_steps s.toX (g ▸ PX.generalize hz (occurs_open ow z) d)
    · have fe := (fl_fe p).1 f (by omega)
      obtain ⟨L, hL, nL⟩ := names_of G p
      obtain ⟨d, hd, _⟩ := sup p
      obtain ⟨a, r⟩ := rel_exists d L fe o.good q
      have oa := rel_fine hd hL r o
      obtain ⟨fa, _, c⟩ := rel_spec r
      refine .detach (ih a (by omega) oa ?_ (rel_valid hd nL r v)) (rel_prac sup hd hL _ a p (Nat.le_refl _) r oa o)
      exact (fe_fl a).1 fa

theorem fl_go (p : F) : (Fl p → Fl (go univ k p)) ∧ (Fl' p → Fl' (go exist k p)) := by
  induction p with
  | atom => exact ⟨id, id⟩
  | neg p ih => exact ⟨ih.2, ih.1⟩
  | bind => exact ⟨id, id⟩
  | disj p r ih jh =>
    have up := fun q => fl_apply (plainAct_open 0) q
    by_cases hp : GenX.Uses 0 p
    · by_cases hr : GenX.Uses 0 r
      · simp only [go, hp, hr, ite_true]; exact ⟨id, id⟩
      · simp only [go, hp, hr, ite_true, ite_false]; exact ⟨fun h => ⟨ih.1 h.1, (up r).1 h.2⟩, fun h => ⟨ih.2 h.1, (up r).2 h.2⟩⟩
    · simp only [go, hp, ite_false]; exact ⟨fun h => ⟨(up p).1 h.1, jh.1 h.2⟩, fun h => ⟨(up p).2 h.1, jh.2 h.2⟩⟩
/-- One quantifier before an elementary matrix keeps such a matrix when it is pushed in. -/
theorem fl_sink_plain (c : Q) {p : F} (h : Plain p) : Fl (sink c k p) ∧ Fl' (sink c k p) := by
  have go' : ∀ {p : F}, Plain p → ∀ c, Fl (go c k p) ∧ Fl' (go c k p) := by
    intro p
    induction p with
    | atom => exact fun h c => by cases c with
      | univ => exact ⟨trivial, h⟩
      | exist => exact ⟨h, trivial⟩
    | neg p ih => exact fun h c => ⟨(ih h _).2, (ih h _).1⟩
    | bind => exact fun h => h.elim
    | disj p r ih jh =>
      intro h c
      have fl := fun {q : F} (h : Plain q) => fe_fl (un q)
      have up := fun {q : F} (h : Plain q) => (⟨(fl h).1 (fe_plain (plain_un h)), (fl h).2 (fe_plain (plain_un h))⟩ : Fl (un q) ∧ Fl' (un q))
      by_cases hp : GenX.Uses 0 p
      · by_cases hr : GenX.Uses 0 r
        · simp only [go, hp, hr, ite_true]
          have a := fe_fl (disj p r)
          cases c with
          | univ => exact ⟨a.1 (fe_plain h), h⟩
          | exist => exact ⟨h, a.2 (fe_plain h)⟩
        · simp only [go, hp, hr, ite_true, ite_false]; exact ⟨⟨(ih h.1 c).1, (up h.2).1⟩, (ih h.1 c).2, (up h.2).2⟩
      · simp only [go, hp, ite_false]; exact ⟨⟨(up h.1).1, (jh h.2 c).1⟩, (up h.1).2, (jh h.2 c).2⟩
  unfold sink
  split
  · exact go' h c
  · exact ⟨(fe_fl _).1 (fe_plain (plain_un h)), (fe_fl _).2 (fe_plain (plain_un h))⟩
/-- Pushing in keeps the condition. -/
theorem fl_inner (p : F) : (Fl p → Fl (inner p)) ∧ (Fl' p → Fl' (inner p)) := by
  induction p with
  | atom => exact ⟨id, id⟩
  | neg p ih => exact ⟨ih.2, ih.1⟩
  | disj p r ih jh => exact ⟨And.imp ih.1 jh.1, And.imp ih.2 jh.2⟩
  | bind c k p ih =>
    cases c with
    | univ =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · show Fl (sink univ k (inner p))
        unfold sink; split
        · exact (fl_go _).1 (ih.1 h)
        · exact (fl_apply (plainAct_open 0) _).1 (ih.1 h)
      · show Fl' (sink univ k (inner p))
        rw [inner_plain h]; exact (fl_sink_plain univ h).2
    | exist =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · show Fl (sink exist k (inner p))
        rw [inner_plain h]; exact (fl_sink_plain exist h).1
      · show Fl' (sink exist k (inner p))
        unfold sink; split
        · exact (fl_go _).2 (ih.2 h)
        · exact (fl_apply (plainAct_open 0) _).2 (ih.2 h)

/-- **What `Prac` proves**, for such formulas, exactly: what is valid. `XTrace` and `GTrace` prove no more of them. -/
theorem prac_iff (sup : GenX.Supply G) (h : Fine G p) (f : Fl (inner p)) :
    (Prac G p ↔ Valid G p) ∧ (XTrace G p ↔ Prac G p) ∧ (GTrace G p ↔ Prac G p) := by
  have main : Valid G p → Prac G p ∧ XTrace G p := fun v => by
    obtain ⟨y, hy, _⟩ := sup p
    obtain ⟨hi, _⟩ := inner_fine hy h
    have keep : ∀ {u w}, XSteps u w → (Valid G w → Valid G u) ∧ (Ready G u → Prac G u → Prac G w) ∧ (XTrace G (w ⇒ p) → XTrace G (u ⇒ p)) := fun s => by
      induction s with
      | refl => exact ⟨id, fun _ => id, id⟩
      | step e _ ih => exact ⟨fun v => (Valid.step e).mpr (ih.1 v), fun r d => ih.2.1 (xstep_ready e r.1 r.2) (.unfoldDef e r d),
          fun d => .context (.left (.negative e)) (ih.2.2 d)⟩
    have s := inner_back p h.good.nonvac
    have k := prac_complete sup _ _ (Nat.le_refl _) hi f ((keep s).1 v)
    exact ⟨(keep s).2.1 hi.ready k.1, .detach k.2 ((keep s).2.2 (.base (trace_id sup h)))⟩
  exact ⟨⟨free_valid, fun v => (main v).1⟩, ⟨fun x => (main (gtrace_valid (.ofX x))).1, fun d => (main (free_valid d)).2⟩,
    fun g => (main (gtrace_valid g)).1, fun d => .ofX (main (free_valid d)).2⟩
end M2.SectionB.Hist

#print axioms M2.SectionB.Hist.fe_plain
#print axioms M2.SectionB.Hist.fe_flat
#print axioms M2.SectionB.Hist.fe_apply
#print axioms M2.SectionB.Hist.e_neg
#print axioms M2.SectionB.Hist.e_left
#print axioms M2.SectionB.Hist.e_right
#print axioms M2.SectionB.Hist.at_sh
#print axioms M2.SectionB.Hist.fe_pull
#print axioms M2.SectionB.Hist.big_plain
#print axioms M2.SectionB.Hist.qc_plain
#print axioms M2.SectionB.Hist.rel_spec
#print axioms M2.SectionB.Hist.fine_l
#print axioms M2.SectionB.Hist.fine_r
#print axioms M2.SectionB.Hist.rel_fine
#print axioms M2.SectionB.Hist.rel_exists
#print axioms M2.SectionB.Hist.ev_big
#print axioms M2.SectionB.Hist.fe_mono
#print axioms M2.SectionB.Hist.rel_up
#print axioms M2.SectionB.Hist.rel_down
#print axioms M2.SectionB.Hist.rel_valid
#print axioms M2.SectionB.Hist.rel_pull
#print axioms M2.SectionB.Hist.fe_free
#print axioms M2.SectionB.Hist.PX.context
#print axioms M2.SectionB.Hist.PX.detach
#print axioms M2.SectionB.Hist.PX.generalize
#print axioms M2.SectionB.Hist.prac_steps
#print axioms M2.SectionB.Hist.xsteps_map
#print axioms M2.SectionB.Hist.rel_prac
#print axioms M2.SectionB.Hist.fl_apply
#print axioms M2.SectionB.Hist.fl_fe
#print axioms M2.SectionB.Hist.fl_pull
#print axioms M2.SectionB.Hist.fe_fl
#print axioms M2.SectionB.Hist.prac_complete
#print axioms M2.SectionB.Hist.fl_go
#print axioms M2.SectionB.Hist.fl_sink_plain
#print axioms M2.SectionB.Hist.fl_inner
#print axioms M2.SectionB.Hist.prac_iff
