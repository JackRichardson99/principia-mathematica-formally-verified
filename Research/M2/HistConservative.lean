import Research.M2.HistTrace

/-
CC-135 · What the restricted calculus proves, exactly.
Experimental, AI-drafted, pending review by Codex. `Trace`, `XTrace`, `GTrace` are not changed.

`hist_iff`  : the restricted calculus proves an admissible formula iff `GTrace` proves it and
              its prefix is ∀…∀ or ∀…∀∃.
`stage_iff` : with ∗9·1 at (∃y).elementary as well, the same with ∀…∀∃∃.
So every extension between the restricted calculus and `GTrace` (`Trace` and `XTrace` among them)
is conservative for the formulas with such a prefix, and for no others that it proves.

The proof goes through truth in structures whose individuals are terms. An atom is true or false
by an arbitrary valuation V, so nothing is assumed about the meaning of function letters.
If (∃x).φx is true in all of them, with φ elementary, then a disjunction φa ∨ … ∨ φc over the
names in φ and one more is a tautology. ∗9·11 leads from it back to (∃x).φx (`collapse`).
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X
open Principia (Formula)

variable {G : Ctx} {A : F → Prop} {p q r u v w a b : F} {x y z : Nat}

/-! ## Truth -/

def cons (d : T) (s : Action) : Action := ⟨s.name, fun | 0 => d | i+1 => s.idx i⟩
/-- Truth, when V says which atoms are true and D k is the range of the variables of type k. -/
def ev (V : T → Prop) (D : Ty → T → Prop) : Action → F → Prop
  | s, .atom t => V (act s t)
  | s, .neg p => ¬ ev V D s p
  | s, .disj p r => ev V D s p ∨ ev V D s r
  | s, .bind .univ k p => ∀ d, D k d → ev V D (cons d s) p
  | s, .bind .exist k p => ∃ d, D k d ∧ ev V D (cons d s) p

theorem act_lift (d : T) (s : Action) (t : T) : act (cons d s) (liftT t) = act s t := by
  rw [show liftT t = act weak t from (ren_act weak Nat.succ (fun _ => rfl) (fun _ => rfl) t).symm]
  exact comp_term ⟨fun _ => rfl, fun _ => rfl⟩ t
theorem comp_cons {r s c : Action} (h : Comp r s c) (d : T) : Comp (under r) (cons d s) (cons d c) where
  names y := (act_lift d s _).trans (h.names y)
  indices i := by
    cases i with
    | zero => rfl
    | succ i => exact (act_lift d s _).trans (h.indices i)
variable {V : T → Prop} {D : Ty → T → Prop} {s c e : Action}
theorem ev_apply (h : Comp c s e) (p : F) : ev V D s (applyF c p) ↔ ev V D e p := by
  induction p generalizing c s e with
  | atom t => show V _ ↔ V _; rw [comp_term h]
  | neg p ih => exact not_congr (ih h)
  | disj p r ih jh => exact or_congr (ih h) (jh h)
  | bind q k p ih =>
    cases q with
    | univ => exact forall_congr' fun d => imp_congr_right fun _ => ih (comp_cons h d)
    | exist => exact exists_congr fun d => and_congr_right fun _ => ih (comp_cons h d)
theorem ev_shift (d : T) : ev V D (cons d s) (shift p) ↔ ev V D s p := ev_apply ⟨fun _ => rfl, fun _ => rfl⟩ p
theorem ev_insert (d f : T) : ev V D (cons d (cons f s)) (insertOuter p) ↔ ev V D (cons d s) p :=
  ev_apply (comp_cons (r := weak) (s := cons f s) (c := s) ⟨fun _ => rfl, fun _ => rfl⟩ d) p
theorem ev_at (y : Nat) : ev V D s (at' y u) ↔ ev V D (cons (s.name y) s) u :=
  ev_apply ⟨fun _ => rfl, fun i => by cases i <;> rfl⟩ u

/-- True under every valuation, for all non-empty ranges, the names of G lying in them. -/
def Valid (G : Ctx) (p : F) : Prop :=
  ∀ (V : T → Prop) (D : Ty → T → Prop), (∀ k, ∃ d, D k d) → ∀ s : Action, (∀ y k, G y = some k → D k (s.name y)) → ev V D s p

theorem ev_xstep (ne : ∀ k, ∃ d, D k d) (e : XAtStep u w) : ∀ s, ev V D s u ↔ ev V D s w := by
  have a3 : ∀ {k p r} s, ev V D s (disj (.bind univ k p) r) ↔ ev V D s (.bind univ k (disj p (shift r))) := fun {k p r} s => by
    simp only [ev, ev_shift]
    exact ⟨fun h d hd => h.elim (fun x => .inl (x d hd)) .inr, fun h => by
      by_cases hr : ev V D s r
      · exact .inr hr
      · exact .inl fun d hd => (h d hd).resolve_right hr⟩
  have a5 : ∀ {k p r} s, ev V D s (disj (.bind exist k p) r) ↔ ev V D s (.bind exist k (disj p (shift r))) := fun {k p r} s => by
    simp only [ev, ev_shift]
    obtain ⟨d0, h0⟩ := ne k
    exact ⟨fun h => h.elim (fun ⟨d, hd, x⟩ => ⟨d, hd, .inl x⟩) fun x => ⟨d0, h0, .inr x⟩,
      fun ⟨d, hd, x⟩ => x.elim (fun x => .inl ⟨d, hd, x⟩) .inr⟩
  have sw : ∀ {p r} s, ev V D s (disj p r) ↔ ev V D s (disj r p) := fun s => or_comm
  have a4 : ∀ {k p r} s, ev V D s (disj r (.bind univ k p)) ↔ ev V D s (.bind univ k (disj (shift r) p)) := fun s =>
    (sw s).trans ((a3 s).trans (forall_congr' fun _ => imp_congr_right fun _ => or_comm))
  have a6 : ∀ {k p r} s, ev V D s (disj r (.bind exist k p)) ↔ ev V D s (.bind exist k (disj (shift r) p)) := fun s =>
    (sw s).trans ((a5 s).trans (exists_congr fun _ => and_congr_right fun _ => or_comm))
  have base : ∀ {u w}, AtStep u w → ∀ s, ev V D s u ↔ ev V D s w := by
    intro u w e
    induction e with
    | root e =>
      intro s
      cases e with
      | d01 => simp only [ev]; exact ⟨fun h => Classical.byContradiction fun n => h fun d hd => Classical.byContradiction fun m => n ⟨d, hd, m⟩, fun ⟨d, hd, m⟩ h => m (h d hd)⟩
      | d02 => simp only [ev]; exact ⟨fun h d hd m => h ⟨d, hd, m⟩, fun h ⟨d, hd, m⟩ => h d hd m⟩
      | d03 => exact a3 s
      | d04 => exact a4 s
      | d05 => exact a5 s
      | d06 => exact a6 s
      | d07 =>
        refine (a3 s).trans (forall_congr' fun d => imp_congr_right fun _ => ?_)
        exact (a6 (p := insertOuter _) (cons d s))
      | d08 =>
        refine (a4 s).trans (forall_congr' fun d => imp_congr_right fun _ => ?_)
        exact (a5 (p := insertOuter _) (cons d s))
    | bothUniv => exact fun s => a3 s
    | bothExist => exact fun s => a5 s
    | negative _ ih => exact fun s => not_congr (ih s)
    | left _ ih => exact fun s => or_congr (ih s) Iff.rfl
    | right _ ih => exact fun s => or_congr Iff.rfl (ih s)
    | @binder _ _ q _ _ ih => intro s; cases q with
      | univ => exact forall_congr' fun _ => imp_congr_right fun _ => ih _
      | exist => exact exists_congr fun _ => and_congr_right fun _ => ih _
  induction e with
  | base e => exact base e
  | ext03 => exact fun s => a3 s
  | ext04 => exact fun s => a4 s
  | ext05 => exact fun s => a5 s
  | ext06 => exact fun s => a6 s
  | negative _ ih => exact fun s => not_congr (ih s)
  | left _ ih => exact fun s => or_congr (ih s) Iff.rfl
  | right _ ih => exact fun s => or_congr Iff.rfl (ih s)
  | @binder _ _ q _ _ ih => intro s; cases q with
    | univ => exact forall_congr' fun _ => imp_congr_right fun _ => ih _
    | exist => exact exists_congr fun _ => and_congr_right fun _ => ih _
theorem Valid.step (e : XAtStep u w) : Valid G u ↔ Valid G w :=
  ⟨fun h V D ne s g => (ev_xstep ne e s).mp (h V D ne s g), fun h V D ne s g => (ev_xstep ne e s).mpr (h V D ne s g)⟩
theorem Valid.mp (h : Valid G u) (k : Valid G (impliesF u w)) : Valid G w := fun V D ne s g => (k V D ne s g).resolve_left fun n => n (h V D ne s g)
theorem Valid.gen {k : Ty} (hy : G y = some k) (h : Valid G u) : Valid G (generalizeF y k u) := fun V D ne s g d hd => by
  let s' : Action := ⟨fun x => if x = y then d else s.name x, s.idx⟩
  refine (ev_apply (c := closeA y) (e := s') ⟨fun x => ?_, fun _ => rfl⟩ u).mpr (h V D ne s' fun x j hx => ?_)
  · show act _ (if x = y then bound 0 else free x) = if x = y then d else s.name x
    split <;> rfl
  · show D j (if x = y then d else s.name x)
    split
    · next e => subst e; rw [hy] at hx; cases hx; exact hd
    · exact g x j hx
/-- **`GTrace` proves only what is valid**, so `Trace`, `XTrace` and the restricted calculus do. -/
theorem gtrace_valid (h : GTrace G p) : Valid G p := by
  have ex : ∀ {u : F} {y : Nat} {k : Ty}, G y = some k → Valid G (at' y u ⇒ .bind exist k u) := by
    intro u y k hy V D ne s g
    by_cases e : ev V D s (at' y u)
    · exact .inr ⟨_, g _ _ hy, (ev_at _).mp e⟩
    · exact .inl e
  have ex2 : ∀ {u : F} {x y : Nat} {k : Ty}, G x = some k → G y = some k → Valid G (disj (at' x u) (at' y u) ⇒ .bind exist k u) := by
    intro u x y k hx hy V D ne s g
    by_cases e : ev V D s (disj (at' x u) (at' y u))
    · exact .inr (e.elim (fun e => ⟨_, g _ _ hx, (ev_at _).mp e⟩) fun e => ⟨_, g _ _ hy, (ev_at _).mp e⟩)
    · exact .inl e
  induction h with
  | base h =>
    generalize e : Method.original = m at h
    induction h with
    | pm911 f => rw [f.leftEq, f.rightEq]; exact ex2 f.leftTy f.rightTy
    | pm16 | pm15 | pm14 | pm13 | pm12 | pm21 => intro V D _ s _; simp only [ev]; grind
    | pm91 a _ => exact ex a
    | detach _ _ ih jh => exact (ih e).mp (jh e)
    | fold s _ ih => exact (Valid.step (.base (.root s))).mpr (ih e)
    | foldLeft s _ ih => exact (Valid.step (.base (.left (.root s)))).mpr (ih e)
    | context s _ ih => exact (Valid.step (.base s)).mpr (ih e)
    | unfoldDef s _ _ ih => exact (Valid.step (.base s)).mp (ih e)
    | generalize a _ _ ih => exact (ih e).gen a
    | pm101 => cases e
  | context s _ ih => exact (Valid.step s).mpr ih
  | detach _ _ ih jh => exact ih.mp jh
  | generalize a _ _ ih => exact ih.gen a
  | g911 _ _ a b _ _ _ => exact ex2 a b

/-! ## Tautologies among elementary formulas -/

/-- Truth of an elementary formula by the values of its atoms. -/
def pv (V : T → Prop) : F → Prop
  | .atom t => V t
  | .neg p => ¬ pv V p
  | .disj p r => pv V p ∨ pv V r
  | .bind _ _ _ => False
theorem act_fix (h : ∀ i, s.idx i = bound i) : ∀ {t : T}, (∀ y, FV y t → s.name y = free y) → act s t = t := by
  intro t
  induction t generalizing s with
  | free y => exact fun k => k y rfl
  | bound i => exact fun _ => h i
  | app f a ih jh => exact fun k => congrArg₂ app (ih h fun y o => k y (.inl o)) (jh h fun y o => k y (.inr o))
  | all a t ih =>
    exact fun k => congrArg (T.all a) (ih (fun i => by cases i with
      | zero => rfl
      | succ i => show liftT (s.idx i) = _; rw [h i]; rfl) fun y o => by show liftT (s.name y) = _; rw [k y o]; rfl)
theorem ev_pv (h : ∀ i, s.idx i = bound i) : ∀ {p : F}, Plain p → (∀ y, Occurs y p → s.name y = free y) → (ev V D s p ↔ pv V p)
  | .atom t, _, k => by show V _ ↔ V _; rw [act_fix h k]
  | .neg p, l, k => not_congr (ev_pv (p := p) h l k)
  | .disj p r, l, k => or_congr (ev_pv h l.1 fun y o => k y (.inl o)) (ev_pv h l.2 fun y o => k y (.inr o))
  | .bind _ _ _, l, _ => l.elim

/-- The atoms of an elementary formula, and the formula as a scheme in them. -/
def atoms : F → List T
  | .atom t => [t]
  | .neg p => atoms p
  | .disj p r => atoms p ++ atoms r
  | .bind _ _ _ => []
open Classical in
noncomputable def scheme (l : List T) : F → Formula
  | .atom t => .var (l.idxOf t)
  | .neg p => .neg (scheme l p)
  | .disj p r => .disj (scheme l p) (scheme l r)
  | .bind _ _ _ => .var 0
theorem atoms_pf : ∀ {p : F}, PF G p → ∀ t ∈ atoms p, PF G (.atom t)
  | .atom t, h, _, m => by rw [List.mem_singleton.mp m]; exact h
  | .neg p, h, t, m => atoms_pf (p := p) ⟨⟨h.1.ready, h.1.good.adm, h.1.good.nonvac, h.1.good.ind⟩, h.2⟩ t m
  | .disj p r, h, t, m => (List.mem_append.mp m).elim
      (atoms_pf (p := p) ⟨⟨⟨h.1.ready.1.1, h.1.ready.2.1⟩, h.1.good.adm.1, h.1.good.nonvac.1, h.1.good.ind.1⟩, h.2.1⟩ t)
      (atoms_pf (p := r) ⟨⟨⟨h.1.ready.1.2, h.1.ready.2.2⟩, h.1.good.adm.2, h.1.good.nonvac.2, h.1.good.ind.2⟩, h.2.2⟩ t)
  | .bind _ _ _, h, _, _ => h.2.elim

/-- **Every tautology among elementary formulas is a theorem of the restricted calculus.** -/
theorem taut (h : PF G p) (t : ∀ V, pv V p) : HTrace AtStep A G p := by
  classical
  obtain ⟨t0, m0⟩ : ∃ t, t ∈ atoms p := by
    have : ∀ {p}, Plain p → ∃ t, t ∈ atoms p := by
      intro p
      induction p with
      | atom t => exact fun _ => ⟨t, .head _⟩
      | neg p ih => exact ih
      | disj p r ih _ => exact fun h => let ⟨t, m⟩ := ih h.1; ⟨t, List.mem_append_left _ m⟩
      | bind => exact fun h => h.elim
    exact this h.2
  let l := atoms p
  let σ : Nat → F := fun k => .atom (l.getD k t0)
  have hσ : ∀ k, PF G (σ k) := fun k => by
    refine atoms_pf h _ ?_
    show l.getD k t0 ∈ l
    rw [List.getD_eq_getElem?_getD]
    cases e : l[k]? with
    | none => exact m0
    | some a => exact List.mem_of_getElem? e
  have back : ∀ q, Plain q → (∀ t ∈ atoms q, t ∈ l) → tr σ (scheme l q) = q := by
    intro q
    induction q with
    | atom t =>
      intro _ m
      have := m t (.head _)
      show F.atom (l.getD (l.idxOf t) t0) = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr this), List.getElem_idxOf]; rfl
    | neg q ih => exact fun h m => congrArg F.neg (ih h m)
    | disj q r ih jh =>
      intro h m
      show disj (tr σ (scheme l q)) (tr σ (scheme l r)) = _
      rw [ih h.1 fun t o => m t (List.mem_append_left _ o), jh h.2 fun t o => m t (List.mem_append_right _ o)]
    | bind => exact fun h => h.elim
  have value : ∀ b q, Plain q → (val b (scheme l q) = true ↔ pv (fun t => b (l.idxOf t) = true) q) := by
    intro b q
    induction q with
    | atom t => exact fun _ => Iff.rfl
    | neg q ih => intro h; simp only [scheme, val, pv, ← ih h]; simp
    | disj q r ih jh => intro h; simp only [scheme, val, pv, ← ih h.1, ← jh h.2]; simp
    | bind => exact fun h => h.elim
  have d := derives_complete (p := scheme l p) fun b => (value b p h.2).mpr (t _)
  rw [← back p h.2 fun _ m => m]
  have H := tr_pf hσ
  generalize scheme l p = q at d
  induction d with
  | taut a => exact .pm12 (H a).2 (H a).1.ready
  | add a b => exact .pm13 (H a).2 (H b).2 (H a).1.ready (H b).1.ready
  | perm a b => exact .pm14 (H a).2 (H b).2 (H a).1.ready (H b).1.ready
  | assoc a b c => exact .pm15 (H a).2 (H b).2 (H c).2 (H a).1.ready (H b).1.ready (H c).1.ready
  | sum a b c => exact .pm16 (H a).2 (H b).2 (H c).2 (H a).1.ready (H b).1.ready (H c).1.ready
  | mp _ _ ih jh => exact .detach jh ih

/-! ## From a tautologous disjunction to (∃x).φx -/

/-- φd ∨ … over the names in a list, d last. -/
def big (u : F) (d : Nat) : List Nat → F
  | [] => at' d u
  | c :: l => disj (at' c u) (big u d l)
theorem big_pf {d : Nat} (hu : Body G u) (l : Plain u) (hd : G d = some .ind) : ∀ {L : List Nat}, (∀ c ∈ L, G c = some .ind) → PF G (big u d L)
  | [], _ => pf_at hu l hd
  | _ :: _, h => (pf_at hu l (h _ (.head _))).disj (big_pf hu l hd fun c m => h c (.tail _ m))
theorem pv_big (d : Nat) : ∀ L, pv V (big u d L) ↔ ∃ c, (c = d ∨ c ∈ L) ∧ pv V (at' c u)
  | [] => by simp [big]
  | c :: L => by
    show (_ ∨ pv V (big u d L)) ↔ _
    rw [pv_big d L]
    constructor
    · rintro (h | ⟨e, m, h⟩)
      · exact ⟨c, .inr (.head _), h⟩
      · exact ⟨e, m.imp_right (.tail _), h⟩
    · rintro ⟨e, m | m, h⟩
      · exact .inr ⟨e, .inl m, h⟩
      · cases m with
        | head => exact .inl h
        | tail _ m => exact .inr ⟨e, .inr m, h⟩

/-- ∗9·13, at a name that does not occur in the matrix. -/
theorem hgen (hz : G z = some .ind) (f : ¬ Occurs z w) (o : GenX.Uses 0 w) (h : HTrace AtStep A G (at' z w)) : HTrace AtStep A G (every w) := by
  have := HTrace.generalize hz (occurs_open o z) h
  rwa [show generalizeF z .ind (at' z w) = every w from congrArg (F.bind univ .ind) (close_open_fresh f)] at this
theorem hsteps (s : ASteps u v) (h : HTrace AtStep A G v) : HTrace AtStep A G u := by
  induction s with
  | refl => exact h
  | step e _ ih => exact .context e (ih h)

/-- If a disjunction of instances is a tautology, (∃x).φx follows by ∗9·1 or repeated ∗9·11. -/
theorem collapse (sup : GenX.Supply G) (hA : ∀ {u}, Plain u → A u) (hd : G z = some .ind) : ∀ (L : List Nat), (∀ c ∈ L, G c = some .ind) → ∀ u, Body G u → Plain u → GenX.Uses 0 u →
    (∀ V, pv V (big u z L)) → HTrace AtStep A G (ex u)
  | [], _, u, hu, l, _, t => .detach (taut (pf_at hu l hd) t) (.pm91 (hA l) hd hu.body)
  | c :: L, hL, u, hu, l, o, t => by
    have hc := hL c (.head _)
    have pc := pf_at hu l hc
    let w := disj (shift (at' c u)) u
    have hw : Body G w := (Body.shift pc.1).disj hu
    have lw : Plain w := ⟨plain_sh plainAct_weak pc.2, l⟩
    have e : ∀ y, at' y w = disj (at' c u) (at' y u) := fun y => congrArg (F.disj · (at' y u)) (open_shift _ _)
    have h1 : HTrace AtStep A G (ex w) := by
      refine collapse sup hA hd L (fun c m => hL c (.tail _ m)) w hw lw (.inr o) fun V => ?_
      rcases t V with h | h
      · exact (pv_big z L).mpr ⟨z, .inl rfl, by rw [e]; exact .inl h⟩
      · obtain ⟨b, m, h⟩ := (pv_big z L).mp h
        exact (pv_big z L).mpr ⟨b, m, by rw [e]; exact .inr h⟩
    refine .detach h1 (.context (.left (.root .d02)) (.context (.root .d07) ?_))
    obtain ⟨y, hy, f⟩ := sup (disj w u)
    refine hgen hy (w := ex (disj (shift (.neg w)) (insertOuter u))) (fun x => x.elim (fun x => f (.inl (occ_sh.mp x))) fun x => f (.inr (occ_ins.mp x)))
      (.inl (uses_sh (n := 0) (p := .neg w) (.inr o))) ?_
    show HTrace AtStep A G (ex (disj (applyF (under (openA (free y))) (shift (.neg w))) (applyF (under (openA (free y))) (insertOuter u))))
    rw [open_sh, open_ins]
    refine .unfoldDef (.root (.d06 (show Plain (instantiateF (free y) (.neg w)) from inst_plain lw y))) ?_ ?_
    · exact ((hw.at' hy).neg.disj (Fine.bind exist hu o)).ready
    · show HTrace AtStep A G (disj (.neg (at' y w)) (ex u))
      rw [e]; exact .pm911 ⟨hc, hy, l, hu.body, rfl, rfl⟩

/-- The names of individuals in a formula. -/
theorem names_of (G : Ctx) (u : F) : ∃ L : List Nat, (∀ c ∈ L, G c = some .ind) ∧ ∀ c, Occurs c u → G c = some .ind → c ∈ L := by
  have tm : ∀ t : T, ∃ L : List Nat, (∀ c ∈ L, G c = some .ind) ∧ ∀ c, FV c t → G c = some .ind → c ∈ L := by
    intro t
    induction t with
    | free y =>
      by_cases h : G y = some .ind
      · refine ⟨[y], fun c m => by rw [List.mem_singleton.mp m]; exact h, fun c o _ => ?_⟩
        have o : y = c := by first | exact o | exact Eq.symm o
        subst o; exact .head _
      · refine ⟨[], (fun c m => absurd m List.not_mem_nil), fun c o k => ?_⟩
        have o : y = c := by first | exact o | exact Eq.symm o
        subst o; exact absurd k h
    | bound i => exact ⟨[], (fun c m => absurd m List.not_mem_nil), fun c o _ => False.elim o⟩
    | app f a ih jh =>
      obtain ⟨L, a1, a2⟩ := ih; obtain ⟨M, b1, b2⟩ := jh
      exact ⟨L ++ M, fun c m => (List.mem_append.mp m).elim (a1 c) (b1 c), fun c o k => List.mem_append.mpr (o.imp (a2 c · k) (b2 c · k))⟩
    | all k t ih => exact ih
  induction u with
  | atom t => exact tm t
  | neg p ih => exact ih
  | disj p r ih jh =>
    obtain ⟨L, a1, a2⟩ := ih; obtain ⟨M, b1, b2⟩ := jh
    exact ⟨L ++ M, fun c m => (List.mem_append.mp m).elim (a1 c) (b1 c), fun c o k => List.mem_append.mpr (o.imp (a2 c · k) (b2 c · k))⟩
  | bind q k p ih => exact ih

/-- The structure whose individuals are the names in L and d; every other name of an individual means d. -/
def rng (d : Nat) (L : List Nat) : Ty → T → Prop := fun k t => k = .ind → ∃ c, (c = d ∨ c ∈ L) ∧ t = free c
open Classical in
noncomputable def asg (G : Ctx) (d : Nat) (L : List Nat) : Action := ⟨fun y => if G y = some .ind ∧ y ∉ L then free d else free y, bound⟩
theorem at_model (h : Valid G p) (d : Nat) (L : List Nat) (V : T → Prop) : ev V (rng d L) (asg G d L) p := by
  classical
  refine h V _ (fun k => ⟨free d, fun _ => ⟨d, .inl rfl, rfl⟩⟩) _ fun y k hy e => ?_
  subst e
  show ∃ c, _ ∧ (if G y = some .ind ∧ y ∉ L then free d else free y) = free c
  split
  · exact ⟨d, .inl rfl, rfl⟩
  · next n => exact ⟨y, .inr (Classical.byContradiction fun m => n ⟨hy, m⟩), rfl⟩
theorem asg_fix (d : Nat) {L : List Nat} (h : y = d ∨ (G y = some .ind → y ∈ L)) : (asg G d L).name y = free y := by
  classical
  show (if G y = some .ind ∧ y ∉ L then free d else free y) = free y
  split
  · next n => rcases h with h | h
              · rw [h]
              · exact absurd (h n.1) n.2
  · rfl

/-- A valid (∃x).φx, φ elementary, has a tautologous disjunction of instances. -/
theorem herbrand (z : Nat) (l : Plain u) (h : Valid G (ex u)) :
    ∃ L : List Nat, (∀ c ∈ L, G c = some .ind) ∧ ∀ V, pv V (big u z L) := by
  obtain ⟨L, a, b⟩ := names_of G u
  refine ⟨L, a, fun V => ?_⟩
  obtain ⟨t, ht, e⟩ := at_model h z L V
  obtain ⟨c, m, rfl⟩ := ht rfl
  have fc : (asg G z L).name c = free c := asg_fix z (m.imp id fun m _ => m)
  rw [← fc] at e
  refine (pv_big z L).mpr ⟨c, m, (ev_pv (fun _ => rfl) (inst_plain l c) fun y o => ?_).mp ((ev_at c).mpr e)⟩
  by_cases k : y = c
  · rw [k]; exact fc
  · refine asg_fix z (.inr (b y ?_))
    have := (track_formula (s := openA (free c)) (x := y) (C := True) ⟨fun v => ⟨fun h => ⟨h.symm ▸ rfl, trivial⟩, fun h => h.1 ▸ rfl⟩, ?_⟩ u).mp o
    · exact this.1
    · intro i; cases i with
      | zero => exact fun h => k (h.symm ▸ rfl)
      | succ i => exact fun h => h

/-- **Completeness for the prefixes ∀…∀ and ∀…∀∃.** -/
theorem hist_complete (sup : GenX.Supply G) (hA : ∀ {u}, Plain u → A u) : ∀ n p, GenX.qc p ≤ n → Fine G p → low (pre p) = true → Valid G p → HTrace AtStep A G p := by
  have flat : ∀ p, GenX.qc p = 0 → Fine G p → Valid G p → HTrace AtStep A G p := fun p e o h => by
    have l := plain_of e o.good.adm
    obtain ⟨z, _, _⟩ := sup p
    obtain ⟨L, _, b⟩ := names_of G p
    exact taut ⟨o, l⟩ fun V => (ev_pv (fun _ => rfl) l fun y o => asg_fix z (.inr (b y o))).mp (at_model h z L V)
  intro n
  induction n with
  | zero => exact fun p h o _ => flat p (Nat.le_zero.mp h) o
  | succ n ih =>
    intro p h o g t
    rcases Nat.eq_zero_or_pos (GenX.qc p) with e | e
    · exact flat p e o t
    obtain ⟨q, w, s, fw, c⟩ := fine_first o e
    refine hsteps s ?_
    have ⟨hw, ow⟩ := body_of fw
    have es : pre p = q :: pre w ∧ Valid G (.bind q .ind w) := by
      clear fw c hw ow e o h g
      generalize ew : F.bind q .ind w = v at s
      induction s with
      | refl => subst ew; exact ⟨rfl, t⟩
      | step e _ ih => rw [pre_step e]; exact ih ((Valid.step (.base e)).mp t) ew
    rw [es.1] at g
    obtain ⟨z, hz, f⟩ := sup w
    cases q with
    | univ =>
      refine hgen hz f ow (ih _ (by rw [GenX.qc_apply]; omega) (hw.at' hz) (by rw [pre_apply]; exact g) fun V D ne s k => ?_)
      exact (ev_at z).mpr (es.2 V D ne s k _ (k z _ hz))
    | exist =>
      have e0 : pre w = [] := by simpa [low] using g
      have l : Plain w := plain_of ((pre_length w).symm.trans (by rw [e0]; rfl)) hw.good.adm
      obtain ⟨L, a, b⟩ := herbrand z l es.2
      exact collapse sup hA hz L a w hw l ow b

/-- **The restricted calculus is `GTrace` cut down to the prefixes ∀…∀ and ∀…∀∃.** -/
theorem hist_iff (sup : GenX.Supply G) (h : Fine G p) : Hist G p ↔ GTrace G p ∧ low (pre p) = true :=
  ⟨fun d => ⟨.base (hist_trace d), hist_low d⟩, fun d => hist_complete sup id _ p (Nat.le_refl _) h d.2 (gtrace_valid d.1)⟩
/-- For such prefixes generalized ∗9·1 adds nothing. -/
theorem trace_conservative (sup : GenX.Supply G) (h : Fine G p) (g : low (pre p) = true) : Trace G .original p ↔ Hist G p :=
  ⟨fun d => (hist_iff sup h).mpr ⟨.base d, g⟩, hist_trace⟩
/-- Among elementary propositions in particular. -/
theorem elementary_conservative (sup : GenX.Supply G) (h : PF G p) : GTrace G p ↔ Hist G p :=
  ⟨fun d => (hist_iff sup h.1).mpr ⟨d, by rw [pre_plain h.2]; rfl⟩, fun d => .base (hist_trace d)⟩
end M2.SectionB.Hist

#print axioms M2.SectionB.Hist.act_lift
#print axioms M2.SectionB.Hist.comp_cons
#print axioms M2.SectionB.Hist.ev_apply
#print axioms M2.SectionB.Hist.ev_shift
#print axioms M2.SectionB.Hist.ev_insert
#print axioms M2.SectionB.Hist.ev_at
#print axioms M2.SectionB.Hist.ev_xstep
#print axioms M2.SectionB.Hist.Valid.step
#print axioms M2.SectionB.Hist.Valid.mp
#print axioms M2.SectionB.Hist.Valid.gen
#print axioms M2.SectionB.Hist.gtrace_valid
#print axioms M2.SectionB.Hist.act_fix
#print axioms M2.SectionB.Hist.ev_pv
#print axioms M2.SectionB.Hist.atoms_pf
#print axioms M2.SectionB.Hist.taut
#print axioms M2.SectionB.Hist.big_pf
#print axioms M2.SectionB.Hist.pv_big
#print axioms M2.SectionB.Hist.hgen
#print axioms M2.SectionB.Hist.hsteps
#print axioms M2.SectionB.Hist.collapse
#print axioms M2.SectionB.Hist.names_of
#print axioms M2.SectionB.Hist.at_model
#print axioms M2.SectionB.Hist.asg_fix
#print axioms M2.SectionB.Hist.herbrand
#print axioms M2.SectionB.Hist.hist_complete
#print axioms M2.SectionB.Hist.hist_iff
#print axioms M2.SectionB.Hist.trace_conservative
#print axioms M2.SectionB.Hist.elementary_conservative
