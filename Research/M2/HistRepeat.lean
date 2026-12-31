import Research.M2.Hist911

/-
CC-129, CC-135, second round · The process of ∗9 repeated.
Experimental, AI-drafted, pending review by Codex. No earlier calculus is changed.

PM 1910, p. 134, calls (x).φx and (∃x).φx "first-order propositions" when φ is elementary, and says on
p. 136 that the definitions "can be repeated for successive types, and thus reach propositions of
any type". `Rep n` is one way to make that exact: after n repetitions the functions φ of ∗9·1 and
∗9·11, and the side formula p of ∗9·03 to ∗9·06, may have n quantifiers. ∗1·2 to ∗1·6 and ∗2·1 stay at
elementary propositions, as in ∗9, where the rest is proved. That a stage is measured by the
number of quantifiers is our reading: the text does not say how the stages are to be counted.

`rep_zero`  : no repetition gives the restricted calculus `Hist`.
`gtrace_of_rep`, `rep_of_gtrace` : all the stages together are `GTrace`, with its generalized ∗9·11, up to
              the reading of definitions in formulas with idle or higher quantifiers.
`rep_cnt`   : a theorem of stage n has at most 2n+1 quantifiers that come out as ∃. So no stage
              is the last (`rep_strict`).
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X

variable {U U' : F → Prop} {G : Ctx} {p q r u v w a b : F} {x y z n m : Nat} {k : Ty}

/-- What counts as given at stage n. -/
def Given (n : Nat) (p : F) : Prop := Plain p ∨ (0 < n ∧ GenX.qc p ≤ n)
/-- The definitions at stage n. -/
inductive RStep (n : Nat) : F → F → Prop where
  | base {u w : F} : AtStep u w → RStep n u w
  | ext03 {k : Ty} {p r : F} : Given n r → RStep n (disj (.bind univ k p) r) (.bind univ k (disj p (shift r)))
  | ext04 {k : Ty} {p r : F} : Given n r → RStep n (disj r (.bind univ k p)) (.bind univ k (disj (shift r) p))
  | ext05 {k : Ty} {p r : F} : Given n r → RStep n (disj (.bind exist k p) r) (.bind exist k (disj p (shift r)))
  | ext06 {k : Ty} {p r : F} : Given n r → RStep n (disj r (.bind exist k p)) (.bind exist k (disj (shift r) p))
  | negative {u w : F} : RStep n u w → RStep n (.neg u) (.neg w)
  | left {u w z : F} : RStep n u w → RStep n (disj u z) (disj w z)
  | right {u w z : F} : RStep n u w → RStep n (disj z u) (disj z w)
  | binder {u w : F} {q : Q} {k : Ty} : RStep n u w → RStep n (.bind q k u) (.bind q k w)

/-- **∗9 after n repetitions.** U says for which formulas a definition may be read from left to right. In `Trace`
    that is every well-typed formula; `GTrace` has it as a derived rule for admissible ones only. -/
inductive Rep (U : F → Prop) (G : Ctx) (n : Nat) : F → Prop where
  | base {p : F} : Hist G p → Rep U G n p
  | pm91 {u : F} {y : Nat} {k : Ty} : Given n u → G y = some k → BodyAt G k u → Rep U G n (at' y u ⇒ .bind exist k u)
  -- With the conditions of `GTrace`. The elementary ∗9·11 is in `Hist`.
  | pm911 {u : F} {x y : Nat} : Given n u → BodyAt G .ind u → Good (ex u) → G x = some .ind → G y = some .ind → x ≠ y → ¬ Occurs x u → ¬ Occurs y u →
      Rep U G n (disj (at' x u) (at' y u) ⇒ ex u)
  | detach {u w : F} : Rep U G n u → Rep U G n (u ⇒ w) → Rep U G n w
  | context {u w : F} : RStep n u w → Rep U G n w → Rep U G n u
  -- The definitions read from left to right, for the formulas in U.
  | unfoldDef {u w : F} : AtStep u w → Ready G u → U u → Rep U G n u → Rep U G n w
  | generalize {u : F} {y : Nat} {k : Ty} : G y = some k → Occurs y u → Rep U G n u → Rep U G n (generalizeF y k u)

theorem given_mono (h : n ≤ m) : Given n p → Given m p := fun g => g.imp id fun g => ⟨Nat.lt_of_lt_of_le g.1 h, Nat.le_trans g.2 h⟩
theorem rstep_mono (h : n ≤ m) (e : RStep n u w) : RStep m u w := by
  induction e with
  | base e => exact .base e
  | ext03 g => exact .ext03 (given_mono h g)
  | ext04 g => exact .ext04 (given_mono h g)
  | ext05 g => exact .ext05 (given_mono h g)
  | ext06 g => exact .ext06 (given_mono h g)
  | negative _ ih => exact .negative ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | binder _ ih => exact .binder ih
/-- Each stage contains the one before. -/
theorem rep_mono (h : n ≤ m) (d : Rep U G n p) : Rep U G m p := by
  induction d with
  | base d => exact .base d
  | pm91 g a b => exact .pm91 (given_mono h g) a b
  | pm911 g a b c d e f i => exact .pm911 (given_mono h g) a b c d e f i
  | detach _ _ ih jh => exact .detach ih jh
  | context s _ ih => exact .context (rstep_mono h s) ih
  | unfoldDef s r o _ ih => exact .unfoldDef s r o ih
  | generalize a b _ ih => exact .generalize a b ih

/-- **Stage 0 is the restricted calculus.** -/
theorem rep_zero : Rep U G 0 p ↔ Hist G p := by
  have g0 : ∀ {q}, Given 0 q → Plain q := fun g => g.elim id fun g => absurd g.1 (Nat.lt_irrefl 0)
  have st : ∀ {u w}, RStep 0 u w → AtStep u w := fun e => by
    induction e with
    | base e => exact e
    | ext03 g => exact .root (.d03 (g0 g))
    | ext04 g => exact .root (.d04 (g0 g))
    | ext05 g => exact .root (.d05 (g0 g))
    | ext06 g => exact .root (.d06 (g0 g))
    | negative _ ih => exact .negative ih
    | left _ ih => exact .left ih
    | right _ ih => exact .right ih
    | binder _ ih => exact .binder ih
  refine ⟨fun d => ?_, .base⟩
  induction d with
  | base d => exact d
  | pm91 g a b => exact .pm91 (g0 g) a b
  | pm911 g b _ hx hy _ _ _ => exact .pm911 ⟨hx, hy, g0 g, b, rfl, rfl⟩
  | detach _ _ ih jh => exact .detach ih jh
  | context s _ ih => exact .context (st s) ih
  | unfoldDef s r _ _ ih => exact .unfoldDef s r ih
  | generalize a b _ ih => exact .generalize a b ih

/-- The definitions keep a formula admissible. -/
theorem xstep_fine (e : XAtStep u w) (h : Fine G u) : Fine G w := by
  have us : ∀ {u w}, XAtStep u w → ∀ n, GenX.Uses n u → GenX.Uses n w := fun e n h => by
    rw [← inner_uses, ← inner_step e, inner_uses]; exact h
  have sh : ∀ {q : F}, Good q → Good (shift q) := fun h => ⟨adm_apply h.adm plainAct_weak, nonvac_apply h.nonvac _, ind_apply h.ind _⟩
  have two : ∀ {p r : F} {k j : Ty}, Good (.bind univ k p) → Good (.bind exist j r) → Good (disj (shift p) (insertOuter r)) ∧ GenX.Uses 0 (disj (shift p) (insertOuter r)) ∧ GenX.Uses 1 (disj (shift p) (insertOuter r)) := fun {p r k j} hp hr => by
    have a := sh (q := p) ⟨hp.adm, hp.nonvac.2, hp.ind.2⟩
    have b : Good (insertOuter r) := ⟨adm_apply (p := r) hr.adm (plainAct_under plainAct_weak), nonvac_apply hr.nonvac.2 _, ind_apply hr.ind.2 _⟩
    exact ⟨⟨⟨a.adm, b.adm⟩, ⟨a.nonvac, b.nonvac⟩, a.ind, b.ind⟩, .inr ((uses_under weak r).mpr hr.nonvac.1), .inl ((uses_shift p).mpr hp.nonvac.1)⟩
  have ext : ∀ {k q} {p r : F}, Good (.bind q k p) → Good r → Good (.bind q k (disj p (shift r))) ∧ Good (.bind q k (disj (shift r) p)) := fun hp hr => by
    have k := sh hr
    exact ⟨⟨⟨hp.adm, k.adm⟩, ⟨.inl hp.nonvac.1, hp.nonvac.2, k.nonvac⟩, hp.ind.1, hp.ind.2, k.ind⟩, ⟨k.adm, hp.adm⟩, ⟨.inr hp.nonvac.1, k.nonvac, hp.nonvac.2⟩, hp.ind.1, k.ind, hp.ind.2⟩
  have lr : ∀ {p r : F}, Good (disj p r) → Good p ∧ Good r := fun h => ⟨⟨h.adm.1, h.nonvac.1, h.ind.1⟩, h.adm.2, h.nonvac.2, h.ind.2⟩
  have good : ∀ {u w}, XAtStep u w → Good u → Good w := by
    have base : ∀ {u w}, AtStep u w → Good u → Good w := fun e => by
      induction e with
      | root d =>
        intro h
        cases d with
        | d01 | d02 => exact ⟨h.adm, h.nonvac, h.ind⟩
        | d03 | d05 => exact (ext (lr h).1 (lr h).2).1
        | d04 | d06 => exact (ext (lr h).2 (lr h).1).2
        | d07 =>
          have ⟨a, b, c⟩ := two (lr h).1 (lr h).2
          exact ⟨a.adm, ⟨c, b, a.nonvac⟩, h.ind.1.1, h.ind.2.1, a.ind⟩
        | d08 =>
          have ⟨a, b, c⟩ := two (lr h).2 (lr h).1
          exact ⟨⟨a.adm.2, a.adm.1⟩, ⟨c.symm, b.symm, a.nonvac.2, a.nonvac.1⟩, h.ind.2.1, h.ind.1.1, a.ind.2, a.ind.1⟩
      | bothUniv | bothExist => exact fun h => (ext (lr h).1 (lr h).2).1
      | negative _ ih => exact fun h => have k := ih ⟨h.adm, h.nonvac, h.ind⟩; ⟨k.adm, k.nonvac, k.ind⟩
      | left _ ih => exact fun h => have k := ih (lr h).1; ⟨⟨k.adm, h.adm.2⟩, ⟨k.nonvac, h.nonvac.2⟩, k.ind, h.ind.2⟩
      | right _ ih => exact fun h => have k := ih (lr h).2; ⟨⟨h.adm.1, k.adm⟩, ⟨h.nonvac.1, k.nonvac⟩, h.ind.1, k.ind⟩
      | binder e ih => exact fun h => have k := ih ⟨h.adm, h.nonvac.2, h.ind.2⟩; ⟨k.adm, ⟨us (.base e) 0 h.nonvac.1, k.nonvac⟩, h.ind.1, k.ind⟩
    intro u w e
    induction e with
    | base e => exact base e
    | ext03 | ext05 => exact fun h => (ext (lr h).1 (lr h).2).1
    | ext04 | ext06 => exact fun h => (ext (lr h).2 (lr h).1).2
    | negative _ ih => exact fun h => have k := ih ⟨h.adm, h.nonvac, h.ind⟩; ⟨k.adm, k.nonvac, k.ind⟩
    | left _ ih => exact fun h => have k := ih (lr h).1; ⟨⟨k.adm, h.adm.2⟩, ⟨k.nonvac, h.nonvac.2⟩, k.ind, h.ind.2⟩
    | right _ ih => exact fun h => have k := ih (lr h).2; ⟨⟨h.adm.1, k.adm⟩, ⟨h.nonvac.1, k.nonvac⟩, h.ind.1, k.ind⟩
    | binder e ih => exact fun h => have k := ih ⟨h.adm, h.nonvac.2, h.ind.2⟩; ⟨k.adm, ⟨us e 0 h.nonvac.1, k.nonvac⟩, h.ind.1, k.ind⟩
  exact ⟨xstep_ready e h.ready.1 h.ready.2, good e h.good⟩

/-- **Every stage stays within `GTrace`**, for definitions read from left to right in admissible formulas. -/
theorem gtrace_of_rep (sup : GenX.Supply G) (d : Rep (Fine G) G n p) : GTrace G p := by
  have st : ∀ {u w}, RStep n u w → XAtStep u w := fun e => by
    induction e with
    | base e => exact .base e
    | ext03 => exact .ext03
    | ext04 => exact .ext04
    | ext05 => exact .ext05
    | ext06 => exact .ext06
    | negative _ ih => exact .negative ih
    | left _ ih => exact .left ih
    | right _ ih => exact .right ih
    | binder _ ih => exact .binder ih
  induction d with
  | base d => exact .base (hist_trace d)
  | pm91 _ a b => exact .base (.pm91 a b)
  | pm911 _ a b c d e f i => exact .g911 a b c d e f i
  | detach _ _ ih jh => exact .detach ih jh
  | context s _ ih => exact .context (st s) ih
  | unfoldDef s _ o _ ih => exact .detach ih (.context (.left (.negative (.base s))) (.base (trace_id sup (xstep_fine (.base s) o))))
  | generalize a b _ ih => exact .generalize a b ih
/-- **Every theorem of `GTrace`, so of `Trace` and `XTrace`, is reached at some stage.** -/
theorem rep_of_gtrace (d : GTrace G p) : ∃ n, Rep (fun _ => True) G n p := by
  have gv : ∀ p, Given (GenX.qc p + 1) p := fun p => .inr ⟨Nat.succ_pos _, Nat.le_succ _⟩
  have st : ∀ {u w}, XAtStep u w → ∃ n, RStep n u w := fun e => by
    induction e with
    | base e => exact ⟨0, .base e⟩
    | ext03 => exact ⟨_, .ext03 (gv _)⟩
    | ext04 => exact ⟨_, .ext04 (gv _)⟩
    | ext05 => exact ⟨_, .ext05 (gv _)⟩
    | ext06 => exact ⟨_, .ext06 (gv _)⟩
    | negative _ ih => exact ih.imp fun _ => .negative
    | left _ ih => exact ih.imp fun _ => .left
    | right _ ih => exact ih.imp fun _ => .right
    | binder _ ih => exact ih.imp fun _ => .binder
  have det : ∀ {u w}, (∃ n, Rep (fun _ => True) G n u) → (∃ n, Rep (fun _ => True) G n (u ⇒ w)) → ∃ n, Rep (fun _ => True) G n w := fun ⟨n, a⟩ ⟨m, b⟩ =>
    ⟨max n m, .detach (rep_mono (Nat.le_max_left _ _) a) (rep_mono (Nat.le_max_right _ _) b)⟩
  have con : ∀ {u w}, XAtStep u w → (∃ n, Rep (fun _ => True) G n w) → ∃ n, Rep (fun _ => True) G n u := fun e ⟨n, a⟩ => by
    obtain ⟨m, e⟩ := st e
    exact ⟨max n m, .context (rstep_mono (Nat.le_max_right _ _) e) (rep_mono (Nat.le_max_left _ _) a)⟩
  induction d with
  | base d =>
    generalize e : Method.original = o at d
    induction d with
    | pm911 f => exact ⟨0, .base (.pm911 f)⟩
    | pm16 a b c d f g => exact ⟨0, .base (.pm16 a b c d f g)⟩
    | pm15 a b c d f g => exact ⟨0, .base (.pm15 a b c d f g)⟩
    | pm14 a b c d => exact ⟨0, .base (.pm14 a b c d)⟩
    | pm13 a b c d => exact ⟨0, .base (.pm13 a b c d)⟩
    | pm12 a b => exact ⟨0, .base (.pm12 a b)⟩
    | pm21 a b => exact ⟨0, .base (.pm21 a b)⟩
    | pm91 a b => exact ⟨_, .pm91 (gv _) a b⟩
    | detach _ _ ih jh => exact det (ih e) (jh e)
    | fold s _ ih => exact con (.base (.root s)) (ih e)
    | foldLeft s _ ih => exact con (.base (.left (.root s))) (ih e)
    | context s _ ih => exact con (.base s) (ih e)
    | unfoldDef s r _ ih => exact (ih e).imp fun _ => .unfoldDef s r trivial
    | generalize a b _ ih => exact (ih e).imp fun _ => .generalize a b
    | pm101 => cases e
  | context s _ ih => exact con s ih
  | detach _ _ ih jh => exact det ih jh
  | generalize a b _ ih => exact ih.imp fun _ => .generalize a b
  | g911 a b c d e f g => exact ⟨_, .pm911 (gv _) a b c d e f g⟩

/-! ## No stage is the last -/

/-- **At stage n at most 2n+1 quantifiers come out as ∃.** -/
theorem rep_cnt (d : Rep U G n p) : (cnt p).1 ≤ 2 * n + 1 := by
  have gc : ∀ {q}, Given n q → GenX.qc q ≤ n := fun {q} g => g.elim (fun l => by have := cnt_qc q; rw [cnt_plain l] at this; omega) And.right
  have st : ∀ {u w}, RStep n u w → cnt u = cnt w := fun e => by
    induction e with
    | base e => exact cnt_step e
    | ext03 | ext04 | ext05 | ext06 => simp only [cnt, shift, cnt_apply]; rw [Prod.mk.injEq]; constructor <;> omega
    | negative _ ih | left _ ih | right _ ih => simp only [cnt, ih]
    | @binder _ _ q _ _ ih => cases q <;> simp only [cnt, ih]
  induction d with
  | base d => exact Nat.le_trans (histX_cnt (hist_histX d)) (by omega)
  | @pm91 u _ _ g _ _ => have := gc g; have := cnt_qc u; simp only [cnt, cnt_apply]; omega
  | @pm911 u _ _ g => have := gc g; have := cnt_qc u; simp only [cnt, cnt_apply]; omega
  | detach _ _ _ jh => simp only [cnt] at jh; omega
  | context s _ ih => rw [st s]; exact ih
  | unfoldDef s _ _ _ ih => rw [← cnt_step s]; exact ih
  | generalize _ _ _ ih => simpa only [generalizeF, abstractF, cnt, cnt_apply] using ih
/-- ∗9·1 at a function with more than 2n quantifiers is not a theorem of stage n. -/
theorem not_91_rep (y : Nat) (h : 2 * n < GenX.qc u) : ¬ Rep U G n (at' y u ⇒ .bind exist k u) := fun d => by
  have c := rep_cnt d
  have := cnt_qc u
  simp only [cnt, cnt_apply] at c; omega

/-- A function with n quantifiers: A(x, x) ∨ (∃y).A(y, y) ∨ …. -/
def many : Nat → F
  | 0 => Obs.A (bound 0) (bound 0)
  | n+1 => disj (many n) (ex (Obs.A (bound 0) (bound 0)))
theorem many_spec : ∀ n, GenX.qc (many n) = n ∧ Body Obs.ctxO (many n) ∧ GenX.Uses 0 (many n)
  | 0 => ⟨rfl, ⟨by show BodyAt Obs.ctxO .ind (Obs.A (bound 0) (bound 0)); unfold BodyAt; rd, goodB_ok rfl⟩, .inr rfl⟩
  | n+1 => by
    obtain ⟨a, b, c⟩ := many_spec n
    have g : Good (ex (Obs.A (bound 0) (bound 0))) := goodB_ok rfl
    have t : BodyAt Obs.ctxO .ind (ex (Obs.A (bound 0) (bound 0))) := by unfold BodyAt; rd
    exact ⟨congrArg Nat.succ a, b.disj ⟨t, g⟩, .inl c⟩
/-- **No finite number of repetitions gives all that the process gives**, nor all of `Trace`. -/
theorem rep_strict (n : Nat) : ∃ p, Fine Obs.ctxO p ∧ Tr Obs.ctxO p ∧ (∃ m, Rep (fun _ => True) Obs.ctxO m p) ∧ ¬ Rep (fun _ => True) Obs.ctxO n p := by
  obtain ⟨a, b, c⟩ := many_spec (2 * n + 1)
  obtain ⟨y, hy, _⟩ := supplyO (.atom (free 0))
  have d : Tr Obs.ctxO (at' y (many (2 * n + 1)) ⇒ ex (many (2 * n + 1))) := .pm91 hy b.body
  exact ⟨_, (b.at' hy).neg.disj (Fine.bind exist b c), d, rep_of_gtrace (.base d), not_91_rep y (by rw [a]; exact Nat.lt_succ_self _)⟩

/-! ## The first repetition -/

/-- One repetition gives ∗9·1 at (∃y).elementary, hence everything in `Stage`: ∗9·21, ∗9·22 and ∗9·3 among it. -/
theorem stage_rep (d : Stage G p) : Rep (fun _ => True) G 1 p := by
  induction d with
  | pm12 a b => exact .base (.pm12 a b)
  | pm13 a b c d => exact .base (.pm13 a b c d)
  | pm14 a b c d => exact .base (.pm14 a b c d)
  | pm15 a b c d e f => exact .base (.pm15 a b c d e f)
  | pm16 a b c d e f => exact .base (.pm16 a b c d e f)
  | pm21 a b => exact .base (.pm21 a b)
  | @pm91 u _ _ a b c =>
    refine .pm91 ?_ b c
    have z : ∀ {q}, Plain q → GenX.qc q = 0 := fun {q} l => by have := cnt_qc q; rw [cnt_plain l] at this; exact this.symm
    match u, a with
    | .bind .exist _ p, a => exact .inr ⟨Nat.zero_lt_one, by show GenX.qc p + 1 ≤ 1; rw [z (q := p) a]; exact Nat.le_refl _⟩
    | .atom _, a => exact .inl a
    | .neg _, a => exact .inl a
    | .disj _ _, a => exact .inl a
  | pm911 a => exact .base (.pm911 a)
  | detach _ _ ih jh => exact .detach ih jh
  | context s _ ih => exact .context (.base s) ih
  | unfoldDef s r _ ih => exact .unfoldDef s r trivial ih
  | generalize a b _ ih => exact .generalize a b ih

/-- **∗9·31 at the first repetition**, by its printed lines: ∗9·03 with (∃z).φz as side formula, φ elementary. -/
theorem rep_931 (sup : GenX.Supply G) (hu : Body G u) (ou : GenX.Uses 0 u) (l : Plain u) : Rep U G 1 (disj (ex u) (ex u) ⇒ ex u) := by
  have gE : Given 1 (ex u) := .inr ⟨Nat.zero_lt_one, by show GenX.qc u + 1 ≤ 1; have := cnt_qc u; rw [cnt_plain l] at this; omega⟩
  have gen : ∀ {z w}, G z = some .ind → ¬ Occurs z w → GenX.Uses 0 w → Rep U G 1 (at' z w) → Rep U G 1 (every w) := fun {z w} hz f o h => by
    have := Rep.generalize hz (occurs_open o z) h
    rwa [show generalizeF z .ind (at' z w) = every w from congrArg (F.bind univ .ind) (close_open_fresh f)] at this
  have l2 : ∀ x, G x = some .ind → Rep U G 1 (ex (disj (shift (at' x u)) u) ⇒ ex u) := fun x hx => by
    obtain ⟨y, hy, f⟩ := sup (disj (at' x u) u)
    refine .context (.left (.base (.root .d02))) (.context (.ext03 gE) ?_)
    refine gen hy (fun o => o.elim (fun o => o.elim (fun o => f (.inl (occ_sh.mp o))) fun o => f (.inr o)) fun o => f (.inr (show Occurs y (ex u) from occ_sh.mp o))) (.inl (.inr ou)) ?_
    show Rep U G 1 (disj (.neg (disj (at' y (shift (at' x u))) (at' y u))) (at' y (shift (ex u))))
    rw [show at' y (shift (at' x u)) = at' x u from open_shift _ _, show at' y (shift (ex u)) = ex u from open_shift _ _]
    exact .base (.pm911 ⟨hx, hy, l, hu.body, rfl, rfl⟩)
  have l3 : Rep U G 1 (every (ex (disj (shift u) (insertOuter u)) ⇒ shift (ex u))) := by
    obtain ⟨x, hx, f⟩ := sup u
    refine gen hx (fun o => o.elim (fun o => o.elim (f ∘ occ_sh.mp) (f ∘ occ_ins.mp)) (fun o => f (show Occurs x (ex u) from occ_sh.mp o))) (.inl (.inl (uses_sh ou))) ?_
    show Rep U G 1 (disj (.neg (ex (disj (applyF (under (openA (free x))) (shift u)) (applyF (under (openA (free x))) (insertOuter u))))) (at' x (shift (ex u))))
    rw [open_sh, open_ins, show at' x (shift (ex u)) = ex u from open_shift _ _]
    exact l2 x hx
  exact .context (.left (.negative (.ext05 gE))) (.context (.left (.negative (.binder (.ext06 (.inl l)))))
    (.context (.left (.base (.root .d02))) (.context (.ext03 gE) l3)))
end M2.SectionB.Hist

#print axioms M2.SectionB.Hist.given_mono
#print axioms M2.SectionB.Hist.rstep_mono
#print axioms M2.SectionB.Hist.rep_mono
#print axioms M2.SectionB.Hist.rep_zero
#print axioms M2.SectionB.Hist.xstep_fine
#print axioms M2.SectionB.Hist.gtrace_of_rep
#print axioms M2.SectionB.Hist.rep_of_gtrace
#print axioms M2.SectionB.Hist.rep_cnt
#print axioms M2.SectionB.Hist.not_91_rep
#print axioms M2.SectionB.Hist.many_spec
#print axioms M2.SectionB.Hist.rep_strict
#print axioms M2.SectionB.Hist.stage_rep
#print axioms M2.SectionB.Hist.rep_931
