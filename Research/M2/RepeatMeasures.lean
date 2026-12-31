import Research.M2.PracticeMinimum

/-
CC-156 · Ways to count how often the process of ∗9 is repeated.
Experimental, AI-drafted, pending review by Codex. No earlier calculus is changed.

What the authors say (1910): p. 133, the definitions reach two apparent variables "by merely repeating the
process"; p. 135, ∗9 proves that what holds of propositions with n apparent variables holds of those with n+1, so
that ten variables take ten applications of the same proof; p. 136, the definitions can be repeated for successive types.
They count apparent variables, in the propositions put for p, q, r. They do not say to what functions ∗9·1 is
to apply at each application. The header of `HistRepeat.lean` says that the text gives no way to count; that is wrong.

Formal choices compared here, each with ∗9·11 kept elementary, as in ∗9, where it is used once:
`Count n` : ∗9·1 at functions with at most n quantifiers.   At most n+1 of the quantifiers come out as ∃ (`count_cnt`).
`Depth d` : ∗9·1 at functions with at most d quantifiers one inside the other. At most d+1 ∃ one inside the other (`depth_chain`).
The first bound is reached at every stage (`count_sharp`), the second at d = 1 (`depth_not_prac`).
`letters_921` : for φ and ψ with n quantifiers each, ∗9·21 is at no stage of `Count` before 2n+1. So one
              application in PM's sense, which adds one variable to p, q, r, is not one stage of `Count`.
`depth_count` : `Depth 1` is in no `Count n`.   `count_depth` : `Count n` is in `Depth n`.
`count_all`   : the stages of `Count` together contain `XTrace`.
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X S11B S11 Multi

variable {G : Ctx} {A : F → Prop} {p q r u v w a b : F} {x y z c n m d : Nat} {k : Ty}

/-- The most quantifiers one inside the other. -/
def dep : F → Nat
  | .atom _ => 0
  | .neg p => dep p
  | .disj p r => max (dep p) (dep r)
  | .bind _ _ p => dep p + 1
abbrev Count (n : Nat) (G : Ctx) : F → Prop := HTrace XAtStep (fun u => GenX.qc u ≤ n) G
abbrev Depth (d : Nat) (G : Ctx) : F → Prop := HTrace XAtStep (fun u => dep u ≤ d) G

/-! ## By the number of quantifiers -/

/-- **With ∗9·11 elementary, a theorem of stage n has at most n+1 ∃.** With ∗9·11 repeated too the bound was 2n+1 (`rep_cnt`). -/
theorem count_cnt (h : Count n G p) : (cnt p).1 ≤ n + 1 := by
  have np : ∀ {p}, Plain p → (cnt p).1 ≤ n + 1 := fun h => by rw [cnt_plain h]; exact Nat.zero_le _
  induction h with
  | pm12 a _ => exact np ⟨⟨a, a⟩, a⟩
  | pm13 a b _ _ => exact np ⟨b, a, b⟩
  | pm14 a b _ _ => exact np ⟨⟨a, b⟩, b, a⟩
  | pm15 a b d _ _ _ => exact np ⟨⟨a, b, d⟩, b, a, d⟩
  | pm16 a b d _ _ _ => exact np ⟨⟨b, d⟩, ⟨a, b⟩, a, d⟩
  | pm21 a _ => exact np ⟨a, a⟩
  | @pm91 u _ _ a _ _ => have := cnt_qc u; simp only [cnt, cnt_apply]; omega
  | pm911 f => simp only [f.leftEq, f.rightEq, cnt, cnt_apply, cnt_plain f.elementary]; omega
  | detach _ _ _ jh => simp only [cnt] at jh; omega
  | context s _ ih => rw [cnt_xstep s]; exact ih
  | unfoldDef s _ _ ih => rw [← cnt_xstep s]; exact ih
  | generalize _ _ _ ih => simpa only [generalizeF, abstractF, cnt, cnt_apply] using ih
/-- The bound is reached, so that no stage is the last. -/
theorem count_sharp (n : Nat) : ∃ p, Count n Obs.ctxO p ∧ (cnt p).1 = n + 1 ∧ ∀ m, m < n → ¬ Count m Obs.ctxO p := by
  obtain ⟨a, b, _⟩ := many_spec n
  obtain ⟨y, hy, _⟩ := supplyO (.atom (free 0))
  have e : (cnt (at' y (many n) ⇒ ex (many n))).1 = n + 1 := by have := cnt_qc (many n); simp only [cnt, cnt_apply]; omega
  exact ⟨_, .pm91 (Nat.le_of_eq a) hy b.body, e, fun m h d => by have : (cnt (at' y (many n) ⇒ ex (many n))).1 ≤ m + 1 := count_cnt d; omega⟩
/-- **The variables of the letters against the quantifiers of the function.** ∗9·21 for φ and ψ is not at stage
    m of `Count` unless m is greater than the number of quantifiers of φ and ψ together. -/
theorem letters_921 (h : Count m G (every (u ⇒ v) ⇒ every u ⇒ every v)) : GenX.qc u + GenX.qc v + 1 ≤ m := by
  have := count_cnt h; have := cnt_qc u; have := cnt_qc v; simp only [cnt] at *; omega
/-- With ∗9·11 repeated too. -/
theorem letters_921_rep {U : F → Prop} (h : Rep U G m (every (u ⇒ v) ⇒ every u ⇒ every v)) : GenX.qc u + GenX.qc v + 1 ≤ 2 * m := by
  have := rep_cnt h; have := cnt_qc u; have := cnt_qc v; simp only [cnt] at *; omega
/-- For elementary φ and ψ the first stage is enough: it is line (3) of the print. -/
theorem letters_first (sup : GenX.Supply G) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (lu : Plain u) (lv : Plain v) :
    Count 1 G (every (u ⇒ v) ⇒ every u ⇒ every v) ∧ ¬ Count 0 G (every (u ⇒ v) ⇒ every u ⇒ every v) := by
  have z : ∀ {q : F}, Plain q → GenX.qc q = 0 := fun {q} l => by have := cnt_qc q; rw [cnt_plain l] at this; exact this.symm
  refine ⟨(line3_921 sup hu hv ou ov lu lv).mono id fun a => ?_, fun h => by have := letters_921 h; omega⟩
  rcases a with a | ⟨j, a, b, rfl, la, lb, _⟩
  · rw [z a]; exact Nat.zero_le _
  · show GenX.qc a + GenX.qc b + 1 ≤ 1; rw [z la, z lb]; exact Nat.le_refl _

/-! ## By the depth of quantifiers -/

/-- The most ∃ on one branch, and the most ∀. -/
def chain : F → Nat × Nat
  | .atom _ => (0, 0)
  | .neg p => ((chain p).2, (chain p).1)
  | .disj p r => (max (chain p).1 (chain r).1, max (chain p).2 (chain r).2)
  | .bind .exist _ p => ((chain p).1 + 1, (chain p).2)
  | .bind .univ _ p => ((chain p).1, (chain p).2 + 1)
theorem chain_apply (p : F) : ∀ s, chain (applyF s p) = chain p := by
  induction p with
  | atom => exact fun _ => rfl
  | neg p ih => exact fun s => by simp only [applyF, chain, ih]
  | disj p r ih jh => exact fun s => by simp only [applyF, chain, ih, jh]
  | bind c k p ih => exact fun s => by cases c <;> simp only [applyF, chain, ih]
theorem chain_dep (p : F) : (chain p).1 ≤ dep p ∧ (chain p).2 ≤ dep p := by
  induction p with
  | atom => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | neg p ih => exact ⟨ih.2, ih.1⟩
  | disj p r ih jh => simp only [chain, dep]; omega
  | bind c k p ih => cases c <;> simp only [chain, dep] <;> omega
theorem chain_go (p : F) : ((chain (go exist k p)).1 ≤ (chain p).1 + 1 ∧ (chain (go exist k p)).2 ≤ (chain p).2) ∧
    (chain (go univ k p)).1 ≤ (chain p).1 ∧ (chain (go univ k p)).2 ≤ (chain p).2 + 1 := by
  induction p with
  | atom | bind => exact ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, Nat.le_refl _, Nat.le_refl _⟩
  | neg p ih => simp only [go, flipQ, chain]; omega
  | disj p r ih jh =>
    by_cases hp : GenX.Uses 0 p
    · by_cases hr : GenX.Uses 0 r
      · simp only [go, hp, hr, ite_true, chain]; omega
      · simp only [go, hp, hr, ite_true, ite_false, chain, un, chain_apply]; omega
    · simp only [go, hp, ite_false, chain, un, chain_apply]; omega
theorem chain_sink (p : F) : ((chain (sink exist k p)).1 ≤ (chain p).1 + 1 ∧ (chain (sink exist k p)).2 ≤ (chain p).2) ∧
    (chain (sink univ k p)).1 ≤ (chain p).1 ∧ (chain (sink univ k p)).2 ≤ (chain p).2 + 1 := by
  unfold sink; split
  · exact chain_go p
  · rw [un, chain_apply]; omega
theorem chain_inner (p : F) : (chain (inner p)).1 ≤ (chain p).1 ∧ (chain (inner p)).2 ≤ (chain p).2 := by
  induction p with
  | atom => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | neg p ih => exact ⟨ih.2, ih.1⟩
  | disj p r ih jh => simp only [inner, chain]; omega
  | bind c k p ih => have := chain_sink (k := k) (inner p); cases c <;> simp only [inner, chain] <;> omega
/-- **At depth d a theorem has at most d+1 ∃ one inside the other**, once its quantifiers are pushed in. -/
theorem depth_chain (h : Depth d G p) : (chain (inner p)).1 ≤ d + 1 := by
  have pl : ∀ {p : F}, Plain p → chain p = (0, 0) := fun {p} h => by
    induction p with
    | atom => rfl
    | neg p ih => simp only [chain, ih h]
    | disj p r ih jh => simp only [chain, ih h.1, jh h.2]; rfl
    | bind => exact h.elim
  have np : ∀ {p}, Plain p → (chain (inner p)).1 ≤ d + 1 := fun h => by rw [inner_plain h, pl h]; exact Nat.zero_le _
  induction h with
  | pm12 a _ => exact np ⟨⟨a, a⟩, a⟩
  | pm13 a b _ _ => exact np ⟨b, a, b⟩
  | pm14 a b _ _ => exact np ⟨⟨a, b⟩, b, a⟩
  | pm15 a b d _ _ _ => exact np ⟨⟨a, b, d⟩, b, a, d⟩
  | pm16 a b d _ _ _ => exact np ⟨⟨b, d⟩, ⟨a, b⟩, a, d⟩
  | pm21 a _ => exact np ⟨a, a⟩
  | @pm91 u _ k a _ _ =>
    have := chain_dep u; have := chain_inner u; have := chain_sink (k := k) (inner u)
    simp only [inner, chain, inner_apply, chain_apply]; omega
  | @pm911 _ _ k u _ _ f =>
    have := chain_sink (k := k) u
    simp only [f.leftEq, f.rightEq, inner, chain, inner_apply, chain_apply, inner_plain f.elementary, pl f.elementary] at this ⊢; omega
  | detach _ _ _ jh => exact Nat.le_trans (Nat.le_max_right _ _) jh
  | context s _ ih => rw [inner_step s]; exact ih
  | unfoldDef s _ _ ih => rw [← inner_step s]; exact ih
  | generalize _ _ _ ih =>
    refine Nat.le_trans (chain_sink (inner (abstractF _ _))).2.1 ?_
    rw [inner_apply, chain_apply]; exact ih
theorem dep_qc (p : F) : dep p ≤ GenX.qc p := by
  induction p with
  | atom => exact Nat.le_refl _
  | neg p ih => exact ih
  | disj p r ih jh => simp only [dep, GenX.qc]; omega
  | bind _ _ p ih => exact Nat.succ_le_succ ih
theorem count_depth (h : Count n G p) : Depth n G p := h.mono id fun {u} a => Nat.le_trans (dep_qc u) a
/-- **The two ways of counting differ at once:** one level of depth holds theorems that are at no given stage of `Count`. -/
theorem depth_count (n : Nat) : ∃ p, Depth 1 Obs.ctxO p ∧ ¬ Count n Obs.ctxO p := by
  obtain ⟨a, b, _⟩ := many_spec (n + 1)
  obtain ⟨y, hy, _⟩ := supplyO (.atom (free 0))
  have e : ∀ n, dep (many n) ≤ 1 := fun n => by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.max_le.mpr ⟨ih, Nat.le_refl _⟩
  exact ⟨_, .pm91 (e _) hy b.body, fun d => by have := count_cnt d; have := cnt_qc (many (n + 1)); simp only [cnt, cnt_apply] at *; omega⟩
/-- `Prac` is at the first level of depth and, by `prac_ap`, short of all of it. -/
theorem depth_not_prac (hz : Obs.ctxO z = some .ind) : Depth 1 Obs.ctxO (deep z) ∧ (chain (inner (deep z))).1 = 2 ∧ ¬ Prac Obs.ctxO (deep z) := by
  have b : BodyAt Obs.ctxO .ind (ex (Obs.A (bound 1) (bound 0))) := by unfold BodyAt; rd
  exact ⟨.pm91 (u := ex (Obs.A (bound 1) (bound 0))) (Nat.le_refl _) hz b, by simp [inner, sink, go, GenX.Uses, UsesT, chain], not_in_prac (by no_ap)⟩

/-! ## All the stages together -/

/-- **Every theorem of `XTrace` is at some stage of `Count`**, though ∗9·11 is never used but for elementary functions. -/
theorem count_all (h : XTrace G p) : ∃ n, Count n G p := by
  have up : ∀ {n m p}, n ≤ m → Count n G p → Count m G p := fun h d => d.mono id fun a => Nat.le_trans a h
  have det : ∀ {u w}, (∃ n, Count n G u) → (∃ n, Count n G (u ⇒ w)) → ∃ n, Count n G w := fun ⟨n, a⟩ ⟨m, b⟩ =>
    ⟨max n m, .detach (up (Nat.le_max_left _ _) a) (up (Nat.le_max_right _ _) b)⟩
  induction h with
  | base d =>
    generalize e : Method.original = o at d
    induction d with
    | pm911 f => exact ⟨0, .pm911 f⟩
    | pm16 a b c d f g => exact ⟨0, .pm16 a b c d f g⟩
    | pm15 a b c d f g => exact ⟨0, .pm15 a b c d f g⟩
    | pm14 a b c d => exact ⟨0, .pm14 a b c d⟩
    | pm13 a b c d => exact ⟨0, .pm13 a b c d⟩
    | pm12 a b => exact ⟨0, .pm12 a b⟩
    | pm21 a b => exact ⟨0, .pm21 a b⟩
    | pm91 a b => exact ⟨_, .pm91 (Nat.le_refl _) a b⟩
    | detach _ _ ih jh => exact det (ih e) (jh e)
    | fold s _ ih => exact (ih e).imp fun _ => .context (.base (.root s))
    | foldLeft s _ ih => exact (ih e).imp fun _ => .context (.base (.left (.root s)))
    | context s _ ih => exact (ih e).imp fun _ => .context (.base s)
    | unfoldDef s r _ ih => exact (ih e).imp fun _ => .unfoldDef (.base s) r
    | generalize a b _ ih => exact (ih e).imp fun _ => .generalize a b
    | pm101 => cases e
  | context s _ ih => exact ih.imp fun _ => .context s
  | detach _ _ ih jh => exact det ih jh
  | generalize a b _ ih => exact ih.imp fun _ => .generalize a b
end M2.SectionB.Hist

#print axioms M2.SectionB.Hist.count_cnt
#print axioms M2.SectionB.Hist.count_sharp
#print axioms M2.SectionB.Hist.letters_921
#print axioms M2.SectionB.Hist.letters_921_rep
#print axioms M2.SectionB.Hist.letters_first
#print axioms M2.SectionB.Hist.chain_apply
#print axioms M2.SectionB.Hist.chain_dep
#print axioms M2.SectionB.Hist.chain_go
#print axioms M2.SectionB.Hist.chain_sink
#print axioms M2.SectionB.Hist.chain_inner
#print axioms M2.SectionB.Hist.depth_chain
#print axioms M2.SectionB.Hist.dep_qc
#print axioms M2.SectionB.Hist.count_depth
#print axioms M2.SectionB.Hist.depth_count
#print axioms M2.SectionB.Hist.depth_not_prac
#print axioms M2.SectionB.Hist.count_all
