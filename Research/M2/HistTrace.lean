import Research.M2.TraceQuantified

/-
CC-129, CC-130 · ∗9 with ∗9·1 and ∗9·11 for elementary functions only.
Experimental, AI-drafted, pending review by Codex. `Trace` is not changed.

PM 1910, p. 134: "In what follows the single letters p and q will represent elementary
propositions, and so will φx, ψx, etc." P. 136: ∗9·1 and ∗9·11 "effect the passage from
elementary to first-order propositions".

`HTrace S A G` has the rules of `Trace`, with two things left open:
  S : which steps count as definitions (∗9·01–∗9·08);
  A : the matrices at which ∗9·1 may be used.
`Hist`  : S = `AtStep`, as in `Trace`; A = elementary. **The restricted calculus of CC-129.**
`Stage` : A = elementary, or one existential quantifier before an elementary matrix. This is
          what line (3) of the printed demonstrations of ∗9·21 and ∗9·22 uses.
`HistX` : A = elementary; ∗9·03–∗9·06 with any side formula, as in `XTrace`.
∗9·11 is for elementary matrices in all of them, and in `Trace` (`Fits911.elementary`).
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules

/-! ## The calculi -/

inductive HTrace (S : F → F → Prop) (A : F → Prop) (G : Ctx) : F → Prop where
  -- ∗1·2–∗1·6 and ∗2·1, at elementary propositions.
  | pm12 {u : F} : Plain u → Ready G u → HTrace S A G (impliesF (disj u u) u)
  | pm13 {u v : F} : Plain u → Plain v → Ready G u → Ready G v → HTrace S A G (impliesF v (disj u v))
  | pm14 {u v : F} : Plain u → Plain v → Ready G u → Ready G v → HTrace S A G (impliesF (disj u v) (disj v u))
  | pm15 {u v w : F} : Plain u → Plain v → Plain w → Ready G u → Ready G v → Ready G w →
      HTrace S A G (impliesF (disj u (disj v w)) (disj v (disj u w)))
  | pm16 {u v w : F} : Plain u → Plain v → Plain w → Ready G u → Ready G v → Ready G w →
      HTrace S A G (impliesF (impliesF v w) (impliesF (disj u v) (disj u w)))
  | pm21 {u : F} : Plain u → Ready G u → HTrace S A G (disj (.neg u) u)
  -- ∗9·1, only at the matrices that A admits.
  | pm91 {u : F} {y : Nat} {k : Ty} : A u → G y = some k → BodyAt G k u →
      HTrace S A G (impliesF (instantiateF (free y) u) (.bind exist k u))
  -- ∗9·11, elementary matrices.
  | pm911 {i j : Nat} {k : Ty} {u l r : F} : Fits911 G i j k u l r → HTrace S A G (impliesF (disj l r) (.bind exist k u))
  -- ∗9·12.
  | detach {u w : F} : HTrace S A G u → HTrace S A G (impliesF u w) → HTrace S A G w
  -- The definitions, read in either direction.
  | context {u w : F} : S u w → HTrace S A G w → HTrace S A G u
  | unfoldDef {u w : F} : S u w → Ready G u → HTrace S A G u → HTrace S A G w
  -- ∗9·13.
  | generalize {u : F} {y : Nat} {k : Ty} : G y = some k → Occurs y u → HTrace S A G u → HTrace S A G (generalizeF y k u)

/-- Elementary, or one existential quantifier before an elementary matrix. -/
def OneEx : F → Prop
  | .bind .exist _ p => Plain p
  | p => Plain p

abbrev Hist (G : Ctx) : F → Prop := HTrace AtStep Plain G
abbrev Stage (G : Ctx) : F → Prop := HTrace AtStep OneEx G
abbrev HistX (G : Ctx) : F → Prop := HTrace XAtStep Plain G

variable {S S' : F → F → Prop} {A A' : F → Prop} {G : Ctx} {p q r u v w a b : F} {x y z : Nat}

theorem HTrace.mono (hS : ∀ {u w}, S u w → S' u w) (hA : ∀ {u}, A u → A' u) (h : HTrace S A G p) : HTrace S' A' G p := by
  induction h with
  | pm12 a b => exact .pm12 a b
  | pm13 a b c d => exact .pm13 a b c d
  | pm14 a b c d => exact .pm14 a b c d
  | pm15 a b c d e f => exact .pm15 a b c d e f
  | pm16 a b c d e f => exact .pm16 a b c d e f
  | pm21 a b => exact .pm21 a b
  | pm91 a b c => exact .pm91 (hA a) b c
  | pm911 a => exact .pm911 a
  | detach _ _ ih jh => exact .detach ih jh
  | context s _ ih => exact .context (hS s) ih
  | unfoldDef s r _ ih => exact .unfoldDef (hS s) r ih
  | generalize a b _ ih => exact .generalize a b ih

/-- **Without the restriction it is `Trace`**, so the matrices of ∗9·1 are the only difference. -/
theorem trace_iff : Trace G .original p ↔ HTrace AtStep (fun _ => True) G p := by
  constructor
  · intro h
    generalize e : Method.original = m at h
    induction h with
    | pm911 h => exact .pm911 h
    | pm16 a b c d f g => exact .pm16 a b c d f g
    | pm15 a b c d f g => exact .pm15 a b c d f g
    | pm14 a b c d => exact .pm14 a b c d
    | pm13 a b c d => exact .pm13 a b c d
    | pm12 a b => exact .pm12 a b
    | pm21 a b => exact .pm21 a b
    | pm91 a b => exact .pm91 trivial a b
    | detach _ _ ih jh => exact .detach (ih e) (jh e)
    | fold s _ ih => exact .context (.root s) (ih e)
    | foldLeft s _ ih => exact .context (.left (.root s)) (ih e)
    | context s _ ih => exact .context s (ih e)
    | unfoldDef s r _ ih => exact .unfoldDef s r (ih e)
    | generalize a b _ ih => exact .generalize a b (ih e)
    | pm101 => cases e
  · intro h
    induction h with
    | pm12 a b => exact .pm12 a b
    | pm13 a b c d => exact .pm13 a b c d
    | pm14 a b c d => exact .pm14 a b c d
    | pm15 a b c d e f => exact .pm15 a b c d e f
    | pm16 a b c d e f => exact .pm16 a b c d e f
    | pm21 a b => exact .pm21 a b
    | pm91 _ b c => exact .pm91 b c
    | pm911 a => exact .pm911 a
    | detach _ _ ih jh => exact .detach ih jh
    | context s _ ih => exact .context s ih
    | unfoldDef s r _ ih => exact .unfoldDef s r ih
    | generalize a b _ ih => exact .generalize a b ih

theorem hist_trace (h : Hist G p) : Trace G .original p := trace_iff.mpr (h.mono id fun _ => trivial)
theorem oneEx_of_plain : ∀ {p : F}, Plain p → OneEx p
  | .atom _, h => h
  | .neg _, h => h
  | .disj _ _, h => h
  | .bind _ _ _, h => h.elim
theorem hist_stage (h : Hist G p) : Stage G p := h.mono id oneEx_of_plain
theorem stage_trace (h : Stage G p) : Trace G .original p := trace_iff.mpr (h.mono id fun _ => trivial)
theorem hist_histX (h : Hist G p) : HistX G p := h.mono .base id

/-! ## The prefix that the definitions give a formula -/

/-- The quantifiers of a disjunction, in the order of ∗9·03–∗9·08: ∀ before ∃. -/
def mix : List Q → List Q → List Q
  | [], l => l
  | k, [] => k
  | .univ :: k, .univ :: l => .univ :: mix k (.univ :: l)
  | .univ :: k, .exist :: l => .univ :: .exist :: mix k l
  | .exist :: k, .univ :: l => .univ :: .exist :: mix k l
  | .exist :: k, .exist :: l => .exist :: mix k (.exist :: l)
/-- The prefix of a formula, when all its quantifiers are brought to the front. -/
def pre : F → List Q
  | .atom _ => []
  | .neg p => (pre p).map flipQ
  | .disj p r => mix (pre p) (pre r)
  | .bind q _ p => q :: pre p

theorem mix_nil (k : List Q) : mix k [] = k := by cases k with
  | nil => rfl
  | cons q k => cases q <;> rfl
theorem pre_apply (s : Action) (p : F) : pre (applyF s p) = pre p := by
  induction p generalizing s with
  | atom => rfl
  | neg p ih => show (pre (applyF s p)).map flipQ = _; rw [ih]; rfl
  | disj p r ih jh => show mix (pre (applyF s p)) (pre (applyF s r)) = _; rw [ih, jh]; rfl
  | bind q k p ih => show q :: pre (applyF (under s) p) = _; rw [ih]; rfl
theorem pre_plain : ∀ {p : F}, Plain p → pre p = []
  | .atom _, _ => rfl
  | .neg p, h => by show (pre p).map flipQ = []; rw [pre_plain (p := p) h]; rfl
  | .disj p r, h => by show mix (pre p) (pre r) = []; rw [pre_plain h.1, pre_plain h.2]; rfl
  | .bind _ _ _, h => h.elim
theorem pre_length (p : F) : (pre p).length = GenX.qc p := by
  have m : ∀ k l, (mix k l).length = k.length + l.length := by
    intro k l
    induction k, l using mix.induct <;> simp_all [mix, mix_nil] <;> omega
  induction p with
  | atom => rfl
  | neg p ih => show ((pre p).map flipQ).length = _; rw [List.length_map, ih]; rfl
  | disj p r ih jh => show (mix _ _).length = _; rw [m, ih, jh]; rfl
  | bind q k p ih => show (pre p).length + 1 = _; rw [ih]; rfl
/-- **The definitions of `Trace` do not change the prefix.** -/
theorem pre_step (e : AtStep u w) : pre u = pre w := by
  induction e with
  | root d =>
    cases d with
    | d01 | d02 => rfl
    | d03 l => show mix (_ :: _) (pre _) = _ :: mix _ (pre (shift _)); rw [pre_apply, pre_plain l, mix_nil, mix_nil]
    | d04 l => show mix (pre _) (_ :: _) = _ :: mix (pre (shift _)) _; rw [pre_apply, pre_plain l]; rfl
    | d05 l => show mix (_ :: _) (pre _) = _ :: mix _ (pre (shift _)); rw [pre_apply, pre_plain l, mix_nil, mix_nil]
    | d06 l => show mix (pre _) (_ :: _) = _ :: mix (pre (shift _)) _; rw [pre_apply, pre_plain l]; rfl
    | d07 => show _ = _ :: _ :: mix (pre (shift _)) (pre (insertOuter _)); rw [pre_apply, pre_apply]; rfl
    | d08 => show _ = _ :: _ :: mix (pre (insertOuter _)) (pre (shift _)); rw [pre_apply, pre_apply]; rfl
  | bothUniv => show _ = _ :: mix _ (pre (shift _)); rw [pre_apply]; rfl
  | bothExist => show _ = _ :: mix _ (pre (shift _)); rw [pre_apply]; rfl
  | negative _ ih => show List.map _ _ = List.map _ _; rw [ih]
  | left _ ih => show mix _ _ = mix _ _; rw [ih]
  | right _ ih => show mix _ _ = mix _ _; rw [ih]
  | binder _ ih => show _ :: _ = _ :: _; rw [ih]
theorem mix_right (k l : List Q) : l.Sublist (mix k l) := by
  induction k, l using mix.induct <;> simp_all [mix, List.Sublist.cons]

/-- A class of prefixes that the rules cannot leave. -/
structure Closed (K : List Q → Prop) : Prop where
  nil : K []
  one : K [exist]
  all : ∀ {l}, K l → K (univ :: l)
  sub : ∀ {k l}, k.Sublist l → K l → K k
/-- **Every theorem keeps its prefix in K**, if the instances of ∗9·1 do. -/
theorem stays {K : List Q → Prop} (c : Closed K) (hA : ∀ {u}, A u → K (mix ((pre u).map flipQ) (exist :: pre u)))
    (h : HTrace AtStep A G p) : K (pre p) := by
  have np : ∀ {p}, Plain p → K (pre p) := fun h => by rw [pre_plain h]; exact c.nil
  induction h with
  | pm12 a _ => exact np ⟨⟨a, a⟩, a⟩
  | pm13 a b _ _ => exact np ⟨b, a, b⟩
  | pm14 a b _ _ => exact np ⟨⟨a, b⟩, b, a⟩
  | pm15 a b d _ _ _ => exact np ⟨⟨a, b, d⟩, b, a, d⟩
  | pm16 a b d _ _ _ => exact np ⟨⟨b, d⟩, ⟨a, b⟩, a, d⟩
  | pm21 a _ => exact np ⟨a, a⟩
  | @pm91 u y k a _ _ =>
    show K (mix ((pre (instantiateF (free y) u)).map flipQ) (exist :: pre u))
    rw [pre_apply]; exact hA a
  | @pm911 i j k u l r f =>
    show K (mix ((mix (pre l) (pre r)).map flipQ) (exist :: pre u))
    rw [f.leftEq, f.rightEq, pre_apply, pre_apply, pre_plain f.elementary]; exact c.one
  | detach _ _ _ jh => exact c.sub (mix_right _ _) jh
  | context s _ ih => rw [pre_step s]; exact ih
  | unfoldDef s _ _ ih => rw [← pre_step s]; exact ih
  | generalize _ _ _ ih => show K (univ :: pre (applyF _ _)); rw [pre_apply]; exact c.all ih

/-- ∀…∀, or ∀…∀∃. -/
def low : List Q → Bool
  | [] => true
  | .univ :: l => low l
  | .exist :: l => l.isEmpty
/-- The same with at most two ∃ at the end. -/
def low2 : List Q → Bool
  | [] => true
  | .univ :: l => low2 l
  | .exist :: l => match l with | [] => true | [.exist] => true | _ => false

theorem low_closed : Closed (low · = true) where
  nil := rfl
  one := rfl
  all h := h
  sub {k l} s h := by
    induction s with
    | slnil => rfl
    | @cons k l q s ih => cases q with
      | univ => exact ih h
      | exist => have : l = [] := by simpa [low] using h
                 subst this; rw [List.sublist_nil.mp s]; rfl
    | @cons_cons k l q s ih => cases q with
      | univ => exact ih h
      | exist => have : l = [] := by simpa [low] using h
                 subst this; rw [List.sublist_nil.mp s]; rfl
theorem low2_ex {l : List Q} (h : low2 (exist :: l) = true) : l = [] ∨ l = [exist] := by
  match l, h with
  | [], _ => exact .inl rfl
  | [.exist], _ => exact .inr rfl
theorem low2_closed : Closed (low2 · = true) where
  nil := rfl
  one := rfl
  all h := h
  sub {k l} s h := by
    induction s with
    | slnil => rfl
    | @cons k l q s ih => cases q with
      | univ => exact ih h
      | exist => exact ih (by rcases low2_ex h with e | e <;> subst e <;> rfl)
    | @cons_cons k l q s ih => cases q with
      | univ => exact ih h
      | exist =>
        rcases low2_ex h with e | e <;> subst e
        · rw [List.sublist_nil.mp s]; rfl
        · cases s with
          | cons _ s => rw [List.sublist_nil.mp s]; rfl
          | cons_cons _ s => rw [List.sublist_nil.mp s]; rfl

/-- **Every theorem of the restricted calculus has the prefix ∀…∀ or ∀…∀∃.** -/
theorem hist_low (h : Hist G p) : low (pre p) = true := stays low_closed (fun h => by rw [pre_plain h]; rfl) h
/-- With ∗9·1 at (∃y).elementary as well, ∀…∀∃∃ is reached, and no more. -/
theorem stage_low (h : Stage G p) : low2 (pre p) = true := by
  refine stays low2_closed (fun {u} h => ?_) h
  match u, h with
  | .bind .exist _ p, h => rw [show pre (.bind exist _ p) = exist :: pre p from rfl, pre_plain (p := p) h]; rfl
  | .atom _, _ => rfl
  | .neg p, h => rw [pre_plain (p := .neg p) h]; rfl
  | .disj p r, h => rw [pre_plain (p := .disj p r) h]; rfl

/-! ## A count that is indifferent to the order of the quantifiers -/

/-- Quantifiers that come out existential, and universal. -/
def cnt : F → Nat × Nat
  | .atom _ => (0, 0)
  | .neg p => ((cnt p).2, (cnt p).1)
  | .disj p r => ((cnt p).1 + (cnt r).1, (cnt p).2 + (cnt r).2)
  | .bind .exist _ p => ((cnt p).1 + 1, (cnt p).2)
  | .bind .univ _ p => ((cnt p).1, (cnt p).2 + 1)
theorem cnt_apply (s : Action) (p : F) : cnt (applyF s p) = cnt p := by
  induction p generalizing s with
  | atom => rfl
  | neg p ih => simp only [applyF, cnt, ih]
  | disj p r ih jh => simp only [applyF, cnt, ih, jh]
  | bind q k p ih => cases q <;> simp only [applyF, cnt, ih]
theorem cnt_plain : ∀ {p : F}, Plain p → cnt p = (0, 0)
  | .atom _, _ => rfl
  | .neg p, h => by simp only [cnt, cnt_plain (p := p) h]
  | .disj p r, h => by simp only [cnt, cnt_plain h.1, cnt_plain h.2]
  | .bind _ _ _, h => h.elim
theorem cnt_step (e : AtStep u w) : cnt u = cnt w := by
  induction e with
  | root d => cases d <;> simp only [cnt, shift, insertOuter, cnt_apply] <;> (try rw [Prod.mk.injEq]) <;> (try constructor) <;> omega
  | bothUniv | bothExist => simp only [cnt, shift, cnt_apply]; rw [Prod.mk.injEq]; constructor <;> omega
  | negative _ ih | left _ ih | right _ ih => simp only [cnt, ih]
  | @binder _ _ q _ _ ih => cases q <;> simp only [cnt, ih]
/-- The extended scope definitions keep the count, though not the order. -/
theorem cnt_xstep (e : XAtStep u w) : cnt u = cnt w := by
  induction e with
  | base e => exact cnt_step e
  | ext03 | ext04 | ext05 | ext06 => simp only [cnt, shift, cnt_apply]; rw [Prod.mk.injEq]; constructor <;> omega
  | negative _ ih | left _ ih | right _ ih => simp only [cnt, ih]
  | @binder _ _ q _ _ ih => cases q <;> simp only [cnt, ih]
theorem cnt_qc (p : F) : (cnt p).1 + (cnt p).2 = GenX.qc p := by
  induction p with
  | atom => rfl
  | neg p ih => simp only [cnt, GenX.qc]; omega
  | disj p r ih jh => simp only [cnt, GenX.qc]; omega
  | bind q k p ih => cases q <;> simp only [cnt, GenX.qc] <;> omega
/-- **With ∗9·1 at elementary matrices, no theorem has two existential quantifiers**, whatever
    side formulas the scope definitions allow. -/
theorem histX_cnt (h : HistX G p) : (cnt p).1 ≤ 1 := by
  have np : ∀ {p}, Plain p → (cnt p).1 ≤ 1 := fun h => by rw [cnt_plain h]; exact Nat.zero_le _
  induction h with
  | pm12 a _ => exact np ⟨⟨a, a⟩, a⟩
  | pm13 a b _ _ => exact np ⟨b, a, b⟩
  | pm14 a b _ _ => exact np ⟨⟨a, b⟩, b, a⟩
  | pm15 a b d _ _ _ => exact np ⟨⟨a, b, d⟩, b, a, d⟩
  | pm16 a b d _ _ _ => exact np ⟨⟨b, d⟩, ⟨a, b⟩, a, d⟩
  | pm21 a _ => exact np ⟨a, a⟩
  | pm91 a _ _ => simp only [cnt, cnt_apply, cnt_plain a]; omega
  | pm911 f => simp only [cnt, f.leftEq, f.rightEq, cnt_apply, cnt_plain f.elementary]; omega
  | detach _ _ _ jh => simp only [cnt] at jh; omega
  | context s _ ih => rw [cnt_xstep s]; exact ih
  | unfoldDef s _ _ ih => rw [← cnt_xstep s]; exact ih
  | generalize _ _ _ ih => simpa only [generalizeF, abstractF, cnt, cnt_apply] using ih

/-! ## CC-131 to CC-133: ∗9·21, ∗9·22, ∗9·3 and ∗9·31 are not theorems of the restricted calculus

No condition on φ and ψ is needed, and no condition on the names in G. -/

/-- **∗9·21 is not derivable**, even with the extended scope definitions. -/
theorem not_921 (u v : F) : ¬ HistX G (every (u ⇒ v) ⇒ every u ⇒ every v) := fun h => by
  have := histX_cnt h; simp only [cnt] at this; omega
/-- **∗9·22 is not derivable**, even with the extended scope definitions. -/
theorem not_922 (u v : F) : ¬ HistX G (every (u ⇒ v) ⇒ ex u ⇒ ex v) := fun h => by
  have := histX_cnt h; simp only [cnt] at this; omega
/-- ∗9·3 is not derivable either. -/
theorem not_93 (u : F) : ¬ HistX G (disj (every u) (every u) ⇒ every u) := fun h => by
  have := histX_cnt h; simp only [cnt] at this; omega
/-- **∗9·31 is not derivable**, nor with ∗9·1 at matrices (∃y).elementary. -/
theorem not_931_stage (l : Plain u) : ¬ Stage G (disj (ex u) (ex u) ⇒ ex u) := fun h => by
  have := stage_low h
  simp only [pre, pre_plain l] at this
  exact absurd this (by decide)
theorem not_931 (u : F) : ¬ Hist G (disj (ex u) (ex u) ⇒ ex u) := fun h => by
  have c := histX_cnt (hist_histX h)
  simp only [cnt] at c
  have z : GenX.qc u = 0 := by have := cnt_qc u; omega
  have e : pre u = [] := List.length_eq_zero_iff.mp ((pre_length u).trans z)
  have := hist_low h
  simp only [pre, e] at this
  exact absurd this (by decide)
/-- **Generalized ∗9·1 is not admissible in the restricted calculus.** No instance of it at a matrix
    with a quantifier is derivable; in particular not the one in line (3) of the printed
    demonstrations of ∗9·21 and ∗9·22. -/
theorem not_91 {u : F} (y : Nat) (k : Ty) (h : 0 < GenX.qc u) : ¬ HistX G (at' y u ⇒ .bind exist k u) := fun d => by
  have c := histX_cnt d
  have := cnt_qc u
  simp only [at', instantiateF, cnt, cnt_apply] at c; omega
/-- Nor is generalized ∗9·11. -/
theorem not_911 {u : F} (x y : Nat) (k : Ty) (h : 0 < GenX.qc u) : ¬ HistX G (disj (at' x u) (at' y u) ⇒ .bind exist k u) := fun d => by
  have c := histX_cnt d
  have := cnt_qc u
  simp only [at', instantiateF, cnt, cnt_apply] at c; omega
end M2.SectionB.Hist

#print axioms M2.SectionB.Hist.HTrace.mono
#print axioms M2.SectionB.Hist.trace_iff
#print axioms M2.SectionB.Hist.hist_trace
#print axioms M2.SectionB.Hist.oneEx_of_plain
#print axioms M2.SectionB.Hist.hist_stage
#print axioms M2.SectionB.Hist.stage_trace
#print axioms M2.SectionB.Hist.hist_histX
#print axioms M2.SectionB.Hist.mix_nil
#print axioms M2.SectionB.Hist.pre_apply
#print axioms M2.SectionB.Hist.pre_plain
#print axioms M2.SectionB.Hist.pre_length
#print axioms M2.SectionB.Hist.pre_step
#print axioms M2.SectionB.Hist.mix_right
#print axioms M2.SectionB.Hist.stays
#print axioms M2.SectionB.Hist.low_closed
#print axioms M2.SectionB.Hist.low2_ex
#print axioms M2.SectionB.Hist.low2_closed
#print axioms M2.SectionB.Hist.hist_low
#print axioms M2.SectionB.Hist.stage_low
#print axioms M2.SectionB.Hist.cnt_apply
#print axioms M2.SectionB.Hist.cnt_plain
#print axioms M2.SectionB.Hist.cnt_step
#print axioms M2.SectionB.Hist.cnt_xstep
#print axioms M2.SectionB.Hist.cnt_qc
#print axioms M2.SectionB.Hist.histX_cnt
#print axioms M2.SectionB.Hist.not_921
#print axioms M2.SectionB.Hist.not_922
#print axioms M2.SectionB.Hist.not_93
#print axioms M2.SectionB.Hist.not_931_stage
#print axioms M2.SectionB.Hist.not_931
#print axioms M2.SectionB.Hist.not_91
#print axioms M2.SectionB.Hist.not_911
