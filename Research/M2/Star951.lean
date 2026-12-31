import Research.M2.SectionB

/-
CL-039 · ∗9·51, ∗9·511, ∗9·52 and ∗9·521 (1910 pp. 141–142).

Each follows the printed pattern for ∗9·51 and ∗9·52:

1. "∗1·6": for ∗9·51, (p ⊃ φx) ⊃ (p∨r ⊃ φx∨r); for ∗9·52, (φx ⊃ q) ⊃ (φx∨r ⊃ q∨r).
   Both put the added disjunct on the right. Literal ∗1·6 puts it on the left,
   so as for ∗9·5 the line comes from `Scope95.right_sum` (Sum with Perm, the
   ∗2·36/∗2·38 pattern).
2. "∗9·13·21" or "∗9·13·22": generalize x, then ∗9·21 or ∗9·22 at the two
   elementary bodies (`Scope934.both`).
3. The printed folds ∗9·03·04 (∗9·51), ∗9·05·01 and ∗9·03 (∗9·52), and their
   existential counterparts for the "[As above]" entries ∗9·511 and ∗9·521.

Names: 0 is the individual x, 1 is p, 2 is φ, 3 is r. For ∗9·52/∗9·521, q is name 1
and r is name 3. No `Trace` rule, `AtStep` case, `Expands` case or Lean axiom is
added. AI-drafted, pending review.
-/
namespace M2.SectionB.Star951
open T F Q Scope921 Scope934 Scope94 Scope95

/-! ### A Boolean occurrence check, to discharge `Occurs` side conditions -/

def fvB (x : Nat) : T → Bool
  | .free y => Nat.beq y x
  | .bound _ => false
  | .app f a => fvB x f || fvB x a
  | .all _ t => fvB x t

def occB (x : Nat) : F → Bool
  | .atom t => fvB x t
  | .neg p => occB x p
  | .disj p r => occB x p || occB x r
  | .bind _ _ p => occB x p

theorem or_true_cases {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> first | exact .inl rfl | exact .inr rfl | exact absurd h Bool.false_ne_true

theorem fv_of (h : fvB x t = true) : FV x t := by
  induction t with
  | free y => exact Nat.eq_of_beq_eq_true h
  | bound _ => exact absurd h Bool.false_ne_true
  | app f a ih jh => exact (or_true_cases h).elim (fun l => .inl (ih l)) (fun r => .inr (jh r))
  | all _ t ih => exact ih h

theorem occurs_of (h : occB x u = true) : Occurs x u := by
  induction u with
  | atom t => exact fv_of h
  | neg p ih => exact ih h
  | disj p r ih jh => exact (or_true_cases h).elim (fun l => .inl (ih l)) (fun r => .inr (jh r))
  | bind _ _ p ih => exact ih h

/-! ### ∗9·51 and ∗9·511 -/

/-- The two bodies of ∗9·51 (2): p ⊃ φx and p∨r ⊃ φx∨r. -/
abbrev u51 : F := impliesF fixed base934
abbrev v51 : F := impliesF (disj fixed other) (disj base934 other)
/-- Line (1) at the real variable x = 0. -/
abbrev z51 : F := impliesF (impliesF fixed (fz 1)) (impliesF (disj fixed other) (disj (fz 1) other))

/-- ∗9·51: p .⊃. (x).φx :⊃:. p∨r .⊃: (x).φx .∨. r. -/
abbrev target51 (k : Q) : F :=
  impliesF (impliesF fixed (.bind k .ind base934))
    (impliesF (disj fixed other) (disj (.bind k .ind base934) other))

theorem elem_atoms (hp : G 1 = some .prop) (hf : G 2 = some (.arr .ind .prop))
    (hr : G 3 = some .prop) (hx : G 0 = some .ind) :
    Elem G fixed ∧ Elem G other ∧ Elem G (fz 1) ∧ BodyAt G .ind base934 := by
  have atomT : BodyAt G .ind base934 :=
    ⟨Has.ap (Has.var hf) (Has.idx rfl), True.intro, Nat.zero_lt_succ 0⟩
  exact ⟨⟨True.intro, Has.var hp, True.intro⟩, ⟨True.intro, Has.var hr, True.intro⟩,
    ⟨⟨True.intro, True.intro⟩, pm915_open atomT (Has.var hx) True.intro⟩, atomT⟩

theorem routes51 (hp : G 1 = some .prop) (hf : G 2 = some (.arr .ind .prop))
    (hr : G 3 = some .prop) (hx : G 0 = some .ind) :
    Trace G .original (target51 univ) ∧ Trace G .original (target51 exist) := by
  obtain ⟨ep, er, ex0, bt⟩ := elem_atoms hp hf hr hx
  have hu : BodyAt G .ind u51 := ⟨⟨Has.var hp, bt.1⟩, True.intro, bt.2⟩
  have hv : BodyAt G .ind v51 :=
    ⟨⟨⟨Has.var hp, Has.var hr⟩, bt.1, Has.var hr⟩, ⟨True.intro, True.intro⟩, bt.2, True.intro⟩
  have pz : Plain z51 := ⟨⟨True.intro, True.intro, True.intro⟩, ⟨True.intro, True.intro⟩,
    ⟨True.intro, True.intro⟩, True.intro⟩
  have pl : Plain (leftBody u51 v51) :=
    ⟨⟨True.intro, True.intro, True.intro⟩, ⟨True.intro, True.intro⟩, ⟨True.intro, True.intro⟩, True.intro⟩
  have mono := both (z := z51) hx hu hv pl
    ⟨pz, rfl, occurs_of rfl, rfl⟩ ⟨pz, rfl, occurs_of rfl, rfl⟩
  -- (1) by Sum with Perm, then ∗9·13.
  have one : Trace G .original z51 := right_sum er ep ex0
  have two : Trace G .original (every (impliesF u51 v51)) :=
    Trace.generalize hx (u := z51) (occurs_of rfl) one
  have plF : Plain (.neg fixed) := True.intro
  have plO : Plain other := True.intro
  have plN : Plain (.neg (disj fixed other)) := ⟨True.intro, True.intro⟩
  exact ⟨Trace.context (.left (.negative (.root (.d04 plF))))
      (Trace.context (.right (.right (.root (.d03 plO))))
        (Trace.context (.right (.root (.d04 plN))) (Trace.detach two mono.1))),
    Trace.context (.left (.negative (.root (.d06 plF))))
      (Trace.context (.right (.right (.root (.d05 plO))))
        (Trace.context (.right (.root (.d06 plN))) (Trace.detach two mono.2)))⟩

/-! ### ∗9·52 and ∗9·521 -/

/-- The bodies of ∗9·52 (2): φx ⊃ q and φx∨r ⊃ q∨r. -/
abbrev u52 : F := impliesF base934 fixed
abbrev v52 : F := impliesF (disj base934 other) (disj fixed other)
abbrev z52 : F := impliesF (impliesF (fz 1) fixed) (impliesF (disj (fz 1) other) (disj fixed other))

/-- ∗9·52: (x).φx .⊃. q :⊃:. (x).φx .∨. r :⊃. q∨r. With `exist`, ∗9·521. -/
abbrev target52 (k : Q) : F :=
  impliesF (impliesF (.bind k .ind base934) fixed)
    (impliesF (disj (.bind k .ind base934) other) (disj fixed other))

theorem routes52 (hp : G 1 = some .prop) (hf : G 2 = some (.arr .ind .prop))
    (hr : G 3 = some .prop) (hx : G 0 = some .ind) :
    Trace G .original (target52 univ) ∧ Trace G .original (target52 exist) := by
  obtain ⟨ep, er, ex0, bt⟩ := elem_atoms hp hf hr hx
  have hu : BodyAt G .ind u52 := ⟨⟨bt.1, Has.var hp⟩, bt.2, True.intro⟩
  have hv : BodyAt G .ind v52 :=
    ⟨⟨⟨bt.1, Has.var hr⟩, Has.var hp, Has.var hr⟩, ⟨bt.2, True.intro⟩, True.intro, True.intro⟩
  have pz : Plain z52 := ⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, ⟨⟨True.intro, True.intro⟩, True.intro⟩,
    True.intro, True.intro⟩
  have pl : Plain (leftBody u52 v52) :=
    ⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, ⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro, True.intro⟩
  have mono := both (z := z52) hx hu hv pl
    ⟨pz, rfl, occurs_of rfl, rfl⟩ ⟨pz, rfl, occurs_of rfl, rfl⟩
  have one : Trace G .original z52 := right_sum er ex0 ep
  have two : Trace G .original (every (impliesF u52 v52)) :=
    Trace.generalize hx (u := z52) (occurs_of rfl) one
  have plQ : Plain fixed := True.intro
  have plO : Plain other := True.intro
  have plS : Plain (disj fixed other) := ⟨True.intro, True.intro⟩
  -- ∗9·52 uses ∗9·22 (existential bodies after ∗9·01); ∗9·521 uses ∗9·21.
  exact ⟨Trace.context (.left (.negative (.left (.root .d01))))
      (Trace.context (.left (.negative (.root (.d05 plQ))))
        (Trace.context (.right (.left (.negative (.root (.d03 plO)))))
          (Trace.context (.right (.left (.root .d01)))
            (Trace.context (.right (.root (.d05 plS))) (Trace.detach two mono.2))))),
    Trace.context (.left (.negative (.left (.root .d02))))
      (Trace.context (.left (.negative (.root (.d03 plQ))))
        (Trace.context (.right (.left (.negative (.root (.d05 plO)))))
          (Trace.context (.right (.left (.root .d02)))
            (Trace.context (.right (.root (.d03 plS))) (Trace.detach two mono.1)))))⟩

end M2.SectionB.Star951

#print axioms M2.SectionB.Star951.fv_of
#print axioms M2.SectionB.Star951.occurs_of
#print axioms M2.SectionB.Star951.elem_atoms
#print axioms M2.SectionB.Star951.routes51
#print axioms M2.SectionB.Star951.routes52
