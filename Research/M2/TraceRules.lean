import Research.M2.Star10Elementary

/-
CC-121 · Rules for the original calculus `Trace`, with every step taken at names.
Experimental, AI-drafted, pending review by Codex. M2 is not changed.

`Trace` has ∗9·03–∗9·06 for a quantifier-free side formula only, and ∗1·2–∗1·6 at
quantifier-free formulas only. The rules below read the definitions it does have
(∗9·01–∗9·08 and the two cases `bothUniv`, `bothExist`) backwards, with ∗9·1 and ∗9·13.

`derives_complete` : every tautology in ∼ and ∨ is a theorem of Section A (Kalmár).
`ptaut`            : so every tautology is a theorem of `Trace` at quantifier-free formulas.
`mono_ex`          : from φz ⊃ ψz to (∃x).φx ⊃ (∃x).ψx, for *any* matrices φ, ψ.
-/
namespace M2.SectionB.TRules
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 GenP SupS G911X S911 Obs
open Principia (Formula Derives)
open Principia.Formula

/-! ## Every tautology is a theorem of Section A -/

def val (b : Nat → Bool) : Formula → Bool
  | .var k => b k
  | .neg p => !(val b p)
  | .disj p q => val b p || val b q
def top : Formula → Nat
  | .var k => k+1
  | .neg p => top p
  | .disj p q => max (top p) (top q)
def sgn (b : Bool) (p : Formula) : Formula := if b then p else .neg p

theorem link {h p q : Formula} (a : Derives (Principia.imp h p)) (k : Derives (Principia.imp p q)) : Derives (Principia.imp h q) :=
  .mp (.mp (Principia.PM_2_05 h p q) k) a
theorem link2 {h p q r : Formula} (a : Derives (Principia.imp h p)) (c : Derives (Principia.imp h q))
    (k : Derives (Principia.imp p (Principia.imp q r))) : Derives (Principia.imp h r) :=
  .mp (.mp (Principia.PM_2_77 h q r) (link a k)) c

theorem kalmar {h : Formula} (b : Nat → Bool) : ∀ p : Formula, (∀ k, k < top p → Derives (Principia.imp h (sgn (b k) (.var k)))) →
    Derives (Principia.imp h (sgn (val b p) p))
  | .var k, l => l k (Nat.lt_succ_self k)
  | .neg p, l => by
    have a := kalmar b p l
    show Derives (Principia.imp h (sgn (!(val b p)) (.neg p)))
    cases e : val b p <;> rw [e] at a
    · exact a
    · exact link a (Principia.PM_2_12 p)
  | .disj p q, l => by
    have a := kalmar b p fun k hk => l k (Nat.lt_of_lt_of_le hk (Nat.le_max_left _ _))
    have c := kalmar b q fun k hk => l k (Nat.lt_of_lt_of_le hk (Nat.le_max_right _ _))
    show Derives (Principia.imp h (sgn (val b p || val b q) (.disj p q)))
    cases e : val b p <;> rw [e] at a
    · cases e' : val b q <;> rw [e'] at c
      · -- ∼p ⊃ (∼q ⊃ ∼(p ∨ q))
        have k1 : Derives (Principia.imp (.neg p) (Principia.imp (.disj p q) q)) := Principia.PM_2_55 p q
        exact link2 a c (link k1 (Principia.PM_2_16 (.disj p q) q))
      · exact link c (.add p q)
    · exact link a (Principia.PM_2_2 p q)

/-- The same signed letters as one hypothesis. -/
def hyp (b : Nat → Bool) : Nat → Formula
  | 0 => Principia.imp (.var 0) (.var 0)
  | k+1 => Principia.PM_3_01 (hyp b k) (sgn (b k) (.var k))
theorem hyp_has (b : Nat → Bool) : ∀ n k, k < n → Derives (Principia.imp (hyp b n) (sgn (b k) (.var k)))
  | n+1, k, hk => by
    by_cases e : k = n
    · subst e; exact Principia.PM_3_27 _ _
    · exact link (Principia.PM_3_26 _ _) (hyp_has b n k (by omega))
theorem hyp_congr {b c : Nat → Bool} : ∀ n, (∀ k, k < n → b k = c k) → hyp b n = hyp c n
  | 0, _ => rfl
  | n+1, h => by show Principia.PM_3_01 _ _ = Principia.PM_3_01 _ _; rw [hyp_congr n fun k hk => h k (by omega), h n (by omega)]
theorem unhyp {p : Formula} : ∀ n, (∀ b, Derives (Principia.imp (hyp b n) p)) → Derives p
  | 0, l => .mp (l fun _ => true) (Principia.PM_2_08 _)
  | n+1, l => unhyp n fun b => by
    have get : ∀ x : Bool, Derives (Principia.imp (hyp b n) (Principia.imp (sgn x (.var n)) p)) := fun x => by
      have := l fun k => if k = n then x else b k
      have e : hyp (fun k => if k = n then x else b k) n = hyp b n := hyp_congr n fun k hk => by simp; omega
      have t : Derives (Principia.imp (Principia.PM_3_01 (hyp b n) (sgn x (.var n))) p) := by simpa [hyp, e] using this
      exact .mp (Principia.PM_3_3 _ _ _) t
    exact link2 (get true) (get false) (Principia.PM_2_61 (.var n) p)

/-- **Every tautology in ∼ and ∨ is a theorem of Section A.** -/
theorem derives_complete {p : Formula} (t : ∀ b, val b p = true) : Derives p :=
  unhyp (top p) fun b => by
    have k := kalmar b p (hyp_has b (top p))
    rwa [t b] at k

/-! ## Tautologies in `Trace`, at quantifier-free formulas -/

variable {G : Ctx} {u v w a b c p r : F} {x y z : Nat}

/-- The calculus `Trace`. -/
abbrev Tr (G : Ctx) (p : F) : Prop := Trace G .original p
/-- A quantifier-free admissible formula. -/
structure PF (G : Ctx) (p : F) : Prop where
  fine : Fine G p
  plain : Plain p
theorem PF.neg (h : PF G p) : PF G (.neg p) := ⟨h.1.neg, h.2⟩
theorem PF.disj (h : PF G p) (k : PF G r) : PF G (.disj p r) := ⟨h.1.disj k.1, h.2, k.2⟩

/-- Letters from a list, the last one repeated. -/
def pick (z : F) : List F → Nat → F
  | [], _ => z
  | p :: _, 0 => p
  | _ :: l, k+1 => pick z l k
theorem pick_ok (hz : PF G p) : ∀ {l : List F}, (∀ q ∈ l, PF G q) → ∀ k, PF G (pick p l k)
  | [], _, _ => hz
  | _ :: _, h, 0 => h _ (.head _)
  | _ :: _, h, k+1 => pick_ok hz (fun q hq => h q (.tail _ hq)) k
theorem tr_pf {σ : Nat → F} (h : ∀ k, PF G (σ k)) : ∀ A, PF G (tr σ A)
  | .var i => h i
  | .neg p => (tr_pf h p).neg
  | .disj p q => (tr_pf h p).disj (tr_pf h q)

/-- **Every tautology holds in `Trace` at quantifier-free formulas.** -/
theorem ptaut (l : List F) (hz : PF G p) (h : ∀ q ∈ l, PF G q) (A : Formula) (t : ∀ b, val b A = true) : Tr G (tr (pick p l) A) := by
  have H := tr_pf (pick_ok hz h)
  have d := derives_complete t
  clear t
  induction d with
  | taut a => exact .pm12 (H a).2 (H a).1.ready
  | add a b => exact .pm13 (H a).2 (H b).2 (H a).1.ready (H b).1.ready
  | perm a b => exact .pm14 (H a).2 (H b).2 (H a).1.ready (H b).1.ready
  | assoc a b c => exact .pm15 (H a).2 (H b).2 (H c).2 (H a).1.ready (H b).1.ready (H c).1.ready
  | sum a b c => exact .pm16 (H a).2 (H b).2 (H c).2 (H a).1.ready (H b).1.ready (H c).1.ready
  | mp _ _ ih jh => exact .detach jh ih

/-- A truth table with at most seven letters. -/
macro "table" : tactic => `(tactic| (intro b; simp only [val]; cases (b 0) <;> cases (b 1) <;> cases (b 2) <;> cases (b 3) <;>
  cases (b 4) <;> cases (b 5) <;> cases (b 6) <;> rfl))

/-! ## Quantifiers at names -/

/-- ∗9·13 at a name that does not occur in the matrix. -/
theorem gen (hz : G z = some .ind) (f : ¬ Occurs z w) (o : GenX.Uses 0 w) (h : Tr G (at' z w)) : Tr G (every w) := by
  have := Trace.generalize hz (occurs_open o z) h
  rwa [show generalizeF z .ind (at' z w) = every w from congrArg (F.bind univ .ind) (close_open_fresh f)] at this
/-- ∗9·1 and ∗1·11. -/
theorem exi (hy : G y = some .ind) (hw : Body G w) (h : Tr G (at' y w)) : Tr G (ex w) := .detach h (.pm91 hy hw.body)
/-- ∗9·11 and ∗1·11. -/
theorem exi2 (hx : G x = some .ind) (hy : G y = some .ind) (hw : Body G w) (l : Plain w) (h : Tr G (disj (at' x w) (at' y w))) : Tr G (ex w) :=
  .detach h (.pm911 ⟨hx, hy, l, hw.body, rfl, rfl⟩)

theorem open_ins (v : T) (r : F) : applyF (under (openA v)) (insertOuter r) = r := open_insert v r
theorem open_sh (v : T) (p : F) : applyF (under (openA v)) (shift p) = shift (instantiateF v p) := shift_comm _ p
theorem occ_sh {p : F} : Occurs z (shift p) ↔ Occurs z p := kept (weak_tracks z) p
theorem occ_ins {p : F} : Occurs z (insertOuter p) ↔ Occurs z p := kept (tracks_under (weak_tracks z)) p
theorem uses_sh {n : Nat} {p : F} (h : GenX.Uses n p) : GenX.Uses (n+1) (shift p) := uses_apply h rfl

/-- ∗9·01 and ∗9·02 under a disjunction. -/
theorem neg_all (h : Tr G (disj (ex (.neg a)) c)) : Tr G (disj (.neg (every a)) c) := .context (.left (.root .d01)) h
theorem neg_ex (h : Tr G (disj (every (.neg a)) c)) : Tr G (disj (.neg (ex a)) c) := .context (.left (.root .d02)) h

/-- ∗9·07: (x).φx ∨ (∃y).ψy from (∃y) . φz ∨ ψy. -/
theorem all_ex (hz : G z = some .ind) (fa : ¬ Occurs z a) (fb : ¬ Occurs z b) (oa : GenX.Uses 0 a)
    (h : Tr G (ex (disj (shift (at' z a)) b))) : Tr G (disj (every a) (ex b)) := by
  refine .context (.root .d07) (gen hz (w := ex (disj (shift a) (insertOuter b))) (fun o => o.elim (fa ∘ occ_sh.mp) (fb ∘ occ_ins.mp)) (.inl (uses_sh oa)) ?_)
  show Tr G (ex (disj (applyF (under (openA (free z))) (shift a)) (applyF (under (openA (free z))) (insertOuter b))))
  rw [open_sh, open_ins]; exact h
/-- ∗9·08: (∃y).ψy ∨ (x).φx from (∃y) . ψy ∨ φz. -/
theorem ex_all (hz : G z = some .ind) (fa : ¬ Occurs z a) (fb : ¬ Occurs z b) (oa : GenX.Uses 0 a)
    (h : Tr G (ex (disj b (shift (at' z a))))) : Tr G (disj (ex b) (every a)) := by
  refine .context (.root .d08) (gen hz (w := ex (disj (insertOuter b) (shift a))) (fun o => o.elim (fb ∘ occ_ins.mp) (fa ∘ occ_sh.mp)) (.inr (uses_sh oa)) ?_)
  show Tr G (ex (disj (applyF (under (openA (free z))) (insertOuter b)) (applyF (under (openA (free z))) (shift a))))
  rw [open_sh, open_ins]; exact h
/-- (x).φx ∨ (y).ψy from φz ∨ (y).ψy. -/
theorem all_all (hz : G z = some .ind) (fa : ¬ Occurs z a) (fb : ¬ Occurs z b) (oa : GenX.Uses 0 a)
    (h : Tr G (disj (at' z a) (every b))) : Tr G (disj (every a) (every b)) := by
  refine .context .bothUniv (gen hz (w := disj a (shift (every b))) (fun o => o.elim fa (fb ∘ occ_sh.mp)) (.inl oa) ?_)
  show Tr G (disj (at' z a) (at' z (shift (every b))))
  rw [show at' z (shift (every b)) = every b from open_shift _ _]; exact h
/-- (∃x).φx ∨ (∃y).ψy from φy ∨ (∃y).ψy. -/
theorem ex_ex (hy : G y = some .ind) (ha : Body G a) (hb : Fine G (ex b)) (h : Tr G (disj (at' y a) (ex b))) : Tr G (disj (ex a) (ex b)) := by
  refine .context .bothExist (exi hy (w := disj a (shift (ex b))) (ha.disj (Body.shift hb)) ?_)
  show Tr G (disj (at' y a) (at' y (shift (ex b))))
  rw [show at' y (shift (ex b)) = ex b from open_shift _ _]; exact h
/-- ∗9·03: (x).φx ∨ p from φz ∨ p, p elementary. -/
theorem all_p (hz : G z = some .ind) (fa : ¬ Occurs z a) (fp : ¬ Occurs z p) (oa : GenX.Uses 0 a) (l : Plain p)
    (h : Tr G (disj (at' z a) p)) : Tr G (disj (every a) p) := by
  refine .context (.root (.d03 l)) (gen hz (w := disj a (shift p)) (fun o => o.elim fa (fp ∘ occ_sh.mp)) (.inl oa) ?_)
  show Tr G (disj (at' z a) (at' z (shift p)))
  rw [show at' z (shift p) = p from open_shift _ _]; exact h
/-- ∗9·04: p ∨ (x).φx from p ∨ φz, p elementary. -/
theorem p_all (hz : G z = some .ind) (fa : ¬ Occurs z a) (fp : ¬ Occurs z p) (oa : GenX.Uses 0 a) (l : Plain p)
    (h : Tr G (disj p (at' z a))) : Tr G (disj p (every a)) := by
  refine .context (.root (.d04 l)) (gen hz (w := disj (shift p) a) (fun o => o.elim (fp ∘ occ_sh.mp) fa) (.inr oa) ?_)
  show Tr G (disj (at' z (shift p)) (at' z a))
  rw [show at' z (shift p) = p from open_shift _ _]; exact h

/-- **From φz ⊃ ψz to (∃x).φx ⊃ (∃x).ψx**, for any admissible matrices. -/
theorem mono_ex (hz : G z = some .ind) (fa : ¬ Occurs z a) (fb : ¬ Occurs z b) (ha : Body G a) (hb : Body G b) (oa : GenX.Uses 0 a)
    (h : Tr G (at' z a ⇒ at' z b)) : Tr G (ex a ⇒ ex b) := by
  refine neg_ex (all_ex hz (a := .neg a) fa fb oa (exi hz (w := disj (shift (at' z (.neg a))) b) ((Body.shift (ha.neg.at' hz)).disj hb) ?_))
  show Tr G (disj (at' z (shift (at' z (.neg a)))) (at' z b))
  rw [show at' z (shift (at' z (.neg a))) = .neg (at' z a) from open_shift _ _]; exact h
/-- **From φz ⊃ ψz to (x).φx ⊃ (x).ψx**, for any admissible matrices. -/
theorem mono_all (hz : G z = some .ind) (fa : ¬ Occurs z a) (fb : ¬ Occurs z b) (ha : Body G a) (hb : Body G b) (ob : GenX.Uses 0 b)
    (h : Tr G (at' z a ⇒ at' z b)) : Tr G (every a ⇒ every b) := by
  refine neg_all (ex_all hz fb (b := .neg a) fa ob (exi hz (w := disj (.neg a) (shift (at' z b))) (ha.neg.disj (Body.shift (hb.at' hz))) ?_))
  show Tr G (disj (.neg (at' z a)) (at' z (shift (at' z b))))
  rw [show at' z (shift (at' z b)) = at' z b from open_shift _ _]; exact h
end M2.SectionB.TRules

#print axioms M2.SectionB.TRules.link
#print axioms M2.SectionB.TRules.link2
#print axioms M2.SectionB.TRules.kalmar
#print axioms M2.SectionB.TRules.hyp_has
#print axioms M2.SectionB.TRules.hyp_congr
#print axioms M2.SectionB.TRules.unhyp
#print axioms M2.SectionB.TRules.derives_complete
#print axioms M2.SectionB.TRules.PF.neg
#print axioms M2.SectionB.TRules.PF.disj
#print axioms M2.SectionB.TRules.pick_ok
#print axioms M2.SectionB.TRules.tr_pf
#print axioms M2.SectionB.TRules.ptaut
#print axioms M2.SectionB.TRules.gen
#print axioms M2.SectionB.TRules.exi
#print axioms M2.SectionB.TRules.exi2
#print axioms M2.SectionB.TRules.open_ins
#print axioms M2.SectionB.TRules.open_sh
#print axioms M2.SectionB.TRules.occ_sh
#print axioms M2.SectionB.TRules.occ_ins
#print axioms M2.SectionB.TRules.uses_sh
#print axioms M2.SectionB.TRules.neg_all
#print axioms M2.SectionB.TRules.neg_ex
#print axioms M2.SectionB.TRules.all_ex
#print axioms M2.SectionB.TRules.ex_all
#print axioms M2.SectionB.TRules.all_all
#print axioms M2.SectionB.TRules.ex_ex
#print axioms M2.SectionB.TRules.all_p
#print axioms M2.SectionB.TRules.p_all
#print axioms M2.SectionB.TRules.mono_ex
#print axioms M2.SectionB.TRules.mono_all
