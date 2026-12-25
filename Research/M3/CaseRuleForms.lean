import Research.M3.CaseRule

/-
CC-136 · More forms of the question whether `GTrace` is stronger than `XTrace`.
Experimental, AI-drafted, pending review by Codex. M2 is not changed.

`CaseLaw` : ⊢ (χ ⊃ p) . (∼χ ⊃ p) .⊃. p, χ elementary: ∗2·61 as one formula.
`Join`    : ⊢ (p ⊃ χ .⊃. χ) ⊃ (χ ⊃ p .⊃. p), χ elementary. This is the axiom that
            Łukasiewicz's many-valued logic adds to logic without ∗1·2.

`case_law_forms` : in `XTrace`, over a context with a supply of names, each is equivalent to
∗1·2 at every admissible formula. So an algebraic countermodel cannot be an MV-algebra,
nor anything else in which `Join` holds. This decides nothing about `XTrace` itself.

`known_of_mix` : if some elementary Mx can be shown to have an x, and Mx makes x serve for
a when χ and for b when ∼χ, then the instance of `Known` follows. So a countermodel must
have no such M. By `mix_exists`, Mx may be θx ≡ χ for any elementary θ with θa and ∼θb.
-/
namespace M3.InM2
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Quant
open T F Q M2.SectionB.Scope921 M2.SectionB.XScope M2.SectionB.GenX M2.SectionB.GenC M2.SectionB.GenP M2.SectionB.SupS M2.SectionB.G911X
open Principia.NoTaut.Package

variable {G : Ctx} {D : F → Prop} {χ p q : F}

def CaseLaw (G : Ctx) (D : F → Prop) : Prop := ∀ χ p, El G χ → Fine G p → D ((χ ⇒ p) & (.neg χ ⇒ p) ⇒ p)
def Join (G : Ctx) (D : F → Prop) : Prop := ∀ χ p, El G χ → Fine G p → D (((p ⇒ χ) ⇒ χ) ⇒ ((χ ⇒ p) ⇒ p))

section
variable (K : Kit G D) (sup : GenX.Supply G)
include K sup

/-- The rule gives the formula. -/
theorem law_of_cases (C : Cases G D) : CaseLaw G D := fun χ p hχ hp => by
  have L := Log.of K sup
  have c := hχ.fine
  have a : Fine G (χ ⇒ p) := by fine
  have b : Fine G (.neg χ ⇒ p) := by fine
  refine C χ _ hχ (by fine) (L.comm (by fine) c hp ?_) (L.comm (by fine) c.neg hp ?_)
  · exact L.pc a b hp hp (free_3_26 v0 v1)
  · exact L.pc a b hp hp (free_3_27 v0 v1)
theorem cases_of_law (C : CaseLaw G D) : Cases G D := fun χ p hχ hp h k => by
  have L := Log.of K sup
  have c := hχ.fine
  have a : Fine G (χ ⇒ p) := by fine
  have b : Fine G (.neg χ ⇒ p) := by fine
  exact L.mp (by fine) hp (L.mp b (by fine) k (L.mp a (by fine) h (L.pc a b hp hp (free_3_2 v0 v1)))) (C χ p hχ hp)

/-- `Join` from cases. -/
theorem join_of_cases (C : Cases G D) : Join G D := fun χ p hχ hp => by
  have L := Log.of K sup
  have c := hχ.fine
  have a : Fine G ((p ⇒ χ) ⇒ χ) := by fine
  have b : Fine G ((χ ⇒ p) ⇒ p) := by fine
  refine C χ _ hχ (by fine) (L.syl c b (by fine) (L.pc c hp hp hp (free_2_27 v0 v1)) (L.pc a b b b (free_2_02 v0 v1))) ?_
  -- ∼χ and (p ⊃ χ) ⊃ χ give p ∨ χ, hence p
  have h1 : D (.neg χ ⇒ (p ∨' χ) ⇒ p) := L.pc hp c c c (free_2_56 v0 v1)
  have h2 : D (((p ⇒ χ) ⇒ χ) ⇒ p ∨' χ) := L.pc hp c c c (free_2_68 v0 v1)
  have h3 : D (((p ⇒ χ) ⇒ χ) ⇒ .neg χ ⇒ p) := L.syl a (by fine) (by fine) h2 (L.comm c.neg (by fine) hp h1)
  exact L.comm a c.neg b (L.post a c.neg hp b h3 (L.pc (by fine : Fine G (χ ⇒ p)) hp hp hp (free_2_02 v0 v1)))
/-- Cases from `Join` at ∼χ. The only repetition is of the elementary ∼χ. -/
theorem cases_of_join (J : Join G D) : Cases G D := fun χ p hχ hp h k => by
  have L := Log.of K sup
  have c := hχ.fine
  have n := hχ.neg
  have a : D ((p ⇒ .neg χ) ⇒ (χ ⇒ .neg χ)) :=
    L.mp (by fine) (by fine) h (L.pc c hp c.neg c.neg (free_2_06 v0 v1 v2))
  have b : D ((p ⇒ .neg χ) ⇒ .neg χ) := L.syl (by fine) (by fine) c.neg a (dupD K n)
  exact L.mp (by fine) hp k (L.mp (by fine) (by fine) b (J _ p n hp))

/-! ## When a and b can be mixed -/

theorem known_of_mix {u M : F} {a b : Nat} (hχ : El G χ) (hu : Body G u) (ou : GenX.Uses 0 u) (ha : G a = some .ind) (hb : G b = some .ind)
    (hM : Body G M) (oM : GenX.Uses 0 M) (e : D (ex M))
    (h : ∀ z, G z = some .ind → D (at' z M ⇒ ((χ & at' a u) ∨' (.neg χ & at' b u) ⇒ at' z u))) :
    D ((χ & at' a u) ∨' (.neg χ & at' b u) ⇒ ex u) := by
  have L := Log.of K sup
  have c := hχ.fine; have x := hu.at' ha; have y := hu.at' hb
  have fE := Fine.bind exist hu ou
  have fX : Fine G ((χ & at' a u) ∨' (.neg χ & at' b u)) := by fine
  obtain ⟨z, hz, f⟩ := sup (disj ((χ & at' a u) ∨' (.neg χ & at' b u) ⇒ ex u) M)
  exact K.mp e (K.exE hz (fun o => f (.inl o)) (fun o => f (.inr o)) oM (L.post (hM.at' hz) fX (hu.at' hz) fE (h z hz) (K.exI hz hu)))

/-- ⊢ θa and ⊢ ∼θb give (∃x) : (χ ⊃ θx) . (θx ⊃ χ), by the elementary ∗1·2 alone. -/
theorem mix_exists {θ : F} {a b : Nat} (hχ : El G χ) (hθ : Body G θ) (oθ : GenX.Uses 0 θ) (l : Plain θ) (ha : G a = some .ind) (hb : G b = some .ind)
    (ta : D (at' a θ)) (tb : D (.neg (at' b θ))) : D (ex ((shift χ ⇒ θ) & (θ ⇒ shift χ))) := by
  have L := Log.of K sup
  have c := hχ.fine
  let M : F := (shift χ ⇒ θ) & (θ ⇒ shift χ)
  have hM : Body G M := (((Body.shift c).neg.disj hθ).neg.disj (hθ.neg.disj (Body.shift c)).neg).neg
  have pM : Plain M := ⟨⟨plain_apply hχ.plain plainAct_weak, l⟩, ⟨l, plain_apply hχ.plain plainAct_weak⟩⟩
  have oM : GenX.Uses 0 M := .inl (.inr oθ)
  have em : ∀ d, at' d M = ((χ ⇒ at' d θ) & (at' d θ ⇒ χ)) := fun d => by
    show F.neg (disj (.neg (disj (.neg (at' d (shift χ))) _)) (.neg (disj _ (at' d (shift χ))))) = _
    rw [show at' d (shift χ) = χ from open_shift _ _]; rfl
  have fE := Fine.bind exist hM oM
  have x := hθ.at' ha; have y := hθ.at' hb
  have fa := hM.at' ha; have fb := hM.at' hb
  have dup : D (ex M ∨' ex M ⇒ ex M) := taut_exs K sup 1 (.ex (.plain pM)) fE
  have l1 : D (χ ⇒ ex M) := by
    refine L.syl c fa fE ?_ (K.exI ha hM)
    rw [em]
    have r1 : D (χ ⇒ at' a θ) := L.weak c x ta
    exact L.syl c (by fine) (by fine) (L.pc x c c c (free_2_02 v0 v1)) (L.mp (by fine) (by fine) r1 (L.pc (p := χ ⇒ at' a θ) (q := at' a θ ⇒ χ) (by fine) (by fine) x x (free_3_2 v0 v1)))
  have l2 : D (.neg χ ⇒ ex M) := by
    refine L.syl c.neg fb fE ?_ (K.exI hb hM)
    rw [em]
    have r1 : D (at' b θ ⇒ χ) := L.mp y.neg (by fine) tb (L.pc y c c c (free_2_21 v0 v1))
    exact L.syl c.neg (by fine) (by fine) (L.pc c y y y (free_2_21 v0 v1)) (L.mp (by fine) (by fine) r1 (L.pc (p := χ ⇒ at' b θ) (q := at' b θ ⇒ χ) (by fine) (by fine) x x (free_3_21 v0 v1)))
  exact L.mp (by fine) fE (L.mp (by fine) (by fine) (L.id c) (L.mono_disj c.neg c fE fE l2 l1)) dup
end

/-- **Two more forms of the open question.** -/
theorem case_law_forms (sup : GenX.Supply G) :
    ((∀ u, GTrace G u → XTrace G u) ↔ CaseLaw G (XTrace G)) ∧ ((∀ u, GTrace G u → XTrace G u) ↔ Join G (XTrace G)) := by
  have t := (case_forms (G := G) sup).1
  exact ⟨⟨fun h => law_of_cases kitX sup (t.mp h), fun h => t.mpr (cases_of_law kitX sup h)⟩,
    ⟨fun h => join_of_cases kitX sup (t.mp h), fun h => t.mpr (cases_of_join kitX sup h)⟩⟩
end M3.InM2

#print axioms M3.InM2.law_of_cases
#print axioms M3.InM2.cases_of_law
#print axioms M3.InM2.join_of_cases
#print axioms M3.InM2.cases_of_join
#print axioms M3.InM2.known_of_mix
#print axioms M3.InM2.mix_exists
#print axioms M3.InM2.case_law_forms
