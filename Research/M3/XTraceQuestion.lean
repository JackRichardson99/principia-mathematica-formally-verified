import Research.M3.FirstOrderM2
/-
CC-062 · The exact obligation behind "is `GTrace` stronger than `XTrace`?"
Experimental, AI-drafted, pending review by Codex. M2 is not changed.

`Medial D` : ⊢ (∃x).φx .∨. (∃x).ψx :⊃: (∃x). φx ∨ ψx   (half of ∗10·42).

`xtrace_forms` : over any context with a supply of names, three statements are
equivalent: `XTrace` has ∗1·2 at every admissible formula; it has the medial law
at every admissible pair; it proves every theorem of `GTrace`. So deciding one
formula scheme decides the question. This does not decide it.

`medial_needed_once` : it is enough to have the medial law for ψ = φ.
-/
namespace M3.InM2
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Quant
open T F Q M2.SectionB.Scope921 M2.SectionB.XScope M2.SectionB.GenX M2.SectionB.GenC M2.SectionB.GenP M2.SectionB.SupS M2.SectionB.G911X
open Principia.NoTaut.Package

variable {G : Ctx} {D : F → Prop}

def Medial (G : Ctx) (D : F → Prop) : Prop := ∀ u v, Body G u → Body G v → GenX.Uses 0 u → GenX.Uses 0 v →
  D (impliesF (disj (.bind exist .ind u) (.bind exist .ind v)) (.bind exist .ind (disj u v)))
/-- The same for one matrix only. -/
def MedialSame (G : Ctx) (D : F → Prop) : Prop := ∀ u, Body G u → GenX.Uses 0 u →
  D (impliesF (disj (.bind exist .ind u) (.bind exist .ind u)) (.bind exist .ind (disj u u)))

/-- ∗1·2 gives the medial law. -/
theorem medial_of_full (K : Full2 G D) (sup : GenX.Supply G) : Medial G D := by
  intro u v hu hv ou ov
  obtain ⟨z, hz, f⟩ := sup (disj u v)
  have fu : ¬ Occurs z u := fun o => f (.inl o)
  have fv : ¬ Occurs z v := fun o => f (.inr o)
  have ouv : GenX.Uses 0 (disj u v) := .inl ou
  have a : D (impliesF (.bind exist .ind u) (.bind exist .ind (disj u v))) :=
    K.kit.mono_ex sup hz fu f hu (hu.disj hv) ou ouv (left' K sup (hu.at' hz) (hv.at' hz))
  have b : D (impliesF (.bind exist .ind v) (.bind exist .ind (disj u v))) :=
    K.kit.mono_ex sup hz fv f hv (hu.disj hv) ov ouv (right' K sup (hu.at' hz) (hv.at' hz))
  exact cases' K sup (Fine.bind exist hu ou) (Fine.bind exist hv ov) (Fine.bind exist (hu.disj hv) ouv) a b

/-- The medial law, for one matrix, gives ∗1·2 at every admissible formula, by
    induction on the number of quantifiers after bringing one to the front. -/
theorem taut_of_medial (K : Kit G D) (sup : GenX.Supply G) (M : MedialSame G D) :
    ∀ n (p : F), qc p ≤ n → Fine G p → D (impliesF (disj p p) p) := by
  have back : ∀ {u w : F}, XSteps u w → D w → D u := fun s d => by
    induction s with
    | refl => exact d
    | step e _ ih => exact K.step e (ih d)
  intro n
  induction n with
  | zero => exact fun p h o => K.ofX (.base (.pm12 (plain_of (Nat.le_zero.mp h) o.good.adm) o.ready))
  | succ n ih =>
    intro p h o
    cases Nat.eq_zero_or_pos (qc p) with
    | inl e => exact K.ofX (.base (.pm12 (plain_of e o.good.adm) o.ready))
    | inr e =>
      obtain ⟨q, a, W, s⟩ := extract p e
      obtain ⟨r, g, c⟩ := esteps_all s o.ready o.good
      refine back (ESteps.con s) ?_
      have ha : a = .ind := g.ind.1
      subst ha
      have fW : Fine G (.bind q .ind W) := ⟨r, g⟩
      have ⟨hW, u⟩ := body_of fW
      obtain ⟨z, hz, f⟩ := sup W
      have small : qc (at' z W) ≤ n := by
        rw [qc_apply]
        have : qc W + 1 = qc p := c
        omega
      have hz' := hW.at' hz
      have t := ih _ small hz'
      cases q with
      | univ =>
        have sp := K.spec sup hz hW u
        exact K.genI hz (fun o => o.elim f f) f u
          (K.syl sup (fW.disj fW) (hz'.disj hz') hz' (K.mono_disj sup fW fW hz' hz' sp sp) t)
      | exist =>
        have uu : GenX.Uses 0 (disj W W) := .inl u
        exact K.syl sup (fW.disj fW) (Fine.bind exist (hW.disj hW) uu) fW (M W hW u)
          (K.mono_ex sup hz (fun o => o.elim f f) f (hW.disj hW) hW uu u t)

theorem medial_needed_once (K : Kit G D) (sup : GenX.Supply G) (M : MedialSame G D) : Medial G D :=
  medial_of_full ⟨K, taut_of_medial K sup M _ _ (Nat.le_refl _)⟩ sup

/-- **The open question in three forms**, over any context with a supply of names. -/
theorem xtrace_forms (sup : GenX.Supply G) :
    ((∀ u, GTrace G u → XTrace G u) ↔ ∀ p, Fine G p → XTrace G (impliesF (disj p p) p)) ∧
    ((∀ u, GTrace G u → XTrace G u) ↔ Medial G (XTrace G)) := by
  have a : (∀ u, GTrace G u → XTrace G u) → ∀ p, Fine G p → XTrace G (impliesF (disj p p) p) := fun h p o => h _ ((gfull sup).taut o)
  have b : (∀ p, Fine G p → XTrace G (impliesF (disj p p) p)) → ∀ u, GTrace G u → XTrace G u := fun h u d => by
    have := M2.SectionB.Cons911.to_XC sup d
    clear d
    induction this with
    | x d => exact d
    | context e _ ih => exact .context e ih
    | detach _ _ ih jh => exact .detach ih jh
    | generalize hy occ _ ih => exact .generalize hy occ ih
    | conE hW gE => exact h _ ⟨⟨hW.1, hW.2⟩, gE⟩
  refine ⟨⟨a, b⟩, fun h => medial_of_full ⟨kitX, fun {p} => a h p⟩ sup, fun M => b ?_⟩
  exact fun p o => taut_of_medial kitX sup (fun u hu o => M u u hu hu o o) _ p (Nat.le_refl _) o

end M3.InM2

#print axioms M3.InM2.medial_of_full
#print axioms M3.InM2.taut_of_medial
#print axioms M3.InM2.medial_needed_once
#print axioms M3.InM2.xtrace_forms
