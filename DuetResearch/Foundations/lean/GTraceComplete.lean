import Research.M3.FirstOrderM2
import Research.M2.HistConservative
/-
Duet, DU-019. AI-drafted, not reviewed. Changes no file of the project.

`handover/cc-155/COMPARISON.md` §3 (4) and `handover/cc-189/TRACE-COMPARISON.md` §5 (3) say that it has not been examined
whether `GTrace` proves every valid admissible formula. It does. `M3.InM2.gtrace_complete` (CC-061) already has this for contexts
whose names are individuals, propositions and functions of individuals, and for truth in typed models. Here it is stated in the
terms of COMPARISON.md itself (`Hist.Valid`), without the condition on the context, from the project's own `henkin`.
-/
namespace Duet
open M2 M2.SectionB T F Q
open M2.SectionB.Quant (Fine Body at' body_of)
open M2.SectionB.G911X (GTrace)
open M2.SectionB.XScope (XTrace)
open M2.SectionB.Hist (ev Valid cons ev_at gtrace_valid)
open M3.InM2 (Henkin henkin gfull fsize fsize_apply)

variable {G : Ctx}

def s0 : Action := ⟨free, bound⟩
theorem act_s0 : ∀ t : T, PlainTerm t → act s0 t = t
  | .free _, _ => rfl
  | .bound _, _ => rfl
  | .app f a, h => by show app (act s0 f) (act s0 a) = app f a; rw [act_s0 f h.1, act_s0 a h.2]
  | .all _ _, h => h.elim

def V0 (𝒯 : F → Prop) (t : T) : Prop := 𝒯 (.atom t)
def D0 (G : Ctx) (k : Ty) (d : T) : Prop := k = .ind → ∃ y, G y = some .ind ∧ d = free y

theorem truth0 {𝒯 : F → Prop} (H : Henkin G 𝒯) : ∀ n p, fsize p ≤ n → Fine G p → (ev (V0 𝒯) (D0 G) s0 p ↔ 𝒯 p) := by
  have atoms : ∀ t, Fine G (.atom t) → (ev (V0 𝒯) (D0 G) s0 (.atom t) ↔ 𝒯 (.atom t)) := fun t o => by
    show 𝒯 (.atom (act s0 t)) ↔ _
    rw [act_s0 t o.good.adm]
  intro n
  induction n with
  | zero =>
    intro p l o
    cases p with
    | atom t => exact atoms t o
    | _ => simp only [fsize] at l; omega
  | succ n ih =>
    intro p l o
    cases p with
    | atom t => exact atoms t o
    | neg p =>
      have op : Fine G p := ⟨o.ready, ⟨o.good.adm, o.good.nonvac, o.good.ind⟩⟩
      exact (not_congr (ih p (by simp only [fsize] at l; omega) op)).trans (H.neg p op).symm
    | disj p r =>
      have l : fsize p + fsize r + 1 ≤ n + 1 := l
      have op : Fine G p := ⟨⟨o.ready.1.1, o.ready.2.1⟩, ⟨o.good.adm.1, o.good.nonvac.1, o.good.ind.1⟩⟩
      have or' : Fine G r := ⟨⟨o.ready.1.2, o.ready.2.2⟩, ⟨o.good.adm.2, o.good.nonvac.2, o.good.ind.2⟩⟩
      exact (or_congr (ih p (by omega) op) (ih r (by omega) or')).trans (H.disj p r op or').symm
    | bind k a p =>
      have e : a = .ind := o.good.ind.1
      subst e
      have ⟨hp, _⟩ := body_of o
      have at'' : ∀ y, G y = some .ind → (ev (V0 𝒯) (D0 G) (cons (free y) s0) p ↔ 𝒯 (at' y p)) := fun y hy =>
        (ev_at (V := V0 𝒯) (D := D0 G) (s := s0) (u := p) y).symm.trans
          (ih _ (by rw [fsize_apply]; exact Nat.le_of_succ_le_succ l) (hp.at' hy))
      cases k with
      | univ =>
        refine Iff.trans ⟨fun h y hy => (at'' y hy).mp (h (free y) fun _ => ⟨y, hy, rfl⟩), fun h d hd => ?_⟩ (H.all p o).symm
        obtain ⟨y, hy, e⟩ := hd rfl
        subst e; exact (at'' y hy).mpr (h y hy)
      | exist =>
        refine Iff.trans ⟨fun ⟨d, hd, h⟩ => ?_, fun ⟨y, hy, h⟩ => ⟨free y, fun _ => ⟨y, hy, rfl⟩, (at'' y hy).mpr h⟩⟩ (H.ex p o).symm
        obtain ⟨y, hy, e⟩ := hd rfl
        subst e; exact ⟨y, hy, (at'' y hy).mp h⟩

/-- **`GTrace` proves exactly the valid admissible formulas**, over any context with a supply of names of individuals. -/
theorem gtrace_iff_valid (sup : GenX.Supply G) {u : F} (o : Fine G u) : GTrace G u ↔ Valid G u := by
  refine ⟨gtrace_valid, fun v => Classical.byContradiction fun n => ?_⟩
  obtain ⟨𝒯, H, t⟩ := henkin (gfull sup) sup ⟨o, n⟩
  obtain ⟨z, hz, _⟩ := sup u
  refine t ((truth0 H _ u (Nat.le_refl _) o).mp (v (V0 𝒯) (D0 G) (fun k => ⟨free z, fun _ => ⟨z, hz, rfl⟩⟩) s0 fun y k h e => ?_))
  subst e; exact ⟨y, h, rfl⟩

/-- So the open comparison of `XTrace` with `GTrace` is the question whether `XTrace` is complete. -/
theorem xtrace_question (sup : GenX.Supply G) :
    (∀ u, Fine G u → GTrace G u → XTrace G u) ↔ ∀ u, Fine G u → Valid G u → XTrace G u :=
  forall_congr' fun _ => forall_congr' fun o => imp_congr (gtrace_iff_valid sup o) .rfl

/-- The hypothesis is met. -/
theorem supply_met : ∃ G : Ctx, GenX.Supply G := ⟨Obs.ctxO, GenX.supplyO⟩
end Duet
#print axioms Duet.gtrace_iff_valid
#print axioms Duet.xtrace_question
#print axioms Duet.supply_met
