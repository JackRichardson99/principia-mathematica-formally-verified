import Research.M3.FirstOrderM2
import Research.M2.TermExtension
/-
CC-117 · ∗9·1 for compound terms is conservative over formulas of the old language.
Experimental, AI-drafted, pending review by Codex. M2 is not changed.

`TTrace` is `GTrace` with ∗9·1 at terms f(x), where f is a function into the
individuals. `TermExtension` shows that it proves more when a formula contains such a
term (`strict`), and nothing more when the context has no such function
(`conservative`). The case left open was: the context has such functions, and the
formula does not contain them.

`term_conservative` : then `TTrace` proves no more than `GTrace`; it proves no more even
than `GTrace` in the context from which all functions but functions of individuals have
been removed. For formulas with quantifiers over individuals (`Fine`).

The proof is semantic, by completeness of `GTrace` for that language. No way of removing
the terms from a given derivation is given.
-/
namespace M3.InM2
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec M2.SectionB.Quant
open T F Q M2.SectionB.Scope921 M2.SectionB.XScope M2.SectionB.GenX M2.SectionB.G911X

variable {G H : Ctx}

/-! ## 1. More names in the context -/
def Sub (H G : Ctx) : Prop := ∀ i a, H i = some a → G i = some a
theorem has_sub (s : Sub H G) {B : Ctx} {t : T} {a : Ty} (h : Has H B t a) : Has G B t a := by
  induction h with
  | var e => exact .var (s _ _ e)
  | idx e => exact .idx e
  | ap _ _ ih jh => exact .ap ih jh
  | quant _ ih => exact .quant ih
theorem typed_sub (s : Sub H G) {u : F} : ∀ {B : Ctx}, Typed H B u → Typed G B u := by
  induction u with
  | atom => exact has_sub s
  | neg _ ih => exact ih
  | disj _ _ ih jh => exact fun h => ⟨ih h.1, jh h.2⟩
  | bind _ _ _ ih => exact ih
theorem ready_sub (s : Sub H G) {u : F} (h : Ready H u) : Ready G u := ⟨typed_sub s h.1, h.2⟩
theorem body_sub (s : Sub H G) {a : Ty} {u : F} (h : BodyAt H a u) : BodyAt G a u := ⟨typed_sub s h.1, h.2⟩
theorem trace_sub (s : Sub H G) {m : Method} {u : F} (d : Trace H m u) : Trace G m u := by
  induction d with
  | pm911 h => exact .pm911 ⟨s _ _ h.leftTy, s _ _ h.rightTy, h.elementary, body_sub s h.body, h.leftEq, h.rightEq⟩
  | pm16 a b c d e f => exact .pm16 a b c (ready_sub s d) (ready_sub s e) (ready_sub s f)
  | pm15 a b c d e f => exact .pm15 a b c (ready_sub s d) (ready_sub s e) (ready_sub s f)
  | pm14 a b c d => exact .pm14 a b (ready_sub s c) (ready_sub s d)
  | pm13 a b c d => exact .pm13 a b (ready_sub s c) (ready_sub s d)
  | pm12 a b => exact .pm12 a (ready_sub s b)
  | pm21 a b => exact .pm21 a (ready_sub s b)
  | pm91 a b => exact .pm91 (s _ _ a) (body_sub s b)
  | detach _ _ ih jh => exact .detach ih jh
  | fold e _ ih => exact .fold e ih
  | foldLeft e _ ih => exact .foldLeft e ih
  | context e _ ih => exact .context e ih
  | unfoldDef e r _ ih => exact .unfoldDef e (ready_sub s r) ih
  | generalize e o _ ih => exact .generalize (s _ _ e) o ih
  | pm101 a b => exact .pm101 (s _ _ a) (body_sub s b)
theorem gtrace_sub (s : Sub H G) {u : F} (d : GTrace H u) : GTrace G u := by
  induction d with
  | base d => exact .base (trace_sub s d)
  | context e _ ih => exact .context e ih
  | detach _ _ ih jh => exact .detach ih jh
  | generalize e o _ ih => exact .generalize (s _ _ e) o ih
  | g911 h g a b ne fa fb => exact .g911 (body_sub s h) g (s _ _ a) (s _ _ b) ne fa fb

/-! ## 2. The meaning of a formula depends on the names it is typed by -/
theorem tev_agree {α : Type} {σ τ : Nat → TV α} (h : ∀ i a, H i = some a → σ i = τ i) {B : Ctx} {t : T} {a : Ty} (k : Has H B t a) : ∀ ρ, tev σ t ρ = tev τ t ρ := by
  induction k with
  | var e => exact fun _ => h _ _ e
  | idx => exact fun _ => rfl
  | ap _ _ ih jh => exact fun ρ => by show tapp _ _ = tapp _ _; rw [ih ρ, jh ρ]
  | @quant _ a t _ ih =>
    intro ρ
    cases a with
    | ind => show some _ = some _; exact congrArg (fun p : Prop => (some ⟨.prop, p⟩ : TV α)) (propext (forall_congr' fun x => by rw [ih]))
    | _ => rfl
theorem tF_agree {α : Type} {σ τ : Nat → TV α} (h : ∀ i a, H i = some a → σ i = τ i) {u : F} : ∀ {B : Ctx}, Typed H B u → ∀ ρ, tF σ u ρ ↔ tF τ u ρ := by
  induction u with
  | atom => exact fun k ρ => by show taccepts _ ↔ taccepts _; rw [tev_agree h k ρ]
  | neg _ ih => exact fun k ρ => not_congr (ih k ρ)
  | disj _ _ ih jh => exact fun k ρ => or_congr (ih k.1 ρ) (jh k.2 ρ)
  | bind q _ _ ih => exact fun k ρ => by cases q with
    | univ => exact forall_congr' fun v => ih k _
    | exist => exact exists_congr fun v => ih k _

/-! ## 3. Conservativity -/
open Classical in
/-- The names of G that are individuals, propositions or functions of individuals. -/
noncomputable def flatPart (G : Ctx) : Ctx := fun i => match G i with
  | some k => if Flat k then some k else none
  | none => none
theorem flatPart_some {i : Nat} {k : Ty} : flatPart G i = some k ↔ G i = some k ∧ Flat k := by
  unfold flatPart
  cases G i with
  | none => simp
  | some c =>
    by_cases f : Flat c
    · simp only [f, ↓reduceIte, Option.some.injEq]; exact ⟨fun e => ⟨e, e ▸ f⟩, fun e => e.1⟩
    · simp only [f, ↓reduceIte, Option.some.injEq]; exact ⟨fun e => (nomatch e), fun e => absurd (e.1 ▸ e.2) f⟩
/-- **CC-117.** For formulas over individuals that contain no function into the
    individuals, and no other name outside the flat part, ∗9·1 at compound terms adds
    nothing, whatever functions the context has. -/
theorem term_conservative (sup : GenX.Supply G) {u : F} (o : Fine (flatPart G) u) :
    (TTrace G u ↔ GTrace G u) ∧ (TTrace G u ↔ GTrace (flatPart G) u) := by
  have s : Sub (flatPart G) G := fun i k e => (flatPart_some.mp e).1
  have hF : FlatC (flatPart G) := fun i k e => (flatPart_some.mp e).2
  have sup' : GenX.Supply (flatPart G) := fun p => by
    obtain ⟨z, hz, f⟩ := sup p; exact ⟨z, flatPart_some.mpr ⟨hz, .inl rfl⟩, f⟩
  obtain ⟨y, hy, _⟩ := sup' u
  have down : TTrace G u → GTrace (flatPart G) u := fun d => gtrace_complete hF sup' o fun σ m ρ => by
    let τ : Nat → TV (Nm (flatPart G)) := fun i => match flatPart G i, G i with
      | some _, _ => σ i
      | none, some k => some ⟨k, dom_default ⟨y, hy⟩ k⟩
      | none, none => none
    have a : ∀ i k, flatPart G i = some k → τ i = σ i := fun i k e => by simp only [τ, e]
    refine (tF_agree a o.ready.1 ρ).mp (tt_sound ⟨y, hy⟩ d τ (fun i k e => ?_) ρ)
    cases c : flatPart G i with
    | some k' =>
      have : k' = k := by have := s i k' c; rw [e] at this; cases this; rfl
      subst this
      obtain ⟨v, hv⟩ := m i _ c
      exact ⟨v, (a i _ c).trans hv⟩
    | none => exact ⟨dom_default ⟨y, hy⟩ k, by simp only [τ, c, e]⟩
  exact ⟨⟨fun d => gtrace_sub s (down d), .ofG⟩, ⟨down, fun d => .ofG (gtrace_sub s d)⟩⟩
end M3.InM2

#print axioms M3.InM2.has_sub
#print axioms M3.InM2.typed_sub
#print axioms M3.InM2.ready_sub
#print axioms M3.InM2.body_sub
#print axioms M3.InM2.trace_sub
#print axioms M3.InM2.gtrace_sub
#print axioms M3.InM2.tev_agree
#print axioms M3.InM2.tF_agree
#print axioms M3.InM2.flatPart_some
#print axioms M3.InM2.term_conservative
