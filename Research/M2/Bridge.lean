import Research.M2.Star9Compound
import Research.M2.TypedGaps
import Research.M2.QuantKit

/-
CC-010 · The existing semantics `evalF` and the typed semantics agree on every
formula whose bound variables are individuals; so the *unrestricted* calculi
are sound for `evalF` on such conclusions, over every domain with at least one
individual (`trace_evalF`, `xtrace_evalF`, `gtrace_evalF`). Experimental, AI-drafted, pending
review by Codex. No calculus and no semantics is changed.

The defect (`trace_unsound`) stands: it concerns a conclusion that binds a
variable of type ind → ind, for which `Realizes` has no value. The theorem
here says that this is the *only* way it can show: a derivation may pass
through such formulas, but if its conclusion binds individuals only, the
conclusion is true in every model over an inhabited domain.
-/
namespace M2.SectionB.Bridge
open T F Q Scope921 XScope GenX SupS G911X RouteA Typed Obs
open M2.TwoBinder
open M2.Soundness (evalF consV)

variable {α : Type}

/-- Every value of the existing semantics as a typed value. -/
def emb : Val α → TV α
  | .obj x => some ⟨.ind, x⟩
  | .rel r => some ⟨.arr .ind (.arr .ind .prop), r⟩
  | .pred p => some ⟨.arr .ind .prop, p⟩
  | .truth p => some ⟨.prop, p⟩
  | .arrow => some ⟨.arr .prop (.arr .prop .prop), fun p q => p → q⟩
  | .premise p => some ⟨.arr .prop .prop, fun q => p → q⟩
  | .invalid => none

theorem emb_app (f x : Val α) : emb (applyVal f x) = tapp (emb f) (emb x) := by
  cases f <;> cases x <;> rfl

theorem emb_accepts (v : Val α) : accepts v ↔ taccepts (emb v) := by
  cases v <;> exact Iff.rfl

theorem emb_eval (σ : Nat → Val α) (t : T) : ∀ (ρ : Nat → Val α) (ρ' : Nat → TV α),
    (∀ i, emb (ρ i) = ρ' i) → emb (evaluate σ ρ t) = tev (fun n => emb (σ n)) t ρ' := by
  induction t with
  | free => intros; rfl
  | bound i => intro ρ ρ' h; exact h i
  | app f a ih jh =>
    intro ρ ρ' h
    show emb (applyVal (evaluate σ ρ f) (evaluate σ ρ a)) = _
    rw [emb_app, ih ρ ρ' h, jh ρ ρ' h]; rfl
  | all k body ih =>
    intro ρ ρ' h
    cases k with
    | ind =>
      have e : (∀ x : α, accepts (evaluate σ (consVal x ρ) body)) =
          ∀ x : α, taccepts (tev (fun n => emb (σ n)) body (tcons (some ⟨.ind, x⟩) ρ')) :=
        propext (forall_congr' fun x => (emb_accepts _).trans (iff_of_eq (congrArg taccepts
          (ih (consVal x ρ) _ fun i => by cases i with | zero => rfl | succ j => exact h j))))
      show some (⟨.prop, _⟩ : (k : Ty) × Dom α k) = some ⟨.prop, _⟩
      exact congrArg (fun P : Prop => (some ⟨.prop, P⟩ : TV α)) e
    | prop => rfl
    | arr _ _ => rfl

theorem realizes_ind {v : Val α} : Realizes .ind v ↔ ∃ x, v = .obj x := by
  constructor
  · intro h; cases h with | obj x => exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩; exact .obj x

/-- **The two semantics agree** on formulas that bind individuals only. -/
theorem agree {u : F} (hu : IndOnly u) : ∀ (σ ρ : Nat → Val α),
    evalF σ u ρ ↔ tF (fun n => emb (σ n)) u (fun i => emb (ρ i)) := by
  induction u with
  | atom t =>
    intro σ ρ
    exact (emb_accepts _).trans (iff_of_eq (congrArg taccepts (emb_eval σ t ρ _ fun _ => rfl)))
  | neg _ ih => exact fun σ ρ => not_congr (ih hu σ ρ)
  | disj _ _ ih jh => exact fun σ ρ => or_congr (ih hu.1 σ ρ) (jh hu.2 σ ρ)
  | bind q k p ih =>
    intro σ ρ
    obtain ⟨rfl, hp⟩ := hu
    have e : ∀ x : α, evalF σ p (consV (.obj x) ρ) ↔
        tF (fun n => emb (σ n)) p (tcons (some ⟨.ind, x⟩) (fun i => emb (ρ i))) := fun x => by
      refine (ih hp σ _).trans (iff_of_eq (congrArg _ (funext fun i => ?_)))
      cases i <;> rfl
    cases q with
    | univ =>
      exact ⟨fun h x => (e x).mp (h _ (.obj x)), fun h v hv => by
        obtain ⟨x, rfl⟩ := realizes_ind.mp hv; exact (e x).mpr (h x)⟩
    | exist =>
      constructor
      · rintro ⟨v, hv, h⟩; obtain ⟨x, rfl⟩ := realizes_ind.mp hv; exact ⟨x, (e x).mp h⟩
      · rintro ⟨x, h⟩; exact ⟨_, .obj x, (e x).mpr h⟩

theorem emb_models {G : Ctx} {σ : Nat → Val α} (m : Models G σ) :
    TModels G (fun n => emb (σ n)) := by
  intro i a h
  have := m i a h
  generalize e : σ i = v at this
  cases this <;> exact ⟨_, by simp only [e]; rfl⟩

/-- **Soundness of the unrestricted original calculus for `evalF`** at
    conclusions that bind individuals only. The derivation is not restricted. -/
theorem trace_evalF {G : Ctx} {m : Method} {u : F} (x : α) (hu : IndOnly u) (d : Trace G m u)
    (σ : Nat → Val α) (hσ : Models G σ) (ρ : Nat → Val α) : evalF σ u ρ :=
  (agree hu σ ρ).mpr (tsound x d _ (emb_models hσ) _)

theorem xtrace_evalF {G : Ctx} {u : F} (x : α) (hu : IndOnly u) (d : XTrace G u)
    (σ : Nat → Val α) (hσ : Models G σ) (ρ : Nat → Val α) : evalF σ u ρ :=
  (agree hu σ ρ).mpr (txsound x d _ (emb_models hσ) _)

theorem gtrace_evalF {G : Ctx} {u : F} (x : α) (hu : IndOnly u) (d : GTrace G u)
    (σ : Nat → Val α) (hσ : Models G σ) (ρ : Nat → Val α) : evalF σ u ρ :=
  (agree hu σ ρ).mpr (tgsound x d _ (emb_models hσ) _)

/-- Every admissible conclusion of any of the three calculi is true in every
    typed model and in every `evalF` model, over any inhabited domain. This is
    the semantic check for the entries of `Star10Full`, `Star10Elementary`,
    `Star9Quantified` and `Star9Compound`. -/
theorem admissible_valid {G : Ctx} {u : F} (x : α) (h : Quant.Fine G u) (d : GTrace G u) :
    (∀ σ : Nat → TV α, TModels G σ → ∀ ρ, tF σ u ρ) ∧
      (∀ σ : Nat → Val α, Models G σ → ∀ ρ, evalF σ u ρ) :=
  ⟨tgsound x d, gtrace_evalF x h.good.ind d⟩

/-- The restriction on the conclusion cannot be dropped, and the defect's
    formula is exactly of the excluded kind. -/
theorem restriction_needed : ¬ IndOnly badF ∧ Trace Obs.ctxO .original badF ∧
    ∃ σ : Nat → Val Nat, Models Obs.ctxO σ ∧ ∃ ρ, ¬ evalF σ badF ρ :=
  ⟨(fun h => nomatch h.2.2.1), trace_derives_badF, _, σO_models _ _, _, badF_false⟩

/-! ## The ∗9 derivations -/

/-- What non-vacuous soundness means for a derivation in context G: G has a
    model with these individuals, and the conclusion is true in every one. -/
def NonVacuous (α : Type) (G : Ctx) (u : F) : Prop :=
  (∃ σ : Nat → Val α, Models G σ) ∧ ∀ σ : Nat → Val α, Models G σ → ∀ ρ, evalF σ u ρ

theorem nonvacuous {G : Ctx} {m : Method} {u : F} (x : α) (w : ∃ σ : Nat → Val α, Models G σ)
    (hu : IndOnly u) (d : Trace G m u) : NonVacuous α G u := ⟨w, trace_evalF x hu d⟩

/-- A context whose names all have types that `Realizes` gives values to has a
    model over every inhabited domain. -/
theorem model_of (x : α) {G : Ctx} (h : ∀ i a, G i = some a → supTy a = true) :
    ∃ σ : Nat → Val α, Models G σ := by
  refine ⟨fun i => match G i with
    | some a => if k : supTy a = true then Classical.choose ((witnessed_iff_sup x a).mpr k) else .invalid
    | none => .invalid, fun i a e => ?_⟩
  have k := h i a e
  simp only [e, k, dite_true]
  exact Classical.choose_spec ((witnessed_iff_sup x a).mpr k)

/-- The conclusion is not true of everything: a well-typed atom fails. -/
theorem evalF_nontrivial : ∃ σ : Nat → Val Nat, Models Obs.ctxO σ ∧ ∀ ρ, ¬ evalF σ (Af 3 4) ρ :=
  ⟨σO (fun _ _ => False) (fun _ _ => False), σO_models _ _, fun _ h => h⟩

section copies
open IndRecord.Subst9
theorem sup4 {a b c d : Option Ty} (ha : ∀ k, a = some k → supTy k = true)
    (hb : ∀ k, b = some k → supTy k = true) (hc : ∀ k, c = some k → supTy k = true)
    (hd : ∀ k, d = some k → supTy k = true) : ∀ i k, ctxQ a b c d i = some k → supTy k = true
  | 0, k, h => ha k h
  | 1, k, h => hb k h
  | 2, k, h => hc k h
  | 3, k, h => hd k h
  | _+4, _, h => by cases h
macro "s4" : tactic => `(tactic| exact sup4 (by intro k h; cases h <;> rfl) (by intro k h; cases h <;> rfl)
  (by intro k h; cases h <;> rfl) (by intro k h; cases h <;> rfl))
theorem m21 (x : α) : ∃ σ : Nat → Val α, Models C21 σ := model_of x (by s4)
theorem m23 (x : α) : ∃ σ : Nat → Val α, Models C23 σ := model_of x (by s4)
theorem m3 (x : α) : ∃ σ : Nat → Val α, Models C3 σ := model_of x (by s4)
theorem m4 (x : α) : ∃ σ : Nat → Val α, Models C4 σ := model_of x (by s4)
theorem m93 (x : α) : ∃ σ : Nat → Val α, Models C93 σ := model_of x (by s4)
macro "io" : tactic => `(tactic| (repeat' constructor))

theorem pm921_nonvacuous (x : α) : NonVacuous α C21 (_root_.M2.SectionB.Scope921.target 0 1) :=
  nonvacuous x (m21 x) (by io) pm921_trace
theorem pm922_nonvacuous (x : α) : NonVacuous α C21 (_root_.M2.SectionB.Scope922.result 0 1) :=
  nonvacuous x (m21 x) (by io) pm922_trace
theorem pm923_nonvacuous (x : α) : NonVacuous α C23 (impliesF (_root_.M2.SectionB.Scope921.every (_root_.M2.SectionB.Scope921.phi 0 0)) (_root_.M2.SectionB.Scope921.every (_root_.M2.SectionB.Scope921.phi 0 0))) :=
  nonvacuous x (m23 x) (by io) pm923_trace
theorem pm924_nonvacuous (x : α) : NonVacuous α C23 (impliesF (_root_.M2.SectionB.Scope921.ex (_root_.M2.SectionB.Scope921.phi 0 0)) (_root_.M2.SectionB.Scope921.ex (_root_.M2.SectionB.Scope921.phi 0 0))) :=
  nonvacuous x (m23 x) (by io) pm924_trace
theorem pm925_nonvacuous (x : α) : NonVacuous α C3 (impliesF (_root_.M2.SectionB.Scope921.every (_root_.M2.SectionB.Scope925.c 0)) (disj _root_.M2.SectionB.Scope925.fixedP (_root_.M2.SectionB.Scope921.every (_root_.M2.SectionB.Scope921.phi 1 0)))) :=
  nonvacuous x (m3 x) (by io) pm925_trace
theorem pm932_nonvacuous (x : α) : NonVacuous α C3 (_root_.M2.SectionB.Scope932.goal32) :=
  nonvacuous x (m3 x) (by io) pm932_trace
theorem pm933_nonvacuous (x : α) : NonVacuous α C3 (_root_.M2.SectionB.Scope932.goal33) :=
  nonvacuous x (m3 x) (by io) pm933_trace
theorem pm934_nonvacuous (x : α) : NonVacuous α C3 (_root_.M2.SectionB.Scope934.goal .univ) :=
  nonvacuous x (m3 x) (by io) pm934_trace
theorem pm935_nonvacuous (x : α) : NonVacuous α C3 (_root_.M2.SectionB.Scope934.goal .exist) :=
  nonvacuous x (m3 x) (by io) pm935_trace
theorem pm936_nonvacuous (x : α) : NonVacuous α C3 (_root_.M2.SectionB.Scope936.forward .univ) :=
  nonvacuous x (m3 x) (by io) pm936_trace
theorem pm9361_nonvacuous (x : α) : NonVacuous α C3 (_root_.M2.SectionB.Scope936.reverseF .univ) :=
  nonvacuous x (m3 x) (by io) pm9361_trace
theorem pm937_nonvacuous (x : α) : NonVacuous α C3 (_root_.M2.SectionB.Scope936.forward .exist) :=
  nonvacuous x (m3 x) (by io) pm937_trace
theorem pm9371_nonvacuous (x : α) : NonVacuous α C3 (_root_.M2.SectionB.Scope936.reverseF .exist) :=
  nonvacuous x (m3 x) (by io) pm9371_trace
theorem pm94_nonvacuous (x : α) : NonVacuous α C4 (_root_.M2.SectionB.Scope94.assocF _root_.M2.SectionB.Scope934.fixed _root_.M2.SectionB.Scope94.other (_root_.M2.SectionB.Scope94.boundP .univ)) :=
  nonvacuous x (m4 x) (by io) pm94_trace
theorem pm9401_nonvacuous (x : α) : NonVacuous α C4 (_root_.M2.SectionB.Scope94.assocF _root_.M2.SectionB.Scope934.fixed _root_.M2.SectionB.Scope94.other (_root_.M2.SectionB.Scope94.boundP .exist)) :=
  nonvacuous x (m4 x) (by io) pm9401_trace
theorem pm941_nonvacuous (x : α) : NonVacuous α C4 (_root_.M2.SectionB.Scope94.assocF _root_.M2.SectionB.Scope934.fixed (_root_.M2.SectionB.Scope94.boundP .univ) _root_.M2.SectionB.Scope94.other) :=
  nonvacuous x (m4 x) (by io) pm941_trace
theorem pm9411_nonvacuous (x : α) : NonVacuous α C4 (_root_.M2.SectionB.Scope94.assocF _root_.M2.SectionB.Scope934.fixed (_root_.M2.SectionB.Scope94.boundP .exist) _root_.M2.SectionB.Scope94.other) :=
  nonvacuous x (m4 x) (by io) pm9411_trace
theorem pm942_nonvacuous (x : α) : NonVacuous α C4 (_root_.M2.SectionB.Scope94.assocF (_root_.M2.SectionB.Scope94.boundP .univ) _root_.M2.SectionB.Scope934.fixed _root_.M2.SectionB.Scope94.other) :=
  nonvacuous x (m4 x) (by io) pm942_trace
theorem pm9421_nonvacuous (x : α) : NonVacuous α C4 (_root_.M2.SectionB.Scope94.assocF (_root_.M2.SectionB.Scope94.boundP .exist) _root_.M2.SectionB.Scope934.fixed _root_.M2.SectionB.Scope94.other) :=
  nonvacuous x (m4 x) (by io) pm9421_trace
theorem pm95_nonvacuous (x : α) : NonVacuous α C4 (_root_.M2.SectionB.Scope95.target95 .univ) :=
  nonvacuous x (m4 x) (by io) pm95_trace
theorem pm9501_nonvacuous (x : α) : NonVacuous α C4 (_root_.M2.SectionB.Scope95.target95 .exist) :=
  nonvacuous x (m4 x) (by io) pm9501_trace
theorem pm951_nonvacuous (x : α) : NonVacuous α C4 (_root_.M2.SectionB.Star951.target51 .univ) :=
  nonvacuous x (m4 x) (by io) pm951_trace
theorem pm9511_nonvacuous (x : α) : NonVacuous α C4 (_root_.M2.SectionB.Star951.target51 .exist) :=
  nonvacuous x (m4 x) (by io) pm9511_trace
theorem pm952_nonvacuous (x : α) : NonVacuous α C4 (_root_.M2.SectionB.Star951.target52 .univ) :=
  nonvacuous x (m4 x) (by io) pm952_trace
theorem pm9521_nonvacuous (x : α) : NonVacuous α C4 (_root_.M2.SectionB.Star951.target52 .exist) :=
  nonvacuous x (m4 x) (by io) pm9521_trace
theorem pm93_nonvacuous (x : α) : NonVacuous α C93 _root_.M2.SectionB.Scope93.goal93 :=
  nonvacuous x (m93 x) (by io) pm93_trace
end copies

end M2.SectionB.Bridge

#print axioms M2.SectionB.Bridge.emb_app
#print axioms M2.SectionB.Bridge.emb_accepts
#print axioms M2.SectionB.Bridge.emb_eval
#print axioms M2.SectionB.Bridge.realizes_ind
#print axioms M2.SectionB.Bridge.agree
#print axioms M2.SectionB.Bridge.emb_models
#print axioms M2.SectionB.Bridge.trace_evalF
#print axioms M2.SectionB.Bridge.xtrace_evalF
#print axioms M2.SectionB.Bridge.gtrace_evalF
#print axioms M2.SectionB.Bridge.admissible_valid
#print axioms M2.SectionB.Bridge.restriction_needed
#print axioms M2.SectionB.Bridge.nonvacuous
#print axioms M2.SectionB.Bridge.model_of
#print axioms M2.SectionB.Bridge.evalF_nontrivial
#print axioms M2.SectionB.Bridge.sup4
#print axioms M2.SectionB.Bridge.m21
#print axioms M2.SectionB.Bridge.m23
#print axioms M2.SectionB.Bridge.m3
#print axioms M2.SectionB.Bridge.m4
#print axioms M2.SectionB.Bridge.m93
#print axioms M2.SectionB.Bridge.pm921_nonvacuous
#print axioms M2.SectionB.Bridge.pm922_nonvacuous
#print axioms M2.SectionB.Bridge.pm923_nonvacuous
#print axioms M2.SectionB.Bridge.pm924_nonvacuous
#print axioms M2.SectionB.Bridge.pm925_nonvacuous
#print axioms M2.SectionB.Bridge.pm932_nonvacuous
#print axioms M2.SectionB.Bridge.pm933_nonvacuous
#print axioms M2.SectionB.Bridge.pm934_nonvacuous
#print axioms M2.SectionB.Bridge.pm935_nonvacuous
#print axioms M2.SectionB.Bridge.pm936_nonvacuous
#print axioms M2.SectionB.Bridge.pm9361_nonvacuous
#print axioms M2.SectionB.Bridge.pm937_nonvacuous
#print axioms M2.SectionB.Bridge.pm9371_nonvacuous
#print axioms M2.SectionB.Bridge.pm94_nonvacuous
#print axioms M2.SectionB.Bridge.pm9401_nonvacuous
#print axioms M2.SectionB.Bridge.pm941_nonvacuous
#print axioms M2.SectionB.Bridge.pm9411_nonvacuous
#print axioms M2.SectionB.Bridge.pm942_nonvacuous
#print axioms M2.SectionB.Bridge.pm9421_nonvacuous
#print axioms M2.SectionB.Bridge.pm95_nonvacuous
#print axioms M2.SectionB.Bridge.pm9501_nonvacuous
#print axioms M2.SectionB.Bridge.pm951_nonvacuous
#print axioms M2.SectionB.Bridge.pm9511_nonvacuous
#print axioms M2.SectionB.Bridge.pm952_nonvacuous
#print axioms M2.SectionB.Bridge.pm9521_nonvacuous
#print axioms M2.SectionB.Bridge.pm93_nonvacuous
