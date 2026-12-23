import Research.M2.Generalized911Soundness
import Research.M2.Rename9

/-
CL-149 · Context weakening for the supported and experimental calculi.
Experimental status: AI-drafted, pending review by Codex.

Each of `Trace`, `TraceS`, `XTrace`, `XTraceS`, `GTrace` and `GTraceS` keeps
its derivations when the context is extended (`Extends G G'`). The proofs are
by induction on the derivation; every side condition that mentions the
context (`Ready`, `BodyAt`, `Fits911`, a declared name) is weakened by the
identity renaming. No calculus is changed. Strengthening, renaming and
substitution for these calculi are not proved here.
-/
namespace M2.SectionB.ContextMetaX
open T F Q Rename9 XScope G911X G911S SupS

theorem rn_id_act (t : T) : act (rn id) t = t := by
  induction t with
  | free => rfl
  | bound => rfl
  | app f a ih jh => exact congrArg₂ app ih jh
  | all k t ih =>
    show all k (act (under (rn id)) t) = all k t
    rw [act_under_rn, ih]

theorem rn_id (u : F) : applyF (rn id) u = u := by
  induction u with
  | atom t => exact congrArg F.atom (rn_id_act t)
  | neg _ ih => exact congrArg F.neg ih
  | disj _ _ ih jh => show F.disj _ _ = F.disj _ _; rw [ih, jh]
  | bind q k _ ih =>
    show F.bind q k (applyF (under (rn id)) _) = _
    rw [applyF_under_rn, ih]

def Extends (G G' : Ctx) : Prop := ∀ y k, G y = some k → G' y = some k

variable {G G' : Ctx}

theorem ready_w (h : Extends G G') {u : F} (r : Ready G u) : Ready G' u := by
  have := ready_rn (π := id) h r; rwa [rn_id] at this

theorem bodyAt_w (h : Extends G G') {k : Ty} {u : F} (r : BodyAt G k u) : BodyAt G' k u := by
  have := bodyAt_rn (π := id) h r; rwa [rn_id] at this

theorem fits911_w (h : Extends G G') {i j : Nat} {k : Ty} {u l r : F}
    (f : Fits911 G i j k u l r) : Fits911 G' i j k u l r := by
  have := fits911_rn (π := id) h f; rwa [rn_id, rn_id, rn_id] at this

theorem weakenT (h : Extends G G') {m : Method} {u : F} (d : Trace G m u) : Trace G' m u := by
  have := Trace.rename (π := id) (fun _ _ e => e) h d
  rwa [rn_id] at this

theorem weakenTS (h : Extends G G') {m : Method} {u : F} (d : TraceS G m u) : TraceS G' m u := by
  induction d with
  | pm911 f => exact .pm911 (fits911_w h f)
  | pm16 a b c d e f => exact .pm16 a b c (ready_w h d) (ready_w h e) (ready_w h f)
  | pm15 a b c d e f => exact .pm15 a b c (ready_w h d) (ready_w h e) (ready_w h f)
  | pm14 a b c d => exact .pm14 a b (ready_w h c) (ready_w h d)
  | pm13 a b c d => exact .pm13 a b (ready_w h c) (ready_w h d)
  | pm12 a b => exact .pm12 a (ready_w h b)
  | pm21 a b => exact .pm21 a (ready_w h b)
  | pm91 hy hb => exact .pm91 (h _ _ hy) (bodyAt_w h hb)
  | detach _ _ ih jh => exact .detach ih jh
  | fold e _ ih => exact .fold e ih
  | foldLeft e _ ih => exact .foldLeft e ih
  | context e x _ ih => exact .context e x ih
  | unfoldDef e x r _ ih => exact .unfoldDef e x (ready_w h r) ih
  | generalize hy ho _ ih => exact .generalize (h _ _ hy) ho ih
  | pm101 hy hb => exact .pm101 (h _ _ hy) (bodyAt_w h hb)

theorem weakenX (h : Extends G G') {u : F} (d : XTrace G u) : XTrace G' u := by
  induction d with
  | base d => exact .base (weakenT h d)
  | context e _ ih => exact .context e ih
  | detach _ _ ih jh => exact .detach ih jh
  | generalize hy ho _ ih => exact .generalize (h _ _ hy) ho ih

theorem weakenXS (h : Extends G G') {u : F} (d : XTraceS G u) : XTraceS G' u := by
  induction d with
  | base d => exact .base (weakenTS h d)
  | context e x _ ih => exact .context e x ih
  | detach _ _ ih jh => exact .detach ih jh
  | generalize hy ho _ ih => exact .generalize (h _ _ hy) ho ih

theorem weakenG (h : Extends G G') {u : F} (d : GTrace G u) : GTrace G' u := by
  induction d with
  | base d => exact .base (weakenT h d)
  | context e _ ih => exact .context e ih
  | detach _ _ ih jh => exact .detach ih jh
  | generalize hy ho _ ih => exact .generalize (h _ _ hy) ho ih
  | g911 hW gE ha hb hab hna hnb => exact .g911 (bodyAt_w h hW) gE (h _ _ ha) (h _ _ hb) hab hna hnb

theorem weakenGS (h : Extends G G') {u : F} (d : GTraceS G u) : GTraceS G' u := by
  induction d with
  | base d => exact .base (weakenXS h d)
  | context e x _ ih => exact .context e x ih
  | detach _ _ ih jh => exact .detach ih jh
  | generalize hy ho _ ih => exact .generalize (h _ _ hy) ho ih
  | g911 hW gE ha hb hab hna hnb => exact .g911 (bodyAt_w h hW) gE (h _ _ ha) (h _ _ hb) hab hna hnb

end M2.SectionB.ContextMetaX

#print axioms M2.SectionB.ContextMetaX.rn_id
#print axioms M2.SectionB.ContextMetaX.weakenT
#print axioms M2.SectionB.ContextMetaX.weakenTS
#print axioms M2.SectionB.ContextMetaX.weakenX
#print axioms M2.SectionB.ContextMetaX.weakenXS
#print axioms M2.SectionB.ContextMetaX.weakenG
#print axioms M2.SectionB.ContextMetaX.weakenGS
