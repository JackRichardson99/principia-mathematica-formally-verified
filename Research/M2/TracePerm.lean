import Research.M2.TraceQuantified

/-
CC-137 · ∗1·4 in the original calculus `Trace` when p and q are both quantified.
Experimental, AI-drafted, pending review by Codex. M2 is not changed.

⊢ p ∨ q .⊃. q ∨ p, for p and q each of the form (x).φx or (∃x).φx with φ elementary.

`TraceQuantified.lean` has one quantified letter only. With (x).φx ∨ (x).ψx the order that the
definitions of `Trace` force is wrong: the x of φx on the left has to be chosen before the
variable on the right that it should equal. `reorder` supplies such an x, by ∗9·1 at a matrix
with a quantifier (`Trace931.lean`).

`swap_quant` : from ⊢ (y):(∃x). φx ∨ ψy to ⊢ (∃x) : φx ∨ (y).ψy, for φ, ψ elementary. This
is the scope step that `XTrace` has and `Trace` lacks, as a rule.
-/
namespace M2.SectionB.TRules
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10
open Principia.Formula

variable {G : Ctx} {a b p U V : F} {x y z : Nat}

/-- An elementary matrix over one individual. -/
structure Mat (G : Ctx) (a : F) : Prop where
  body : Body G a
  uses : GenX.Uses 0 a
  plain : Plain a
theorem Mat.at (h : Mat G a) (hz : G z = some .ind) : PF G (at' z a) := pf_at h.body h.plain hz

section
variable (sup : GenX.Supply G)
include sup

/-- **(∃x) : φx ∨ (y).ψy from (y):(∃x). φx ∨ ψy.** -/
theorem swap_quant (hU : Mat G U) (hV : Mat G V)
    (h : ∀ y, G y = some .ind → Tr G (ex (disj U (shift (at' y V))))) : Tr G (ex (disj U (shift (every V)))) := by
  have fV : Fine G (every V) := Fine.bind univ hV.body hV.uses
  have hB : Body G (below U) := body2' .univ hU.body hU.body.neg hU.uses
  obtain ⟨z, hz, f⟩ := sup (disj (below U) (disj U (shift (every V))))
  refine .detach (reorder sup hU.body hU.uses hU.plain) (mono_ex hz (fun o => f (.inl o)) (fun o => f (.inr o)) hB (hU.body.disj (Body.shift fV)) (.inl (uses_sh (n := 0) hU.uses)) ?_)
  have pz := hU.at hz
  have e1 : at' z (disj U (shift (every V))) = disj (at' z U) (every V) := congrArg (F.disj _) (open_shift _ _)
  rw [e1, at_below]
  -- (∃y).∼(φz ∨ ∼φy) ∨ (φz ∨ (y).ψy)
  let q : F := .neg (disj (shift (at' z U)) (.neg U))
  let r : F := disj (shift (at' z U)) V
  obtain ⟨y, hy, fy⟩ := sup (disj r q)
  refine .context (.right (.root (.d04 pz.2))) (neg_all (ex_all hy (a := r) (b := q) (fun o => fy (.inl o)) (fun o => fy (.inr o)) (.inr hV.uses) ?_))
  have py := hV.at hy
  have e2 : at' y r = disj (at' z U) (at' y V) := congrArg (F.disj · (at' y V)) (open_shift _ _)
  rw [e2]
  have pr : PF G (disj (at' z U) (at' y V)) := pz.disj py
  have hq : Body G q := ((Body.shift pz.1).disj hU.body.neg).neg
  -- the hypothesis at y
  have hL : Body G (disj U (shift (at' y V))) := hU.body.disj (Body.shift py.1)
  obtain ⟨w, hw, fw⟩ := sup (disj (disj U (shift (at' y V))) (disj q (shift (disj (at' z U) (at' y V)))))
  refine .detach (h y hy) (mono_ex hw (fun o => fw (.inl o)) (fun o => fw (.inr o)) hL (hq.disj (Body.shift pr.1)) (.inl hU.uses) ?_)
  have pw := hU.at hw
  have e3 : at' w (disj U (shift (at' y V))) = disj (at' w U) (at' y V) := congrArg (F.disj _) (open_shift _ _)
  have e4 : at' w (disj q (shift (disj (at' z U) (at' y V)))) = disj (.neg (disj (at' z U) (.neg (at' w U)))) (disj (at' z U) (at' y V)) := by
    show disj (.neg (disj (at' w (shift (at' z U))) (.neg (at' w U)))) (at' w (shift _)) = _
    rw [show at' w (shift (at' z U)) = at' z U from open_shift _ _, show at' w (shift (disj (at' z U) (at' y V))) = _ from open_shift _ _]
  rw [e3, e4]
  exact ptaut [at' z U, at' w U, at' y V] pz (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨pz, pw, py⟩)
    (.disj (.neg (.disj (.var 1) (.var 2))) (.disj (.neg (.disj (.var 0) (.neg (.var 1)))) (.disj (.var 0) (.var 2)))) (by table)

omit sup in
/-- ∗9·06 and ∗9·1: p ∨ (∃x).φx from p ∨ φy. -/
theorem p_ex (hy : G y = some .ind) (hp : PF G p) (ha : Body G a) (h : Tr G (disj p (at' y a))) : Tr G (disj p (ex a)) := by
  refine .context (.root (.d06 hp.2)) (exi hy (w := disj (shift p) a) ((Body.shift hp.1).disj ha) ?_)
  rwa [show at' y (disj (shift p) a) = disj p (at' y a) from congrArg (F.disj · (at' y a)) (open_shift _ _)]

/-- ∗1·4 for (x).φx and (x).ψx. -/
theorem perm_all_all (hU : Mat G U) (hV : Mat G V) : Tr G (every U ∨' every V ⇒ every V ∨' every U) := by
  have fU : Fine G (every U) := Fine.bind univ hU.body hU.uses
  have fV : Fine G (every V) := Fine.bind univ hV.body hV.uses
  refine .context (.left (.negative .bothUniv)) (neg_all (.context (.right .bothUniv) ?_))
  let L : F := .neg (disj U (shift (every V)))
  let R : F := disj V (shift (every U))
  obtain ⟨z, hz, f⟩ := sup (disj L R)
  refine ex_all hz (a := R) (b := L) (fun o => f (.inr o)) (fun o => f (.inl o)) (.inl hV.uses) ?_
  have qz := hV.at hz
  have e1 : at' z R = disj (at' z V) (every U) := congrArg (F.disj _) (open_shift _ _)
  rw [e1]
  have hL : Body G L := (hU.body.disj (Body.shift fV)).neg
  have hB : Body G (below (.neg U)) := body2' .univ hU.body.neg hU.body.neg.neg hU.uses
  let W : F := disj L (shift (disj (at' z V) (every U)))
  have hW : Body G W := hL.disj (Body.shift (qz.1.disj fU))
  -- x with φx ⊃ (y).φy
  obtain ⟨x, hx, fx⟩ := sup (disj (below (.neg U)) W)
  refine .detach (reorder sup hU.body.neg hU.uses hU.plain) (mono_ex hx (fun o => fx (.inl o)) (fun o => fx (.inr o)) hB hW (.inl (uses_sh (n := 0) hU.uses)) ?_)
  have px := hU.at hx
  have e2 : at' x W = disj (.neg (disj (at' x U) (every V))) (disj (at' z V) (every U)) := by
    show disj (.neg (disj (at' x U) (at' x (shift (every V))))) (at' x (shift _)) = _
    rw [show at' x (shift (every V)) = every V from open_shift _ _, show at' x (shift (disj (at' z V) (every U))) = _ from open_shift _ _]
  rw [e2, at_below]
  let q : F := .neg (disj (shift (at' x (.neg U))) (.neg (.neg U)))
  let l : F := .neg (disj (shift (at' x U)) V)
  let r : F := disj (shift (at' z V)) U
  refine .context (.right (.left (.negative (.root (.d04 px.2))))) (.context (.right (.left (.root .d01))) (.context (.right (.right (.root (.d04 qz.2)))) (.context (.right (.root .d08)) (neg_all ?_))))
  let R2 : F := ex (disj (insertOuter l) (shift r))
  obtain ⟨y, hy, fy⟩ := sup (disj (disj l r) q)
  refine ex_all hy (a := R2) (b := q) (fun o => o.elim (fun o => fy (.inl (.inl (occ_ins.mp o)))) (fun o => fy (.inl (.inr (occ_sh.mp o))))) (fun o => fy (.inr o)) (.inr (uses_sh (n := 0) (.inr hU.uses))) ?_
  have py := hU.at hy
  have pr : PF G (disj (at' z V) (at' y U)) := qz.disj py
  have e3 : at' y R2 = ex (disj l (shift (disj (at' z V) (at' y U)))) := by
    show ex (disj (applyF (under (openA (free y))) (insertOuter l)) (applyF (under (openA (free y))) (shift r))) = _
    rw [open_ins, open_sh]
    rw [show instantiateF (free y) r = disj (at' z V) (at' y U) from congrArg (F.disj · (at' y U)) (open_shift _ _)]
  rw [e3]
  have hq : Body G q := ((Body.shift px.neg.1).disj hU.body.neg.neg).neg
  have hl : Body G l := ((Body.shift px.1).disj hV.body).neg
  have hs : Body G (disj l (shift (disj (at' z V) (at' y U)))) := hl.disj (Body.shift pr.1)
  have fs : Fine G (ex (disj l (shift (disj (at' z V) (at' y U))))) := Fine.bind exist hs (.inl (.inr hV.uses))
  refine exi hy (w := disj q (shift (ex (disj l (shift (disj (at' z V) (at' y U))))))) (hq.disj (Body.shift fs)) ?_
  have e4 : at' y (disj q (shift (ex (disj l (shift (disj (at' z V) (at' y U))))))) =
      disj (.neg (disj (.neg (at' x U)) (.neg (.neg (at' y U))))) (ex (disj l (shift (disj (at' z V) (at' y U))))) := by
    show disj (.neg (disj (at' y (shift (at' x (.neg U)))) _)) (at' y (shift _)) = _
    rw [show at' y (shift (at' x (.neg U))) = at' x (.neg U) from open_shift _ _, show at' y (shift (ex (disj l (shift (disj (at' z V) (at' y U)))))) = _ from open_shift _ _]
    rfl
  rw [e4]
  refine p_ex hz (px.neg.disj py.neg.neg).neg hs ?_
  have e5 : at' z (disj l (shift (disj (at' z V) (at' y U)))) = disj (.neg (disj (at' x U) (at' z V))) (disj (at' z V) (at' y U)) := by
    show disj (.neg (disj (at' z (shift (at' x U))) _)) (at' z (shift _)) = _
    rw [show at' z (shift (at' x U)) = at' x U from open_shift _ _, show at' z (shift (disj (at' z V) (at' y U))) = _ from open_shift _ _]
  rw [e5]
  exact ptaut [at' x U, at' y U, at' z V] px (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨px, py, qz⟩)
    (.disj (.neg (.disj (.neg (.var 0)) (.neg (.neg (.var 1))))) (.disj (.neg (.disj (.var 0) (.var 2))) (.disj (.var 2) (.var 1)))) (by table)

/-- ∗1·4 for (∃x).φx and (∃x).ψx. -/
theorem perm_ex_ex (hU : Mat G U) (hV : Mat G V) : Tr G (ex U ∨' ex V ⇒ ex V ∨' ex U) := by
  have fU : Fine G (ex U) := Fine.bind exist hU.body hU.uses
  refine .context (.left (.negative .bothExist)) (neg_ex (.context (.right .bothExist) ?_))
  let L : F := .neg (disj U (shift (ex V)))
  let R : F := disj V (shift (ex U))
  obtain ⟨x, hx, f⟩ := sup (disj L R)
  refine all_ex hx (a := L) (b := R) (fun o => f (.inl o)) (fun o => f (.inr o)) (.inl hU.uses) ?_
  have px := hU.at hx
  have e1 : at' x L = .neg (disj (at' x U) (ex V)) := congrArg (fun t => F.neg (disj (at' x U) t)) (open_shift _ _)
  rw [e1]
  have hR : Body G R := hV.body.disj (Body.shift fU)
  have hB : Body G (below V) := body2' .univ hV.body hV.body.neg hV.uses
  let K : F := .neg (disj (at' x U) (ex V))
  have fK : Fine G K := (px.1.disj (Fine.bind exist hV.body hV.uses)).neg
  have hW : Body G (disj (shift K) R) := (Body.shift fK).disj hR
  -- y with (∃y).ψy ⊃ ψy
  obtain ⟨y, hy, fy⟩ := sup (disj (below V) (disj (shift K) R))
  refine .detach (reorder sup hV.body hV.uses hV.plain) (mono_ex hy (fun o => fy (.inl o)) (fun o => fy (.inr o)) hB hW (.inl (uses_sh (n := 0) hV.uses)) ?_)
  have py := hV.at hy
  have e2 : at' y (disj (shift K) R) = disj K (disj (at' y V) (ex U)) := by
    show disj (at' y (shift K)) (disj (at' y V) (at' y (shift (ex U)))) = _
    rw [show at' y (shift K) = K from open_shift _ _, show at' y (shift (ex U)) = ex U from open_shift _ _]
  rw [e2, at_below]
  let q : F := .neg (disj (shift (at' y V)) (.neg V))
  let l : F := .neg (disj (shift (at' x U)) V)
  let r : F := disj (shift (at' y V)) U
  refine .context (.right (.left (.negative (.root (.d06 px.2))))) (.context (.right (.left (.root .d02))) (.context (.right (.right (.root (.d06 py.2)))) (.context (.right (.root .d07)) (neg_all ?_))))
  let R2 : F := ex (disj (shift l) (insertOuter r))
  obtain ⟨w, hw, fw⟩ := sup (disj (disj l r) q)
  refine ex_all hw (a := R2) (b := q) (fun o => o.elim (fun o => fw (.inl (.inl (occ_sh.mp o)))) (fun o => fw (.inl (.inr (occ_ins.mp o))))) (fun o => fw (.inr o)) (.inl (uses_sh (n := 0) (.inr hV.uses))) ?_
  have pw := hV.at hw
  let c : F := .neg (disj (at' x U) (at' w V))
  have pc : PF G c := (px.disj pw).neg
  have e3 : at' w R2 = ex (disj (shift c) r) := by
    show ex (disj (applyF (under (openA (free w))) (shift l)) (applyF (under (openA (free w))) (insertOuter r))) = _
    rw [open_ins, open_sh]
    rw [show instantiateF (free w) l = c from congrArg (fun t => F.neg (disj t (at' w V))) (open_shift _ _)]
  rw [e3]
  have hq : Body G q := ((Body.shift py.1).disj hV.body.neg).neg
  have hr : Body G r := (Body.shift py.1).disj hU.body
  have hs : Body G (disj (shift c) r) := (Body.shift pc.1).disj hr
  have fs : Fine G (ex (disj (shift c) r)) := Fine.bind exist hs (.inr (.inr hU.uses))
  refine exi hw (w := disj q (shift (ex (disj (shift c) r)))) (hq.disj (Body.shift fs)) ?_
  have e4 : at' w (disj q (shift (ex (disj (shift c) r)))) = disj (.neg (disj (at' y V) (.neg (at' w V)))) (ex (disj (shift c) r)) := by
    show disj (.neg (disj (at' w (shift (at' y V))) _)) (at' w (shift _)) = _
    rw [show at' w (shift (at' y V)) = at' y V from open_shift _ _, show at' w (shift (ex (disj (shift c) r))) = _ from open_shift _ _]
    rfl
  rw [e4]
  refine p_ex hx (py.disj pw.neg).neg hs ?_
  have e5 : at' x (disj (shift c) r) = disj c (disj (at' y V) (at' x U)) := by
    show disj (at' x (shift c)) (disj (at' x (shift (at' y V))) _) = _
    rw [show at' x (shift c) = c from open_shift _ _, show at' x (shift (at' y V)) = at' y V from open_shift _ _]
  rw [e5]
  exact ptaut [at' x U, at' y V, at' w V] px (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨px, py, pw⟩)
    (.disj (.neg (.disj (.var 1) (.neg (.var 2)))) (.disj (.neg (.disj (.var 0) (.var 2))) (.disj (.var 1) (.var 0)))) (by table)

omit sup in
theorem d07_body (hU : Mat G U) (hV : Mat G V) : Body G (.neg (ex (disj (shift U) (insertOuter V)))) := (body2' .exist hU.body hV.body hV.uses).neg
omit sup in
theorem d08_body (hU : Mat G U) (hV : Mat G V) : Body G (.neg (ex (disj (insertOuter V) (shift U)))) := (body2 .exist hU.body hV.body hV.uses).neg

/-- ∗1·4 for (x).φx and (∃x).ψx. -/
theorem perm_all_ex (hU : Mat G U) (hV : Mat G V) : Tr G (every U ∨' ex V ⇒ ex V ∨' every U) := by
  refine .context (.left (.negative (.root .d07))) (neg_all (.context (.right (.root .d08)) ?_))
  let L : F := .neg (ex (disj (shift U) (insertOuter V)))
  let R : F := ex (disj (insertOuter V) (shift U))
  obtain ⟨z, hz, f⟩ := sup (disj (disj L R) (disj U V))
  have cu : ¬ Occurs z U := fun o => f (.inr (.inl o))
  have cv : ¬ Occurs z V := fun o => f (.inr (.inr o))
  refine ex_all hz (a := R) (b := L) (fun o => f (.inl (.inr o))) (fun o => f (.inl (.inl o))) (.inr (uses_sh (n := 0) hU.uses)) ?_
  have pz := hU.at hz
  let m : F := disj (shift (at' z U)) V
  let n : F := disj V (shift (at' z U))
  have e1 : at' z R = ex n := by
    show ex (disj (applyF (under (openA (free z))) _) (applyF (under (openA (free z))) _)) = _
    rw [open_ins, open_sh]
  have e0 : at' z L = .neg (ex m) := by
    show F.neg (ex (disj (applyF (under (openA (free z))) _) (applyF (under (openA (free z))) _))) = _
    rw [open_ins, open_sh]
  have hm : Body G m := (Body.shift pz.1).disj hV.body
  have hn : Body G n := hV.body.disj (Body.shift pz.1)
  have um : GenX.Uses 0 m := .inr hV.uses
  have un : GenX.Uses 0 n := .inl hV.uses
  have fn : Fine G (ex n) := Fine.bind exist hn un
  have hL : Body G L := d07_body hU hV
  rw [e1]
  refine exi hz (w := disj L (shift (ex n))) (hL.disj (Body.shift fn)) ?_
  rw [show at' z (disj L (shift (ex n))) = disj (.neg (ex m)) (ex n) by
    show disj (at' z L) (at' z (shift (ex n))) = _; rw [e0, show at' z (shift (ex n)) = ex n from open_shift _ _]]
  obtain ⟨y, hy, fy⟩ := sup (disj m n)
  have py := hV.at hy
  refine mono_ex hy (fun o => fy (.inl o)) (fun o => fy (.inr o)) hm hn um ?_
  have em : at' y m = disj (at' z U) (at' y V) := congrArg (F.disj · _) (open_shift _ _)
  have en : at' y n = disj (at' y V) (at' z U) := congrArg (F.disj _) (open_shift _ _)
  rw [em, en]
  exact .pm14 pz.2 py.2 pz.1.ready py.1.ready

/-- ∗1·4 for (∃x).ψx and (x).φx. -/
theorem perm_ex_all (hU : Mat G U) (hV : Mat G V) : Tr G (ex V ∨' every U ⇒ every U ∨' ex V) := by
  refine .context (.left (.negative (.root .d08))) (neg_all (.context (.right (.root .d07)) ?_))
  let L : F := .neg (ex (disj (insertOuter V) (shift U)))
  let R : F := ex (disj (shift U) (insertOuter V))
  obtain ⟨z, hz, f⟩ := sup (disj (disj L R) (disj U V))
  have cu : ¬ Occurs z U := fun o => f (.inr (.inl o))
  have cv : ¬ Occurs z V := fun o => f (.inr (.inr o))
  refine ex_all hz (a := R) (b := L) (fun o => f (.inl (.inr o))) (fun o => f (.inl (.inl o))) (.inl (uses_sh (n := 0) hU.uses)) ?_
  have pz := hU.at hz
  let m : F := disj V (shift (at' z U))
  let n : F := disj (shift (at' z U)) V
  have e1 : at' z R = ex n := by
    show ex (disj (applyF (under (openA (free z))) _) (applyF (under (openA (free z))) _)) = _
    rw [open_ins, open_sh]
  have e0 : at' z L = .neg (ex m) := by
    show F.neg (ex (disj (applyF (under (openA (free z))) _) (applyF (under (openA (free z))) _))) = _
    rw [open_ins, open_sh]
  have hm : Body G m := hV.body.disj (Body.shift pz.1)
  have hn : Body G n := (Body.shift pz.1).disj hV.body
  have um : GenX.Uses 0 m := .inl hV.uses
  have un : GenX.Uses 0 n := .inr hV.uses
  have fn : Fine G (ex n) := Fine.bind exist hn un
  have hL : Body G L := d08_body hU hV
  rw [e1]
  refine exi hz (w := disj L (shift (ex n))) (hL.disj (Body.shift fn)) ?_
  rw [show at' z (disj L (shift (ex n))) = disj (.neg (ex m)) (ex n) by
    show disj (at' z L) (at' z (shift (ex n))) = _; rw [e0, show at' z (shift (ex n)) = ex n from open_shift _ _]]
  obtain ⟨y, hy, fy⟩ := sup (disj m n)
  have py := hV.at hy
  refine mono_ex hy (fun o => fy (.inl o)) (fun o => fy (.inr o)) hm hn um ?_
  have em : at' y m = disj (at' y V) (at' z U) := congrArg (F.disj _) (open_shift _ _)
  have en : at' y n = disj (at' z U) (at' y V) := congrArg (F.disj · _) (open_shift _ _)
  rw [em, en]
  exact .pm14 py.2 pz.2 py.1.ready pz.1.ready
end

/-- **∗1·4 in `Trace` for all four pairs of quantifiers.** -/
theorem trace_perm (sup : GenX.Supply G) (q r : Q) (hU : Mat G U) (hV : Mat G V) :
    Tr G (.bind q .ind U ∨' .bind r .ind V ⇒ .bind r .ind V ∨' .bind q .ind U) :=
  match q, r with
  | .univ, .univ => perm_all_all sup hU hV
  | .univ, .exist => perm_all_ex sup hU hV
  | .exist, .univ => perm_ex_all sup hV hU
  | .exist, .exist => perm_ex_ex sup hU hV

/-- Not vacuous: φ(x) is A(x, x). -/
theorem perm_example : Tr Obs.ctxO (every (Obs.A (bound 0) (bound 0)) ∨' every (Obs.B (bound 0) (bound 0)) ⇒
    every (Obs.B (bound 0) (bound 0)) ∨' every (Obs.A (bound 0) (bound 0))) :=
  perm_all_all supplyO ⟨⟨by unfold BodyAt; rd, by exact goodB_ok rfl⟩, usesB_ok rfl, Obs.plA 0 0⟩ ⟨⟨by unfold BodyAt; rd, by exact goodB_ok rfl⟩, usesB_ok rfl, Obs.plB 0 0⟩
end M2.SectionB.TRules

#print axioms M2.SectionB.TRules.Mat.at
#print axioms M2.SectionB.TRules.swap_quant
#print axioms M2.SectionB.TRules.p_ex
#print axioms M2.SectionB.TRules.perm_all_all
#print axioms M2.SectionB.TRules.perm_ex_ex
#print axioms M2.SectionB.TRules.d07_body
#print axioms M2.SectionB.TRules.d08_body
#print axioms M2.SectionB.TRules.perm_all_ex
#print axioms M2.SectionB.TRules.perm_ex_all
#print axioms M2.SectionB.TRules.trace_perm
#print axioms M2.SectionB.TRules.perm_example
