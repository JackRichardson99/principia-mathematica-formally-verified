import Research.M2.TraceRules

/-
CC-122 · ∗9·31 in the original calculus `Trace`.
Experimental, AI-drafted, pending review by Codex. M2 is not changed.

∗9·31:  ⊢ (∃x).φx .∨. (∃x).φx :⊃: (∃x).φx,  at every elementary matrix φ.

It was open whether `Trace` has it: the printed proof reads ∗9·03 with a quantified side
formula, which `Trace` lacks. In the only order that the definitions of `Trace` allow the
formula becomes (x):(∃z):(y) : φx ∨ φy .⊃. φz, with z to be found before y.

The way round. `reorder` :  ⊢ (∃z):(y). φy ⊃ φz.  The definitions of `Trace` do not give
this from (∃z).φz .∨. (y).∼φy, which they read as (y):(∃z). But ∗9·1 is a primitive
proposition at *every* matrix, and at the matrix (y).∼φy, with an idle x, it says
∼(y).∼φy .∨. (∃x):(y).∼φy; ∗9·01 and the case `bothExist` bring *its* first ∃ to the front.
Then z is chosen by `reorder`, and φx ∨ φy ⊃ φz follows from φx ⊃ φz and φy ⊃ φz, two
instances of an elementary matrix, by the printed ∗9·11.
-/
namespace M2.SectionB.TRules
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10
open Principia.Formula

variable {G : Ctx} {U a b : F} {x y z : Nat}

/-- A matrix with one bound variable more, φ(y) ∨ ψ(x), under (y) or (∃y). -/
theorem body2 (q : Q) (ha : Body G a) (hb : Body G b) (ob : GenX.Uses 0 b) : Body G (.bind q .ind (disj (insertOuter b) (shift a))) :=
  ⟨⟨⟨apply_ty (maps_under (weak_maps _ _ _) _) hb.body.1, apply_ty (weak_maps _ _ _) ha.body.1⟩,
     apply_scope (fits_under (weak_fits 0)) hb.body.2, apply_scope (weak_fits 1) ha.body.2⟩,
   ⟨⟨adm_apply hb.good.adm (plainAct_under plainAct_weak), adm_apply ha.good.adm plainAct_weak⟩,
    ⟨.inl (uses_apply ob rfl), nonvac_apply hb.good.nonvac _, nonvac_apply ha.good.nonvac _⟩,
    rfl, ind_apply hb.good.ind _, ind_apply ha.good.ind _⟩⟩
/-- The same with the disjuncts in the other order. -/
theorem body2' (q : Q) (ha : Body G a) (hb : Body G b) (ob : GenX.Uses 0 b) : Body G (.bind q .ind (disj (shift a) (insertOuter b))) :=
  ⟨⟨⟨apply_ty (weak_maps _ _ _) ha.body.1, apply_ty (maps_under (weak_maps _ _ _) _) hb.body.1⟩,
     apply_scope (weak_fits 1) ha.body.2, apply_scope (fits_under (weak_fits 0)) hb.body.2⟩,
   ⟨⟨adm_apply ha.good.adm plainAct_weak, adm_apply hb.good.adm (plainAct_under plainAct_weak)⟩,
    ⟨.inr (uses_apply ob rfl), nonvac_apply ha.good.nonvac _, nonvac_apply hb.good.nonvac _⟩,
    rfl, ind_apply ha.good.ind _, ind_apply hb.good.ind _⟩⟩

/-- (y). φy ⊃ φx, the matrix of `reorder`. -/
abbrev below (U : F) : F := every (disj (shift U) (insertOuter (.neg U)))
theorem at_below : at' z (below U) = every (disj (shift (at' z U)) (.neg U)) := by
  show every (disj (applyF (under (openA (free z))) (shift U)) (applyF (under (openA (free z))) (insertOuter (.neg U)))) = _
  rw [open_sh, open_ins]
/-- An elementary formula that contains x and is false. -/
abbrev idle (U : F) : F := .neg (disj U (.neg U))
/-- (y).∼φy, with an idle x. -/
abbrev none (U : F) : F := every (disj (insertOuter (.neg U)) (shift (idle U)))
theorem at_none : at' z (none U) = every (disj (.neg U) (shift (at' z (idle U)))) := by
  show every (disj (applyF (under (openA (free z))) (insertOuter (.neg U))) (applyF (under (openA (free z))) (shift (idle U)))) = _
  rw [open_sh, open_ins]

theorem pf_at (hU : Body G U) (l : Plain U) (hz : G z = some .ind) : PF G (at' z U) := ⟨hU.at' hz, inst_plain l z⟩
theorem plain_sh {s : Action} (k : PlainAct s) : ∀ {u : F}, Plain u → Plain (applyF s u)
  | .atom _, h => plain_act h k
  | .neg u, h => plain_sh k (u := u) h
  | .disj _ _, h => ⟨plain_sh k h.1, plain_sh k h.2⟩
  | .bind _ _ _, h => h.elim

section
variable (sup : GenX.Supply G) (hU : Body G U) (oU : GenX.Uses 0 U) (l : Plain U)
include sup hU oU l

/-- **(∃x):(y). φy ⊃ φx**, in `Trace`. -/
theorem reorder : Tr G (ex (below U)) := by
  obtain ⟨c, hc, _⟩ := sup U
  have hI : Body G (idle U) := (hU.disj hU.neg).neg
  have hN : Body G (none U) := body2 .univ hI hU.neg oU
  have oN : GenX.Uses 0 (none U) := .inr (uses_sh (n := 0) (p := idle U) (.inl oU))
  have hB : Body G (below U) := body2' .univ hU hU.neg oU
  have fN : Fine G (ex (none U)) := Fine.bind exist hN oN
  -- ∗9·1 at the matrix (y).∼φy
  let k : F := disj (.neg U) (shift (at' c (idle U)))
  have bk : Body G k := hU.neg.disj (Body.shift (hI.at' hc))
  have l1 : Tr G (disj (.neg (every k)) (ex (none U))) := by
    have := Trace.pm91 (G := G) hc hN.body
    rwa [show instantiateF (free c) (none U) = every k from at_none] at this
  have fk : Fine G (every k) := Fine.bind univ bk (.inl oU)
  have l2 : Tr G (disj (ex (.neg k)) (ex (none U))) := .unfoldDef (.left (.root .d01)) (fk.neg.disj fN).ready l1
  have l3 : Tr G (ex (disj (.neg k) (shift (ex (none U))))) := .unfoldDef .bothExist ((Fine.bind exist bk.neg (.inl oU)).disj fN).ready l2
  have b3 : Body G (disj (.neg k) (shift (ex (none U)))) := bk.neg.disj (Body.shift fN)
  obtain ⟨z, hz, f⟩ := sup (disj (disj (.neg k) (shift (ex (none U)))) (below U))
  refine .detach l3 (mono_ex hz (fun o => f (.inl o)) (fun o => f (.inr o)) b3 hB (.inl (.inl oU)) ?_)
  -- now at the name z
  have pz := pf_at hU l hz; have pc := pf_at hU l hc
  have pcI : PF G (at' c (idle U)) := (pc.disj pc.neg).neg
  rw [at_below]
  have e : at' z (disj (.neg k) (shift (ex (none U)))) = disj (.neg (disj (.neg (at' z U)) (at' c (idle U)))) (ex (none U)) := by
    show disj (.neg (disj (.neg (at' z U)) (at' z (shift (at' c (idle U)))))) (at' z (shift (ex (none U)))) = _
    rw [show at' z (shift (at' c (idle U))) = at' c (idle U) from open_shift _ _, show at' z (shift (ex (none U))) = ex (none U) from open_shift _ _]
  rw [e]
  let P : F := .neg (disj (.neg (at' z U)) (at' c (idle U)))
  have pP : PF G P := (pz.neg.disj pcI).neg
  -- ∼(P ∨ (∃x).ν) is (x).∼(P ∨ νx)
  refine .context (.left (.negative (.root (.d06 pP.2)))) (neg_ex ?_)
  obtain ⟨x, hx, fx⟩ := sup (disj (disj (shift P) (none U)) (disj (shift (at' z U)) (.neg U)))
  refine all_all hx (a := .neg (disj (shift P) (none U))) (fun o => fx (.inl o)) (fun o => fx (.inr o)) (.inr oN) ?_
  have px := pf_at hU l hx
  have pxI : PF G (at' x (idle U)) := (px.disj px.neg).neg
  have e2 : at' x (.neg (disj (shift P) (none U))) = .neg (disj P (every (disj (.neg U) (shift (at' x (idle U)))))) := by
    show F.neg (disj (at' x (shift P)) (at' x (none U))) = _
    rw [show at' x (shift P) = P from open_shift _ _, at_none]
  rw [e2]
  refine .context (.left (.negative (.root (.d04 pP.2)))) (neg_all ?_)
  let m : F := disj (shift P) (disj (.neg U) (shift (at' x (idle U))))
  obtain ⟨y, hy, fy⟩ := sup (disj m (disj (shift (at' z U)) (.neg U)))
  refine ex_all hy (a := disj (shift (at' z U)) (.neg U)) (b := .neg m) (fun o => fy (.inr o)) (fun o => fy (.inl o)) (.inr oU) ?_
  have py := pf_at hU l hy
  have bm : Body G m := (Body.shift pP.1).disj (hU.neg.disj (Body.shift pxI.1))
  have e3 : at' y (disj (shift (at' z U)) (.neg U)) = disj (at' z U) (.neg (at' y U)) := by
    show disj (at' y (shift (at' z U))) _ = _
    rw [show at' y (shift (at' z U)) = at' z U from open_shift _ _]; rfl
  rw [e3]
  have pg : PF G (disj (at' z U) (.neg (at' y U))) := pz.disj py.neg
  refine exi hy (bm.neg.disj (Body.shift pg.1)) ?_
  have e4 : at' y (disj (.neg m) (shift (disj (at' z U) (.neg (at' y U))))) =
      disj (.neg (disj P (disj (.neg (at' y U)) (at' x (idle U))))) (disj (at' z U) (.neg (at' y U))) := by
    show disj (.neg (disj (at' y (shift P)) (disj (.neg (at' y U)) (at' y (shift (at' x (idle U))))))) (at' y (shift _)) = _
    rw [show at' y (shift P) = P from open_shift _ _, show at' y (shift (at' x (idle U))) = at' x (idle U) from open_shift _ _,
      show at' y (shift (disj (at' z U) (.neg (at' y U)))) = _ from open_shift _ _]
  rw [e4]
  exact ptaut [at' z U, at' y U, at' x U, at' c U] pz (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨pz, py, px, pc⟩)
    (.disj (.neg (.disj (.neg (.disj (.neg (.var 0)) (.neg (.disj (.var 3) (.neg (.var 3)))))) (.disj (.neg (.var 1)) (.neg (.disj (.var 2) (.neg (.var 2)))))))
      (.disj (.var 0) (.neg (.var 1)))) (by table)

/-- **∗9·31 in `Trace`**, at every elementary matrix. -/
theorem trace_931 : Tr G (disj (ex U) (ex U) ⇒ ex U) := by
  have hE : Fine G (ex U) := Fine.bind exist hU oU
  have hB : Body G (below U) := body2' .univ hU hU.neg oU
  obtain ⟨x, hx, fx⟩ := sup U
  have px := pf_at hU l hx
  -- ∼((∃x).φx ∨ (∃x).φx) is (x).∼(φx ∨ (∃x).φx)
  refine .context (.left (.negative .bothExist)) (neg_ex ?_)
  refine all_ex hx (a := .neg (disj U (shift (ex U)))) (fun o => o.elim fx (fx ∘ occ_sh.mp)) fx (.inl oU) ?_
  have e : at' x (.neg (disj U (shift (ex U)))) = .neg (disj (at' x U) (ex U)) := by
    show F.neg (disj _ (at' x (shift (ex U)))) = _
    rw [show at' x (shift (ex U)) = ex U from open_shift _ _]
  rw [e]
  have fA : Fine G (.neg (disj (at' x U) (ex U))) := (px.1.disj hE).neg
  -- z is chosen by `reorder`
  obtain ⟨z, hz, f⟩ := sup (disj (below U) (disj (shift (.neg (disj (at' x U) (ex U)))) U))
  refine .detach (reorder sup hU oU l) (mono_ex hz (fun o => f (.inl o)) (fun o => f (.inr o)) hB ((Body.shift fA).disj hU) (.inl (uses_sh (n := 0) oU)) ?_)
  have pz := pf_at hU l hz
  have e2 : at' z (disj (shift (.neg (disj (at' x U) (ex U)))) U) = disj (.neg (disj (at' x U) (ex U))) (at' z U) :=
    congrArg (F.disj · (at' z U)) (open_shift _ _)
  rw [e2, at_below]
  -- the conclusion is (y) : φx ∨ φy .⊃. φz
  let m : F := disj (.neg (disj (shift (at' x U)) U)) (shift (at' z U))
  refine .context (.right (.left (.negative (.root (.d06 px.2))))) (.context (.right (.left (.root .d02))) (.context (.right (.root (.d03 pz.2))) (neg_all ?_)))
  let q : F := .neg (disj (shift (at' z U)) (.neg U))
  obtain ⟨y, hy, fy⟩ := sup (disj m q)
  refine ex_all hy (a := m) (b := q) (fun o => fy (.inl o)) (fun o => fy (.inr o)) (.inl (.inr oU)) ?_
  have py := pf_at hU l hy
  let c : F := disj (.neg (disj (at' x U) (at' y U))) (at' z U)
  have pc : PF G c := (px.disj py).neg.disj pz
  have e3 : at' y m = c := by
    show disj (.neg (disj (at' y (shift (at' x U))) (at' y U))) (at' y (shift (at' z U))) = _
    rw [show at' y (shift (at' x U)) = at' x U from open_shift _ _, show at' y (shift (at' z U)) = at' z U from open_shift _ _]
  rw [e3]
  have bq : Body G q := ((Body.shift pz.1).disj hU.neg).neg
  have e4 : ∀ w, at' w (disj q (shift c)) = disj (.neg (disj (at' z U) (.neg (at' w U)))) c := fun w => by
    show disj (.neg (disj (at' w (shift (at' z U))) (.neg (at' w U)))) (at' w (shift c)) = _
    rw [show at' w (shift (at' z U)) = at' z U from open_shift _ _, show at' w (shift c) = c from open_shift _ _]
  -- two instances of an elementary matrix: ∗9·11
  refine exi2 hx hy (bq.disj (Body.shift pc.1)) ⟨⟨plain_sh plainAct_weak pz.2, l⟩, plain_sh plainAct_weak pc.2⟩ ?_
  rw [e4, e4]
  exact ptaut [at' x U, at' y U, at' z U] pz (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨px, py, pz⟩)
    (.disj (.disj (.neg (.disj (.var 2) (.neg (.var 0)))) (.disj (.neg (.disj (.var 0) (.var 1))) (.var 2)))
      (.disj (.neg (.disj (.var 2) (.neg (.var 1)))) (.disj (.neg (.disj (.var 0) (.var 1))) (.var 2)))) (by table)
end
end M2.SectionB.TRules

#print axioms M2.SectionB.TRules.body2
#print axioms M2.SectionB.TRules.body2'
#print axioms M2.SectionB.TRules.at_below
#print axioms M2.SectionB.TRules.at_none
#print axioms M2.SectionB.TRules.pf_at
#print axioms M2.SectionB.TRules.plain_sh
#print axioms M2.SectionB.TRules.reorder
#print axioms M2.SectionB.TRules.trace_931
