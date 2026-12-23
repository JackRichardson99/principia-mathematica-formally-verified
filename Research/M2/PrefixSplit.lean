import Research.M2.MultiControls
/-
CC-041 · ∗1·2 in `XTrace` at some formulas ∃x∀y.
Experimental, AI-drafted, pending review by Codex. No primitive is added.

`Multi.con_pi2` reaches every ∀…∀∃…∃ over a quantifier-free matrix; ∃x∀y was
left open. Here ∃x∀y is reached when the matrix is a disjunction φx ∨ ψy: the two
quantifiers can then be separated by ∗9·04 and ∗9·05, and ∗1·2 passes through
the disjunction (∃x).φx ∨ (y).ψy.

* `con_equiv`  : ∗1·2 passes along provable equivalence in `XTrace`.
* `con_split`  : (∃x)(y).φx ∨ ψy, from ∗1·2 at (∃x).φx and at (y).ψy.
* `con_split_plain` : both given when φ and ψ are quantifier-free.

An ∃x∀y whose matrix joins x and y in one atom is still open. Nothing here says
that ∗1·2 fails there.
-/
namespace M2.SectionB.Multi
open T F Q Scope921 XScope GenX GenC GenP SupS G911X Obs S911 Star10 Quant S10 S10E

variable {G : Ctx}

/-- ∗1·2 passes along provable equivalence. -/
theorem con_equiv (sup : Supply G) {p q : F} (hp : Fine G p) (hq : Fine G q) (h : XTrace G (p ⇒ q)) (k : XTrace G (q ⇒ p))
    (c : Con G p) : Con G q :=
  kitX.syl sup (hq.disj hq) (hp.disj hp) hq (kitX.mono_disj sup hq hq hp hp k k) (kitX.syl sup (hp.disj hp) hp hq c h)

/-- (∃x)(y) . φx ∨ ψy. -/
abbrev split (M N : F) : F := ex (every (disj (shift M) (insertOuter N)))

theorem split_step1 (M N : F) : XAtStep (disj (ex M) (every N)) (ex (disj M (shift (every N)))) := .ext05
theorem split_step2 (M N : F) : XAtStep (ex (disj M (shift (every N)))) (split M N) := .binder .ext04

theorem con_split (sup : Supply G) {M N : F} (hM : Fine G (ex M)) (hN : Fine G (every N)) (hS : Fine G (split M N))
    (cM : Con G (ex M)) (cN : Con G (every N)) : Con G (split M N) := by
  have hP : Fine G (disj (ex M) (every N)) := hM.disj hN
  have i : XTrace G (split M N ⇒ split M N) := kitX.id' sup hS
  have fwd : XTrace G (disj (ex M) (every N) ⇒ split M N) :=
    .context (.left (.negative (split_step1 M N))) (.context (.left (.negative (split_step2 M N))) i)
  have bwd : XTrace G (split M N ⇒ disj (ex M) (every N)) :=
    .context (.right (split_step1 M N)) (.context (.right (split_step2 M N)) i)
  exact con_equiv sup hP hS fwd bwd (con_disj kitX sup hM hN cM cN)

theorem con_split_plain (sup : Supply G) {M N : F} (hM : BN G 1 M) (hN : BN G 1 N) (pM : Plain M) (pN : Plain N)
    (hS : Fine G (split M N)) : Con G (split M N) :=
  con_split sup (Fine.bind exist hM.body hM.use) (Fine.bind univ hN.body hN.use) hS
    (con_exs sup 1 hM pM) (con_pi2 sup 0 1 hN pN)

end M2.SectionB.Multi

namespace M2.SectionB.MControls
open T F Q Scope921 XScope GenX GenC GenP SupS G911X Obs S911 Star10 Quant S10 S10E Multi S11

/-- A certificate: A(x, c) and B(y, c) for two relations and a name c. -/
abbrev Ac : F := .atom (app (app (free 1) (bound 0)) (free 3))
abbrev Bc : F := .atom (app (app (free 2) (bound 0)) (free 3))
theorem one_ok {r : Nat} (h : ctxO r = some rel2) : BN ctxO 1 (.atom (app (app (free r) (bound 0)) (free 3))) :=
  ⟨.ap (.ap (.var h) (.idx rfl)) (.var rfl), ⟨⟨trivial, Nat.zero_lt_one⟩, trivial⟩, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial, trivial⟩,
    fun i hi => by have : i = 0 := by omega
                   subst this; exact .inl (.inr rfl)⟩
theorem split_ok : Fine ctxO (split Ac Bc) := ⟨by
    refine ⟨⟨?_, ?_⟩, ⟨⟨⟨trivial, by show _ < _; decide⟩, trivial⟩, ⟨⟨trivial, by show _ < _; decide⟩, trivial⟩⟩⟩ <;>
      exact .ap (.ap (.var rfl) (.idx rfl)) (.var rfl), goodB_ok rfl⟩
/-- ∗1·2 in `XTrace` at (∃x)(y) . A(x, c) ∨ B(y, c). -/
theorem split_example : Con ctxO (split Ac Bc) :=
  con_split_plain supplyO (one_ok rfl) (one_ok rfl) ⟨⟨trivial, trivial⟩, trivial⟩ ⟨⟨trivial, trivial⟩, trivial⟩ split_ok

end M2.SectionB.MControls

#print axioms M2.SectionB.Multi.con_equiv
#print axioms M2.SectionB.Multi.split_step1
#print axioms M2.SectionB.Multi.split_step2
#print axioms M2.SectionB.Multi.con_split
#print axioms M2.SectionB.Multi.con_split_plain
#print axioms M2.SectionB.MControls.one_ok
#print axioms M2.SectionB.MControls.split_ok
#print axioms M2.SectionB.MControls.split_example
