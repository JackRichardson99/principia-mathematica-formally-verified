import Research.M3.Star30
import Research.M3.Star25Premisses
/-
What ∗30 rests on. Experimental, AI-drafted, provisional. Codex's reviews of 29 and 30 December 2026 read this file and the records of ∗30, without running Lean; nothing here is independently verified.

  §1  ∗13·101 at "xRy", for x and for y, from strict comprehension: for x if y is of no higher order than x, for y if x is of no higher order than y.
      ∗12·1 gives both in every case
  §2  the propositions about =, with these premisses put in: from strict comprehension, and from ∗12·1 (with ∗12·11 where the route asks for it at R and S)
  §3  proofs of our own that need less than the printed route: ·4 without ∗13·101; ·35 ·36 ·41 ·42 without ∗12·11 at R and S
  §4  the citations of ∗30 that are discharged by definition, and line (3) of ∗30·41 with ∗10·35 as printed
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. ∗13·101 at xRy -/

section Subs
/-- ∗13·101 at "x̂Ry, y given", as a function of x: the first half of `subs2N_strict`, with ≤ for =. In Lean the argument y that is given is w, and x, y are the two values of the argument x. -/
theorem subs_x_strict (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) (e : order b ≤ order a) {r : RedMode} {ks : List Nat} (R : Rl G a b) {w : Nat} (hw : G w = some b) :
    HSubs G (Hist G .strict r ks) a (R.yat w) := fun {x y} hx hy => by
  have cc := hist_closed (G := G) hG .strict r ks
  haveI : PrA (A2 a b) := prA2 pa pb
  refine qtrace_predicative.mp ?_
  show Pr G _ (.imp (ident' a x y) (.imp (rat x (rat w ∊R)) (rat y (rat w ∊R))))
  rw [open_swap, open_swap]
  refine xSy_step rich cc R (q_ident pa (.var hx) (.var hy)) hx hw hy hw fun g hg => qtrace_predicative.mpr ?_
  refine subs_of_comp hG rich pa cc (p := .atom (app (app (free g) (bound 0)) (free w))) ⟨_, .ap (.ap (.var hg) (.idx rfl)) (.var hw)⟩ trivial ?_ hx hy
  rw [comp_one]
  refine .ax (.inl (.mk (as := .cons a .nil) ⟨⟨predicativeA_wf _ (pa_one pa), Nat.lt_succ_self _⟩, ⟨_, .ap (.ap (.var hg) (.idx rfl)) (.var hw)⟩, ?_⟩ (pa_one pa) trivial))
  show max (max (look G g) (order a)) (look G w) ≤ max (order a) 0 + 1
  simp only [look, hg, hw]; show max (max (max (order a) (max (order b) 0) + 1) (order a)) (order b) ≤ _; omega
/-- The same at "xRŷ, x given", as a function of y. In Lean the argument x that is given is z, and x, y are the two values of the argument y. -/
theorem subs_y_strict (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) (e : order a ≤ order b) {r : RedMode} {ks : List Nat} (R : Rl G a b) {z : Nat} (hz : G z = some a) :
    HSubs G (Hist G .strict r ks) b (R.xat z) := fun {x y} hx hy => by
  have cc := hist_closed (G := G) hG .strict r ks
  haveI : PrA (A2 a b) := prA2 pa pb
  refine qtrace_predicative.mp ?_
  refine xSy_step rich cc R (I := ident' b x y) (q_ident pb (.var hx) (.var hy)) hz hx hz hy fun g hg => qtrace_predicative.mpr ?_
  refine subs_of_comp hG rich pb cc (p := .atom (app (app (free g) (free z)) (bound 0))) ⟨_, .ap (.ap (.var hg) (.var hz)) (.idx rfl)⟩ trivial ?_ hx hy
  rw [comp_one]
  refine .ax (.inl (.mk (as := .cons b .nil) ⟨⟨predicativeA_wf _ (pa_one pb), Nat.lt_succ_self _⟩, ⟨_, .ap (.ap (.var hg) (.var hz)) (.idx rfl)⟩, ?_⟩ (pa_one pb) trivial))
  show max (max (look G g) (look G z)) (order b) ≤ max (order b) 0 + 1
  simp only [look, hg, hz]; show max (max (max (order a) (max (order b) 0) + 1) (order a)) (order b) ≤ _; omega
/-- Both, where x and y are of the same order; -/
theorem subs2_strict (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) (e : order b = order a) {r : RedMode} {ks : List Nat} (R : Rl G a b) : Subs2 (Hist G .strict r ks) R :=
  ⟨fun _ hw => subs_x_strict hG rich pa pb (Nat.le_of_eq e) R hw, fun _ hz => subs_y_strict hG rich pa pb (Nat.le_of_eq e.symm) R hz⟩
/-- and from ∗12·1 always. -/
theorem subs2_red (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) (R : Rl G a b) : Subs2 (Hist G c .expressions ks) R := by
  haveI : PrA (A2 a b) := prA2 pa pb
  exact subs2_of_names rich (hist_closed hG _ _ _) (subs2N_red hG rich pa pb k) R
end Subs

/-! ## 2. With these premisses put in -/

section Strict
variable (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) (pc : Predicative c) (R : Rl G a b) (Q : Rl G b c) {r : RedMode} {ks : List Nat}
include hG rich pa pb
/-- **From strict comprehension alone**: ∗30·21 and ·31, if y is of no higher order than x; -/
theorem p30_21_strict (e : order b ≤ order a) {y : Nat} (hy : G y = some b) : Pr G (Hist G .strict r ks) (elim (.iff (EDs R y) (.base (.conj (.ex a (R.yat y)) (uniq a (R.yat y)))))) :=
  letI := prA2 pa pb; p30_21 rich (hist_closed hG _ _ _) R hy (strict_symm hG rich pa) (subs_x_strict hG rich pa pb e R hy)
theorem p30_31_strict (e : order b ≤ order a) {x y : Nat} (hx : G x = some a) (hy : G y = some b) :
    Pr G (Hist G .strict r ks) (elim (.iff (eqR x R y) (.base (.conj (rat x (R.yat y)) (onlyN a (R.yat y) x))))) :=
  letI := prA2 pa pb; p30_31 rich (hist_closed hG _ _ _) R hy (strict_symm hG rich pa) (subs_x_strict hG rich pa pb e R hy) hx
/-- ∗30·37, if x is of no higher order than y; -/
theorem p30_37_strict (e : order a ≤ order b) {y z : Nat} (hy : G y = some b) (hz : G z = some b) : Pr G (Hist G .strict r ks) (elim (.imp (.conj (EDs R y) (.base (ident' b y z))) (DD R y R z))) :=
  letI := prA2 pa pb; p30_37 rich (hist_closed hG _ _ _) R (strict_symm hG rich pa) (strict_symm hG rich pb) (fun _ hx => subs_y_strict hG rich pa pb e R hx) hy hz
include pc in
/-- ∗30·501 ·51 ·52, if x and c are of the same order. In ·501, φ is any function: nothing is asked of it. -/
theorem p30_501_strict (e : order b = order a) {z : Nat} (hz : G z = some c) {φ : RF} (hφ : TY G (rpush a rnil) φ) : Pr G (Hist G .strict r ks) (elim (.iff (Dsc2 R Q z (.base φ)) (rhs501 R Q z φ))) :=
  letI := prA2 pa pb; letI := prA2 pb pc; p30_501 rich (hist_closed hG _ _ _) R Q hz (strict_symm hG rich pa) (strict_symm hG rich pb) (subs2_strict hG rich pa pb e R) hφ
include pc in
theorem p30_51_strict (e : order b = order a) {x z : Nat} (hx : G x = some a) (hz : G z = some c) :
    Pr G (Hist G .strict r ks) (.iff (elim (Dsc2 R Q z (.base (identT a (free x) (bound 0))))) (rat x (elim (fn51 R Q z)))) :=
  letI := prA2 pa pb; letI := prA2 pb pc; p30_51 rich (hist_closed hG _ _ _) R Q hz (strict_symm hG rich pa) (strict_symm hG rich pb) (subs2_strict hG rich pa pb e R) hx
include pc in
theorem p30_52_strict (e : order b = order a) {z : Nat} (hz : G z = some c) : Pr G (Hist G .strict r ks) (elim (.iff (EDs2 R Q z) (.ex a (fn51 R Q z)))) :=
  letI := prA2 pa pb; letI := prA2 pb pc; p30_52 rich (hist_closed hG _ _ _) R Q hz (strict_symm hG rich pa) (strict_symm hG rich pb) (subs2_strict hG rich pa pb e R)
end Strict
section Red
variable (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) (pc : Predicative c) (R S : Rl G a b) (Q : Rl G b c) {m : CompMode} {ks : List Nat} (k : 1 ∈ ks)
include hG rich pa pb k
/-- **From ∗12·1**, of whatever orders x, y and z are. -/
theorem p30_21_red {y : Nat} (hy : G y = some b) : Pr G (Hist G m .expressions ks) (elim (.iff (EDs R y) (.base (.conj (.ex a (R.yat y)) (uniq a (R.yat y)))))) :=
  letI := prA2 pa pb; p30_21 rich (hist_closed hG _ _ _) R hy (expressions_symm hG rich pa k) ((subs2_red hG rich pa pb k R).1 _ hy)
theorem p30_31_red {x y : Nat} (hx : G x = some a) (hy : G y = some b) : Pr G (Hist G m .expressions ks) (elim (.iff (eqR x R y) (.base (.conj (rat x (R.yat y)) (onlyN a (R.yat y) x))))) :=
  letI := prA2 pa pb; p30_31 rich (hist_closed hG _ _ _) R hy (expressions_symm hG rich pa k) ((subs2_red hG rich pa pb k R).1 _ hy) hx
theorem p30_37_red {y z : Nat} (hy : G y = some b) (hz : G z = some b) : Pr G (Hist G m .expressions ks) (elim (.imp (.conj (EDs R y) (.base (ident' b y z))) (DD R y R z))) :=
  letI := prA2 pa pb; p30_37 rich (hist_closed hG _ _ _) R (expressions_symm hG rich pa k) (expressions_symm hG rich pb k) (subs2_red hG rich pa pb k R).2 hy hz
/-- By the printed route, with ∗12·11 too. -/
theorem p30_41_red (k2 : 2 ∈ ks) : Pr G (Hist G m .expressions ks) (elim (.iff (allDD R S) (.conj (allE R) (.base (R ≐ S))))) := by
  letI := prA2 pa pb
  haveI := cal_2 hG rich pa pb (c := m) k k2
  haveI := rdc_2 hG rich pa pb (c := m) k k2 R
  haveI := rdc_2 hG rich pa pb (c := m) k k2 S
  exact p30_41 R S (expressions_symm hG rich pa k) (subs2_red hG rich pa pb k R).1 (subs2_red hG rich pa pb k S).1
include pc in
theorem p30_501_red {z : Nat} (hz : G z = some c) {φ : RF} (hφ : TY G (rpush a rnil) φ) : Pr G (Hist G m .expressions ks) (elim (.iff (Dsc2 R Q z (.base φ)) (rhs501 R Q z φ))) :=
  letI := prA2 pa pb; letI := prA2 pb pc; p30_501 rich (hist_closed hG _ _ _) R Q hz (expressions_symm hG rich pa k) (expressions_symm hG rich pb k) (subs2_red hG rich pa pb k R) hφ
include pc in
theorem p30_51_red {x z : Nat} (hx : G x = some a) (hz : G z = some c) : Pr G (Hist G m .expressions ks) (.iff (elim (Dsc2 R Q z (.base (identT a (free x) (bound 0))))) (rat x (elim (fn51 R Q z)))) :=
  letI := prA2 pa pb; letI := prA2 pb pc; p30_51 rich (hist_closed hG _ _ _) R Q hz (expressions_symm hG rich pa k) (expressions_symm hG rich pb k) (subs2_red hG rich pa pb k R) hx
include pc in
theorem p30_52_red {z : Nat} (hz : G z = some c) : Pr G (Hist G m .expressions ks) (elim (.iff (EDs2 R Q z) (.ex a (fn51 R Q z)))) :=
  letI := prA2 pa pb; letI := prA2 pb pc; p30_52 rich (hist_closed hG _ _ _) R Q hz (expressions_symm hG rich pa k) (expressions_symm hG rich pb k) (subs2_red hG rich pa pb k R)
end Red

/-! ## 3. Proofs that need less. They are ours and not PM's -/

section Free
variable [P0 : PrA (A2 a b)] (rich : Rich G) (cc : Closed Predicative G Ax) (R S : Rl G a b)
include rich cc
/-- ∗30·4 without ∗13·16 or ∗13·101. -/
theorem f30_4 {x y : Nat} (hx : G x = some a) (hy : G y = some b) : Pr G Ax (elim (.imp (EDs R y) (.iff (eqR x R y) (.base (rat x (R.yat y)))))) := by
  have pa : Predicative a := P0.pa.1
  have h := ty_yat R hy
  have t := q_isThe pa h
  have te : TY G (rpush a rnil) (Ez a (R.yat y)) := by typ2
  have l := qtrace_predicative.mpr (star14_241 (Ax := Ax) rich cc pa h)
  have i := QTrace.inst (Ax := Ax) hx (u := .iff (R.yat y) (Ez a (R.yat y))) ⟨⟨h, te⟩, te, h⟩ pa
  change Pr G Ax (.imp _ (.iff (rat x (R.yat y)) (rat x (Ez a (R.yat y))))) at i
  rw [Ez_at] at i
  exact s_impT cc l (s_turn cc i)
end Free
section Rel
variable [P0 : PrA (A2 a b)] [E : Cal G Ax (A2 a b)] (R S : Rl G a b)
/-- "R = S" gives ∗21·43's equivalence whatever R and S are; -/
theorem eq_mem : Pr G Ax (.imp (R ≐ S) (allN (A2 a b) (∊R ≡ᶠ ∊S))) :=
  by_read R ⟨okE R S, okA (by oks)⟩ fun M σ ρ rd => by
    rw [tru_imp, rd.eq]
    rintro ⟨-, -, h⟩
    refine (tru_allN _ ρ).mpr ((allS_list _ ρ).mpr fun l hl => ?_)
    rw [tru_iff]; exact h l hl
/-- and the converse holds of a relation that exists. -/
theorem mem_eq : Pr G Ax (.imp (∃!ᶜ R) (.imp (allN (A2 a b) (∊R ≡ᶠ ∊S)) (R ≐ S))) :=
  by_read R ⟨okX R, okA (by oks), okE R S⟩ fun M σ ρ rd => by
    rw [tru_imp, tru_imp, rd.eq, rd.ex]
    rintro ⟨l, hl, h⟩ k
    have k' : ∀ l, M.Ls (A2 a b) l → (R.at M σ ρ l ↔ S.at M σ ρ l) := fun l hl => by
      have q := (allS_list _ ρ).mp ((tru_allN _ ρ).mp k) l hl
      rwa [tru_iff] at q
    exact ⟨rd.mem R l hl h, rd.mem S l hl ((k' l hl).mp h), k'⟩
/-- **∗30·35 ·36 without ∗12·11 at R and S.** -/
theorem f30_35 {y : Nat} (hy : G y = some b) : Pr G Ax (elim (.imp (.base (R ≐ S)) (.iff (EDs R y) (EDs S y)))) :=
  s_impT E.cc (s_impT E.cc (eq_mem R S) (co_at R S hy)) (p30_34 E.rich E.cc R S hy)
theorem f30_36 (sa : HSymm G Ax a) {y : Nat} (hy : G y = some b) : Pr G Ax (elim (.imp (.conj (EDs R y) (.base (R ≐ S))) (DD R y S y))) := by
  have pa : Predicative a := P0.pa.1
  have k : Pr G Ax (elim (.imp (EDs R y) (.iff (.base (co a (R.yat y) (S.yat y))) (DD R y S y)))) := qtrace_predicative.mpr (star14_27 (Ax := Ax) E.rich E.cc pa sa (ty_yat R hy) (ty_yat S hy))
  exact s_36 E.cc (s_impT E.cc (eq_mem R S) (co_at R S hy)) k
/-- **∗30·41 without ∗12·11 at R and S, and without ∗13·101.** (y) . E! Rʻy makes R exist. -/
theorem f30_41 (sa : HSymm G Ax a) : Pr G Ax (elim (.iff (allDD R S) (.conj (allE R) (.base (R ≐ S))))) := by
  have pa : Predicative a := P0.pa.1; have pb : Predicative b := P0.pa.2.1
  have rich := E.rich; have cc := E.cc
  have tE := ty_allE R; have tD := ty_allDD R S
  have oA : OK G (elim (allDD R S)) := ⟨pb, tD⟩
  have oE : OK G (elim (allE R)) := ⟨pb, tE⟩
  have iD : ∀ y, G y = some b → Pr G Ax (.imp (elim (allDD R S)) (elim (DD R y S y))) := fun y hy => by have i := QTrace.inst (Ax := Ax) hy tD pb; rwa [allDD_at] at i
  have iE : ∀ y, G y = some b → Pr G Ax (.imp (elim (allE R)) (elim (EDs R y))) := fun y hy => by have i := QTrace.inst (Ax := Ax) hy tE pb; rwa [allE_at] at i
  have ez : ∀ (R : Rl G a b) y, G y = some b → TY G (rpush a rnil) (Ez a (R.yat y)) := fun R y hy => by have h := ty_yat R hy; typ2
  have l1 : Pr G Ax (.imp (elim (allDD R S)) (elim (allE R))) := genC rich pb oA tE fun y hy => by
    rw [allE_at]
    exact s_impT cc (iD y hy) (route_21 pa (ty_yat R hy) (ez S y hy) (rich a (predicative_wf _ pa)))
  have l2a : Pr G Ax (.imp (elim (allDD R S)) (allN (A2 a b) (∊R ≡ᶠ ∊S))) := genC2 rich pa pb (u := ∊R ≡ᶠ ∊S) (by oks) oA fun x y hx hy => by
    have h := ty_yat R hy; have h' := ty_yat S hy
    rw [rat2_iff, ← yat_xy, ← yat_xy]
    exact s_41 cc (iD y hy) (s_impT cc l1 (iE y hy)) (qtrace_predicative.mpr (star14_142 (Ax := Ax) rich cc pa h h' hx)) (qtrace_predicative.mpr (star14_142 (Ax := Ax) rich cc pa h' h hx))
      (qtrace_predicative.mpr (star14_131 (Ax := Ax) rich cc pa sa h h')) (f30_4 rich cc R hx hy) (f30_4 rich cc S hx hy) (route_21 pa h' (ez R y hy) (rich a (predicative_wf _ pa)))
  have lx : Pr G Ax (.imp (elim (allE R)) (∃!ᶜ R)) := by
    obtain ⟨y, _, hy⟩ := rich b (predicative_wf _ pb) 0
    have k : Pr G Ax (.imp (.ex a (R.yat y)) (∃!ᶜ R)) := exE rich pa (okX R) (ty_yat R hy) fun x hx => by
      rw [yat_xy]; exact ex_two (Ax := Ax) cc pa pb (u := ∊R) (tyM R) hx hy
    exact s_impT cc (s_impT cc (iE y hy) (route_201 (Ax := Ax) pa (ty_yat R hy) rich)) k
  have l3 : Pr G Ax (.imp (.conj (elim (allE R)) (R ≐ S)) (elim (allDD R S))) := genC rich pb ⟨oE, okE R S⟩ tD fun y hy => by
    rw [allDD_at]; exact s_hyp cc (iE y hy) (f30_36 R S sa hy)
  exact s_join cc l1 l2a lx (mem_eq R S) l3
/-- ∗30·42 likewise. -/
theorem f30_42 (sa : HSymm G Ax a) : Pr G Ax (elim (.imp (allE R) (.iff (allDD R S) (.base (R ≐ S))))) := s_42 E.cc (f30_41 R S sa)
end Rel
/-- So ∗30·41 and ·42 follow from strict comprehension, whatever the orders. -/
theorem p30_41_strict (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) (R S : Rl G a b) {r : RedMode} {ks : List Nat} :
    Pr G (Hist G .strict r ks) (elim (.iff (allDD R S) (.conj (allE R) (.base (R ≐ S))))) ∧ Pr G (Hist G .strict r ks) (elim (.imp (allE R) (.iff (allDD R S) (.base (R ≐ S))))) :=
  letI := prA2 pa pb
  haveI := cal_2_strict hG rich pa pb (r := r) (ks := ks)
  ⟨f30_41 R S (strict_symm hG rich pa), f30_42 R S (strict_symm hG rich pa)⟩
/-! ## 4. Two points of the review of 29 December 2026 -/

section Discharged
variable (R : Rl G a b) (P : Rl G a b) (Q : Rl G b c)
/-- Standard §5: where a citation in ∗30 has nothing left to do, both sides being one formula. ∗4·2 and ∗30·01 at ·1; ∗30·1 and ∗14·1 at ·11; -/
theorem dis30_1 (y : Nat) (ψ : RF) : elim (Dsc R y (.base ψ)) = elim (.scope a (.base (R.yat y)) (.base ψ)) ∧ elim (Dsc R y (.base ψ)) = .ex a (.conj (isThe a (R.yat y)) ψ) := ⟨rfl, rfl⟩
/-- ∗4·2, ∗14·11 and ∗30·01 at ·2; -/
theorem dis30_2 (y : Nat) : elim (EDs R y) = elim (.E a (.base (R.yat y))) ∧ elim (EDs R y) = .ex a (isThe a (R.yat y)) := ⟨rfl, rfl⟩
/-- ∗30·2 at ·5, and ∗14·1 at ·501, with PʻQʻz. -/
theorem dis30_5 (z : Nat) (ψ : RF) : elim (EDs2 P Q z) = .ex a (isThe a (xPQ P Q z)) ∧ elim (Dsc2 P Q z (.base ψ)) = .ex a (.conj (isThe a (xPQ P Q z)) ψ) := ⟨rfl, rfl⟩
end Discharged
section Dual
variable (rich : Rich G) (cc : Closed Predicative G Ax) (pb : Predicative b)
include rich cc pb
/-- ∗10·01, (∃y) being primitive here. -/
theorem ex_dual {u : RF} (hu : TY G (rpush b rnil) u) : Pr G Ax (.iff (.ex b u) (.neg (.all b (.neg u)))) := by
  have k : Pr G Ax (.imp (.neg (.ex b u)) (.all b (.neg u))) := genC rich pb (by typ2) (u := .neg u) (by typ2) fun y hy => by
    show Pr G Ax (.imp _ (.neg (rat y u)))
    exact line [.exI hy hu pb]
  exact line [k, .exDef pb hu]
/-- **∗10·35 can do the work of line (3) of ∗30·41**, by the duality of ∗10·01: from ⊢: φy . p .⊃. ψy to ⊢:. (y) . φy : p :⊃. (y) . ψy.
    The argument is Codex's (review of ∗30, §4.2). It shows a use for the printed reference, and not that PM had it in mind. -/
theorem by_10_35 {p u w : RF} (hp : OK G p) (hu : TY G (rpush b rnil) u) (hw : TY G (rpush b rnil) w)
    (d : ∀ y, G y = some b → Pr G Ax (.imp (.conj (rat y u) p) (rat y w))) : Pr G Ax (.imp (.conj (.all b u) p) (.all b w)) := by
  have tk : TY G (rpush b rnil) (.conj (rshift p) (.neg w)) := ⟨q_shift hp b, hw⟩
  have l1 : Pr G Ax (.imp (.all b u) (.all b (.neg (.conj (rshift p) (.neg w))))) := genC rich pb (by typ2) (u := .neg (.conj (rshift p) (.neg w))) tk fun y hy => by -- ∗10·11·27
    have oy := qrat_ok hy hu
    show Pr G Ax (.imp _ (.neg (.conj (rat y (rshift p)) (.neg (rat y w)))))
    rw [ratShift]
    exact line [d y hy, .inst hy hu pb]
  have l2 := ex_dual (Ax := Ax) rich cc pb tk -- ∗10·01
  have l3 := cite10_35 (Ax := Ax) rich cc pb (u := .neg w) hp hw -- ∗10·35
  have l4 := ex_dual (Ax := Ax) rich cc pb (u := .neg w) hw -- ∗10·01
  have l5 : Pr G Ax (.imp (.all b (.neg (.neg w))) (.all b w)) := genC rich pb (by typ2) hw fun y hy => by -- ∗10·11·27
    have i : Pr G Ax (.imp _ (.neg (.neg (rat y w)))) := QTrace.inst (Ax := Ax) hy (u := .neg (.neg w)) hw pb
    exact line [i]
  exact line [l1, l2, l3, l4, l5]
end Dual
/-- **Line (3) of ∗30·41** [∗30·36 . ∗10·11·27·35], with ∗10·35 as printed: (y) . E! Rʻy : R = S :⊃. (y) . Rʻy = Sʻy. -/
theorem line3_by_35 [P0 : PrA (A2 a b)] [E : Cal G Ax (A2 a b)] (R S : Rl G a b) [RdC Ax R] [RdC Ax S] (sa : HSymm G Ax a) :
    Pr G Ax (elim (.imp (.conj (allE R) (.base (R ≐ S))) (allDD R S))) :=
  by_10_35 E.rich E.cc P0.pa.2.1 (okE R S) (ty_allE R) (ty_allDD R S) fun y hy => by
    rw [allE_at, allDD_at]; exact p30_36 (Ax := Ax) R S hy sa
end M3

#print axioms M3.subs_x_strict
#print axioms M3.subs_y_strict
#print axioms M3.subs2_strict
#print axioms M3.subs2_red
#print axioms M3.p30_21_strict
#print axioms M3.p30_31_strict
#print axioms M3.p30_37_strict
#print axioms M3.p30_501_strict
#print axioms M3.p30_51_strict
#print axioms M3.p30_52_strict
#print axioms M3.p30_21_red
#print axioms M3.p30_31_red
#print axioms M3.p30_37_red
#print axioms M3.p30_41_red
#print axioms M3.p30_501_red
#print axioms M3.p30_51_red
#print axioms M3.p30_52_red
#print axioms M3.f30_4
#print axioms M3.eq_mem
#print axioms M3.mem_eq
#print axioms M3.f30_35
#print axioms M3.f30_36
#print axioms M3.f30_41
#print axioms M3.f30_42
#print axioms M3.p30_41_strict
#print axioms M3.dis30_1
#print axioms M3.dis30_2
#print axioms M3.dis30_5
#print axioms M3.ex_dual
#print axioms M3.by_10_35
#print axioms M3.line3_by_35
