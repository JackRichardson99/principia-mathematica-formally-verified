import Research.M3.Star31
import Research.M3.Star30Premisses
/-
What ∗31 rests on. Experimental, AI-drafted, provisional. Codex's review of 30 December 2026 read this file and the records of ∗31, without running Lean; nothing here is independently verified.

  §1  ∗12·11 at the functions of ∗31·02 and ∗31·01. At "yPx" strict comprehension gives it, for any P. At "xQy .≡ₓ,ᵧ. yPx" it is had from comprehension
      by order, or from ∗12·11; whether strict comprehension gives it is not settled here
  §2  proofs of our own that need less than the printed route: ·23 ·41 ·5 without ∗12·11 at P and Q; ·41 ·51 ·52 without ∗31·01
  §3  the propositions with these premisses put in
  §4  what cannot be spared: ∗12·11 at P for ·1 ·111 ·12 ·13 ·24 ·32 ·33 ·34; and that the relation Cnv exists, for ·1 ·111 ·12 to ·16 ·21 ·22 ·33
  §5  the citations of ∗31 that are discharged by definition
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {M : Str} {a b : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. ∗12·11 at the definitions -/

/-- g!(y,x) .≡. h!(x,y), h predicative: comprehension at a matrix. -/
theorem conv_of_matrix (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) (pb : Predicative b) (bo : BoolAt G Ax (A2 a b))
    (cv : ∀ y, G y = some (cl (A2 a b)) → RedAt G Ax (A2 b a) (.atom (app (app (free y) (bound 0)) (bound 1)))) : @Conv11 G Ax a b := ⟨fun P => by
  refine c_valid (c := .base (compN (A2 b a) (maxOrder (A2 b a) + 1) P.cv)) rich cc (red_typed (pa2 pb pa) (letI := prA2 pa pb; q_swap (tyM P))) fun M v σ m ρ => (tru_compN σ ρ).mpr ?_
  obtain ⟨g, sg, e⟩ := in_sem rich (pa2 pa pb) bo v m ρ P.f
  obtain ⟨y, _, hy⟩ := rich (cl (A2 a b)) (predicative_wf _ (cl_pred (pa2 pa pb))) 0
  obtain ⟨k, sk, q⟩ := red_sem (cv y hy) v (mod_update m hy sg) ρ
  refine ⟨k, sk, (agS_args (A2 b a) k ρ).mpr fun l hl => ?_⟩
  have q := (agS_args (A2 b a) k ρ).mp q l hl
  match l, hl with
  | [u, w], ⟨hu, hw, _⟩ =>
    refine Iff.trans ?_ ((e [w, u] ⟨hw, hu, trivial⟩).trans (Iff.trans ?_ q))
    · exact tru_apply (M := M) (σ := σ) (ρ := scons u (scons w ρ)) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩
    · show _ ↔ M.tr (M.app (M.app _ _) _); simp [Str.val, scons, pushL, Str.apL]⟩
/-- From strict comprehension. -/
theorem conv11_strict (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) {r : RedMode} {ks : List Nat} : Conv11 G (Hist G .strict r ks) a b :=
  conv_of_matrix rich (hist_closed hG _ _ _) pa pb (bool_strict (pa2 pa pb)) fun y hy =>
    red_matrix (pa2 pb pa) (ψ := .atom (app (app (free y) (bound 0)) (bound 1))) ⟨⟨predicativeA_wf _ (pa2 pb pa), Nat.lt_succ_self _⟩, (⟨_, .ap (.ap (.var hy) (.idx (i := 0) (a := a) rfl)) (.idx (i := 1) (a := b) rfl)⟩ : RTyped G (pushN (A2 b a) rnil) (.atom (app (app (free y) (bound 0)) (bound 1)))), by
      show max (max (look G y) (order a)) (order b) ≤ max (order b) (max (order a) 0) + 1
      simp only [look, hy]; show max (max (max (order a) (max (order b) 0) + 1) (order a)) (order b) ≤ _; omega⟩ trivial
/-- The order of "xQy", for Q with arguments of orders c and d. -/
def inOrd (c d : Nat) : Nat :=
  let n := max c (max d 0) + 1
  let v := max (max n c) d
  max (n + 1) (max (max (c + 1) (max (d + 1) (max (max v v) (max v v)))) v)
theorem inOrd_le (c d : Nat) : inOrd c d ≤ max c d + 2 := by unfold inOrd; simp only []; omega
/-- From comprehension by order, both. -/
theorem cnv11_order (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) {r : RedMode} {ks : List Nat} : Cnv11 G (Hist G .order r ks) a b where
  conv P := ((conv11_strict (r := r) (ks := ks) hG rich pa pb).conv P).mono fun _ h => .ax (h.imp hmat_order id)
  rel := by
    letI := prA2 pa pb; letI := prA2 pb pa
    have p := pa2 (cl_pred (pa2 pb pa)) (cl_pred (pa2 pa pb))
    have t := qtyped_predicative.mp (ty_CnvF (G := G) (a := a) (b := b))
    refine .ax (.inl (.mk ⟨⟨predicativeA_wf _ p, Nat.lt_succ_self _⟩, t.1, ?_⟩ p t.2))
    -- the greatest order in it is that of the apparent φ in "xQy", which is predicative and of the type of Q
    have b1 := inOrd_le (order b) (order a); have b2 := inOrd_le (order a) (order b)
    have k : max (order b + 1) (max (order a + 1) (max (max (inOrd (order b) (order a)) (inOrd (order a) (order b))) (max (inOrd (order a) (order b)) (inOrd (order b) (order a))))) ≤ max (max (order b) (max (order a) 0) + 1) (max (max (order a) (max (order b) 0) + 1) 0) + 1 := by omega
    exact k
/-- From ∗12·11, both. -/
theorem cnv11_red (pa : Predicative a) (pb : Predicative b) {c : CompMode} {ks : List Nat} (k2 : 2 ∈ ks) : Cnv11 G (Hist G c .expressions ks) a b :=
  letI := prA2 pa pb; letI := prA2 pb pa
  { conv := fun P => red_expressions (as := A2 b a) (pa2 pb pa) (q_swap (tyM P)) k2
    rel := red_expressions (as := A2 (cl (A2 b a)) (cl (A2 a b))) (pa2 (cl_pred (pa2 pb pa)) (cl_pred (pa2 pa pb))) ty_CnvF k2 }

/-! ## 2. Proofs that need less. They are ours and not PM's -/

section Free
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [C : Conv11 G Ax a b] [C' : Conv11 G Ax b a] (P : Rl G a b) (Q : Rl G b a)
omit C' in
/-- **∗31·23 without ∗12·11 at P.** -/
theorem f31_23 : Pr G Ax (P.cnv ≐ 𝐕 ≡ᶠ P ≐ 𝐕) := by
  have t := ty_cvP P
  have l1 : Pr G Ax (allN (A2 b a) ∊P.cnv ≡ᶠ P.cnv ≐ 𝐕) := p25_14 P.cnv
  have l2 : Pr G Ax (allN (A2 b a) ∊P.cnv ≡ᶠ allN (A2 b a) P.cv) := lnE (fc (f31_11 P) f0) (by oks) (by oks) (by tauto5)
  have l3 : Pr G Ax (allN (A2 a b) ∊P ≡ᶠ allN (A2 b a) P.cv) := c11_2 (tyM P)
  have l4 : Pr G Ax (allN (A2 a b) ∊P ≡ᶠ P ≐ 𝐕) := f25_14 P
  exact kl [l1, l2, l3, l4]
/-- "x(P̆)˘y .≡. xPy", from ∗31·11 alone. -/
theorem f_twice : TY G (pushN (A2 a b) rnil) (∊P.cnv.cnv ≡ᶠ ∊P) ∧ Pr G Ax (allN (A2 a b) (∊P.cnv.cnv ≡ᶠ ∊P)) := by
  have k1 : TY G (pushN (A2 a b) rnil) (∊P.cnv.cnv ≡ᶠ P.cnv.cv) ∧ Pr G Ax (allN (A2 a b) (∊P.cnv.cnv ≡ᶠ P.cnv.cv)) := f31_11 (P0 := P1) (P1 := P0) P.cnv
  have t : TY G (pushN (A2 a b) rnil) P.cnv.cv := ty_cvP (P0 := P1) P.cnv
  exact ⟨by oks, lnA (fc k1 (fc (f31_11' P) f0)) (by oks) (by tauto5)⟩
/-- (P̆)˘ = P, without ∗31·01: ∗31·33 for P̆ in place of CnvʻP. -/
theorem f31_33 [RdC Ax P] : Pr G Ax (P.cnv.cnv ≐ P) := iff_mp' E0.cc (f_twice P).2 (k20_43 P.cnv.cnv P)
/-- **∗31·41 without ∗12·11 at P and Q, and without ∗31·01.** -/
theorem f31_41 : Pr G Ax (P ⋐ Q.cnv ≡ᶠ P.cnv ⋐ Q) := by
  have o1 := okS P Q.cnv; have o2 := okS P.cnv Q.cnv.cnv; have o3 := okS P.cnv Q
  have l : Pr G Ax (P.cnv ⋐ Q.cnv.cnv ≡ᶠ P.cnv ⋐ Q) := lnE (fc (f_twice (P0 := P1) (P1 := P0) Q) f0) (p := ∊P.cnv ⊃ᶠ ∊Q.cnv.cnv) (q := ∊P.cnv ⊃ᶠ ∊Q) (by oks) (by oks) (by tauto5)
  exact iff_syll E1.cc (p31_4 P Q.cnv) l
/-- **∗31·51 and ·52 without ∗31·01.** -/
theorem f31_51 (f : RelFn G Ax a b) : Pr G Ax (.all (cl (A2 b a)) f.w ≡ᶠ .all (cl (A2 a b)) f.v) := by
  have cc := E0.cc
  have o1 : OK G (.all (cl (A2 a b)) f.v) := ⟨cl_pred P0.pa, f.tv⟩
  have o2 : OK G (.all (cl (A2 b a)) f.w) := ⟨cl_pred P1.pa, f.tw⟩
  have l1 : Pr G Ax (.all (cl (A2 a b)) f.v ⊃ᶠ .all (cl (A2 b a)) f.w) := genC E1.rich (cl_pred P1.pa) o1 f.tw fun p hp => by
    rw [f.open_w hp]
    have rp := rdVar (Ax := Ax) P1 E1 hp
    exact all_v f (Kls.var (A2 b a) p hp).cnv
  have l2 : Pr G Ax (.all (cl (A2 b a)) f.w ⊃ᶠ .all (cl (A2 a b)) f.v) := genC E0.rich (cl_pred P0.pa) o2 f.tv fun p hp => by
    rw [f.open_v hp]
    have rp := rdVar (Ax := Ax) P0 E0 hp
    have k1 := all_w (Ax := Ax) f (Kls.var (A2 a b) p hp).cnv
    have k4 := QTrace.mp (f31_33 (Ax := Ax) (Kls.var (A2 a b) p hp)) (f.ext _ _)
    exact lin1 cc k1 fun _ => lin1 cc k4 fun _ => lin0 (by sig) (by prop)
  exact iff_intro cc l2 l1
theorem f31_52 (f : RelFn G Ax a b) : Pr G Ax (.ex (cl (A2 b a)) f.w ≡ᶠ .ex (cl (A2 a b)) f.v) := by
  have cc := E0.cc
  have k1 := ex_not (Ax := Ax) E0.rich cc (cl_pred P1.pa) f.tw
  have k2 := ex_not (Ax := Ax) E0.rich cc (cl_pred P0.pa) f.tv
  have k3 : Pr G Ax (.all (cl (A2 b a)) (.neg f.w) ≡ᶠ .all (cl (A2 a b)) (.neg f.v)) := f31_51 f.not
  exact lin1 cc k1 fun _ => lin1 cc k2 fun _ => lin1 cc k3 fun _ => lin0 (by sig) (by prop)
/-- What is known of P̆ in a structure of the theory. -/
structure ReadC (G : RCtx) (Ax : RF → Prop) (a b : RTy) [PrA (A2 a b)] [PrA (A2 b a)] (M : Str) (σ ρ : Nat → M.D) : Prop where
  one : Read G Ax (A2 a b) M σ ρ
  two : Read G Ax (A2 b a) M σ ρ
  at_ : ∀ (P : Rl G a b) x y, M.S a x → M.S b y → (P.cnv.at M σ ρ [y, x] ↔ P.at M σ ρ [x, y])
  red : ∀ P : Rl G a b, P.cnv.red M σ ρ
omit C' in
theorem readC (v : ∀ w, HTrace G Ax w → M.Valid G w) {σ : Nat → M.D} (m : M.Mod G σ) (ρ : Nat → M.D) : ReadC G Ax a b M σ ρ where
  one := readIn v m ρ
  two := readIn v m ρ
  red P := red_sem (C.conv P) v m ρ
  at_ P x y hx hy := by
    have k := (allS_list (A2 b a) ρ).mp ((tru_allN (A2 b a) ρ).mp (s_sound (fun w a => v w (.ax a)) (f31_11 (Ax := Ax) P).2 σ m ρ)) [y, x] ⟨hy, hx, trivial⟩
    rw [tru_iff] at k
    exact k.trans (tru_apply (M := M) (σ := σ) (ρ := scons y (scons x ρ)) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩)
omit C' in
theorem by_readC {p : RF} (o : OK G p) (h : ∀ (M : Str) (σ ρ : Nat → M.D), ReadC G Ax a b M σ ρ → M.tru σ p ρ) : Pr G Ax p :=
  qtrace_predicative.mpr (d_valid (d := .base p) E0.rich E0.cc o fun M v σ m ρ => h M σ ρ (readC v m ρ))
omit C' in
/-- **∗31·5 without ∗12·11 at P.** -/
theorem f31_5 : Pr G Ax (∃!ᶜ P ≡ᶠ ∃!ᶜ P.cnv) :=
  by_readC (a := a) (b := b) ⟨⟨okX P, okX P.cnv⟩, okX P.cnv, okX P⟩ fun M σ ρ rd => by
    rw [tru_iff, rd.one.ex, rd.two.ex]
    constructor
    · rintro ⟨l, hl, h⟩
      match l, hl, h with
      | [x, y], ⟨hx, hy, _⟩, h => exact ⟨[y, x], ⟨hy, hx, trivial⟩, (rd.at_ P x y hx hy).mpr h⟩
    · rintro ⟨l, hl, h⟩
      match l, hl, h with
      | [y, x], ⟨hy, hx, _⟩, h => exact ⟨[x, y], ⟨hx, hy, trivial⟩, (rd.at_ P x y hx hy).mp h⟩
end Free

/-! ## 3. With these premisses put in -/

section In
variable (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) {m : CompMode} {r : RedMode} {ks : List Nat}
include hG rich pa pb
/-- **From strict comprehension alone**: ∗31·11 ·17 ·18 ·23 ·4 ·41 ·5 ·51 ·52. ·23 ·41 ·5 ·51 ·52 are by the proofs of §2, and not the printed routes. -/
theorem star31_strict (P : Rl G a b) (Q : Rl G b a) (f : letI := prA2 pa pb; letI := prA2 pb pa; RelFn G (Hist G .strict r ks) a b) :
    letI := prA2 pa pb; letI := prA2 pb pa
    let T : RF → Prop := Pr G (Hist G .strict r ks)
    (∀ x y, G x = some b → G y = some a → T (rat2 x y ∊P.cnv ≡ᶠ rat2 y x ∊P)) ∧
    (∀ x y, G x = some a → G y = some b → T (elim (.iff (eqR y P.cnv x) (.base (isN b (P.xat x) y))))) ∧
    (∀ x, G x = some a → T (elim (.iff (EDs P.cnv x) (.base (.ex b (isThe b (P.xat x))))))) ∧
    T (P.cnv ≐ 𝐕 ≡ᶠ P ≐ 𝐕) ∧ T (P ⋐ Q.cnv ≡ᶠ P.cnv ⋐ Q) ∧ (∀ R : Rl G a b, T (P ⋐ R ≡ᶠ P.cnv ⋐ R.cnv)) ∧ T (∃!ᶜ P ≡ᶠ ∃!ᶜ P.cnv) ∧
    T (.all (cl (A2 b a)) f.w ≡ᶠ .all (cl (A2 a b)) f.v) ∧ T (.ex (cl (A2 b a)) f.w ≡ᶠ .ex (cl (A2 a b)) f.v) := by
  letI := prA2 pa pb; letI := prA2 pb pa
  haveI := cal_2_strict hG rich pa pb (r := r) (ks := ks); haveI := cal_2_strict hG rich pb pa (r := r) (ks := ks)
  haveI := conv11_strict hG rich pa pb (r := r) (ks := ks); haveI := conv11_strict hG rich pb pa (r := r) (ks := ks)
  exact ⟨fun x y hx hy => p31_11 P hx hy, fun x y hx hy => p31_17 P hx (strict_symm hG rich pb) hy, fun x hx => p31_18 P hx, f31_23 P, f31_41 P Q, fun R => p31_4 P R, f31_5 P, f31_51 f, f31_52 f⟩
/-- **From comprehension by order alone**: ∗31·21 and ·22, which have no letters. -/
theorem star31_order :
    letI := prA2 pa pb; letI := prA2 pb pa
    Pr G (Hist G .order r ks) (CnvD (𝚲 : Rl G a b) (isRel (A2 b a) (𝚲 : Rl G b a))) ∧ Pr G (Hist G .order r ks) (CnvD (𝐕 : Rl G a b) (isRel (A2 b a) (𝐕 : Rl G b a))) := by
  letI := prA2 pa pb; letI := prA2 pb pa
  haveI := cal_2_order hG rich pa pb (r := r) (ks := ks); haveI := cal_2_order hG rich pb pa (r := r) (ks := ks)
  haveI := cnv11_order hG rich pa pb (r := r) (ks := ks)
  exact ⟨p31_21, p31_22⟩
/-- The sixteen again, from comprehension by order and with no reducibility, if the letters stand for predicative functions. -/
theorem star31_pred {p p' q q' : Nat} (hp : G p = some (cl (A2 a b))) (hp' : G p' = some (cl (A2 a b))) (hq : G q = some (cl (A2 b a))) (hq' : G q' = some (cl (A2 b a))) :
    letI := prA2 pa pb; letI := prA2 pb pa
    let T : RF → Prop := Pr G (Hist G .order r ks)
    let P : Rl G a b := Kls.var (A2 a b) p hp; let P' : Rl G a b := Kls.var (A2 a b) p' hp'
    let Q : Rl G b a := Kls.var (A2 b a) q hq; let Q' : Rl G b a := Kls.var (A2 b a) q' hq'
    T (Q Cnvᵣ P ≡ᶠ allN (A2 b a) (∊Q ≡ᶠ P.cv)) ∧ T (Q Cnvᵣ P ⋏ Q' Cnvᵣ P ⊃ᶠ Q ≐ Q') ∧ T (P.cnv Cnvᵣ P) ∧ T (CnvD P (relIs (A2 b a) P.cnv)) ∧ T (CnvE P) ∧
    (∀ x y, G x = some b → G y = some a → T (cnvAt P x y ≡ᶠ rat2 y x ∊P)) ∧
    T ((Q Cnvᵣ P ≡ᶠ CnvD P (relIs (A2 b a) Q)) ⋏ (CnvD P (relIs (A2 b a) Q) ≡ᶠ Q ≐ P.cnv)) ∧
    T (CnvD (P ∩ᶜ P') (isRel (A2 b a) (capD P P'))) ∧ T (CnvD (P ∪ᶜ P') (isRel (A2 b a) (cupD P P'))) ∧ T (CnvD (−ᶜP) (isRel (A2 b a) (negD P))) ∧
    T (CnvD (𝚲 : Rl G a b) (isRel (A2 b a) (𝚲 : Rl G b a))) ∧ T (CnvD (𝐕 : Rl G a b) (isRel (A2 b a) (𝐕 : Rl G b a))) ∧
    T (P.cnv ≐ 𝚲 ≡ᶠ P ≐ 𝚲) ∧ T (P ≐ P' ≡ᶠ P.cnv ≐ P'.cnv) ∧ T (Cnv2D P (isRel (A2 a b) P)) ∧ T (P ≐ Q.cnv ≡ᶠ Q ≐ P.cnv) := by
  letI := prA2 pa pb; letI := prA2 pb pa
  intro T P P' Q Q'
  haveI E := cal_2_order hG rich pa pb (r := r) (ks := ks); haveI E' := cal_2_order hG rich pb pa (r := r) (ks := ks)
  haveI := cnv11_order hG rich pa pb (r := r) (ks := ks); haveI := cnv11_order hG rich pb pa (r := r) (ks := ks)
  haveI : RdC (Hist G .order r ks) P := rdVar (prA2 pa pb) E hp; haveI : RdC (Hist G .order r ks) P' := rdVar (prA2 pa pb) E hp'
  haveI : RdC (Hist G .order r ks) Q := rdVar (prA2 pb pa) E' hq; haveI : RdC (Hist G .order r ks) Q' := rdVar (prA2 pb pa) E' hq'
  exact ⟨p31_1 Q P, p31_101 Q Q' P, p31_111 P, p31_12 P, p31_13 P, fun x y hx hy => p31_131 P hx hy, p31_132 Q P, p31_14 P P', p31_15 P P', p31_16 P, p31_21, p31_22, p31_24 P, p31_32 P P', p31_33 P, p31_34 P Q⟩
/-- **From ∗12·1 and ∗12·11**: the sixteen that ask for more, by the printed routes and for any letters. -/
theorem star31_red (k : 1 ∈ ks) (k2 : 2 ∈ ks) (P P' : Rl G a b) (Q Q' : Rl G b a) :
    letI := prA2 pa pb; letI := prA2 pb pa
    let T : RF → Prop := Pr G (Hist G m .expressions ks)
    T (Q Cnvᵣ P ≡ᶠ allN (A2 b a) (∊Q ≡ᶠ P.cv)) ∧ T (Q Cnvᵣ P ⋏ Q' Cnvᵣ P ⊃ᶠ Q ≐ Q') ∧ T (P.cnv Cnvᵣ P) ∧ T (CnvD P (relIs (A2 b a) P.cnv)) ∧ T (CnvE P) ∧
    (∀ x y, G x = some b → G y = some a → T (cnvAt P x y ≡ᶠ rat2 y x ∊P)) ∧
    T ((Q Cnvᵣ P ≡ᶠ CnvD P (relIs (A2 b a) Q)) ⋏ (CnvD P (relIs (A2 b a) Q) ≡ᶠ Q ≐ P.cnv)) ∧
    T (CnvD (P ∩ᶜ P') (isRel (A2 b a) (capD P P'))) ∧ T (CnvD (P ∪ᶜ P') (isRel (A2 b a) (cupD P P'))) ∧ T (CnvD (−ᶜP) (isRel (A2 b a) (negD P))) ∧
    T (CnvD (𝚲 : Rl G a b) (isRel (A2 b a) (𝚲 : Rl G b a))) ∧ T (CnvD (𝐕 : Rl G a b) (isRel (A2 b a) (𝐕 : Rl G b a))) ∧
    T (P.cnv ≐ 𝚲 ≡ᶠ P ≐ 𝚲) ∧ T (P ≐ P' ≡ᶠ P.cnv ≐ P'.cnv) ∧ T (Cnv2D P (isRel (A2 a b) P)) ∧ T (P ≐ Q.cnv ≡ᶠ Q ≐ P.cnv) := by
  letI := prA2 pa pb; letI := prA2 pb pa
  haveI := cal_2 hG rich pa pb (c := m) k k2; haveI := cal_2 hG rich pb pa (c := m) k k2
  haveI := cnv11_red (G := G) (c := m) pa pb k2; haveI := cnv11_red (G := G) (c := m) pb pa k2
  haveI := rdc_2 hG rich pa pb (c := m) k k2 P; haveI := rdc_2 hG rich pa pb (c := m) k k2 P'
  haveI := rdc_2 hG rich pb pa (c := m) k k2 Q; haveI := rdc_2 hG rich pb pa (c := m) k k2 Q'
  exact ⟨p31_1 Q P, p31_101 Q Q' P, p31_111 P, p31_12 P, p31_13 P, fun x y hx hy => p31_131 P hx hy, p31_132 Q P, p31_14 P P', p31_15 P P', p31_16 P, p31_21, p31_22, p31_24 P, p31_32 P P', p31_33 P, p31_34 P Q⟩
/-- The routes of ·23 ·41 ·5 ·51 ·52 as printed. -/
theorem star31_red' (k : 1 ∈ ks) (k2 : 2 ∈ ks) (P : Rl G a b) (Q : Rl G b a) (f : letI := prA2 pa pb; letI := prA2 pb pa; RelFn G (Hist G m .expressions ks) a b) :
    letI := prA2 pa pb; letI := prA2 pb pa
    let T : RF → Prop := Pr G (Hist G m .expressions ks)
    T (P.cnv ≐ 𝐕 ≡ᶠ P ≐ 𝐕) ∧ T (P ⋐ Q.cnv ≡ᶠ P.cnv ⋐ Q) ∧ T (∃!ᶜ P ≡ᶠ ∃!ᶜ P.cnv) ∧
    T (.all (cl (A2 b a)) f.w ≡ᶠ .all (cl (A2 a b)) f.v) ∧ T (.ex (cl (A2 b a)) f.w ≡ᶠ .ex (cl (A2 a b)) f.v) := by
  letI := prA2 pa pb; letI := prA2 pb pa
  haveI := cal_2 hG rich pa pb (c := m) k k2; haveI := cal_2 hG rich pb pa (c := m) k k2
  haveI := cnv11_red (G := G) (c := m) pa pb k2; haveI := cnv11_red (G := G) (c := m) pb pa k2
  haveI := rdc_2 hG rich pa pb (c := m) k k2 P; haveI := rdc_2 hG rich pb pa (c := m) k k2 Q
  exact ⟨p31_23 P, p31_41 P Q, p31_5 P, p31_51 f, p31_52 f⟩
end In

/-! ## 4. What cannot be spared -/

/-- (∃φ) . xPy ≡ₓ,ᵧ φ!(x,y): ∗12·11 at P. -/
def hasPhi (P : Rl G a b) : RF := .ex (cl (A2 a b)) (allN (A2 a b) (.iff (lN (A2 a b) P.f) (cv (A2 a b))))
/-- (∃F) : xQy .≡ₓ,ᵧ. yPx :≡_{Q,P}. F!(Q,P): ∗21·703 at ∗31·01. There is such a relation as Cnv. -/
def hasCnv (a b : RTy) : RF := .ex (tyT a b) (CoT a b)
section Need
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] (P P' : Rl G a b) (Q : Rl G b a)
omit P1 in
theorem ok_hasPhi : OK G (hasPhi P) := ⟨cl_pred P0.pa, q_co P0.pa (q_lN P.ty _) (cv_typed (A2 a b) _)⟩
theorem ok_hasCnv : OK G (hasCnv a b) := ⟨cl_pred pr_T, ty_CoT⟩
variable [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)]
omit E0 in
/-- **Q Cnv P gives both**, without any ∗12·11. -/
theorem cnv_needs : Pr G Ax (Q Cnvᵣ P ⊃ᶠ hasPhi P ⋏ hasCnv a b) := by
  have cc := E1.cc
  have oP := ok_hasPhi P; have oC := ok_hasCnv (G := G) (a := a) (b := b)
  refine exE E1.rich (cl_pred pr_T) ⟨oP, oC⟩ (ok_isCnv Q P).2 fun F hF => ?_
  show Pr G Ax (.imp (.conj (rat F (CoT a b)) (rat F _)) _)
  rw [open_cnv]
  have k1 := QTrace.exI (Ax := Ax) hF (ty_CoT (G := G) (a := a) (b := b)) (cl_pred pr_T)
  have k1 : Pr G Ax (.imp (rat F (CoT a b)) (hasCnv a b)) := k1
  have t := ty_FF (G := G) (a := a) (b := b) hF
  have k2 : Pr G Ax (.imp (Cl2 (A2 b a) (A2 a b) Q.f P.f (FF F)) (hasPhi P)) := cl_E E1.rich P1.pa oP Q.ty (ty_Cl2i (as := A2 b a) P0.pa P.ty t) fun h hh => by
    rw [open_Cl2]
    have k3 : Pr G Ax (.imp (Cl0 (A2 a b) P.f (rapply (under (openA (free h))) (FF F))) (hasPhi P)) := cl_E E1.rich P0.pa oP P.ty (q_at t hh) fun g hg => by
      have i := QTrace.exI (Ax := Ax) hg (ok_hasPhi P).2 (cl_pred P0.pa)
      have e0 : rat g (allN (A2 a b) (.iff (lN (A2 a b) P.f) (cv (A2 a b)))) = Coex (A2 a b) P.f (lett (A2 a b) g) := by
        show rapply _ (allN _ _) = _
        rw [apply_allN]
        show allN _ (.iff (rapply _ (lN _ P.f)) (rapply _ (cv _))) = _
        rw [open_cv, open_lN]
      rw [e0] at i
      have l := q_lett (G := G) hg
      have j := lines_two (Ax := Ax) E1.rich cc P0.pa f0 (p := .iff (lett (A2 a b) g) P.f) (q := .iff (lett (A2 a b) g) P.f) (r := .iff P.f (lett (A2 a b) g)) ⟨⟨l, P.ty⟩, P.ty, l⟩ ⟨⟨l, P.ty⟩, P.ty, l⟩ ⟨⟨P.ty, l⟩, l, P.ty⟩ (by tauto5)
      have o := qrat_ok hg (q_at t hh)
      have i : Pr G Ax (.imp (Coex (A2 a b) P.f (lett (A2 a b) g)) (hasPhi P)) := i
      exact lin1 cc i fun _ => lin1 cc j fun _ => lin0 (by sig) (by prop)
    have o := ok_same (G := G) P1.pa (q_lett (G := G) hh) Q.ty
    exact lin1 cc k3 fun _ => lin0 (by sig) (by prop)
  exact lin1 cc k1 fun _ => lin1 cc k2 fun _ => lin0 (by sig) (by prop)
omit E0 in
/-- So does E! CnvʻP; -/
theorem cnvE_needs : Pr G Ax (CnvE P ⊃ᶠ hasPhi P ⋏ hasCnv a b) := by
  have oP := ok_hasPhi P; have oC := ok_hasCnv (G := G) (a := a) (b := b)
  have hu := ty_cnvV (G := G) P
  refine exE E1.rich (cl_pred P1.pa) ⟨oP, oC⟩ (q_IsV P1.pa hu) fun g hg => ?_
  rw [open_IsV]
  have i : Pr G Ax (IsC (A2 b a) (cnvV P) (lett (A2 b a) g) ⊃ᶠ (rat g (cnvV P) ≡ᶠ Kls.var (A2 b a) g hg ≐ Kls.var (A2 b a) g hg)) := IsC_at hu (Kls.var (A2 b a) g hg) hg
  rw [open_cnvV P hg] at i
  have rg := rdVar (Ax := Ax) P1 E1 hg
  exact lin1 E1.cc i fun _ => lin1 E1.cc (k20_2 (Ax := Ax) (Kls.var (A2 b a) g hg)) fun _ => lin1 E1.cc (cnv_needs P (Kls.var (A2 b a) g hg)) fun _ => lin0 (by sig) (by prop)
omit E0 in
/-- ∗14·21 for CnvʻP. -/
theorem cnvD_E {h : RF} (hh : TY G (rpush (cl (A2 b a)) rnil) h) : Pr G Ax (CnvD P h ⊃ᶠ CnvE P) := r14_21 (ty_cnvV P) hh
omit E0 in
/-- and whatever is said of CnvʻP, by ∗14·21. -/
theorem cnvD_needs {h : RF} (hh : TY G (rpush (cl (A2 b a)) rnil) h) (d : Pr G Ax (CnvD P h)) : Pr G Ax (hasPhi P ⋏ hasCnv a b) :=
  .mp (.mp d (cnvD_E P hh)) (cnvE_needs P)
theorem cnv2D_needs {h : RF} (hh : TY G (rpush (cl (A2 a b)) rnil) h) (d : Pr G Ax (Cnv2D P h)) : Pr G Ax (hasPhi P ⋏ hasCnv a b) := by
  have oP := ok_hasPhi P; have oC := ok_hasCnv (G := G) (a := a) (b := b)
  have hu := ty_cnv2V (G := G) P
  refine .mp (.mp d (r14_21 hu hh)) (exE E0.rich (cl_pred P0.pa) ⟨oP, oC⟩ (q_IsV P0.pa hu) fun g hg => ?_)
  rw [open_IsV]
  have i : Pr G Ax (IsC (A2 a b) (cnv2V P) (lett (A2 a b) g) ⊃ᶠ (rat g (cnv2V P) ≡ᶠ Kls.var (A2 a b) g hg ≐ Kls.var (A2 a b) g hg)) := IsC_at hu (Kls.var (A2 a b) g hg) hg
  rw [open_cnv2V P hg] at i
  have rg := rdVar (Ax := Ax) P0 E0 hg
  have t : TY G (rpush (cl (A2 b a)) rnil) (cnvC b a (lett (A2 a b) g) (cv (A2 b a))) := ty_cnvC (P0 := P1) (P1 := P0) (by
    have k := q_lN (as := A2 a b) (q_lett (G := G) hg) (cl (A2 b a)); rwa [show lN (A2 a b) (lett (A2 a b) g) = lett (A2 a b) g from lett_fixed _ _ (fun _ => rfl) _] at k) (cv_typed (A2 b a) _)
  exact lin1 E0.cc i fun _ => lin1 E0.cc (k20_2 (Ax := Ax) (Kls.var (A2 a b) g hg)) fun _ => lin1 E0.cc (cnvD_E (Ax := Ax) P t) fun _ => lin1 E0.cc (cnvE_needs P) fun _ => lin0 (by sig) (by prop)
omit E1 in
omit P0 P1 E0 in
theorem red_of_phi (h : Pr G Ax (hasPhi P)) : RedAt G Ax (A2 a b) P.f := qtrace_predicative.mp h
omit P0 P1 E0 E1 in
theorem left_needs (cc : Closed Predicative G Ax) {p q : RF} (h : Pr G Ax (p ⋏ q)) : Pr G Ax p :=
  have o : OK G (p ⋏ q) := pr_ok cc h
  lin1 cc h fun _ => lin0 ⟨o, o.1⟩ (by prop)
omit P0 P1 E0 E1 in
theorem right_needs (cc : Closed Predicative G Ax) {p q : RF} (h : Pr G Ax (p ⋏ q)) : Pr G Ax q :=
  have o : OK G (p ⋏ q) := pr_ok cc h
  lin1 cc h fun _ => lin0 ⟨o, o.2⟩ (by prop)
variable [C : Conv11 G Ax a b]
/-- A function P with no φ!(x̂,ŷ) has P̆ = Λ̇, but not P = Λ̇. -/
theorem no_phi (R S : Rl G b a) (e : ∀ M σ ρ, ReadC G Ax a b M σ ρ → (R.red M σ ρ ∧ S.red M σ ρ ∧ ((∀ x y, M.S a x → M.S b y → ¬ P.at M σ ρ [x, y]) → ∀ l, M.Ls (A2 b a) l → (R.at M σ ρ l ↔ S.at M σ ρ l)))) :
    Pr G Ax (hasPhi P ⋎ R ≐ S) :=
  by_readC (a := a) (b := b) ⟨ok_hasPhi P, okE R S⟩ fun M σ ρ rd => by
    show M.tru σ (hasPhi P) ρ ∨ M.tru σ (R ≐ S) ρ
    by_cases r : P.red M σ ρ
    · exact .inl ((tru_compN (as := A2 a b) (n := maxOrder (A2 a b) + 1) σ ρ).mpr r)
    · refine .inr ((rd.two.eq R S).mpr ⟨(e M σ ρ rd).1, (e M σ ρ rd).2.1, (e M σ ρ rd).2.2 fun x y hx hy h => r (rd.one.mem P [x, y] ⟨hx, hy, trivial⟩ h)⟩)
theorem phi_of_eq : Pr G Ax (P ≐ P' ⊃ᶠ hasPhi P) :=
  by_readC (a := a) (b := b) ⟨okE P P', ok_hasPhi P⟩ fun M σ ρ rd => by
    rw [tru_imp, rd.one.eq]; exact fun h => (tru_compN (as := A2 a b) (n := maxOrder (A2 a b) + 1) σ ρ).mpr h.1
omit E0 E1 C in
theorem conv_null {M : Str} {σ ρ : Nat → M.D} (rd : ReadC G Ax a b M σ ρ) (n : ∀ x y, M.S a x → M.S b y → ¬ P.at M σ ρ [x, y]) : ∀ l, M.Ls (A2 b a) l → ¬ P.cnv.at M σ ρ l
  | [y, x], ⟨hy, hx, _⟩ => fun h => n x y hx hy ((rd.at_ P x y hx hy).mp h)
/-- **∗12·11 at P is needed** at ∗31·1 ·111 ·12 ·13 ·24 ·32 ·33 ·34: each has an instance that gives it back. -/
theorem need_31_1 (d : Pr G Ax ((𝚲 : Rl G b a) Cnvᵣ P ≡ᶠ allN (A2 b a) (∊(𝚲 : Rl G b a) ≡ᶠ P.cv))) : RedAt G Ax (A2 a b) P.f := by
  have k0 := no_phi (Ax := Ax) P 𝚲 P.cnv fun M σ ρ rd => ⟨rd.two.rnul, rd.red P, fun n l hl => iff_of_false (rd.two.nul l hl) (conv_null P rd n l hl)⟩
  have k1 := k20_43 (Ax := Ax) (𝚲 : Rl G b a) P.cnv
  have t := ty_cvP P
  have k2 : Pr G Ax (allN (A2 b a) (∊(𝚲 : Rl G b a) ≡ᶠ ∊P.cnv) ≡ᶠ allN (A2 b a) (∊(𝚲 : Rl G b a) ≡ᶠ P.cv)) := lnE (fc (f31_11 P) f0) (by oks) (by oks) (by tauto5)
  exact red_of_phi P (lin1 E0.cc k0 fun _ => lin1 E0.cc k1 fun _ => lin1 E0.cc k2 fun _ => lin1 E0.cc d fun _ => lin1 E0.cc (cnv_needs P 𝚲) fun _ => lin0 (by sig) (by prop))
theorem need_31_24 (d : Pr G Ax (P.cnv ≐ 𝚲 ≡ᶠ P ≐ 𝚲)) : RedAt G Ax (A2 a b) P.f := by
  have k0 := no_phi (Ax := Ax) P P.cnv 𝚲 fun M σ ρ rd => ⟨rd.red P, rd.two.rnul, fun n l hl => iff_of_false (conv_null P rd n l hl) (rd.two.nul l hl)⟩
  exact red_of_phi P (lin1 E0.cc k0 fun _ => lin1 E0.cc d fun _ => lin1 E0.cc (phi_of_eq (Ax := Ax) P 𝚲) fun _ => lin0 (by sig) (by prop))
theorem need_31_32 (d : Pr G Ax (P ≐ 𝚲 ≡ᶠ P.cnv ≐ (𝚲 : Rl G a b).cnv)) : RedAt G Ax (A2 a b) P.f := by
  have k0 := no_phi (Ax := Ax) P P.cnv (𝚲 : Rl G a b).cnv fun M σ ρ rd => ⟨rd.red P, rd.red 𝚲, fun n l hl => iff_of_false (conv_null P rd n l hl) (conv_null 𝚲 rd (fun x y hx hy => rd.one.nul [x, y] ⟨hx, hy, trivial⟩) l hl)⟩
  exact red_of_phi P (lin1 E0.cc k0 fun _ => lin1 E0.cc d fun _ => lin1 E0.cc (phi_of_eq (Ax := Ax) P 𝚲) fun _ => lin0 (by sig) (by prop))
theorem need_31_34 (d : Pr G Ax (P ≐ (𝚲 : Rl G b a).cnv ≡ᶠ (𝚲 : Rl G b a) ≐ P.cnv)) : RedAt G Ax (A2 a b) P.f := by
  have k0 := no_phi (Ax := Ax) P 𝚲 P.cnv fun M σ ρ rd => ⟨rd.two.rnul, rd.red P, fun n l hl => iff_of_false (rd.two.nul l hl) (conv_null P rd n l hl)⟩
  exact red_of_phi P (lin1 E0.cc k0 fun _ => lin1 E0.cc d fun _ => lin1 E0.cc (phi_of_eq (Ax := Ax) P (𝚲 : Rl G b a).cnv) fun _ => lin0 (by sig) (by prop))
/-- **That the relation Cnv exists is needed** at ∗31·1 ·111 ·12 ·13 ·131 ·132 ·14 ·15 ·16 ·21 ·22 ·33, for P = V̇ if not for any P. -/
theorem need_rel :
    (Pr G Ax ((𝐕 : Rl G a b).cnv Cnvᵣ 𝐕 ≡ᶠ allN (A2 b a) (∊(𝐕 : Rl G a b).cnv ≡ᶠ (𝐕 : Rl G a b).cv)) → Pr G Ax (hasCnv a b)) ∧
    (Pr G Ax (P.cnv Cnvᵣ P) → Pr G Ax (hasCnv a b)) ∧
    (Pr G Ax (CnvE P) → Pr G Ax (hasCnv a b)) ∧
    (∀ x y, G x = some b → G y = some a → Pr G Ax (cnvAt (𝐕 : Rl G a b) x y ≡ᶠ rat2 y x ∊(𝐕 : Rl G a b)) → Pr G Ax (hasCnv a b)) ∧
    (Pr G Ax ((P.cnv Cnvᵣ P ≡ᶠ CnvD P (relIs (A2 b a) P.cnv)) ⋏ (CnvD P (relIs (A2 b a) P.cnv) ≡ᶠ P.cnv ≐ P.cnv)) → Pr G Ax (hasCnv a b)) ∧
    (∀ h, TY G (rpush (cl (A2 b a)) rnil) h → Pr G Ax (CnvD P h) → Pr G Ax (hasCnv a b)) ∧
    (Pr G Ax (Cnv2D P (isRel (A2 a b) P)) → Pr G Ax (hasCnv a b)) := by
  have cc := E0.cc
  refine ⟨fun d => ?_, fun d => right_needs cc (.mp d (cnv_needs P P.cnv)), fun d => right_needs cc (.mp d (cnvE_needs P)), fun x y hx hy d => ?_, fun d => ?_, fun h hh d => right_needs cc (cnvD_needs P hh d), fun d => right_needs cc (cnv2D_needs P (ty_isRel P) d)⟩
  · exact lin1 cc d fun _ => lin1 cc (f31_11 (Ax := Ax) (𝐕 : Rl G a b)).2 fun _ => lin1 cc (cnv_needs (Ax := Ax) (𝐕 : Rl G a b) (𝐕 : Rl G a b).cnv) fun _ => lin0 (by sig) (by prop)
  · have k : Pr G Ax (rat2 y x ∊(𝐕 : Rl G a b)) := .mp p25_104 (at_two (Ax := Ax) cc P0.pa.1 P0.pa.2.1 (tyM _) hy hx)
    have e : Pr G Ax (cnvAt (𝐕 : Rl G a b) x y ⊃ᶠ CnvE (𝐕 : Rl G a b)) := cnvD_E (Ax := Ax) (𝐕 : Rl G a b) (ty_relAt hx hy)
    exact lin1 cc d fun _ => lin1 cc k fun _ => lin1 cc e fun _ => lin1 cc (cnvE_needs (Ax := Ax) (𝐕 : Rl G a b)) fun _ => lin0 (by sig) (by prop)
  · have k := k20_2 (Ax := Ax) P.cnv
    have e := cnvD_E (Ax := Ax) P (ty_relIs P.cnv)
    exact lin1 cc d fun _ => lin1 cc k fun _ => lin1 cc e fun _ => lin1 cc (cnvE_needs (Ax := Ax) P) fun _ => lin0 (by sig) (by prop)
end Need
/-- **The eight have instances that need ∗12·11.** w is x̂ŷ y!(x,y), for a function name y of order 2 or more, of two individuals. Whatever the comprehension, and with ∗12·1 if it is
    wanted, none of these is derivable. -/
theorem star31_not_free (hG : WFC G) (rich : Rich G) {c : CompMode} {r : RedMode} {ks : List Nat} (l : ∀ i ∈ ks, i ≤ 1) {y n : Nat} (hy : G y = some (two .ind .ind n)) (hn : 2 ≤ n) :
    let w : Rl G .ind .ind := rlAt G hy
    let L : Rl G .ind .ind := 𝚲
    let N : RF → Prop := fun u => ¬ HTrace G (Hist G c r ks) u
    N (L Cnvᵣ w ≡ᶠ allN (A2 .ind .ind) (∊L ≡ᶠ w.cv)) ∧ N (w.cnv Cnvᵣ w) ∧ N (CnvD w (relIs (A2 .ind .ind) w.cnv)) ∧ N (CnvE w) ∧ N (w.cnv ≐ L ≡ᶠ w ≐ L) ∧
    N (w ≐ L ≡ᶠ w.cnv ≐ L.cnv) ∧ N (Cnv2D w (isRel (A2 .ind .ind) w)) ∧ N (w ≐ L.cnv ≡ᶠ L ≐ w.cnv) := by
  intro w L N
  have up : ∀ {u}, HTrace G (Hist G c r ks) u → Pr G (Hist G .order r ks) u := fun d => qtrace_predicative.mpr <| d.mono fun w h => by
    rcases h with h | h
    · cases c with
      | off => exact h.elim
      | strict => exact .ax (.inl (hmat_order h))
      | order => exact .ax (.inl h)
    · exact .ax (.inr h)
  haveI : Cal G (Hist G .order r ks) (A2 .ind .ind) := cal_2_order (a := .ind) (b := .ind) hG rich trivial trivial
  haveI : Conv11 G (Hist G .order r ks) .ind .ind := (cnv11_order (a := .ind) (b := .ind) hG rich trivial trivial).toConv11
  have cc := hist_closed (G := G) hG .order r ks
  have no : ¬ RedAt G (Hist G .order r ks) (A2 .ind .ind) w.f := fun d => arity_survives (k := 1) hG rich l hy hn ((red_lett (A2 .ind .ind) y).mp d)
  exact ⟨fun d => no (need_31_1 w (up d)), fun d => no (red_of_phi w (left_needs cc (.mp (up d) (cnv_needs w w.cnv)))), fun d => no (red_of_phi w (left_needs cc (cnvD_needs w (ty_relIs w.cnv) (up d)))),
    fun d => no (red_of_phi w (left_needs cc (.mp (up d) (cnvE_needs w)))), fun d => no (need_31_24 w (up d)), fun d => no (need_31_32 w (up d)),
    fun d => no (red_of_phi w (left_needs cc (cnv2D_needs w (ty_isRel w) (up d)))), fun d => no (need_31_34 w (up d))⟩

/-! ## 5. Discharged by definition -/

section Discharged
variable [PrA (A2 a b)] [PrA (A2 b a)] (P : Rl G a b) (Q : Rl G b a)
/-- ∗31·01 at ·1: "Q Cnv P" is Q{Q̂P̂(xQy .≡ₓ,ᵧ. yPx)}P by ∗21·08; ∗31·02 at ·11: P̆ is x̂ŷ(yPx); -/
theorem dis31_1 : (CnvR G a b).f = CnvF a b ∧ (Q Cnvᵣ P) = cnvC a b Q.f P.f ∧ P.cnv.f = P.cv := ⟨rfl, rfl, rfl⟩
/-- ∗23·02·03·04 at ·14 ·15 ·16, with CnvʻP and CnvʻQ, the scope of each being the smallest; -/
theorem dis31_14 (P' : Rl G a b) : (capD P P').f = .conj (cnvM P) (cnvM P') ∧ (cupD P P').f = .disj (cnvM P) (cnvM P') ∧ (negD P).f = .neg (cnvM P) := ⟨rfl, rfl, rfl⟩
omit [PrA (A2 a b)] [PrA (A2 b a)] in
/-- ∗30·01·02 with ∗14·01·02: the two descriptions, and E! CnvʻP. -/
theorem dis31_12 (h : RF) : CnvD P h = .ex (cl (A2 b a)) (.conj (IsV (A2 b a) (cnvV P)) h) ∧ CnvE P = .ex (cl (A2 b a)) (IsV (A2 b a) (cnvV P)) ∧
    Cnv2D P h = .ex (cl (A2 a b)) (.conj (IsV (A2 a b) (cnv2V P)) h) := ⟨rfl, rfl, rfl⟩
end Discharged
end M3

#print axioms M3.conv_of_matrix
#print axioms M3.conv11_strict
#print axioms M3.inOrd_le
#print axioms M3.cnv11_order
#print axioms M3.cnv11_red
#print axioms M3.f31_23
#print axioms M3.f_twice
#print axioms M3.f31_33
#print axioms M3.f31_41
#print axioms M3.f31_51
#print axioms M3.f31_52
#print axioms M3.readC
#print axioms M3.by_readC
#print axioms M3.f31_5
#print axioms M3.star31_strict
#print axioms M3.star31_order
#print axioms M3.star31_pred
#print axioms M3.star31_red
#print axioms M3.star31_red'
#print axioms M3.ok_hasPhi
#print axioms M3.ok_hasCnv
#print axioms M3.cnv_needs
#print axioms M3.cnvE_needs
#print axioms M3.cnvD_E
#print axioms M3.cnvD_needs
#print axioms M3.cnv2D_needs
#print axioms M3.red_of_phi
#print axioms M3.left_needs
#print axioms M3.right_needs
#print axioms M3.no_phi
#print axioms M3.phi_of_eq
#print axioms M3.conv_null
#print axioms M3.need_31_1
#print axioms M3.need_31_24
#print axioms M3.need_31_32
#print axioms M3.need_31_34
#print axioms M3.need_rel
#print axioms M3.star31_not_free
#print axioms M3.dis31_1
#print axioms M3.dis31_14
#print axioms M3.dis31_12
