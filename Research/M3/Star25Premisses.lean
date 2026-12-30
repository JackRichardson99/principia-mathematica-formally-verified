import Research.M3.Star25
import Research.M3.Star24Premisses
/-
CC-182, CC-184 · What ∗25 rests on, and the two misprints of p. 242. Experimental, AI-drafted, provisional. Codex's reviews of December 2026 read part of this round's records and Lean text, without running Lean; nothing here is independently verified.

  §1  the premisses of `Star25`, from ∗12·1 and ∗12·11 or from strict comprehension. The results of `Star24Premisses` at two arguments:
      16 propositions hold without the ∗12·11 that the route asks for (`f25_…`), and 23 have instances that are not derivable without ∗12·11:
      a letter for a function of order 2 or more of two individuals, with reducibility at one argument at most (`star25_not_free`)
  §2  ∗25·37. Unlike ∗24·37 it needs ∗13·101 at "xSy" in each place. This is not a weakness of the route: ∗25·37 at S and ∸S gives it back
      (`need_25_37`). Strict comprehension supplies it if x and y are of the same order; ∗12·1 always does
  §3  the printed forms of ∗25·37 and ∗25·412 are false: for V̇ and Λ̇ their denials are derivable
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {M : Str} {a b : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. Reducibility -/

theorem cal_2_order (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) {r : RedMode} {ks : List Nat} : @Cal G (Hist G .order r ks) (A2 a b) (prA2 pa pb) :=
  have cc := hist_closed (G := G) hG .order r ks
  @cal_of_bool _ _ rich cc _ (prA2 pa pb) (three_2 rich cc pa pb)
    ((leib_of_mem rich (hist_closed hG _ _ _) (pa2 pa pb) (mem_strict_2 hG rich pa pb (r := r) (ks := ks))).mono fun _ h => .ax (h.imp hmat_order id)) (id_2 rich cc pa pb) (bool_order (pa2 pa pb))

/-! Sixteen whose route asks for ∗12·11 at a letter, and which hold without it. The proofs are ours and not PM's. -/
section Free
variable [P0 : PrA (A2 a b)] [E : Cal G Ax (A2 a b)]
theorem f25_102 (R : Rl G a b) : Pr G Ax (.all a (.all b R.f) ≡ᶠ R ≐ 𝐕) := f24_102 R
theorem f25_103 (R : Rl G a b) : Pr G Ax (.all a (.all b ∼ᶠR.f) ≡ᶠ R ≐ 𝚲) := f24_103 R
theorem f25_14 (R : Rl G a b) : Pr G Ax (.all a (.all b ∊R) ≡ᶠ R ≐ 𝐕) := f24_14 R
theorem f25_141 (R : Rl G a b) : Pr G Ax (𝐕 ⋐ R ≡ᶠ 𝐕 ≐ R) := f24_141 R
theorem f25_17 (R : Rl G a b) : Pr G Ax (R ≐ 𝐕 ≡ᶠ −ᶜR ≐ 𝚲) := f24_17 R
theorem f25_33 (R S : Rl G a b) : Pr G Ax (R ≐ 𝐕 ⊃ᶠ R ∪ᶜ S ≐ 𝐕) := f24_33 R S
theorem f25_34 (R S : Rl G a b) : Pr G Ax (R ≐ 𝚲 ⊃ᶠ R ∩ᶜ S ≐ 𝚲) := f24_34 R S
theorem f25_38 (R S : Rl G a b) : Pr G Ax (R ∩ᶜ S ≐ 𝚲 ⊃ᶠ ∼ᶠ(R ≐ S) ⋎ (R ≐ 𝚲 ⋏ S ≐ 𝚲)) := f24_38 R S
theorem f25_412 (P Q S : Rl G a b) : Pr G Ax (Q ⋐ P ⋏ S ⋐ Q ⊃ᶠ (P −ᶜ Q) ∪ᶜ (Q −ᶜ S) ≐ P −ᶜ S) := f24_412 P Q S
theorem f25_42 (P Q R : Rl G a b) : Pr G Ax (P ∩ᶜ Q ⋐ R ⋏ P −ᶜ Q ⋐ R ≡ᶠ P ⋐ R) := f24_42 P Q R
theorem f25_46 (P Q R : Rl G a b) : Pr G Ax ((P ∩ᶜ R) ∪ᶜ (Q −ᶜ R) ≐ 𝚲 ⊃ᶠ P ∩ᶜ Q ≐ 𝚲) := f24_46 P Q R
theorem f25_49 (P Q R : Rl G a b) : Pr G Ax (P ∩ᶜ Q ≐ 𝚲 ⊃ᶠ (P ⋐ Q ∪ᶜ R ≡ᶠ P ⋐ R)) := f24_49 P Q R
theorem f25_495 (P Q R : Rl G a b) : Pr G Ax (P ∩ᶜ R ≐ 𝚲 ⊃ᶠ (P ∪ᶜ R) −ᶜ (Q ∪ᶜ R) ≐ P −ᶜ Q) := f24_495 P Q R
theorem f25_57 (R S : Rl G a b) : Pr G Ax (R ∩ᶜ S ≐ 𝚲 ⊃ᶠ (∃!ᶜ R ⊃ᶠ ∼ᶠ(R ≐ S))) := f24_57 R S
theorem f25_571 (R S : Rl G a b) : Pr G Ax (∃!ᶜ R ⋏ R ≐ S ⊃ᶠ ∃!ᶜ (R ∩ᶜ S)) := f24_571 R S
theorem f25_62 (R S : Rl G a b) : Pr G Ax (∼ᶠ∃!ᶜ S ⊃ᶠ R ∩ᶜ S ≐ 𝚲) := f24_62 R S
end Free

section Need
theorem need_25_313 {as : Args} [P : PrA as] [E : Cal G Ax as] (R S : Kls G as) (d : Pr G Ax (R ∩ᶜ S ≐ (𝚲 : Kls G as) ≡ᶠ R −ᶜ S ≐ R)) : RedAt G Ax as R.f := by nd R d
instance : PrA (A2 .ind .ind) := prA2 trivial trivial
/-- The relation x̂ŷ y!(x,y), for a function name y. -/
def rlAt (G : RCtx) {y n : Nat} (hy : G y = some (two .ind .ind n)) : Rl G .ind .ind := ⟨lettN (A2 .ind .ind) y, ⟨_, .ap (.ap (.var hy) (.idx rfl)) (.idx rfl)⟩⟩
/-- **The other 23 have instances that need ∗12·11.** w is x̂ŷ y!(x,y), for a function name y of order 2 or more, of two individuals. Whatever the comprehension, and with ∗12·1 if it
    is wanted, none of the 23 is derivable with w for the letter in question in the instance written out below. The other letters
    are V̇, Λ̇, w or any relation, but P ∪ w for R in the first at ∗25·47, and V̇ − w for R at ∗25·492. In the order of ∗25. -/
theorem star25_not_free (hG : WFC G) (rich : Rich G) {c : CompMode} {r : RedMode} {ks : List Nat} (l : ∀ i ∈ ks, i ≤ 1) {y n : Nat} (hy : G y = some (two .ind .ind n)) (hn : 2 ≤ n) :
    let w : Rl G .ind .ind := rlAt G hy
    let V : Rl G .ind .ind := 𝐕
    let L : Rl G .ind .ind := 𝚲
    let N : RF → Prop := fun u => ¬ HTrace G (Hist G c r ks) u
    N (w ≐ L ≡ᶠ w ⋐ L) ∧
    N ((.all .ind (.all .ind ∼ᶠ∊w) ≡ᶠ w ≐ L)) ∧
    N (w ∪ᶜ L ≐ w) ∧
    N (w ∩ᶜ V ≐ w) ∧
    (∀ S, N (w ∩ᶜ S ≐ L ≡ᶠ w −ᶜ S ≐ w)) ∧
    N (w ∪ᶜ L ≐ L ≡ᶠ w ≐ L ⋏ L ≐ L) ∧
    N (L ∪ᶜ w ≐ L ≡ᶠ L ≐ L ⋏ w ≐ L) ∧
    N (V ≐ V ⊃ᶠ V ∩ᶜ w ≐ w) ∧
    N (L ≐ L ⊃ᶠ L ∪ᶜ w ≐ w) ∧
    (∀ S, N (((w ∩ᶜ S ≐ L ≡ᶠ (w ∪ᶜ S) −ᶜ w ≐ S) ⋏ ((w ∪ᶜ S) −ᶜ w ≐ S ≡ᶠ (w ∪ᶜ S) −ᶜ S ≐ w)))) ∧
    (∀ R, N (((R ∩ᶜ w ≐ L ≡ᶠ (R ∪ᶜ w) −ᶜ R ≐ w) ⋏ ((R ∪ᶜ w) −ᶜ R ≐ w ≡ᶠ (R ∪ᶜ w) −ᶜ w ≐ R)))) ∧
    (∀ S, N ((w ≐ (w ∩ᶜ S) ∪ᶜ (w −ᶜ S)))) ∧
    N ((L ⋐ w ⊃ᶠ w ≐ L ∪ᶜ (w −ᶜ L))) ∧
    (∀ R, N ((R ∩ᶜ w ≐ L ⋏ R ∪ᶜ w ≐ R ∪ᶜ w ≡ᶠ R ⋐ R ∪ᶜ w ⋏ w ≐ (R ∪ᶜ w) −ᶜ R))) ∧
    N (L ∩ᶜ L ≐ L ⋏ L ∪ᶜ L ≐ w ≡ᶠ L ⋐ w ⋏ L ≐ w −ᶜ L) ∧
    N ((w ⋐ V ⋏ w ⋐ V ⋏ L ⋐ L ⋏ L ⋐ L ⋏ V ∩ᶜ L ≐ L ⊃ᶠ (w ∪ᶜ L ≐ w ∪ᶜ L ≡ᶠ w ≐ w ⋏ L ≐ L))) ∧
    N ((L ∩ᶜ w ≐ L ⋏ L ∩ᶜ w ≐ L ⊃ᶠ (L ∪ᶜ w ≐ L ∪ᶜ w ≡ᶠ w ≐ w))) ∧
    N ((w ⋐ w ⋏ L ⋐ L ⋏ w ∩ᶜ L ≐ L ⊃ᶠ (w ∪ᶜ L ≐ w ∪ᶜ L ≡ᶠ w ≐ w ⋏ L ≐ L))) ∧
    N ((V ∩ᶜ L ≐ L ⋏ w ⋐ V ∪ᶜ L ⊃ᶠ w −ᶜ V ≐ w ∩ᶜ L ⋏ w −ᶜ L ≐ w ∩ᶜ V ⋏ w ≐ (w −ᶜ V) ∪ᶜ (w −ᶜ L))) ∧
    N ((w ⋐ V ⋏ V −ᶜ w ≐ V −ᶜ w ⊃ᶠ V −ᶜ (V −ᶜ w) ≐ w)) ∧
    N ((L ∩ᶜ L ≐ L ⊃ᶠ w ≐ (w −ᶜ L) ∪ᶜ (w −ᶜ L))) ∧
    N ((w ⋐ V ⋏ L ⋐ L ⋏ V ∩ᶜ L ≐ L ⊃ᶠ (w ∪ᶜ L) −ᶜ V ≐ L ⋏ (w ∪ᶜ L) −ᶜ L ≐ w)) ∧
    N ((L ⋐ L ⋏ w ⋐ V ⋏ L ∩ᶜ V ≐ L ⊃ᶠ (L ∪ᶜ w) −ᶜ L ≐ w ⋏ (L ∪ᶜ w) −ᶜ V ≐ L)) ∧
    N (∼ᶠ∃!ᶜ w ≡ᶠ w ≐ L) ∧
    N ((∃!ᶜ w ≡ᶠ ∼ᶠ(w ≐ L))) ∧
    N ((w ⋐ w ⊃ᶠ (∼ᶠ(w ≐ w) ≡ᶠ ∃!ᶜ (w −ᶜ w)))) ∧
    N (∼ᶠ∃!ᶜ L ⊃ᶠ w ∪ᶜ L ≐ w) := by
  intro w V L N
  have up : ∀ {u}, HTrace G (Hist G c r ks) u → Pr G (Hist G .order r ks) u := fun d => qtrace_predicative.mpr <| d.mono fun w h => by
    rcases h with h | h
    · cases c with
      | off => exact h.elim
      | strict => exact .ax (.inl (hmat_order h))
      | order => exact .ax (.inl h)
    · exact .ax (.inr h)
  haveI : Cal G (Hist G .order r ks) (A2 .ind .ind) := cal_2_order (a := .ind) (b := .ind) hG rich trivial trivial
  have no : ¬ RedAt G (Hist G .order r ks) (A2 .ind .ind) w.f := fun d => arity_survives (k := 1) hG rich l hy hn ((red_lett (A2 .ind .ind) y).mp d)
  exact ⟨fun d => no (need_24_13 w (up d)),
    fun d => no (need_24_15 w (up d)),
    fun d => no (need_24_24 w (up d)),
    fun d => no (need_24_26 w (up d)),
    fun S d => no (need_25_313 w S (up d)),
    fun d => no (need_24_32 w (up d)),
    fun d => no (need_24_32' w (up d)),
    fun d => no (need_24_35 w (up d)),
    fun d => no (need_24_36 w (up d)),
    fun S d => no (need_24_4 w S (up d)),
    fun R d => no (need_24_4' R w (up d)),
    fun S d => no (need_24_41 w S (up d)),
    fun d => no (need_24_411 w (up d)),
    fun R d => no (need_24_47 R w (up d)),
    fun d => no (need_24_47' w (up d)),
    fun d => no (need_24_48 w (up d)),
    fun d => no (need_24_481 w (up d)),
    fun d => no (need_24_482 w (up d)),
    fun d => no (need_24_491 w (up d)),
    fun d => no (need_24_492 w (up d)),
    fun d => no (need_24_493 w (up d)),
    fun d => no (need_24_494 w (up d)),
    fun d => no (need_24_494' w (up d)),
    fun d => no (need_24_51 w (up d)),
    fun d => no (need_24_54 w (up d)),
    fun d => no (need_24_6 w (up d)),
    fun d => no (need_24_61 w (up d))⟩
end Need

/-! ## 2. ∗25·37 -/

section Pairs
/-- ∗13·101 at "xSy", from ∗13·101 at "φ!(x,y)", by ∗21·01. -/
theorem xSy_step [P0 : PrA (A2 a b)] (rich : Rich G) (cc : Closed Predicative G Ax) (S : Rl G a b) {I : RF} (oI : OK G I) {x y x' y' : Nat} (hx : G x = some a) (hy : G y = some b) (hx' : G x' = some a) (hy' : G y' = some b)
    (h : ∀ g, G g = some (cl (A2 a b)) → Pr G Ax (.imp I (.imp (.atom (app (app (free g) (free x)) (free y))) (.atom (app (app (free g) (free x')) (free y')))))) :
    Pr G Ax (.imp I (.imp (rat2 x y ∊S) (rat2 x' y' ∊S))) := by
  have at' : ∀ u v, rat2 u v ∊S = Cl0 (A2 a b) S.f (.atom (app (app (bound 0) (free u)) (free v))) := fun u v => xRy_at a b S.f u v
  have tx : ∀ {u v}, G u = some a → G v = some b → TY G (rpush (cl (A2 a b)) rnil) (.atom (app (app (bound 0) (free u)) (free v))) := fun hu hv => ⟨_, .ap (.ap (.idx rfl) (.var hu)) (.var hv)⟩
  have o1 : OK G (Cl0 (A2 a b) S.f (.atom (app (app (bound 0) (free x)) (free y)))) := q_Cl0 P0.pa S.ty (tx hx hy)
  have o2 : OK G (Cl0 (A2 a b) S.f (.atom (app (app (bound 0) (free x')) (free y')))) := q_Cl0 P0.pa S.ty (tx hx' hy')
  rw [at', at']
  have k : Pr G Ax (.imp (Cl0 (A2 a b) S.f (.atom (app (app (bound 0) (free x)) (free y)))) (.imp I (Cl0 (A2 a b) S.f (.atom (app (app (bound 0) (free x')) (free y')))))) :=
    cl_E rich P0.pa ⟨oI, o2⟩ S.ty (tx hx hy) fun g hg => by
      have i : Pr G Ax (.imp (.conj (Coex (A2 a b) (lett (A2 a b) g) S.f) (.atom (app (app (free g) (free x')) (free y')))) (Cl0 (A2 a b) S.f (.atom (app (app (bound 0) (free x')) (free y'))))) := cl_I P0.pa S.ty (tx hx' hy') hg
      have o3 := ok_same (G := G) P0.pa (q_lett (as := A2 a b) hg) S.ty
      have o4 : OK G (.atom (app (app (free g) (free x)) (free y))) := ⟨_, .ap (.ap (.var hg) (.var hx)) (.var hy)⟩
      show Pr G Ax (.imp (.conj (Coex (A2 a b) (lett (A2 a b) g) S.f) (.atom (app (app (free g) (free x)) (free y)))) _)
      exact line [h g hg, i]
  generalize Cl0 (A2 a b) S.f _ = A at *
  generalize Cl0 (A2 a b) S.f _ = B at *
  exact line [k]
theorem subs2_of_names [P0 : PrA (A2 a b)] (rich : Rich G) (cc : Closed Predicative G Ax) (h : Subs2N G Ax a b) (S : Rl G a b) : Subs2 Ax S := by
  have pa : Predicative a := P0.pa.1
  have pb : Predicative b := P0.pa.2.1
  constructor
  · intro w hw x y hx hy
    refine qtrace_predicative.mp ?_
    show Pr G Ax (.imp (ident' a x y) (.imp (rat x (rat w ∊S)) (rat y (rat w ∊S))))
    rw [open_swap, open_swap]
    exact xSy_step rich cc S (q_ident pa (.var hx) (.var hy)) hx hw hy hw fun g hg => qtrace_predicative.mpr ((h g hg).1 w hw hx hy)
  · intro z hz x y hx hy
    refine qtrace_predicative.mp ?_
    exact xSy_step rich cc S (I := ident' b x y) (q_ident pb (.var hx) (.var hy)) hz hx hz hy fun g hg => qtrace_predicative.mpr ((h g hg).2 z hz hx hy)
/-- Strict comprehension gives ∗13·101 at φ!(x,y) if x and y are of the same order; -/
theorem subs2N_strict (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) (e : order b = order a) {r : RedMode} {ks : List Nat} : Subs2N G (Hist G .strict r ks) a b := fun g hg => by
  have cc := hist_closed (G := G) hG .strict r ks
  constructor
  · intro w hw x y h1 h2
    refine subs_of_comp hG rich pa cc (p := .atom (app (app (free g) (bound 0)) (free w))) ⟨_, .ap (.ap (.var hg) (.idx rfl)) (.var hw)⟩ trivial ?_ h1 h2
    rw [comp_one]
    refine .ax (.inl (.mk (as := .cons a .nil) ⟨⟨predicativeA_wf _ (pa_one pa), Nat.lt_succ_self _⟩, ⟨_, .ap (.ap (.var hg) (.idx rfl)) (.var hw)⟩, ?_⟩ (pa_one pa) trivial))
    show max (max (look G g) (order a)) (look G w) ≤ max (order a) 0 + 1
    simp only [look, hg, hw]; show max (max (max (order a) (max (order b) 0) + 1) (order a)) (order b) ≤ _; omega
  · intro z hz x y h1 h2
    refine subs_of_comp hG rich pb cc (p := .atom (app (app (free g) (free z)) (bound 0))) ⟨_, .ap (.ap (.var hg) (.var hz)) (.idx rfl)⟩ trivial ?_ h1 h2
    rw [comp_one]
    refine .ax (.inl (.mk (as := .cons b .nil) ⟨⟨predicativeA_wf _ (pa_one pb), Nat.lt_succ_self _⟩, ⟨_, .ap (.ap (.var hg) (.var hz)) (.idx rfl)⟩, ?_⟩ (pa_one pb) trivial))
    show max (max (look G g) (look G z)) (order b) ≤ max (order b) 0 + 1
    simp only [look, hg, hz]; show max (max (max (order a) (max (order b) 0) + 1) (order a)) (order b) ≤ _; omega
/-- ∗12·1 at expressions gives it always. -/
theorem subs2N_red (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) : Subs2N G (Hist G c .expressions ks) a b := fun _ hg =>
  ⟨fun _ hw _ _ => expressions_subs hG rich pa k (p := .atom (app (app (free _) (bound 0)) (free _))) ⟨_, .ap (.ap (.var hg) (.idx rfl)) (.var hw)⟩ trivial,
   fun _ hz _ _ => expressions_subs hG rich pb k (p := .atom (app (app (free _) (free _)) (bound 0))) ⟨_, .ap (.ap (.var hg) (.var hz)) (.idx rfl)⟩ trivial⟩
/-- The right-hand side of ∗25·37. -/
def right37 (R S : Rl G a b) : RF := .all a (.all b (.all a (.all b (fst2 R ⋏ snd2 S ⊃ᶠ ne4 a b))))
/-- **∗25·37 from strict comprehension alone**, x and y being of the same order, as for two individuals; -/
theorem p25_37_strict (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) (e : order b = order a) {r : RedMode} {ks : List Nat} (R S : Rl G a b) :
    letI := prA2 pa pb
    Pr G (Hist G .strict r ks) (R ∩ᶜ S ≐ 𝚲 ≡ᶠ right37 R S) := by
  letI := prA2 pa pb
  haveI : Cal G (Hist G .strict r ks) (A2 a b) := cal_2_strict hG rich pa pb
  exact p25_37 R S hG (strict_symm hG rich pa) (strict_symm hG rich pb) (subs2_of_names rich (hist_closed hG _ _ _) (subs2N_strict hG rich pa pb e) S)
/-- and from ∗12·1 and ∗12·11 in every case. -/
theorem p25_37_red (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) (k2 : 2 ∈ ks) (R S : Rl G a b) :
    letI := prA2 pa pb
    Pr G (Hist G c .expressions ks) (R ∩ᶜ S ≐ 𝚲 ≡ᶠ right37 R S) := by
  letI := prA2 pa pb
  haveI : Cal G (Hist G c .expressions ks) (A2 a b) := cal_2 hG rich pa pb k k2
  exact p25_37 R S hG (expressions_symm hG rich pa k) (expressions_symm hG rich pb k) (subs2_of_names rich (hist_closed hG _ _ _) (subs2N_red hG rich pa pb k) S)

variable [P0 : PrA (A2 a b)] [E : Cal G Ax (A2 a b)] (R S : Rl G a b)
omit P0 in
theorem ok_right37 [PrA (A2 a b)] : OK G (right37 R S) := by
  have P0 : PrA (A2 a b) := inferInstance
  exact ⟨P0.pa.1, P0.pa.2.1, P0.pa.1, P0.pa.2.1, ⟨ty_fst2 R, ty_snd2 S⟩, ty_eq4⟩
omit P0 E in
/-- What it says in a structure. -/
theorem tru_right37 (σ ρ : Nat → M.D) : M.tru σ (right37 R S) ρ ↔
    ∀ x, M.S a x → ∀ y, M.S b y → ∀ z, M.S a z → ∀ w, M.S b w → R.at M σ ρ [x, y] ∧ S.at M σ ρ [z, w] → ¬ M.same a x z ∨ ¬ M.same b y w := by
  refine forall_congr' fun x => imp_congr .rfl <| forall_congr' fun y => imp_congr .rfl <| forall_congr' fun z => imp_congr .rfl <| forall_congr' fun w => imp_congr .rfl ?_
  refine (tru_imp _ _ _ _).trans (imp_congr ((tru_conj _ _ _ _).trans (and_congr ?_ ?_)) ?_)
  · exact (tru_shift σ _ w _).trans (tru_shift σ _ z _)
  · exact (tru_apply (M := M) (σ := σ) (ρ := scons w (scons z (scons x ρ))) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).trans
      (tru_apply (M := M) (σ := σ) (ρ := scons w (scons z ρ)) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩)
  · show ¬ M.tru σ (identT a (bound 3) (bound 1)) _ ∨ ¬ M.tru σ (identT b (bound 2) (bound 0)) _ ↔ _
    rw [tru_identT, tru_identT]; exact .rfl
/-- **∗25·37 needs ∗13·101 at xSy**, for x and for y: put S for R and ∸S for S. -/
theorem need_25_37 (d : Pr G Ax (S ∩ᶜ −ᶜS ≐ 𝚲 ≡ᶠ right37 S (−ᶜS))) : Subs2 Ax S := by
  have pa : Predicative a := P0.pa.1
  have pb : Predicative b := P0.pa.2.1
  have d' : Pr G Ax (right37 S (−ᶜS)) := by
    have o := ok_right37 S (−ᶜS)
    exact kl [d, p24_21 S]
  -- in a structure: x = z . y = w .⊃: xSy .⊃. zSw
  have go : ∀ (M : Str) (σ ρ : Nat → M.D), Read G Ax (A2 a b) M σ ρ → M.tru σ (right37 S (−ᶜS)) ρ → ∀ {x y z w}, M.S a x → M.S b y → M.S a z → M.S b w → M.same a x z → M.same b y w →
      S.at M σ ρ [x, y] → S.at M σ ρ [z, w] := fun M σ ρ rd t {x y z w} hx hy hz hw e1 e2 h => by
    refine Classical.byContradiction fun n => ?_
    have k := (tru_right37 S (−ᶜS) σ ρ).mp t x hx y hy z hz w hw ⟨h, (rd.neg S [z, w] ⟨hz, hw, trivial⟩).mpr n⟩
    exact k.elim (fun k => k e1) (fun k => k e2)
  have val : ∀ (M : Str) (σ ρ : Nat → M.D) (x y : Nat), M.tru σ (rat2 x y ∊S) ρ ↔ S.at M σ ρ [σ x, σ y] := fun M σ ρ x y => by
    rw [← open_swap, tru_open, tru_open]; exact .rfl
  constructor
  · intro w hw x y hx hy
    refine d_valid (d := .base (sub101 a (rat w ∊S) x y)) E.rich E.cc ⟨q_ident pa (.var hx) (.var hy), by rw [open_swap]; exact ok_at2 (tyM S) hx hw, by rw [open_swap]; exact ok_at2 (tyM S) hy hw⟩ fun M v σ m ρ => ?_
    show M.tru σ (.imp (ident' a x y) (.imp (rat x (rat w ∊S)) (rat y (rat w ∊S)))) ρ
    rw [open_swap, open_swap, tru_imp, tru_imp, val, val]
    exact fun e h => go M σ ρ (readIn v m ρ) (s_sound (fun w a => v w (.ax a)) d' σ m ρ) (m x _ hx) (m w _ hw) (m y _ hy) (m w _ hw) ((tru_identT _ _ _ _).mp e) (same_refl _) h
  · intro z hz x y hx hy
    refine d_valid (d := .base (sub101 b (rapply (under (openA (free z))) ∊S) x y)) E.rich E.cc ⟨q_ident pb (.var hx) (.var hy), ok_at2 (tyM S) hz hx, ok_at2 (tyM S) hz hy⟩ fun M v σ m ρ => ?_
    show M.tru σ (.imp (ident' b x y) (.imp (rat2 z x ∊S) (rat2 z y ∊S))) ρ
    rw [tru_imp, tru_imp, val, val]
    exact fun e h => go M σ ρ (readIn v m ρ) (s_sound (fun w a => v w (.ax a)) d' σ m ρ) (m z _ hz) (m x _ hx) (m z _ hz) (m y _ hy) (same_refl _) ((tru_identT _ _ _ _).mp e) h

/-! ## 3. The two misprints of p. 242 -/

/-- **∗25·37 as printed**, with "zRw" for "zSw", fails for every R that exists, if S is Λ̇; -/
theorem star25_37_printed : Pr G Ax (∃!ᶜ R ⊃ᶠ ∼ᶠ(R ∩ᶜ 𝚲 ≐ 𝚲 ≡ᶠ right37 R R)) := by
  have o := ok_right37 R R
  refine by_read R (by oks) fun M σ ρ rd => ?_
  rw [tru_imp, tru_neg, tru_iff, rd.ex, rd.eq, tru_right37]
  rintro ⟨l, hl, h⟩ k
  match l, hl, h with
  | [x, y], ⟨hx, hy, _⟩, h =>
    refine (k.mp ⟨rd.rcap _ _, rd.rnul, fun l hl => ⟨fun q => ((rd.cap _ _ l hl).mp q).2, fun q => (rd.nul l hl q).elim⟩⟩ x hx y hy x hx y hy ⟨h, h⟩).elim (fun k => k (same_refl _)) (fun k => k (same_refl _))
/-- so for V̇ and Λ̇ its denial is derivable. -/
theorem star25_37_refuted : Pr G Ax (∼ᶠ((𝐕 : Rl G a b) ∩ᶜ 𝚲 ≐ 𝚲 ≡ᶠ right37 (𝐕 : Rl G a b) 𝐕)) := by
  have o := ok_right37 (𝐕 : Rl G a b) 𝐕
  exact kl [star25_37_printed (𝐕 : Rl G a b), p25_52 (G := G) (Ax := Ax) (a := a) (b := b)]
/-- **∗25·412 as printed**, with "R ⋐ Q" for "S ⋐ Q", fails for every P that exists, if S is P, and Q and R are Λ̇; -/
theorem star25_412_printed : Pr G Ax (∃!ᶜ R ⊃ᶠ ∼ᶠ((𝚲 : Rl G a b) ⋐ R ⋏ (𝚲 : Rl G a b) ⋐ 𝚲 ⊃ᶠ (R −ᶜ 𝚲) ∪ᶜ (𝚲 −ᶜ R) ≐ R −ᶜ R)) := by
  refine by_read R (by oks) fun M σ ρ rd => ?_
  rw [tru_imp, tru_neg, tru_imp, tru_conj, rd.ex, rd.eq, rd.sub, rd.sub]
  rintro ⟨l, hl, h⟩ k
  have red := rd.mem R l hl h
  have n : ∀ l, M.Ls (A2 a b) l → ¬ (𝚲 : Rl G a b).at M σ ρ l := rd.nul
  have k := (k (by grind [rd.rnul])).2.2 l hl
  rw [rd.cup _ _ l hl, rd.cap _ _ l hl, rd.cap _ _ l hl, rd.cap _ _ l hl, rd.neg _ l hl, rd.neg _ l hl] at k
  have := n l hl
  grind
/-- so for V̇ and Λ̇ its denial is derivable. -/
theorem star25_412_refuted : Pr G Ax (∼ᶠ((𝚲 : Rl G a b) ⋐ 𝐕 ⋏ (𝚲 : Rl G a b) ⋐ 𝚲 ⊃ᶠ ((𝐕 : Rl G a b) −ᶜ 𝚲) ∪ᶜ (𝚲 −ᶜ 𝐕) ≐ 𝐕 −ᶜ 𝐕)) :=
  kl [star25_412_printed (𝐕 : Rl G a b), p25_52 (G := G) (Ax := Ax) (a := a) (b := b)]
end Pairs
end M3

#print axioms M3.cal_2_order
#print axioms M3.f25_102
#print axioms M3.f25_103
#print axioms M3.f25_14
#print axioms M3.f25_141
#print axioms M3.f25_17
#print axioms M3.f25_33
#print axioms M3.f25_34
#print axioms M3.f25_38
#print axioms M3.f25_412
#print axioms M3.f25_42
#print axioms M3.f25_46
#print axioms M3.f25_49
#print axioms M3.f25_495
#print axioms M3.f25_57
#print axioms M3.f25_571
#print axioms M3.f25_62
#print axioms M3.need_25_313
#print axioms M3.star25_not_free
#print axioms M3.xSy_step
#print axioms M3.subs2_of_names
#print axioms M3.subs2N_strict
#print axioms M3.subs2N_red
#print axioms M3.p25_37_strict
#print axioms M3.p25_37_red
#print axioms M3.ok_right37
#print axioms M3.tru_right37
#print axioms M3.need_25_37
#print axioms M3.star25_37_printed
#print axioms M3.star25_37_refuted
#print axioms M3.star25_412_printed
#print axioms M3.star25_412_refuted
