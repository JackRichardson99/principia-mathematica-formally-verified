import Research.M3.Star23Premisses
import Research.M3.Star23Symbols
/-
CC-167 · What must not be derivable in the calculus of relations.
Experimental, AI-drafted, provisional. Codex's reviews of December 2026 read part of this round's records and Lean text, without running Lean; nothing here is independently verified.

Every test holds whatever comprehension and reducibility are assumed, of those treated here (`Hist G c r ks`, for all c, r
and ks). The structure is `Tagged`, in which every condition is the extension of a function of each order. So these forms fail
for reasons of logic, and not for want of ∗12·11.

  `star23_81_printed`     ∗23·81 as the page has it: R ⋐ S .≡. ∸R ⋐ ∸S
  `star23_81_refuted`     its denial is derivable, for one R and one S
  `reversed_at`           xRy .⊃. yRx
  `reversed_all`          xRy .⊃ₓ,ᵧ. yRx, which would be ∗23·42 with the second pair of arguments reversed
  `reversed_typed`        with x, y of different types the reversed form is not even significant
  `rel_scope_matters`     [R] . ∼fR .⊃. ∼{[R] . fR}
  `captured_is_wrong`     ∗21·01 with ψ not moved past the new variable φ makes (P) . xPy derivable; done properly, it is not
  `rel_not_extensional`   φ(x,y) ≡ₓ,ᵧ ψ(x,y) .⊃: F(φ!(x̂,ŷ)) ≡ F(ψ!(x̂,ŷ))
  `coextensive_not_equal` φ(x,y) ≡ₓ,ᵧ ψ(x,y) .⊃. x̂ŷφ(x,y) = x̂ŷψ(x,y), without ∗12·11
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {M : Str}
local notation "Pr" => QTrace Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. Two relations of individuals with given extensions -/

/-- "z(x,y)", z a function name of two arguments. -/
abbrev relF (z : Nat) : RF := .atom (app (app (free z) (bound 1)) (bound 0))
def rho : Nat → TObj := fun _ => ⟨.ind, true⟩
theorem tag2 (n : Nat) (s : Bool) (P : Bool → Bool → Prop) (x y : Bool) :
    Tagged.tr (Tagged.app (Tagged.app ⟨two .ind .ind n, (s, (P : TA (A2 .ind .ind)))⟩ ⟨.ind, x⟩) ⟨.ind, y⟩) ↔ P x y :=
  iff_of_eq (congrArg Tagged.tr ((congrArg (fun t => Tagged.app t ⟨.ind, y⟩) (tagApp_eq (a := .ind) (r := .cons .ind .nil) (n := n) s P x)).trans (tagApp_eq (a := .ind) (r := .nil) (n := n) s (P x : TA (.cons .ind .nil)) y)))
theorem tagged_base (G : RCtx) : ∃ σ, Tagged.Mod G σ := ⟨fun i => match G i with | some a => ⟨a, td_default a⟩ | none => ⟨.ind, true⟩, fun i a e => ⟨td_default a, by simp [e]⟩⟩
/-- f and g have the extensions P and Q; then "x f̂ y" has the extension P, whatever scope the relation has. -/
theorem two_relations {f g n : Nat} (hf : G f = some (two .ind .ind n)) (hg : G g = some (two .ind .ind n)) (ne : f ≠ g) (P Q : Bool → Bool → Prop) :
    ∃ σ, Tagged.Mod G σ ∧ (∀ ρ x y, Tagged.tru σ (inR .ind .ind (relF f)) (scons ⟨.ind, y⟩ (scons ⟨.ind, x⟩ ρ)) ↔ P x y) ∧
      ∀ ρ x y, Tagged.tru σ (inR .ind .ind (relF g)) (scons ⟨.ind, y⟩ (scons ⟨.ind, x⟩ ρ)) ↔ Q x y := by
  obtain ⟨σ₀, m0⟩ := tagged_base G
  have m := mod_update (mod_update m0 hf (v := (⟨two .ind .ind n, (false, (P : TA (A2 .ind .ind)))⟩ : TObj)) ⟨_, rfl⟩) hg (v := (⟨two .ind .ind n, (false, (Q : TA (A2 .ind .ind)))⟩ : TObj)) ⟨_, rfl⟩
  obtain ⟨σ, m, sf, sg⟩ : ∃ σ : Nat → TObj, Tagged.Mod G σ ∧ σ f = ⟨two .ind .ind n, (false, (P : TA (A2 .ind .ind)))⟩ ∧ σ g = ⟨two .ind .ind n, (false, (Q : TA (A2 .ind .ind)))⟩ := ⟨_, m, by simp [ne], by simp⟩
  have go : ∀ (z : Nat) (R : Bool → Bool → Prop), σ z = ⟨two .ind .ind n, (false, (R : TA (A2 .ind .ind)))⟩ → ∀ ρ x y, Tagged.tru σ (inR .ind .ind (relF z)) (scons ⟨.ind, y⟩ (scons ⟨.ind, x⟩ ρ)) ↔ R x y := fun z R e ρ x y => by
    have l : Tagged.Ls (A2 .ind .ind) [⟨.ind, x⟩, ⟨.ind, y⟩] := ⟨⟨x, rfl⟩, ⟨y, rfl⟩, trivial⟩
    obtain ⟨u, hu⟩ := tagged_curry (A2 .ind .ind) (Tagged.tru σ (relF z)) ρ
    refine (in_iff l (ρ := ρ) (ψ := relF z) ⟨_, ⟨(false, u), rfl⟩, hu _ false⟩).trans ?_
    show Tagged.tr (Tagged.app (Tagged.app (σ z) ⟨.ind, x⟩) ⟨.ind, y⟩) ↔ _
    rw [e]; exact tag2 n false R x y
  exact ⟨σ, m, go f P sf, go g Q sg⟩
/-- What R ⋐ S says there. -/
theorem sub_reads {σ ρ : Nat → TObj} {p q : RF} {P Q : Bool → Bool → Prop} (hp : ∀ x y, Tagged.tru σ p (scons ⟨.ind, y⟩ (scons ⟨.ind, x⟩ ρ)) ↔ P x y) (hq : ∀ x y, Tagged.tru σ q (scons ⟨.ind, y⟩ (scons ⟨.ind, x⟩ ρ)) ↔ Q x y) :
    Tagged.tru σ (allN (A2 .ind .ind) (.imp p q)) ρ ↔ ∀ x y, P x y → Q x y := by
  constructor
  · exact fun h x y k => (hq x y).mp ((tru_imp _ _ _ _).mp (h ⟨.ind, x⟩ ⟨x, rfl⟩ ⟨.ind, y⟩ ⟨y, rfl⟩) ((hp x y).mpr k))
  · rintro h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact (tru_imp _ _ _ _).mpr fun k => (hq x y).mpr (h x y ((hp x y).mp k))

/-! ## 2. ∗23·81 as printed -/

section Letters
variable {f g n : Nat} (hf : G f = some (two .ind .ind n)) (hg : G g = some (two .ind .ind n)) (ne : f ≠ g) (c : CompMode) (r : RedMode) (ks : List Nat)
include hf hg ne
/-- **∗23·81 as printed is no theorem**: R ⋐ S does not give ∸R ⋐ ∸S. Let R be empty and S not. -/
theorem star23_81_printed : ¬ HTrace G (Hist G c r ks) (.iff (SubR .ind .ind (relF f) (relF g)) (SubR .ind .ind (negR .ind .ind (relF f)) (negR .ind .ind (relF g)))) := fun d => by
  have v := s_sound (tagged_all c r ks) (qtrace_predicative.mpr d)
  obtain ⟨σ, m, hF, hH⟩ := two_relations hf hg ne (fun _ _ => False) (fun _ _ => True)
  have neg : ∀ (z : Nat) (P : Bool → Bool → Prop), (∀ ρ x y, Tagged.tru σ (inR .ind .ind (relF z)) (scons ⟨.ind, y⟩ (scons ⟨.ind, x⟩ ρ)) ↔ P x y) →
      ∀ x y, Tagged.tru σ (inR .ind .ind (negR .ind .ind (relF z))) (scons ⟨.ind, y⟩ (scons ⟨.ind, x⟩ rho)) ↔ ¬ P x y := fun z P h x y => by
    have l : Tagged.Ls (A2 .ind .ind) [⟨.ind, x⟩, ⟨.ind, y⟩] := ⟨⟨x, rfl⟩, ⟨y, rfl⟩, trivial⟩
    obtain ⟨u, hu⟩ := tagged_curry (A2 .ind .ind) (Tagged.tru σ (negR .ind .ind (relF z))) rho
    exact (in_iff l (ρ := rho) (ψ := negR .ind .ind (relF z)) ⟨_, ⟨(false, u), rfl⟩, hu _ false⟩).trans (not_congr (h rho x y))
  have h := (tru_iff _ _ _ _).mp (v σ m rho)
  have a := (sub_reads (hF rho) (hH rho)).mpr fun _ _ => False.elim
  exact (sub_reads (neg f _ hF) (neg g _ hH)).mp (h.mp a) true true id trivial

/-! ## 3. The arguments reversed -/

/-- Nor xRy .⊃ₓ,ᵧ. yRx. -/
theorem reversed_all : ¬ HTrace G (Hist G c r ks) (allN (A2 .ind .ind) (.imp (inR .ind .ind (relF f)) (turn (inR .ind .ind (relF f))))) := fun d => by
  have v := s_sound (tagged_all c r ks) (qtrace_predicative.mpr d)
  obtain ⟨σ, m, hF, _⟩ := two_relations hf hg ne (fun x y => x = true ∧ y = false) (fun _ _ => True)
  have t : ∀ x y, Tagged.tru σ (turn (inR .ind .ind (relF f))) (scons ⟨.ind, y⟩ (scons ⟨.ind, x⟩ rho)) ↔ (y = true ∧ x = false) := fun x y =>
    (tru_apply (M := Tagged) (σ := σ) (ρ := scons ⟨.ind, x⟩ (scons ⟨.ind, y⟩ rho)) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).trans (hF rho y x)
  have h := (sub_reads (hF rho) t).mp (v σ m rho) true false ⟨rfl, rfl⟩
  exact Bool.false_ne_true h.1
end Letters
/-- xRy .⊃. yRx, for names x and y. -/
theorem reversed_at {f n x y : Nat} (hf : G f = some (two .ind .ind n)) (hx : G x = some .ind) (hy : G y = some .ind) (ne : x ≠ y) (c : CompMode) (r : RedMode) (ks : List Nat) :
    ¬ HTrace G (Hist G c r ks) (.imp (rat2 x y (inR .ind .ind (relF f))) (rat2 y x (inR .ind .ind (relF f)))) := fun d => by
  have v := s_sound (tagged_all c r ks) (qtrace_predicative.mpr d)
  let P : Bool → Bool → Prop := fun x y => x = true ∧ y = false
  obtain ⟨σ₀, m0⟩ := tagged_base G
  have m := mod_update (mod_update (mod_update m0 hf (v := (⟨two .ind .ind n, (false, (P : TA (A2 .ind .ind)))⟩ : TObj)) ⟨_, rfl⟩) hx (v := (⟨.ind, true⟩ : TObj)) ⟨true, rfl⟩) hy (v := (⟨.ind, false⟩ : TObj)) ⟨false, rfl⟩
  have n1 : f ≠ x := fun e => by rw [e, hx] at hf; cases hf
  have n2 : f ≠ y := fun e => by rw [e, hy] at hf; cases hf
  obtain ⟨σ, m, sf, sx, sy⟩ : ∃ σ : Nat → TObj, Tagged.Mod G σ ∧ σ f = ⟨two .ind .ind n, (false, (P : TA (A2 .ind .ind)))⟩ ∧ σ x = ⟨.ind, true⟩ ∧ σ y = ⟨.ind, false⟩ := ⟨_, m, by simp [n1, n2], by simp [ne], by simp⟩
  have go : ∀ (u w : Nat) (s t : Bool), σ u = ⟨.ind, s⟩ → σ w = ⟨.ind, t⟩ → (Tagged.tru σ (rat2 u w (inR .ind .ind (relF f))) rho ↔ P s t) := fun u w s t eu ew => by
    have l : Tagged.Ls (A2 .ind .ind) [⟨.ind, s⟩, ⟨.ind, t⟩] := ⟨⟨s, rfl⟩, ⟨t, rfl⟩, trivial⟩
    obtain ⟨k, hk⟩ := tagged_curry (A2 .ind .ind) (Tagged.tru σ (relF f)) rho
    have s1 : Tagged.tru σ (rat2 u w (inR .ind .ind (relF f))) rho ↔ Tagged.tru σ (inR .ind .ind (relF f)) (scons (σ w) (scons (σ u) rho)) :=
      (tru_apply (M := Tagged) (σ := σ) (ρ := scons (σ w) rho) ⟨fun _ => rfl, fun i => by cases i <;> rfl⟩).trans (tru_apply (M := Tagged) (σ := σ) (ρ := scons (σ w) (scons (σ u) rho)) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩)
    rw [eu, ew] at s1
    refine s1.trans ((in_iff l (ρ := rho) (ψ := relF f) ⟨_, ⟨(false, k), rfl⟩, hk _ false⟩).trans ?_)
    show Tagged.tr (Tagged.app (Tagged.app (σ f) ⟨.ind, s⟩) ⟨.ind, t⟩) ↔ _
    rw [sf]; exact tag2 n false P s t
  have h := (tru_imp _ _ _ _).mp (v σ m rho) ((go x y true false sx sy).mpr ⟨rfl, rfl⟩)
  exact Bool.false_ne_true ((go y x false true sy sx).mp h).1
/-- **If x and y are of different types, "yRx" is not significant** where "xRy" is. -/
theorem reversed_typed {a b : RTy} (ne : a ≠ b) {f n : Nat} (hf : G f = some (two a b n)) (pa : Predicative a) (pb : Predicative b) :
    TY G (rpush b (rpush a rnil)) (inR a b (relF f)) ∧ ¬ TY G (rpush b (rpush a rnil)) (turn (relF f)) := by
  refine ⟨(xRy_typed_iff pa pb).mpr ⟨_, .ap (.ap (.var hf) (.idx rfl)) (.idx rfl)⟩, ?_⟩
  rintro ⟨_, h⟩
  have h : RHas G (rpush b (rpush a rnil)) (app (app (free f) (bound 0)) (bound 1)) _ := h
  cases h with
  | ap h k => cases h with
    | ap h k' => cases h with
      | var e =>
        rw [hf] at e; cases e
        cases k with | idx e => exact ne (by cases e; rfl)

/-! ## 4. The scope of a relation -/

/-- **The scope of a relation matters** under ∼, for a function F of relations that is not extensional: [R] . ∼FR does not give
    ∼{[R] . FR}. The same as `class_scope_matters`, for two arguments. No reducibility helps. -/
theorem rel_scope_matters {F g n : Nat} (hF : G F = some (one (cl (A2 .ind .ind)) 2)) (_hg : G g = some (two .ind .ind n)) (c : CompMode) (r : RedMode) (ks : List Nat) :
    let f : CF := .base (.atom (app (free F) (bound 0)))
    ¬ CThm G (Hist G c r ks) (.imp (.cls (A2 .ind .ind) (.base (relF g)) (.neg f)) (.neg (.cls (A2 .ind .ind) (.base (relF g)) f))) := by
  intro f d
  obtain ⟨σ₀, m0⟩ := tagged_base G
  let e : TA (.cons (cl (A2 .ind .ind)) .nil) := fun p : Bool × TA (A2 .ind .ind) => (p.1 = true : Prop)
  let FF : TObj := ⟨one (cl (A2 .ind .ind)) 2, (false, e)⟩
  obtain ⟨σ, m, sF⟩ : ∃ σ, Tagged.Mod G σ ∧ σ F = FF := ⟨_, mod_update m0 hF ⟨_, (rfl : FF = _)⟩, ite_eq_left rfl⟩
  have h := (c_imp _ _ _ _).mp (c_sound (M := Tagged) d (tagged_all c r ks) m rho)
  obtain ⟨u, hu⟩ := tagged_curry (A2 .ind .ind) (Tagged.tru σ (relF g)) rho
  have val : ∀ t : Bool, Tagged.tr (Tagged.app FF ⟨cl (A2 .ind .ind), (t, u)⟩) ↔ t = true := fun t =>
    iff_of_eq (congrArg Tagged.tr (tagApp_eq (a := cl (A2 .ind .ind)) (r := .nil) false e (t, u)))
  refine h ⟨_, ⟨(false, u), rfl⟩, hu _ false, fun t => ?_⟩ ⟨_, ⟨(true, u), rfl⟩, hu _ true, ?_⟩
  · have t : Tagged.tr (Tagged.app (σ F) ⟨cl (A2 .ind .ind), (false, u)⟩) := t
    rw [sF] at t; exact Bool.false_ne_true ((val false).mp t)
  · show Tagged.tr (Tagged.app (σ F) ⟨cl (A2 .ind .ind), (true, u)⟩)
    rw [sF]; exact (val true).mpr rfl

/-! ## 5. A captured variable -/

/-- "xPy" under "(x,y) : (P)", freed of the relation by ∗21·01; P is bound 0 there, and ψ is moved past φ if `moved`. -/
abbrev xPy (moved : Bool) : RF :=
  .ex (cl (A2 .ind .ind)) (.conj (.all .ind (.all .ind (.iff (.atom (app (app (bound 2) (bound 1)) (bound 0)))
    (if moved then lift2 (.atom (app (app (bound 2) (bound 1)) (bound 0))) else .atom (app (app (bound 2) (bound 1)) (bound 0)))))) (.atom (app (app (bound 0) (bound 3)) (bound 2))))
/-- **A captured variable changes the meaning.** Properly eliminated, "(x,y) : (P) . xPy" is no theorem, whatever is assumed. If the P of
    ψ is caught by the φ that ∗21·01 brings in, it becomes one, already with strict comprehension alone. -/
theorem captured_is_wrong (hG : WFC G) (rich : Rich G) :
    (xPy true = ClR .ind .ind (.atom (app (app (bound 2) (bound 1)) (bound 0))) (.atom (app (app (bound 0) (bound 3)) (bound 2)))) ∧
    (∀ c r ks, ¬ HTrace G (Hist G c r ks) (.all .ind (.all .ind (.all (cl (A2 .ind .ind)) (xPy true))))) ∧
    ∀ r ks, HTrace G (Hist G .strict r ks) (.all .ind (.all .ind (.all (cl (A2 .ind .ind)) (xPy false)))) := by
  refine ⟨rfl, fun c r ks d => ?_, fun r ks => ?_⟩
  · obtain ⟨σ, m⟩ := tagged_base G
    have v := s_sound (tagged_all c r ks) (qtrace_predicative.mpr d) σ m rho
    let em : TA (A2 .ind .ind) := fun _ _ => False
    let E : TObj := ⟨cl (A2 .ind .ind), (false, em)⟩
    obtain ⟨φ, ⟨⟨s, w⟩, rfl⟩, k⟩ := v ⟨.ind, true⟩ ⟨true, rfl⟩ ⟨.ind, true⟩ ⟨true, rfl⟩ E ⟨_, rfl⟩
    have k := (tru_conj _ _ _ _).mp k
    have k1 := (tru_iff _ _ _ _).mp (k.1 ⟨.ind, true⟩ ⟨true, rfl⟩ ⟨.ind, true⟩ ⟨true, rfl⟩)
    have k3 := k1.mp k.2
    exact (tag2 1 false (fun _ _ => False) true true).mp k3
  · have cc := hist_closed (G := G) hG .strict r ks
    have q : PredicativeA (A2 .ind .ind) := pa2 trivial trivial
    have pc := cl_pred q
    refine qtrace_predicative.mp ?_
    have at1 : ∀ B : RCtx, TY G (rpush .ind (rpush .ind (rpush (cl (A2 .ind .ind)) B))) (.atom (app (app (bound 2) (bound 1)) (bound 0))) := fun B => ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩
    have o : CTyped G rnil (.base (.all .ind (.all .ind (.all (cl (A2 .ind .ind)) (xPy false))))) :=
      ⟨trivial, trivial, pc, pc, ⟨trivial, trivial, ⟨at1 _, at1 _⟩, at1 _, at1 _⟩, ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩⟩
    refine qtrace_predicative.mpr (c_valid rich cc o fun M v σ m ρ => ?_)
    obtain ⟨c, d⟩ := bool_sem rich q (bool_strict q) v m
    intro x sx y sy P sP
    obtain ⟨P', sP', e'⟩ := d P sP
    obtain ⟨u, su, e⟩ := c P P' sP sP'
    obtain ⟨k, sk, ek⟩ := d u su
    refine ⟨k, sk, (tru_conj _ _ _ _).mpr ⟨fun _ _ _ _ => (tru_iff _ _ _ _).mpr .rfl, ?_⟩⟩
    have l : M.Ls (A2 .ind .ind) [x, y] := ⟨sx, sy, trivial⟩
    exact (ek _ l).mp fun t => by have t := (e _ l).mpr t; exact (e' _ l).mpr t.2 t.1

/-! ## 6. Extensionality without a licence -/

/-- "φ(x,y) .≡ₓ,ᵧ. ψ(x,y) .⊃. Fφ ≡ Fψ". -/
abbrev extR (f g F : Nat) : RF := .imp (CoexR .ind .ind (relF f) (relF g)) (.iff (.atom (app (free F) (free f))) (.atom (app (free F) (free g))))
/-- **Functions of functions of two arguments are not extensional.** PM do not say that they are. What ∗21 and ∗23 have in its place is
    f{x̂ŷφ(x,y)}, which is extensional in φ by the form of ∗21·01 (∗21·11). -/
theorem rel_not_extensional {f g F n k : Nat} (hf : G f = some (two .ind .ind n)) (hg : G g = some (two .ind .ind n)) (hF : G F = some (one (two .ind .ind n) k)) (ne : f ≠ g)
    (c : CompMode) (r : RedMode) (ks : List Nat) : ¬ HTrace G (Hist G c r ks) (extR f g F) := fun d => by
  have v := s_sound (tagged_all c r ks) (qtrace_predicative.mpr d)
  let e2 : TA (.cons (two .ind .ind n) .nil) := fun p : Bool × TA (A2 .ind .ind) => (p.1 = true : Prop)
  let t : TA (A2 .ind .ind) := fun _ _ => True
  obtain ⟨σ₀, m0⟩ := tagged_base G
  have m := mod_update (mod_update (mod_update m0 hf (v := (⟨two .ind .ind n, (true, t)⟩ : TObj)) ⟨_, rfl⟩) hg (v := (⟨two .ind .ind n, (false, t)⟩ : TObj)) ⟨_, rfl⟩) hF (v := (⟨one (two .ind .ind n) k, (false, e2)⟩ : TObj)) ⟨_, rfl⟩
  have n1 : f ≠ F := fun e => by
    rw [e, hF] at hf
    have := congrArg (fun o : Option RTy => match o with | some (.pred (.cons .ind _) _) => true | _ => false) hf
    exact Bool.false_ne_true this
  have n2 : g ≠ F := fun e => by
    rw [e, hF] at hg
    have := congrArg (fun o : Option RTy => match o with | some (.pred (.cons .ind _) _) => true | _ => false) hg
    exact Bool.false_ne_true this
  obtain ⟨σ, m, sf, sg, sF⟩ : ∃ σ : Nat → TObj, Tagged.Mod G σ ∧ σ f = ⟨two .ind .ind n, (true, t)⟩ ∧ σ g = ⟨two .ind .ind n, (false, t)⟩ ∧ σ F = ⟨one (two .ind .ind n) k, (false, e2)⟩ := ⟨_, m, by simp [n1, ne], by simp [n2], by simp⟩
  have h := (tru_iff _ _ _ _).mp ((tru_imp _ _ _ _).mp (v σ m rho) (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    refine (tru_iff _ _ _ _).mpr ?_
    show Tagged.tr (Tagged.app (Tagged.app (σ f) ⟨.ind, x⟩) ⟨.ind, y⟩) ↔ Tagged.tr (Tagged.app (Tagged.app (σ g) ⟨.ind, x⟩) ⟨.ind, y⟩)
    rw [sf, sg]; exact (tag2 n true (fun _ _ => True) x y).trans (tag2 n false (fun _ _ => True) x y).symm))
  have h : Tagged.tr (Tagged.app (σ F) (σ f)) ↔ Tagged.tr (Tagged.app (σ F) (σ g)) := h
  rw [sf, sg, sF] at h
  have val : ∀ s : Bool, Tagged.tr (Tagged.app ⟨one (two .ind .ind n) k, (false, e2)⟩ ⟨two .ind .ind n, (s, t)⟩) ↔ s = true := fun s =>
    iff_of_eq (congrArg Tagged.tr (tagApp_eq (a := two .ind .ind n) (r := .nil) false e2 (s, t)))
  exact Bool.false_ne_true ((val false).mp (h.mp ((val true).mpr rfl)))
/-- **Coextensive functions do not give one relation without ∗12·11**: ∗21·15 is not free, though its hypothesis is as strong as can be. Here both
    functions are the same letter, of order 2 or more. ∗12·1 and comprehension do not help. -/
theorem coextensive_not_equal (hG : WFC G) (rich : Rich G) {c : CompMode} {r : RedMode} {ks : List Nat} (l : ∀ i ∈ ks, i ≤ 1) {y n : Nat} (hy : G y = some (two .ind .ind n)) (hn : 2 ≤ n) :
    ¬ CThm G (Hist G c r ks) (.imp (.base (CoexR .ind .ind (relF y) (relF y))) (eqC (A2 .ind .ind) (relF y) (relF y))) := fun d => by
  have t : TY G (rpush .ind (rpush .ind rnil)) (relF y) := ⟨_, .ap (.ap (.var hy) (.idx rfl)) (.idx rfl)⟩
  exact arity_survives (k := 1) hG rich l hy hn ((red_lett (A2 .ind .ind) y).mp ((need_red rich (hist_closed hG _ _ _) (as := A2 .ind .ind) (pa2 trivial trivial) (ψ := relF y) t).2.1 d))

/-! ## 7. ∗23·81 as printed can be refuted -/

/-- **∼{R ⋐ S .≡. ∸R ⋐ ∸S} is derivable**, by strict comprehension alone, for R = x̂ŷ(P!(x,y) . ∼P!(x,y)) and S = x̂ŷ∼(P!(x,y) . ∼P!(x,y)). So the printed
    ∗23·81, taken as an axiom scheme, would make the calculus contradictory. -/
theorem star23_81_refuted (hG : WFC G) (rich : Rich G) {y : Nat} (hy : G y = some (cl (A2 .ind .ind))) {r : RedMode} {ks : List Nat} :
    let ψ : RF := .conj (relF y) (.neg (relF y))
    HTrace G (Hist G .strict r ks) (.neg (.iff (SubR .ind .ind ψ (.neg ψ)) (SubR .ind .ind (negR .ind .ind ψ) (negR .ind .ind (.neg ψ))))) := by
  intro ψ
  have cc := hist_closed (G := G) hG .strict r ks
  have q : PredicativeA (A2 .ind .ind) := pa2 trivial trivial
  have ta : TY G (rpush .ind (rpush .ind rnil)) (relF y) := ⟨_, .ap (.ap (.var hy) (.idx rfl)) (.idx rfl)⟩
  have t : TY G (pushN (A2 .ind .ind) rnil) ψ := ⟨ta, ta⟩
  have t' : TY G (pushN (A2 .ind .ind) rnil) (.neg ψ) := t
  have o1 := ok_sub (G := G) q t t'
  have o2 := ok_sub (G := G) q (ty_neg q t) (ty_neg q t')
  have bo : BoolAt G (Hist G .strict r ks) (A2 .ind .ind) := bool_strict q
  have o : CTyped G rnil (.base (.neg (.iff (SubR .ind .ind ψ (.neg ψ)) (SubR .ind .ind (negR .ind .ind ψ) (negR .ind .ind (.neg ψ)))))) := ⟨⟨o1, o2⟩, o2, o1⟩
  refine c_valid (c := .base _) rich cc o fun M v σ m ρ => ?_
  obtain ⟨x, _, hx⟩ := rich .ind trivial 0
  have l : M.Ls (A2 .ind .ind) [σ x, σ x] := ⟨m x _ hx, m x _ hx, trivial⟩
  obtain ⟨c, d⟩ := bool_sem rich q bo v m
  obtain ⟨g', sg', e'⟩ := d (σ y) (m y _ hy)
  obtain ⟨u, su, e⟩ := c (σ y) g' (m y _ hy) sg'
  obtain ⟨k, sk, ek⟩ := d u su
  have eψ : M.agS (A2 .ind .ind) (M.tru σ ψ) u ρ := (agS_args _ _ _).mpr fun l' hl => by
    refine (tru_conj _ _ _ _).trans (Iff.trans ?_ (e l' hl))
    have a := tru_lett (A2 .ind .ind) σ ρ y hl
    exact and_congr a ((not_congr a).trans (e' l' hl))
  have eχ : M.agS (A2 .ind .ind) (M.tru σ (.neg ψ)) k ρ := (agS_args _ _ _).mpr fun l' hl => (not_congr ((agS_args _ _ _).mp eψ l' hl)).trans (ek l' hl)
  have no : ¬ M.tru σ ψ (pushL [σ x, σ x] ρ) := fun h => by have h := (tru_conj _ _ _ _).mp h; exact h.2 h.1
  have iψ := in_iff l (σ := σ) (ρ := ρ) (ψ := ψ) ⟨u, su, eψ⟩
  have iχ := in_iff l (σ := σ) (ρ := ρ) (ψ := .neg ψ) ⟨k, sk, eχ⟩
  -- the relations −R and −S have functions too
  obtain ⟨r1, s1, f1⟩ := red_sem (red_neg rich cc q bo t) v m ρ
  obtain ⟨r2, s2, f2⟩ := red_sem (red_neg rich cc q bo t') v m ρ
  have jψ := in_iff l (σ := σ) (ρ := ρ) (ψ := negM (A2 .ind .ind) ψ) ⟨r1, s1, f1⟩
  have jχ := in_iff l (σ := σ) (ρ := ρ) (ψ := negM (A2 .ind .ind) (.neg ψ)) ⟨r2, s2, f2⟩
  show ¬ M.tru σ (.iff _ _) ρ
  intro h
  have h := (tru_iff _ _ _ _).mp h
  have first : M.tru σ (SubR .ind .ind ψ (.neg ψ)) ρ := (tru_allN (A2 .ind .ind) ρ).mpr ((allS_list _ _).mpr fun l' hl => (tru_imp _ _ _ _).mpr fun a => by
    have a := (in_iff hl (σ := σ) (ρ := ρ) (ψ := ψ) ⟨u, su, eψ⟩).mp a
    have a := (tru_conj _ _ _ _).mp a
    exact absurd a.1 a.2)
  have second := (tru_imp _ _ _ _).mp ((allS_list (A2 .ind .ind) ρ).mp ((tru_allN (M := M) (σ := σ) (p := .imp (inC (A2 .ind .ind) (negM (A2 .ind .ind) ψ)) (inC (A2 .ind .ind) (negM (A2 .ind .ind) (.neg ψ)))) (A2 .ind .ind) ρ).mp (h.mp first)) _ l)
  exact jχ.mp (second (jψ.mpr fun a => no (iψ.mp a))) (iχ.mpr no)
end M3

#print axioms M3.tag2
#print axioms M3.tagged_base
#print axioms M3.two_relations
#print axioms M3.sub_reads
#print axioms M3.star23_81_printed
#print axioms M3.reversed_all
#print axioms M3.reversed_at
#print axioms M3.reversed_typed
#print axioms M3.rel_scope_matters
#print axioms M3.captured_is_wrong
#print axioms M3.rel_not_extensional
#print axioms M3.coextensive_not_equal
#print axioms M3.star23_81_refuted
