import Research.M3.Historical
/-
CC-078 · A structure in which coextensive functions differ.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

All earlier models of M3 take a function to be its extension, so all validate
  (x) : f x ≡ g x  .⊃.  F f ≡ F g .                                (`extF`)
Here a function is an extension *with a mark*, and F may ask for the mark. The
structure validates comprehension at every order and for every expression, hence
every theory considered (`tagged_all`), and not (`extF`) (`ext_not_derivable`).

So neither comprehension nor reducibility, at whatever arity and reading, makes
functions of functions extensional. This answers question 7 of CC-065. It agrees
with PM's own statement that functions of functions need not be extensional
(Introduction, ch. III; ∗20). The structure and its semantics are defined
separately from the earlier models; it is still our own construction, not an
external check.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}

mutual
def TD : RTy → Type
  | .ind => Bool
  | .pred as _ => Bool × TA as
def TA : Args → Type
  | .nil => Prop
  | .cons a r => TD a → TA r
end
def ta_default : ∀ as, TA as
  | .nil => False
  | .cons _ r => fun _ => ta_default r
def td_default : ∀ a, TD a
  | .ind => true
  | .pred as _ => (false, ta_default as)

/-- Objects carry their type. -/
abbrev TObj : Type := Σ a : RTy, TD a
open Classical in
noncomputable def tagApp : TObj → TObj → TObj
  | ⟨.pred (.cons a r) n, (t, f)⟩, ⟨b, v⟩ => if h : b = a then ⟨.pred r n, (t, f (h ▸ v))⟩ else ⟨.ind, true⟩
  | _, _ => ⟨.ind, true⟩
def tagTrue : TObj → Prop
  | ⟨.pred .nil _, (_, p)⟩ => p
  | _ => False
noncomputable def Tagged : Str := ⟨TObj, tagApp, tagTrue, fun a d => ∃ v, d = ⟨a, v⟩, ⟨.ind, true⟩⟩

/-- No domain is empty: the structure is not a trivial one. -/
theorem tagged_inhabited (a : RTy) : ∃ d, Tagged.S a d := ⟨_, td_default a, rfl⟩
theorem tagApp_eq {a : RTy} {r : Args} {n : Nat} (t : Bool) (f : TA (.cons a r)) (v : TD a) :
    tagApp ⟨.pred (.cons a r) n, (t, f)⟩ ⟨a, v⟩ = ⟨.pred r n, (t, (f : TD a → TA r) v)⟩ := by simp [tagApp]
/-- Domains are closed under application. -/
theorem tagged_closed {a : RTy} {r : Args} {n : Nat} {f v : TObj} (hf : Tagged.S (.pred (.cons a r) n) f) (hv : Tagged.S a v) : Tagged.S (.pred r n) (tagApp f v) := by
  obtain ⟨⟨t, f⟩, rfl⟩ := hf; obtain ⟨v, rfl⟩ := hv; exact ⟨_, tagApp_eq t f v⟩

/-- Every condition whatever is the extension of a function of each order. -/
theorem tagged_curry : ∀ (as : Args) (P : (Nat → TObj) → Prop) (ρ : Nat → TObj), ∃ g : TA as, ∀ n t, Tagged.agS as P ⟨.pred as n, (t, g)⟩ ρ
  | .nil, P, ρ => ⟨P ρ, fun _ _ => Iff.rfl⟩
  | .cons a r, P, ρ => by
    let g : TD a → TA r := fun v => (tagged_curry r P (scons ⟨a, v⟩ ρ)).choose
    refine ⟨g, fun n t v hv => ?_⟩
    obtain ⟨v, rfl⟩ := hv
    show Tagged.agS r P (tagApp ⟨.pred (.cons a r) n, (t, g)⟩ ⟨a, v⟩) _
    rw [show tagApp ⟨.pred (.cons a r) n, (t, g)⟩ ⟨a, v⟩ = ⟨.pred r n, (t, g v)⟩ from tagApp_eq (r := r) t g v]
    exact (tagged_curry r P (scons ⟨a, v⟩ ρ)).choose_spec n t
theorem tagged_comp (as : Args) (n : Nat) (p : RF) : Tagged.Valid G (compN as n p) := fun σ _ ρ => by
  obtain ⟨g, h⟩ := tagged_curry as (Tagged.tru σ p) ρ
  exact (tru_compN σ ρ).mpr ⟨_, ⟨(false, g), rfl⟩, h n false⟩
/-- Comprehension and reducibility at every arity, for all expressions. -/
theorem tagged_all (c : CompMode) (r : RedMode) (ks : List Nat) : ∀ u, Hist G c r ks u → Tagged.Valid G u := by
  rintro u (h | ⟨k, _, h⟩)
  · cases c with
    | off => exact h.elim
    | strict => cases h with | mk => exact tagged_comp _ _ _
    | order => cases h with | mk => exact tagged_comp _ _ _
  · cases r with
    | letters => cases letters_expressions h with | mk => exact tagged_comp _ _ _
    | expressions => cases h with | mk => exact tagged_comp _ _ _

/-- (x) : f x ≡ g x .⊃. F f ≡ F g. -/
abbrev extF (f g F : Nat) : RF := .imp (.all .ind (.iff (.atom (app (free f) (bound 0))) (.atom (app (free g) (bound 0)))))
  (.iff (.atom (app (free F) (free f))) (.atom (app (free F) (free g))))

theorem tagged_not_ext {f g F n : Nat} (hf : G f = some (one .ind 1)) (hg : G g = some (one .ind 1)) (hF : G F = some (one (one .ind 1) n)) (ne : f ≠ g) : ¬ Tagged.Valid G (extF f g F) := fun v => by
  have base : Tagged.Mod G fun i => match G i with | some a => ⟨a, td_default a⟩ | none => ⟨.ind, true⟩ := fun i a e => ⟨td_default a, by simp [e]⟩
  let e1 : TA (.cons .ind .nil) := fun _ : Bool => (True : Prop)
  let e2 : TA (.cons (one .ind 1) .nil) := fun w : Bool × (Bool → Prop) => (w.1 = true : Prop)
  let ff : TObj := ⟨one .ind 1, (true, e1)⟩
  let gg : TObj := ⟨one .ind 1, (false, e1)⟩
  let FF : TObj := ⟨one (one .ind 1) n, (false, e2)⟩
  have m := mod_update (mod_update (mod_update base hf ⟨_, (rfl : ff = _)⟩) hg ⟨_, (rfl : gg = _)⟩) hF ⟨_, (rfl : FF = _)⟩
  have n1 : f ≠ F := fun e => by rw [e, hF] at hf; cases hf
  have n2 : g ≠ F := fun e => by rw [e, hF] at hg; cases hg
  have h := v _ m fun _ => ⟨.ind, true⟩
  have a1 : Tagged.app FF ff = ⟨.pred .nil n, (false, (true = true : Prop))⟩ := tagApp_eq (a := one .ind 1) (r := .nil) false e2 (true, e1)
  have a2 : Tagged.app FF gg = ⟨.pred .nil n, (false, (false = true : Prop))⟩ := tagApp_eq (a := one .ind 1) (r := .nil) false e2 (false, e1)
  have b1 : ∀ b : Bool, Tagged.app ff ⟨.ind, b⟩ = ⟨.pred .nil 1, (true, True)⟩ := fun b => tagApp_eq (a := .ind) (r := .nil) true e1 b
  have b2 : ∀ b : Bool, Tagged.app gg ⟨.ind, b⟩ = ⟨.pred .nil 1, (false, True)⟩ := fun b => tagApp_eq (a := .ind) (r := .nil) false e1 b
  rcases h with h | h
  · refine h fun x hx => ?_
    obtain ⟨b, rfl⟩ := hx
    refine (tru_iff _ _ _ _).mpr ?_
    show Tagged.tr (Tagged.app (ite _ _ _) _) ↔ Tagged.tr (Tagged.app (ite _ _ _) _)
    simp only [n1, n2, ne]
    show Tagged.tr (Tagged.app ff ⟨.ind, b⟩) ↔ Tagged.tr (Tagged.app gg ⟨.ind, b⟩)
    exact iff_of_eq ((congrArg Tagged.tr (b1 b)).trans (congrArg Tagged.tr (b2 b)).symm)
  · have h := (tru_iff _ _ _ _).mp h
    have h : Tagged.tr (Tagged.app (ite _ _ _) (ite _ _ _)) ↔ Tagged.tr (Tagged.app (ite _ _ _) (ite _ _ _)) := h
    simp only [n1, n2, ne] at h
    have h : Tagged.tr (Tagged.app FF ff) ↔ Tagged.tr (Tagged.app FF gg) := h
    rw [a1, a2] at h
    exact absurd (h.mp rfl) (by show ¬ (false = true); decide)

/-- **Extensionality of functions of functions is not derivable**, whatever the
    comprehension and reducibility assumed. -/
theorem ext_not_derivable {f g F n : Nat} (hf : G f = some (one .ind 1)) (hg : G g = some (one .ind 1)) (hF : G F = some (one (one .ind 1) n)) (ne : f ≠ g)
    (c : CompMode) (r : RedMode) (ks : List Nat) : ¬ HTrace G (Hist G c r ks) (extF f g F) := fun d =>
  tagged_not_ext hf hg hF ne (s_sound (tagged_all c r ks) (qtrace_predicative.mpr d))
/-- Nor in M3 with comprehension at every order and reducibility at every arity. -/
theorem ext_not_derivable_M3 (hG : WFC G) {f g F n : Nat} (hf : G f = some (one .ind 1)) (hg : G g = some (one .ind 1)) (hF : G F = some (one (one .ind 1) n)) (ne : f ≠ g) :
    ¬ RTrace G (Or' (CompN G) (RedN G)) (extF f g F) := fun d =>
  tagged_not_ext hf hg hF ne (s_sound (Q := WF) (fun u h => by
    rcases h with h | h
    · cases h; exact tagged_comp _ _ _
    · cases h with
      | @mk as y n hy => rw [redN_eq, ← comp_closed (t := free y) trivial]; exact tagged_comp _ _ _) ((qtrace_wf hG).mpr d))

end M3

#print axioms M3.tagged_inhabited
#print axioms M3.tagApp_eq
#print axioms M3.tagged_closed
#print axioms M3.tagged_curry
#print axioms M3.tagged_comp
#print axioms M3.tagged_all
#print axioms M3.tagged_not_ext
#print axioms M3.ext_not_derivable
#print axioms M3.ext_not_derivable_M3
