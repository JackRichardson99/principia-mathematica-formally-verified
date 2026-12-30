import Research.M2.Rename9
import Research.M2.Star93Pilot
import Research.M2.Star951

/-
CL-118 · The fixed-variable ∗9 entries, generalized over names. Experimental
status: AI-drafted, pending review by Codex.

Each entry below was proved in the unchanged calculus `Trace` for the names
0, 1, 2 (and 3). Here each is proved for arbitrary distinct names x, p, f, r of
the same types in an arbitrary context, by `Trace.rename`. The formula is the
original one with 0, 1, 2, 3 replaced by x, p, f, r (`applyF (rn (pick4 …))`;
see `pm94_explicit` for one written out).

What this does NOT give: the entries are still about atomic instances. The
predicate letter is a name applied to an individual, and the proposition is a
name. Substituting arbitrary formulas for them is not covered and stays open.
-/
namespace M2.SectionB.Generalize9
open T F Q Rename9 Scope921

/-- The context with exactly four names. -/
def ctx4 (a b c d : Option Ty) : Ctx
  | 0 => a | 1 => b | 2 => c | 3 => d | _ => none

/-- An injective map that sends 0, 1, 2, 3 to x, y, z, w and moves every other
    name above M. -/
def pick4 (x y z w M : Nat) : Nat → Nat
  | 0 => x | 1 => y | 2 => z | 3 => w | n+4 => n + 4 + M

theorem pick4_inj {x y z w M : Nat} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hx : x < M) (hy : y < M) (hz : z < M) (hw : w < M) :
    ∀ a b, pick4 x y z w M a = pick4 x y z w M b → a = b := by
  intro a b e
  rcases a with _ | _ | _ | _ | a <;> rcases b with _ | _ | _ | _ | b <;>
    simp only [pick4] at e <;> omega

/-- Transfer a trace in the four-name context to any four distinct names. -/
theorem transfer4 {a b c d : Option Ty} {G : Ctx} {x y z w M : Nat}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hx : x < M) (hy : y < M) (hz : z < M) (hw : w < M)
    (ta : ∀ k, a = some k → G x = some k) (tb : ∀ k, b = some k → G y = some k)
    (tc : ∀ k, c = some k → G z = some k) (td : ∀ k, d = some k → G w = some k)
    {m : Method} {u : F} (t : Trace (ctx4 a b c d) m u) :
    Trace G m (applyF (rn (pick4 x y z w M)) u) := by
  apply Trace.rename (pick4_inj hxy hxz hxw hyz hyw hzw hx hy hz hw) _ t
  intro n k e
  match n with
  | 0 => exact ta k e
  | 1 => exact tb k e
  | 2 => exact tc k e
  | 3 => exact td k e
  | _+4 => exact absurd e (by simp [ctx4])

/-- The hypotheses shared by the entries: distinct names x (individual),
    p (proposition or predicate), f (predicate) and r (proposition). -/
structure Names4 (x p f r : Nat) : Prop where
  xp : x ≠ p
  xf : x ≠ f
  xr : x ≠ r
  pf : p ≠ f
  pr : p ≠ r
  fr : f ≠ r

abbrev M4 (x p f r : Nat) := x + p + f + r + 1

theorem transfer4' {a b c d : Option Ty} {G : Ctx} {x p f r : Nat} (n : Names4 x p f r)
    (ta : ∀ k, a = some k → G x = some k) (tb : ∀ k, b = some k → G p = some k)
    (tc : ∀ k, c = some k → G f = some k) (td : ∀ k, d = some k → G r = some k)
    {m : Method} {u : F} (t : Trace (ctx4 a b c d) m u) :
    Trace G m (applyF (rn (pick4 x p f r (M4 x p f r))) u) :=
  transfer4 n.xp n.xf n.xr n.pf n.pr n.fr (show x < x + p + f + r + 1 by omega)
    (show p < x + p + f + r + 1 by omega) (show f < x + p + f + r + 1 by omega)
    (show r < x + p + f + r + 1 by omega) ta tb tc td t

/-- For entries with three names, the fourth target is taken fresh. -/
abbrev fresh3 (x p f : Nat) := x + p + f + 1

theorem names3 {x p f : Nat} (xp : x ≠ p) (xf : x ≠ f) (pf : p ≠ f) :
    Names4 x p f (fresh3 x p f) :=
  ⟨xp, xf, show x ≠ x + p + f + 1 by omega, pf, show p ≠ x + p + f + 1 by omega,
    show f ≠ x + p + f + 1 by omega⟩

theorem none_imp {G : Ctx} {r : Nat} : ∀ k, (none : Option Ty) = some k → G r = some k :=
  fun _ e => nomatch e

theorem some_imp {G : Ctx} {r : Nat} {a : Ty} (h : G r = some a) :
    ∀ k, (some a : Option Ty) = some k → G r = some k :=
  fun _ e => (Option.some.inj e) ▸ h

variable {G : Ctx} {x p f r : Nat}

/-! ### ∗9·22 to ∗9·25 (names x, f, g) -/

/-- ∗9·22, any names. -/
theorem pm922_general (xf : x ≠ f) (xg : x ≠ p) (fg : f ≠ p)
    (hx : G x = some .ind) (hf : G f = some (.arr .ind .prop)) (hg : G p = some (.arr .ind .prop)) :
    Trace G .original (applyF (rn (pick4 x f p (fresh3 x f p) (M4 x f p (fresh3 x f p))))
      (Scope922.result 0 1)) :=
  transfer4' (names3 xf xg fg) (some_imp hx) (some_imp hf) (some_imp hg) none_imp
    (Scope922.traced_result (G := ctx4 (some .ind) (some (.arr .ind .prop)) (some (.arr .ind .prop)) none)
      0 1 rfl rfl rfl).2

/-- ∗9·23, any names. -/
theorem pm923_general (xf : x ≠ f) (hx : G x = some .ind) (hf : G f = some (.arr .ind .prop)) :
    Trace G .original (applyF (rn (pick4 x f (fresh3 x f f + 1) (fresh3 x f f) (M4 x f (fresh3 x f f + 1) (fresh3 x f f))))
      (impliesF (every (phi 0 0)) (every (phi 0 0)))) :=
  transfer4' ⟨xf, show x ≠ x + f + f + 1 + 1 by omega, show x ≠ x + f + f + 1 by omega,
    show f ≠ x + f + f + 1 + 1 by omega, show f ≠ x + f + f + 1 by omega,
    show x + f + f + 1 + 1 ≠ x + f + f + 1 by omega⟩ (some_imp hx) (some_imp hf) none_imp none_imp
    (Identity.pm923 (G := ctx4 (some .ind) (some (.arr .ind .prop)) none none) 0 rfl rfl)

/-- ∗9·24, any names. -/
theorem pm924_general (xf : x ≠ f) (hx : G x = some .ind) (hf : G f = some (.arr .ind .prop)) :
    Trace G .original (applyF (rn (pick4 x f (fresh3 x f f + 1) (fresh3 x f f) (M4 x f (fresh3 x f f + 1) (fresh3 x f f))))
      (impliesF (ex (phi 0 0)) (ex (phi 0 0)))) :=
  transfer4' ⟨xf, show x ≠ x + f + f + 1 + 1 by omega, show x ≠ x + f + f + 1 by omega,
    show f ≠ x + f + f + 1 + 1 by omega, show f ≠ x + f + f + 1 by omega,
    show x + f + f + 1 + 1 ≠ x + f + f + 1 by omega⟩ (some_imp hx) (some_imp hf) none_imp none_imp
    (Identity.pm924 (G := ctx4 (some .ind) (some (.arr .ind .prop)) none none) 0 rfl rfl)

/-- ∗9·25, any names. -/
theorem pm925_general (xp : x ≠ p) (xf : x ≠ f) (pf : p ≠ f)
    (hx : G x = some .ind) (hp : G p = some .prop) (hf : G f = some (.arr .ind .prop)) :
    Trace G .original (applyF (rn (pick4 x p f (fresh3 x p f) (M4 x p f (fresh3 x p f))))
      (impliesF (every (Scope925.c 0)) (disj Scope925.fixedP (every (phi 1 0))))) :=
  transfer4' (names3 xp xf pf) (some_imp hx) (some_imp hp) (some_imp hf) none_imp
    (Scope925.pm925 (G := ctx4 (some .ind) (some .prop) (some (.arr .ind .prop)) none) rfl rfl rfl)

/-! ### ∗9·3, ∗9·32 to ∗9·37 -/

/-- ∗9·3, any names (x and b individuals, f a predicate). -/
theorem pm93_general (xf : x ≠ f) (xb : x ≠ p) (fb : f ≠ p)
    (hx : G x = some .ind) (hf : G f = some (.arr .ind .prop)) (hb : G p = some .ind) :
    Trace G .original (applyF (rn (pick4 x f p (fresh3 x f p) (M4 x f p (fresh3 x f p)))) Scope93.goal93) :=
  transfer4' (names3 xf xb fb) (some_imp hx) (some_imp hf) (some_imp hb) none_imp
    (Star93.pm93 (G := ctx4 (some .ind) (some (.arr .ind .prop)) (some .ind) none) rfl rfl rfl)

section ThreeNames
variable (xp : x ≠ p) (xf : x ≠ f) (pf : p ≠ f)
  (hx : G x = some .ind) (hp : G p = some .prop) (hf : G f = some (.arr .ind .prop))
include xp xf pf hx hp hf

abbrev ρ3 (x p f : Nat) := rn (pick4 x p f (fresh3 x p f) (M4 x p f (fresh3 x p f)))
abbrev C3 := ctx4 (some .ind) (some .prop) (some (.arr .ind .prop)) none

private theorem t3 {m : Method} {u : F} (t : Trace C3 m u) : Trace G m (applyF (ρ3 x p f) u) :=
  transfer4' (names3 xp xf pf) (some_imp hx) (some_imp hp) (some_imp hf) none_imp t

/-- ∗9·32, any names. -/
theorem pm932_general : Trace G .original (applyF (ρ3 x p f) Scope932.goal32) :=
  t3 xp xf pf hx hp hf (Scope932.Printed.printed32 rfl rfl rfl)
/-- ∗9·33, any names. -/
theorem pm933_general : Trace G .original (applyF (ρ3 x p f) Scope932.goal33) :=
  t3 xp xf pf hx hp hf (Scope932.existential rfl rfl rfl)
/-- ∗9·34, any names. -/
theorem pm934_general : Trace G .original (applyF (ρ3 x p f) (Scope934.goal univ)) :=
  t3 xp xf pf hx hp hf (Scope934.add_routes rfl rfl rfl).1
/-- ∗9·35, any names. -/
theorem pm935_general : Trace G .original (applyF (ρ3 x p f) (Scope934.goal exist)) :=
  t3 xp xf pf hx hp hf (Scope934.add_routes rfl rfl rfl).2
/-- ∗9·36, any names. -/
theorem pm936_general : Trace G .original (applyF (ρ3 x p f) (Scope936.forward univ)) :=
  t3 xp xf pf hx hp hf (Scope936.reversals rfl rfl rfl).1
/-- ∗9·361, any names. -/
theorem pm9361_general : Trace G .original (applyF (ρ3 x p f) (Scope936.reverseF univ)) :=
  t3 xp xf pf hx hp hf (Scope936.reversals rfl rfl rfl).2.1
/-- ∗9·37, any names. -/
theorem pm937_general : Trace G .original (applyF (ρ3 x p f) (Scope936.forward exist)) :=
  t3 xp xf pf hx hp hf (Scope936.reversals rfl rfl rfl).2.2.1
/-- ∗9·371, any names. -/
theorem pm9371_general : Trace G .original (applyF (ρ3 x p f) (Scope936.reverseF exist)) :=
  t3 xp xf pf hx hp hf (Scope936.reversals rfl rfl rfl).2.2.2
end ThreeNames

/-! ### ∗9·4 to ∗9·521 (names x, p, f, r) -/

section FourNames
variable (n : Names4 x p f r)
  (hx : G x = some .ind) (hp : G p = some .prop) (hf : G f = some (.arr .ind .prop)) (hr : G r = some .prop)
include n hx hp hf hr

abbrev ρ4 (x p f r : Nat) := rn (pick4 x p f r (M4 x p f r))
abbrev C4 := ctx4 (some .ind) (some .prop) (some (.arr .ind .prop)) (some .prop)

private theorem t4 {m : Method} {u : F} (t : Trace C4 m u) : Trace G m (applyF (ρ4 x p f r) u) :=
  transfer4' n (some_imp hx) (some_imp hp) (some_imp hf) (some_imp hr) t

open Scope934 Scope94 in
theorem pm94_general : Trace G .original (applyF (ρ4 x p f r) (assocF fixed other (boundP univ))) :=
  t4 n hx hp hf hr (assoc_routes rfl rfl rfl rfl).1
open Scope934 Scope94 in
theorem pm9401_general : Trace G .original (applyF (ρ4 x p f r) (assocF fixed other (boundP exist))) :=
  t4 n hx hp hf hr (assoc_routes rfl rfl rfl rfl).2.1
open Scope934 Scope94 in
theorem pm941_general : Trace G .original (applyF (ρ4 x p f r) (assocF fixed (boundP univ) other)) :=
  t4 n hx hp hf hr (assoc_routes rfl rfl rfl rfl).2.2.1
open Scope934 Scope94 in
theorem pm9411_general : Trace G .original (applyF (ρ4 x p f r) (assocF fixed (boundP exist) other)) :=
  t4 n hx hp hf hr (assoc_routes rfl rfl rfl rfl).2.2.2.1
open Scope934 Scope94 in
theorem pm942_general : Trace G .original (applyF (ρ4 x p f r) (assocF (boundP univ) fixed other)) :=
  t4 n hx hp hf hr (assoc_routes rfl rfl rfl rfl).2.2.2.2.1
open Scope934 Scope94 in
theorem pm9421_general : Trace G .original (applyF (ρ4 x p f r) (assocF (boundP exist) fixed other)) :=
  t4 n hx hp hf hr (assoc_routes rfl rfl rfl rfl).2.2.2.2.2
theorem pm95_general : Trace G .original (applyF (ρ4 x p f r) (Scope95.target95 univ)) :=
  t4 n hx hp hf hr (Scope95.sum_routes rfl rfl rfl rfl).1
theorem pm9501_general : Trace G .original (applyF (ρ4 x p f r) (Scope95.target95 exist)) :=
  t4 n hx hp hf hr (Scope95.sum_routes rfl rfl rfl rfl).2
theorem pm951_general : Trace G .original (applyF (ρ4 x p f r) (Star951.target51 univ)) :=
  t4 n hx hp hf hr (Star951.routes51 rfl rfl rfl rfl).1
theorem pm9511_general : Trace G .original (applyF (ρ4 x p f r) (Star951.target51 exist)) :=
  t4 n hx hp hf hr (Star951.routes51 rfl rfl rfl rfl).2
theorem pm952_general : Trace G .original (applyF (ρ4 x p f r) (Star951.target52 univ)) :=
  t4 n hx hp hf hr (Star951.routes52 rfl rfl rfl rfl).1
theorem pm9521_general : Trace G .original (applyF (ρ4 x p f r) (Star951.target52 exist)) :=
  t4 n hx hp hf hr (Star951.routes52 rfl rfl rfl rfl).2
end FourNames

/-- ∗9·4 with the names written out: p ∨ (r ∨ (x).f x) ⊃ r ∨ (p ∨ (x).f x)
    for any distinct proposition names p, r and predicate name f. -/
theorem pm94_explicit (n : Names4 x p f r)
    (hx : G x = some .ind) (hp : G p = some .prop) (hf : G f = some (.arr .ind .prop))
    (hr : G r = some .prop) :
    Trace G .original
      (impliesF (disj (.atom (free p)) (disj (.atom (free r)) (.bind univ .ind (.atom (app (free f) (bound 0))))))
        (disj (.atom (free r)) (disj (.atom (free p)) (.bind univ .ind (.atom (app (free f) (bound 0))))))) :=
  pm94_general n hx hp hf hr

end M2.SectionB.Generalize9
#print axioms M2.SectionB.Generalize9.transfer4
#print axioms M2.SectionB.Generalize9.pm922_general
#print axioms M2.SectionB.Generalize9.pm923_general
#print axioms M2.SectionB.Generalize9.pm924_general
#print axioms M2.SectionB.Generalize9.pm925_general
#print axioms M2.SectionB.Generalize9.pm93_general
#print axioms M2.SectionB.Generalize9.pm932_general
#print axioms M2.SectionB.Generalize9.pm933_general
#print axioms M2.SectionB.Generalize9.pm934_general
#print axioms M2.SectionB.Generalize9.pm935_general
#print axioms M2.SectionB.Generalize9.pm936_general
#print axioms M2.SectionB.Generalize9.pm9361_general
#print axioms M2.SectionB.Generalize9.pm937_general
#print axioms M2.SectionB.Generalize9.pm9371_general
#print axioms M2.SectionB.Generalize9.pm94_general
#print axioms M2.SectionB.Generalize9.pm9401_general
#print axioms M2.SectionB.Generalize9.pm941_general
#print axioms M2.SectionB.Generalize9.pm9411_general
#print axioms M2.SectionB.Generalize9.pm942_general
#print axioms M2.SectionB.Generalize9.pm9421_general
#print axioms M2.SectionB.Generalize9.pm95_general
#print axioms M2.SectionB.Generalize9.pm9501_general
#print axioms M2.SectionB.Generalize9.pm951_general
#print axioms M2.SectionB.Generalize9.pm9511_general
#print axioms M2.SectionB.Generalize9.pm952_general
#print axioms M2.SectionB.Generalize9.pm9521_general
#print axioms M2.SectionB.Generalize9.pm94_explicit
