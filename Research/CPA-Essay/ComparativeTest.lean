inductive F where | v : Nat → F | n : F → F | d : F → F → F deriving DecidableEq, Repr
def imp (a b : F) : F := F.d (F.n a) b
def sub : F → F | .v 0 => .n (.v 0) | .v i => .v i | .n a => .n (sub a) | .d a b => .d (sub a) (sub b)
def p : F := .v 0
def q : F := .v 1
def source49 : F := imp (F.n (F.d p q)) (F.d (F.n p) (F.n q))
def corrected : F := imp (F.n (imp p q)) (imp (F.n p) (F.n q))
def rival : F := imp (F.n (imp p q)) (imp p (F.n q))
theorem instance_matches : sub source49 = corrected := rfl
theorem instance_differs : sub source49 ≠ rival := by decide
inductive Route : F → Prop where | prev : Route source49 | subst : Route source49 → Route (sub source49) | trans : Route (imp (imp (F.n p) (F.n q)) (imp q p)) | chain (a b c : F) : Route (imp a b) → Route (imp b c) → Route (imp a c)
theorem later_route : Route (imp (F.n (imp p q)) (imp q p)) := Route.chain _ _ _ (Route.subst Route.prev) Route.trans
theorem middle_differs : imp p (F.n q) ≠ imp (F.n p) (F.n q) := by decide
def eval (pv qv : Bool) : F → Bool | .v 0 => pv | .v _ => qv | .n a => Bool.not (eval pv qv a) | .d a b => eval pv qv a || eval pv qv b
theorem both_true (pv qv : Bool) : eval pv qv corrected = true ∧ eval pv qv rival = true := by cases pv <;> cases qv <;> decide
#print axioms instance_matches
#print axioms instance_differs
#print axioms later_route
#print axioms both_true
