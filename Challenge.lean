module

public section

/-- M1a control for the modern reading of detachment (Vol. I, ∗1·11).
The premise is material implication expanded as disjunction.
This reference proof is independent of Solution and has no placeholders. -/
theorem Principia.detach (p q : Prop) (h : (¬ p) ∨ q) (hp : p) : q :=
  Or.elim h (fun hn => False.elim (hn hp)) (fun hq => hq)
