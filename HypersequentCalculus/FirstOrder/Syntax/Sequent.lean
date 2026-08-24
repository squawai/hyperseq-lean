/-
First-order sequents and hypersequents.

Mirrors `Basic.Sequent` but uses `FOFormula` instead of the
propositional `Formula`.
-/

import HypersequentCalculus.FirstOrder.Syntax.Substitution

namespace HypersequentCalculus

/-- A first-order sequent `ante ⟹ succ`. -/
structure FOSequent where
  ante : List FOFormula
  succ : List FOFormula
  deriving Repr

/-- A first-order hypersequent is a list of first-order sequents. -/
abbrev FOHypersequent := List FOSequent

/-- Free variables of a first-order sequent. -/
def FOSequent.freeVars (S : FOSequent) : List Nat :=
  (S.ante.flatMap FOFormula.freeVars) ++ (S.succ.flatMap FOFormula.freeVars)

/-- Free variables of a first-order hypersequent. -/
def FOHypersequent.freeVars (G : FOHypersequent) : List Nat :=
  G.flatMap FOSequent.freeVars

/-- `x` is not free in any sequent of a hypersequent `G`. -/
def notFreeInHypersequent (x : Nat) (G : FOHypersequent) : Prop :=
  x ∉ G.freeVars

end HypersequentCalculus
