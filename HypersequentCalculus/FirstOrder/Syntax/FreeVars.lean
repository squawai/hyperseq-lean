/-
Free-variable computation for first-order terms and formulas.

We use `List Nat` (with duplicates) rather than `Finset Nat` to
sidestep termination-proof complications with the nested inductive
`List FOTerm` inside `FOTerm.func` / `FOFormula.rel`.  A `Finset`
wrapper can be layered on top if needed.
-/

import HypersequentCalculus.FirstOrder.Syntax.Formula

namespace HypersequentCalculus

/-- Collect free variables of a term (may contain duplicates). -/
def FOTerm.freeVars : FOTerm → List Nat
  | .var n => [n]
  | .func _ ts => ts.flatMap FOTerm.freeVars

/-- Collect free variables of a formula (may contain duplicates). -/
def FOFormula.freeVars : FOFormula → List Nat
  | .rel _ ts => ts.flatMap FOTerm.freeVars
  | .falsum => []
  | .and φ ψ => φ.freeVars ++ ψ.freeVars
  | .or φ ψ => φ.freeVars ++ ψ.freeVars
  | .imp φ ψ => φ.freeVars ++ ψ.freeVars
  | .forall_ x φ => φ.freeVars.filter (· ≠ x)
  | .exists_ x φ => φ.freeVars.filter (· ≠ x)

/-- A variable `x` is free in `φ` when it appears in `φ.freeVars`. -/
def FOFormula.isFreeIn (x : Nat) (φ : FOFormula) : Prop :=
  x ∈ φ.freeVars

end HypersequentCalculus
