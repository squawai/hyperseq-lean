/-
Capture-ignoring substitution for first-order terms and formulas.

Substitution `[x := t]` replaces every free occurrence of variable `x`
by the term `t`.  Bound variables that shadow `x` block the
substitution (but no α-renaming is performed, so capture is possible
when `t` contains variables bound in the target formula).
-/

import HypersequentCalculus.FirstOrder.Syntax.FreeVars

namespace HypersequentCalculus

/-- Substitute `s` for variable `x` in a term. -/
def FOTerm.subst (x : Nat) (s : FOTerm) : FOTerm → FOTerm
  | .var n => if n = x then s else .var n
  | .func f ts => .func f (ts.map (FOTerm.subst x s))

/-- Substitute `t` for free variable `x` in a formula. -/
def FOFormula.subst (x : Nat) (t : FOTerm) : FOFormula → FOFormula
  | .rel r ts => .rel r (ts.map (FOTerm.subst x t))
  | .falsum => .falsum
  | .and φ ψ => .and (φ.subst x t) (ψ.subst x t)
  | .or φ ψ => .or (φ.subst x t) (ψ.subst x t)
  | .imp φ ψ => .imp (φ.subst x t) (ψ.subst x t)
  | .forall_ y φ => if y = x then .forall_ y φ else .forall_ y (φ.subst x t)
  | .exists_ y φ => if y = x then .exists_ y φ else .exists_ y (φ.subst x t)

end HypersequentCalculus
