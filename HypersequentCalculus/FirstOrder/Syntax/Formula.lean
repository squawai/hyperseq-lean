/-
First-order formulas.

Built on top of `FOTerm`; the connective set mirrors the propositional
`Formula` type (falsum, and, or, imp) plus quantifiers (∀, ∃) and
relation symbols.
-/

import HypersequentCalculus.FirstOrder.Syntax.Term

namespace HypersequentCalculus

/-- First-order formulas over `FOTerm`. -/
inductive FOFormula : Type where
  | rel : Nat → List FOTerm → FOFormula
  | falsum : FOFormula
  | and : FOFormula → FOFormula → FOFormula
  | or : FOFormula → FOFormula → FOFormula
  | imp : FOFormula → FOFormula → FOFormula
  | forall_ : Nat → FOFormula → FOFormula
  | exists_ : Nat → FOFormula → FOFormula
  deriving Repr

end HypersequentCalculus
