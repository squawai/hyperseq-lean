/-
Notation for formulas, sequents, and hypersequents.

All notations are declared `scoped` inside the `HypersequentCalculus`
namespace so that importing this file and writing
`open scoped HypersequentCalculus` brings them into scope without
polluting the global notation namespace (in particular without
clashing with Lean/Mathlib's own `∧`, `∨`, `→`, `⊥`).
-/

import HypersequentCalculus.Basic.Formula
import HypersequentCalculus.Basic.Sequent

namespace HypersequentCalculus

/-- The absurdity constant `⊥ : Formula`. -/
scoped notation "⊥" => Formula.falsum

/-- Conjunction `φ ⋀ ψ`. -/
scoped infixr:69 " ⋀ " => Formula.and

/-- Disjunction `φ ⋁ ψ`. -/
scoped infixr:68 " ⋁ " => Formula.or

/-- Implication `φ ⇨ ψ` (right associative). -/
scoped infixr:67 " ⇨ " => Formula.imp

/-- Negation `∼φ := φ ⇨ ⊥`. -/
scoped prefix:max "∼" => Formula.neg

/-- The sequent `Γ ⟹ Δ` with antecedent `Γ` and succedent `Δ`. -/
scoped infix:40 " ⟹ " => Sequent.mk

end HypersequentCalculus
