/-
Propositional formulas for the Hypersequent Calculus library.

This type is designed to be structurally compatible with
`LO.Propositional.Formula` from the `FormalizedFormalLogic/Foundation`
project, so that results can eventually be ported or cross-checked
against that library's development of intuitionistic propositional
logic.
-/

namespace HypersequentCalculus

/-- Propositional formulas over a countable set of atoms indexed by `Nat`.

`falsum` is the primitive absurdity constant `⊥`; negation `∼φ` is
defined as `φ ⇨ falsum`, following the usual intuitionistic convention. -/
inductive Formula : Type where
  /-- A propositional atom `p₀, p₁, …`. -/
  | atom : Nat → Formula
  /-- The absurdity constant `⊥`. -/
  | falsum : Formula
  /-- Conjunction `φ ⋀ ψ`. -/
  | and : Formula → Formula → Formula
  /-- Disjunction `φ ⋁ ψ`. -/
  | or : Formula → Formula → Formula
  /-- Implication `φ ⇨ ψ`. -/
  | imp : Formula → Formula → Formula
  deriving DecidableEq, Repr

namespace Formula

/-- Negation `∼φ := φ ⇨ ⊥`. -/
def neg (φ : Formula) : Formula := imp φ falsum

end Formula

end HypersequentCalculus
