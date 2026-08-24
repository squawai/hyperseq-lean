/-
Sequents and hypersequents.

A `Sequent` is a pair of finite lists of formulas (the antecedent and
the succedent); order and multiplicity are significant, matching the
`List Formula` representation used in the verified prototypes under
`research/hyperseq-lean/lean/` (e.g. `HLJ0.lean`), which is why
structural rules such as exchange and contraction are needed.

A `Hypersequent` is a finite list of sequents, i.e. the `Γ₁ ⟹ Δ₁ | ⋯ | Γₙ ⟹ Δₙ`
notation of the hypersequent calculus literature, represented as a
`List Sequent`.
-/

import HypersequentCalculus.Basic.Formula

namespace HypersequentCalculus

/-- A sequent `ante ⟹ succ`: the antecedent `ante` and the succedent `succ`
are both finite lists of formulas. -/
structure Sequent : Type where
  /-- The antecedent `Γ`. -/
  ante : List Formula
  /-- The succedent `Δ`. -/
  succ : List Formula
  deriving DecidableEq, Repr

/-- A hypersequent `Γ₁ ⟹ Δ₁ | ⋯ | Γₙ ⟹ Δₙ` is represented as a list of
sequents; the `|` separator of the literature corresponds to list
membership. -/
abbrev Hypersequent := List Sequent

end HypersequentCalculus
