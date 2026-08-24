/-
The linearity axiom `LIN`.

`LIN φ ψ := (φ ⇨ ψ) ⋁ (ψ ⇨ φ)` is the propositional axiom that,
added to intuitionistic logic (INT), axiomatises Gödel–Dummett logic
(GD) — the logic of linearly ordered Heyting algebras. The three
sibling files in this directory (`LINFromRS.lean`, `LINFromCom.lean`,
`LINFromLS.lean`) each derive `⟹ LIN φ ψ` in one of the three
hypersequent extensions of `HLJ⁰` (`+ (rs)`, `+ (com)`, `+ (ls)`),
corresponding to Theorem 2.1 (1) of Imamura–Matsumoto–Quawai and to
Avron's Fact 1.3.
-/

import HypersequentCalculus.Basic

namespace HypersequentCalculus

open scoped HypersequentCalculus

/-- The linearity axiom `LIN φ ψ := (φ → ψ) ∨ (ψ → φ)`. -/
def LIN (φ ψ : Formula) : Formula := (φ ⇨ ψ) ⋁ (ψ ⇨ φ)

end HypersequentCalculus
