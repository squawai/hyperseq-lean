/-
`HLJ⁰ + (com) ⊢ ⟹ LIN`, via Avron's communication rule `(com)`.

Ported from the verified prototype's `(rs)`-based route
(`research/hyperseq-lean/lean/HLJ0rs.lean`) but replacing the
`(rs)`-specific construction of `φ ⟹ ψ | ψ ⟹ φ` by the more direct
one via `(com)`, following Avron's Fact 1.3: `(com)` alone (without
`(rs)` or `(ls)`) already derives this pair of components, and hence
`LIN`.

## The proof

```
  φ ⟹ φ            ψ ⟹ ψ            … two instances of (Id)
  ─────────────────────────────  (com), splitting each antecedent
                                        into a "fixed" empty part and a
                                        "movable" part ([φ] resp. [ψ])
        ψ ⟹ φ | φ ⟹ ψ                … hCom
        φ ⟹ ψ | ψ ⟹ φ                … hG (ee, swap to match `LINFromRS`'s order)
```

From `hG` onward the derivation of `⟹ LIN φ ψ` is exactly the tail of
`LINFromRS.lean`'s (→-R⁰, ∨-R, external contraction).
-/

import HypersequentCalculus.Basic
import HypersequentCalculus.Propositional.Calculi.HLJ0com
import HypersequentCalculus.Propositional.Derivations.LIN

namespace HypersequentCalculus

open scoped HypersequentCalculus

/-- The two-component hypersequent `φ ⟹ ψ | ψ ⟹ φ` is `HLJ0com`-derivable,
via Avron's communication rule `(com)` applied directly to the two
identity axioms `φ ⟹ φ` and `ψ ⟹ ψ` (Fact 1.3). Compare
`hlj0rs_com_pair` in `LINFromRS.lean`, which reaches the same target
hypersequent by a longer route through `(rs)` and two cuts. -/
theorem hlj0com_com_pair (φ ψ : Formula) :
    HLJ0com [[φ] ⟹ [ψ], [ψ] ⟹ [φ]] := by
  -- hCom: apply (com) to `φ ⟹ φ` (antecedent split as `[] ++ [φ]`) and
  -- `ψ ⟹ ψ` (antecedent split as `[] ++ [ψ]`); (com) swaps the
  -- "movable" parts `[φ]`, `[ψ]` between the two fixed (empty) parts,
  -- producing `ψ ⟹ φ | φ ⟹ ψ` directly — no cut needed.
  have hCom : HLJ0com [[ψ] ⟹ [φ], [φ] ⟹ [ψ]] :=
    .com (Γ := []) (Δ := [φ]) (Θ := [φ]) (Γ' := []) (Δ' := [ψ]) (Θ' := [ψ])
      (.id φ) (.id ψ)
  -- swap the two components to match the order used by `LINFromRS`.
  exact .ee [] hCom

/-- `HLJ⁰ + (com)` proves the linearity axiom `LIN`. -/
theorem hlj0com_proves_lin (φ ψ : Formula) :
    HLJ0com [[] ⟹ [LIN φ ψ]] := by
  -- hG: φ ⟹ ψ | ψ ⟹ φ, from `hlj0com_com_pair`.
  have hG : HLJ0com [[φ] ⟹ [ψ], [ψ] ⟹ [φ]] := hlj0com_com_pair φ ψ
  -- hH: (→-R⁰) discharges the first component's antecedent `φ`.
  have hH : HLJ0com [[] ⟹ [φ ⇨ ψ], [ψ] ⟹ [φ]] := .impR hG
  -- hI: swap, then (→-R⁰) discharges the second component's antecedent `ψ`.
  have hI : HLJ0com [[] ⟹ [ψ ⇨ φ], [] ⟹ [φ ⇨ ψ]] := .impR (.ee [] hH)
  -- hJ: (∨₂-R) turns the head `⟹ ψ⇨φ` into `⟹ LIN φ ψ`.
  have hJ : HLJ0com [[] ⟹ [LIN φ ψ], [] ⟹ [φ ⇨ ψ]] := .orR₂ hI
  -- hK: swap, then (∨₁-R) turns the new head `⟹ φ⇨ψ` into `⟹ LIN φ ψ`,
  -- giving two identical components.
  have hK : HLJ0com [[] ⟹ [LIN φ ψ], [] ⟹ [LIN φ ψ]] := .orR₁ (.ee [] hJ)
  -- External contraction merges the two identical components.
  exact .ec hK

end HypersequentCalculus
