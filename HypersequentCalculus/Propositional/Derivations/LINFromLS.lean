/-
`HLJ⁰ + (ls) ⊢ ⟹ LIN`, via the left-splitting rule `(ls)`, the dual of
`(rs)`.

`(ls)` splits the *antecedent* of the head component, so the natural
dual of `LINFromRS.lean`'s construction — which pivots the two cuts on
the disjunction `φ ⋁ ψ` built by (∨-L) and eliminated by (rs) — pivots
instead on the conjunction `φ ⋀ ψ`, built by (∧-R) and eliminated by
`(ls)`. (Splitting `φ, ψ ⟹ ψ` directly, as one might first try, only
ever reaches `φ ⟹ ψ | ψ ⟹ ψ`; turning the trivial `ψ ⟹ ψ` into
`ψ ⟹ φ` by a further cut would need `ψ ⟹ φ` — or something equally
strong — as an independent premise, which does not exist for
independent atoms. The conjunction pivot is what lets the cut draw on
the *other* component instead, exactly as `φ ⋁ ψ` does for `(rs)`.)

## The proof figure (dual to `LINFromRS.lean`, read bottom-up)

```
  φ, ψ ⟹ φ ⋀ ψ                          … hA (∧-R, with weakening/exchange)
  φ ⟹ φ⋀ψ | ψ ⟹ φ⋀ψ                     … hB (★ (ls), splitting the head antecedent)
  φ ⟹ ψ | ψ ⟹ φ⋀ψ                       … hD (cut against φ⋀ψ ⟹ ψ)
  ψ ⟹ φ⋀ψ | φ ⟹ ψ                       … hE (ee, swap components)
  ψ ⟹ φ | φ ⟹ ψ                         … hG (cut against φ⋀ψ ⟹ φ)
  φ ⟹ ψ | ψ ⟹ φ                         … (ee, to match `LINFromRS`'s order)
```

From there the derivation of `⟹ LIN φ ψ` is exactly the tail of
`LINFromRS.lean`'s (→-R⁰, ∨-R, external contraction).
-/

import HypersequentCalculus.Basic
import HypersequentCalculus.Propositional.Calculi.HLJ0ls
import HypersequentCalculus.Propositional.Derivations.LIN

namespace HypersequentCalculus

open scoped HypersequentCalculus

/-- The two-component hypersequent `φ ⟹ ψ | ψ ⟹ φ` is `HLJ0ls`-derivable,
dually to `hlj0rs_com_pair` in `LINFromRS.lean`. -/
theorem hlj0ls_com_pair (φ ψ : Formula) :
    HLJ0ls [[φ] ⟹ [ψ], [ψ] ⟹ [φ]] := by
  -- hA: φ, ψ ⟹ φ⋀ψ, via (∧-R) on `φ, ψ ⟹ φ` and `φ, ψ ⟹ ψ`, each
  -- reached by weakening the identity axiom; the first premise also
  -- needs an internal exchange to put the antecedent in the order
  -- `φ, ψ` (dual to hA's `ieR` in `LINFromRS`).
  have hA : HLJ0ls [[φ, ψ] ⟹ [φ ⋀ ψ]] :=
    .andR
      (.ieL [] (.iwL ψ (.id φ)))   -- ψ, φ ⟹ φ  --(ieL)-->  φ, ψ ⟹ φ
      (.iwL φ (.id ψ))             -- φ, ψ ⟹ ψ
  -- hB: ★ (ls) splits the head antecedent `[φ, ψ]` into `[φ]` and `[ψ]`.
  have hB : HLJ0ls [[φ] ⟹ [φ ⋀ ψ], [ψ] ⟹ [φ ⋀ ψ]] := .ls [φ] hA
  -- hC: the cut partner `φ⋀ψ ⟹ ψ` (∧₂-L on `Id ψ`), padded with the
  -- second component `ψ ⟹ φ⋀ψ` via external weakening and exchange so
  -- that the tails of hB and hC line up for the following cut.
  have hC : HLJ0ls [[φ ⋀ ψ] ⟹ [ψ], [ψ] ⟹ [φ ⋀ ψ]] :=
    .andL₂ (.ee [] (.ew ([ψ] ⟹ [φ ⋀ ψ]) (.id ψ)))
  -- hD: cut on `δ = φ⋀ψ` between hB's head and hC's head; the shared
  -- tail `ψ ⟹ φ⋀ψ` is carried along.
  have hD : HLJ0ls [[φ] ⟹ [ψ], [ψ] ⟹ [φ ⋀ ψ]] := .cut hB hC
  -- hE: swap the two components.
  have hE : HLJ0ls [[ψ] ⟹ [φ ⋀ ψ], [φ] ⟹ [ψ]] := .ee [] hD
  -- hF: the cut partner `φ⋀ψ ⟹ φ` (∧₁-L on `Id φ`), padded the same way.
  have hF : HLJ0ls [[φ ⋀ ψ] ⟹ [φ], [φ] ⟹ [ψ]] :=
    .andL₁ (.ee [] (.ew ([φ] ⟹ [ψ]) (.id φ)))
  -- hG: a second cut on `δ = φ⋀ψ` between hE's head and hF's head
  -- reaches `ψ ⟹ φ | φ ⟹ ψ`.
  have hG : HLJ0ls [[ψ] ⟹ [φ], [φ] ⟹ [ψ]] := .cut hE hF
  -- swap once more to match `hlj0rs_com_pair`'s component order.
  exact .ee [] hG

/-- `HLJ⁰ + (ls)` proves the linearity axiom `LIN`. -/
theorem hlj0ls_proves_lin (φ ψ : Formula) :
    HLJ0ls [[] ⟹ [LIN φ ψ]] := by
  -- hG: φ ⟹ ψ | ψ ⟹ φ, from `hlj0ls_com_pair`.
  have hG : HLJ0ls [[φ] ⟹ [ψ], [ψ] ⟹ [φ]] := hlj0ls_com_pair φ ψ
  -- hH: (→-R⁰) discharges the first component's antecedent `φ`.
  have hH : HLJ0ls [[] ⟹ [φ ⇨ ψ], [ψ] ⟹ [φ]] := .impR hG
  -- hI: swap, then (→-R⁰) discharges the second component's antecedent `ψ`.
  have hI : HLJ0ls [[] ⟹ [ψ ⇨ φ], [] ⟹ [φ ⇨ ψ]] := .impR (.ee [] hH)
  -- hJ: (∨₂-R) turns the head `⟹ ψ⇨φ` into `⟹ LIN φ ψ`.
  have hJ : HLJ0ls [[] ⟹ [LIN φ ψ], [] ⟹ [φ ⇨ ψ]] := .orR₂ hI
  -- hK: swap, then (∨₁-R) turns the new head `⟹ φ⇨ψ` into `⟹ LIN φ ψ`,
  -- giving two identical components.
  have hK : HLJ0ls [[] ⟹ [LIN φ ψ], [] ⟹ [LIN φ ψ]] := .orR₁ (.ee [] hJ)
  -- External contraction merges the two identical components.
  exact .ec hK

end HypersequentCalculus
