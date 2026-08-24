/-
Theorem 2.1 (1) of Imamura–Matsumoto–Quawai: `HLJ⁰ + (rs) ⊢ ⟹ LIN`.

Ported from the verified prototype
`research/hyperseq-lean/lean/HLJ0rs.lean` (§6) onto the project's
`HLJ0rs` (`Propositional/Calculi/HLJ0rs.lean`) and shared notation.

## The proof figure (paper p.5, read bottom-up)

```
  φ∨ψ ⟹ φ, ψ                          … hA (∨-L, with weakening)
  φ∨ψ ⟹ φ | φ∨ψ ⟹ ψ                   … hB (★ (rs), splitting the head succedent)
  ψ ⟹ φ | φ∨ψ ⟹ ψ                     … hD (cut against ψ ⟹ φ∨ψ)
  φ∨ψ ⟹ ψ | ψ ⟹ φ                     … hE (ee, swap components)
  φ ⟹ ψ | ψ ⟹ φ                       … hG (cut against φ ⟹ φ∨ψ)
  ⟹ φ⇨ψ | ψ ⟹ φ                       … hH (→-R⁰ on the first component)
  ⟹ ψ⇨φ | ⟹ φ⇨ψ                       … hI (→-R⁰ on the second, after ee)
  ⟹ LIN φ ψ | ⟹ φ⇨ψ                   … hJ (∨₂-R)
  ⟹ LIN φ ψ | ⟹ LIN φ ψ               … hK (∨₁-R, after ee)
  ⟹ LIN φ ψ                           … (ec) external contraction
```
-/

import HypersequentCalculus.Basic
import HypersequentCalculus.Propositional.Calculi.HLJ0rs
import HypersequentCalculus.Propositional.Derivations.LIN

namespace HypersequentCalculus

open scoped HypersequentCalculus

/-- The two-component hypersequent `φ ⟹ ψ | ψ ⟹ φ` is `HLJ0rs`-derivable
for *arbitrary* `φ`, `ψ` — even though, for independent atoms `φ ≠ ψ`,
neither component is derivable on its own. This is exactly the
hypersequent invoked in Remark 3.5 as a witness that `HLJ⁰ + (rs)` is
not strongly sound. Split out as an independent lemma since it is
reused verbatim in `LINFromCom.lean`/`LINFromLS.lean`'s counterparts
and cited by Remark 3.5. -/
theorem hlj0rs_com_pair (φ ψ : Formula) :
    HLJ0rs [[φ] ⟹ [ψ], [ψ] ⟹ [φ]] := by
  -- hA: φ∨ψ ⟹ φ, ψ  (∨-L on `φ ⟹ φ, ψ` and `ψ ⟹ φ, ψ`, each reached by
  -- weakening the identity axiom; the first component also needs an
  -- internal exchange to put `φ` at the head of the succedent).
  have hA : HLJ0rs [[φ ⋁ ψ] ⟹ [φ, ψ]] :=
    .orL
      (.ieR [] (.iwR ψ (.id φ)))   -- φ ⟹ ψ, φ  --(ieR)-->  φ ⟹ φ, ψ
      (.iwR φ (.id ψ))             -- ψ ⟹ φ, ψ
  -- hB: ★ (rs) splits the head succedent `[φ, ψ]` into `[φ]` and `[ψ]`.
  have hB : HLJ0rs [[φ ⋁ ψ] ⟹ [φ], [φ ⋁ ψ] ⟹ [ψ]] := .rs [φ] hA
  -- hC: the cut partner `ψ ⟹ φ∨ψ` (∨₂-R on `Id ψ`), padded with the
  -- second component `φ∨ψ ⟹ ψ` via external weakening and exchange so
  -- that the tails of hC and hB line up for the following cut.
  have hC : HLJ0rs [[ψ] ⟹ [φ ⋁ ψ], [φ ⋁ ψ] ⟹ [ψ]] :=
    .orR₂ (.ee [] (.ew ([φ ⋁ ψ] ⟹ [ψ]) (.id ψ)))
  -- hD: cut on `δ = φ∨ψ` between hC's head and hB's first component;
  -- the shared tail `φ∨ψ ⟹ ψ` is carried along.
  have hD : HLJ0rs [[ψ] ⟹ [φ], [φ ⋁ ψ] ⟹ [ψ]] := .cut hC hB
  -- hE: swap the two components.
  have hE : HLJ0rs [[φ ⋁ ψ] ⟹ [ψ], [ψ] ⟹ [φ]] := .ee [] hD
  -- hF: the cut partner `φ ⟹ φ∨ψ` (∨₁-R on `Id φ`), padded the same way.
  have hF : HLJ0rs [[φ] ⟹ [φ ⋁ ψ], [ψ] ⟹ [φ]] :=
    .orR₁ (.ee [] (.ew ([ψ] ⟹ [φ]) (.id φ)))
  -- hG: a second cut on `δ = φ∨ψ` between hF's head and hE's first
  -- component reaches the target `φ ⟹ ψ | ψ ⟹ φ`.
  exact .cut hF hE

/-- ★ Theorem 2.1 (1): `HLJ⁰ + (rs)` proves the linearity axiom `LIN`. -/
theorem hlj0rs_proves_lin (φ ψ : Formula) :
    HLJ0rs [[] ⟹ [LIN φ ψ]] := by
  -- hG: φ ⟹ ψ | ψ ⟹ φ, from `hlj0rs_com_pair`.
  have hG : HLJ0rs [[φ] ⟹ [ψ], [ψ] ⟹ [φ]] := hlj0rs_com_pair φ ψ
  -- hH: (→-R⁰) discharges the first component's antecedent `φ`.
  have hH : HLJ0rs [[] ⟹ [φ ⇨ ψ], [ψ] ⟹ [φ]] := .impR hG
  -- hI: swap, then (→-R⁰) discharges the second component's antecedent `ψ`.
  have hI : HLJ0rs [[] ⟹ [ψ ⇨ φ], [] ⟹ [φ ⇨ ψ]] := .impR (.ee [] hH)
  -- hJ: (∨₂-R) turns the head `⟹ ψ⇨φ` into `⟹ LIN φ ψ` (whose second
  -- disjunct is `ψ⇨φ`).
  have hJ : HLJ0rs [[] ⟹ [LIN φ ψ], [] ⟹ [φ ⇨ ψ]] := .orR₂ hI
  -- hK: swap, then (∨₁-R) turns the new head `⟹ φ⇨ψ` into `⟹ LIN φ ψ`
  -- (whose first disjunct is `φ⇨ψ`), giving two identical components.
  have hK : HLJ0rs [[] ⟹ [LIN φ ψ], [] ⟹ [LIN φ ψ]] := .orR₁ (.ee [] hJ)
  -- External contraction merges the two identical components.
  exact .ec hK

end HypersequentCalculus
