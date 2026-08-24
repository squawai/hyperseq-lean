/-
# FormalizedFormalLogic (FFL) integration bridge

This module sketches the integration points between the
`HypersequentCalculus` library and the `FormalizedFormalLogic/Foundation`
(FFL) project (https://github.com/FormalizedFormalLogic/Foundation).

## What FFL is

FFL is a Lean 4 formalisation of propositional, first-order, and modal
logics. Its core types live under the `LO.*` namespace. Key types
relevant to this bridge:

| FFL type                            | HypersequentCalculus type   |
|-------------------------------------|-----------------------------|
| `LO.Propositional.Formula (Fin n)`  | `Formula`                   |
| `LO.Entailment`                     | (no direct counterpart)     |
| `LO.Kripke.Frame`                   | `KripkeModel`               |
| `LO.Axioms.Dummett`                 | `LIN`                       |

## Integration plan

1. **Register an `Entailment` instance** for `HLJ0com`, witnessing that
   `HLJ0com` is a proof system (proves theorems, closed under
   consequence).
2. **Prove `Sound` / `Complete`** instances for `HLJ0com` with respect
   to linear Kripke frames, connecting `HLJ0com.sound` to FFL's
   semantics infrastructure.
3. **Show `LO.Axioms.Dummett ≃ LIN`**: our `LIN φ ψ` is definitionally
   `(φ ⇨ ψ) ⋁ (ψ ⇨ φ)`, which is exactly Dummett's axiom in FFL.

## Current status

FFL is **not** a lakefile dependency. This file therefore defines only
stubs and re-states key results in a form that would feed into FFL's
type-class machinery. No `LO.*` imports are used.
-/

import HypersequentCalculus.Basic
import HypersequentCalculus.Propositional.Calculi.HLJ0com
import HypersequentCalculus.Propositional.Semantics.Kripke
import HypersequentCalculus.Propositional.Derivations.LIN
import HypersequentCalculus.Propositional.Derivations.LINFromCom
import HypersequentCalculus.Propositional.Soundness.GDSoundnessCom

namespace HypersequentCalculus

open scoped HypersequentCalculus

/-! ## 1. Formula translation stubs

In an actual integration the translation would map between
`HypersequentCalculus.Formula` (atoms indexed by `Nat`) and
`LO.Propositional.Formula (Fin n)` (atoms indexed by `Fin n`).
Since FFL is not available, we define identity stubs and prove
the round-trip property trivially. -/

/-- Placeholder for the translation `Formula → LO.Propositional.Formula`.
Identity until FFL is linked. -/
def Formula.toLOFormula (φ : Formula) : Formula := φ

/-- Placeholder for the translation `LO.Propositional.Formula → Formula`.
Identity until FFL is linked. -/
def Formula.fromLOFormula (φ : Formula) : Formula := φ

/-- Round-trip: `fromLOFormula ∘ toLOFormula = id`. -/
theorem Formula.toLO_fromLO (φ : Formula) :
    Formula.fromLOFormula (Formula.toLOFormula φ) = φ := rfl

/-- Round-trip: `toLOFormula ∘ fromLOFormula = id`. -/
theorem Formula.fromLO_toLO (φ : Formula) :
    Formula.toLOFormula (Formula.fromLOFormula φ) = φ := rfl

/-! ## 2. Entailment-like interface for `HLJ0com`

FFL's `LO.Entailment` class expects a `Proves` predicate
`Formula → Prop` together with structural properties (identity,
modus ponens, etc.). We define the predicate here and state the
key derivability result. -/

/-- `HLJ0com.proves φ` means `φ` is a theorem of `HLJ0com`, i.e.
the one-component hypersequent `[] ⟹ [φ]` (empty antecedent,
singleton succedent) is derivable. -/
def HLJ0com.proves (φ : Formula) : Prop := HLJ0com [[] ⟹ [φ]]

/-- `HLJ0com` proves the linearity axiom `LIN φ ψ`. This is the
result that would feed into an FFL `Entailment` instance showing
that `HLJ0com` extends intuitionistic logic by Dummett's axiom. -/
theorem HLJ0com.proves_lin (φ ψ : Formula) :
    HLJ0com.proves (LIN φ ψ) :=
  hlj0com_proves_lin φ ψ

/-! ## 3. Linear Kripke frame

A `LinearKripkeFrame` is a `KripkeModel` whose accessibility
relation is total (any two worlds are comparable). This is the
semantic counterpart of Gödel-Dummett logic, and the class of
models for which `HLJ0com` is sound. -/

/-- A Kripke model with a total (linear) accessibility order. -/
structure LinearKripkeFrame where
  /-- The underlying Kripke model. -/
  model : KripkeModel
  /-- Totality: any two worlds are comparable. -/
  linear : ∀ u v : model.W, model.le u v ∨ model.le v u

/-- Soundness of `HLJ0com` on linear frames: every provable formula
is forced at every world of every linear Kripke model.

This combines `HLJ0com.sound` (soundness for `HValid`) with the
unpacking of `HValid` for a singleton hypersequent `[[] ⟹ [φ]]`. -/
theorem HLJ0com.sound_linear (φ : Formula) (h : HLJ0com.proves φ) :
    ∀ F : LinearKripkeFrame, ∀ w : F.model.W, Force F.model w φ := by
  intro F w
  have hsound := h.sound F.model F.linear w
  obtain ⟨S, hS, hv⟩ := hsound
  -- S must be the unique component [] ⟹ [φ]
  cases List.mem_singleton.mp hS
  -- ValidAt at w with empty antecedent
  have hfs := hv w (F.model.refl w) (fun x hx => nomatch hx)
  obtain ⟨ψ, hψmem, hψforce⟩ := hfs
  cases List.mem_singleton.mp hψmem
  exact hψforce

/-! ## 4. LIN = Dummett correspondence

In FFL, Dummett's axiom schema is `(φ → ψ) ∨ (ψ → φ)`. Our `LIN`
is defined as exactly the same thing. We state this as a
definitional equality. -/

/-- `LIN φ ψ` is definitionally `(φ ⇨ ψ) ⋁ (ψ ⇨ φ)`, which is
Dummett's axiom. In FFL this corresponds to `LO.Axioms.Dummett`. -/
theorem lin_is_dummett (φ ψ : Formula) :
    LIN φ ψ = (φ ⇨ ψ) ⋁ (ψ ⇨ φ) := rfl

/-- The validity of `LIN` on linear frames, stated directly in terms
of `Force` and `LinearKripkeFrame`. An immediate corollary of
`HLJ0com.proves_lin` and `HLJ0com.sound_linear`. -/
theorem LIN_valid_linear (F : LinearKripkeFrame) (φ ψ : Formula) (w : F.model.W) :
    Force F.model w (LIN φ ψ) :=
  HLJ0com.sound_linear (LIN φ ψ) (HLJ0com.proves_lin φ ψ) F w

end HypersequentCalculus
