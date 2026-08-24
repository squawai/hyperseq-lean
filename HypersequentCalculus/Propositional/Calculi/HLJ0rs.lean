/-
The extension `HLJ⁰ + (rs)` of the base hypersequent calculus `HLJ⁰` by
the *right-splitting rule* `(rs)`.

This mirrors `HypersequentCalculus.Propositional.Calculi.HLJ0` exactly
(all 20 constructors are re-listed verbatim, with the head type renamed
from `HLJ0` to `HLJ0rs`) and adds one new constructor `rs`. Re-listing
rather than reusing `HLJ0` as a sub-relation is the simplest, most
transparent way to present a rule-set extension; a more economical
parametrised presentation is left for later.

## The rule `(rs)`

```
   Γ ⟹ Δ₁ ++ Δ₂ | G
  ───────────────────  (rs)
  Γ ⟹ Δ₁ | Γ ⟹ Δ₂ | G
```

`(rs)` splits the succedent of the head component into two pieces
`Δ₁`, `Δ₂`, duplicating the antecedent `Γ` across the two resulting
components. Algebraically this corresponds to the inequality
`(γ → δ₁ ∨ δ₂) ≤ (γ → δ₁) ∨ (γ → δ₂)`, which is equivalent to the
linearity axiom `LIN = (φ → ψ) ∨ (ψ → φ)`: adding `(rs)` to `HLJ⁰` lets
one derive `LIN`, i.e. it moves from intuitionistic logic (INT) toward
Gödel–Dummett logic (GD).

The split position `Δ₁` is an *explicit* argument of the constructor:
unlike, say, `ieR`'s swap position, the conclusion of `(rs)` does not
determine on its own how the succedent `Δ₁ ++ Δ₂` of the premise was
partitioned, so the user of the rule must specify it.
-/

import HypersequentCalculus.Basic
import HypersequentCalculus.Propositional.Calculi.HLJ0

namespace HypersequentCalculus

open scoped HypersequentCalculus

/-- The hypersequent calculus `HLJ⁰ + (rs)`: `HLJ⁰` extended with the
right-splitting rule `(rs)`. `HLJ0rs G` means the hypersequent `G` is
derivable in this system. -/
inductive HLJ0rs : Hypersequent → Prop where

  /- ---- Axioms ---- -/

  /-- `(Id)`  `φ ⟹ φ`. -/
  | id (φ : Formula) :
      HLJ0rs [[φ] ⟹ [φ]]

  /-- `(Bot)`  `⊥ ⟹ φ`. -/
  | botL (φ : Formula) :
      HLJ0rs [[Formula.falsum] ⟹ [φ]]

  /- ---- External structural rules (hypersequent level) ---- -/

  /-- `(ew)` External weakening: adjoin a new component `S`. -/
  | ew (S : Sequent) {G : Hypersequent} :
      HLJ0rs G → HLJ0rs (S :: G)

  /-- `(ec)` External contraction: merge a duplicated component `S`. -/
  | ec {S : Sequent} {G : Hypersequent} :
      HLJ0rs (S :: S :: G) → HLJ0rs (S :: G)

  /-- `(ee)` External exchange: swap adjacent components `S`, `T`.
  `G` is the (explicit) list of components before the swapped pair. -/
  | ee (G : Hypersequent) {S T : Sequent} {H : Hypersequent} :
      HLJ0rs (G ++ S :: T :: H) → HLJ0rs (G ++ T :: S :: H)

  /- ---- Internal structural rules (sequent level; act on the head) ---- -/

  /-- `(iw-L)` Internal weakening (left): add `φ` to the antecedent. -/
  | iwL (φ : Formula) {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0rs ((Γ ⟹ Δ) :: G) → HLJ0rs ((φ :: Γ ⟹ Δ) :: G)

  /-- `(iw-R)` Internal weakening (right): add `ψ` to the succedent. -/
  | iwR (ψ : Formula) {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0rs ((Γ ⟹ Δ) :: G) → HLJ0rs ((Γ ⟹ ψ :: Δ) :: G)

  /-- `(ic-L)` Internal contraction (left). -/
  | icL {φ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0rs ((φ :: φ :: Γ ⟹ Δ) :: G) → HLJ0rs ((φ :: Γ ⟹ Δ) :: G)

  /-- `(ic-R)` Internal contraction (right). -/
  | icR {ψ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0rs ((Γ ⟹ ψ :: ψ :: Δ) :: G) → HLJ0rs ((Γ ⟹ ψ :: Δ) :: G)

  /-- `(ie-L)` Internal exchange (left): swap adjacent `φ`, `ψ` in the
  antecedent. `Γ₁` is the (explicit) prefix before the swapped pair. -/
  | ieL (Γ₁ : List Formula) {φ ψ : Formula} {Γ₂ Δ : List Formula}
        {G : Hypersequent} :
      HLJ0rs ((Γ₁ ++ φ :: ψ :: Γ₂ ⟹ Δ) :: G) →
      HLJ0rs ((Γ₁ ++ ψ :: φ :: Γ₂ ⟹ Δ) :: G)

  /-- `(ie-R)` Internal exchange (right): swap adjacent `φ`, `ψ` in the
  succedent. `Δ₁` is the (explicit) prefix before the swapped pair. -/
  | ieR (Δ₁ : List Formula) {φ ψ : Formula} {Γ Δ₂ : List Formula}
        {G : Hypersequent} :
      HLJ0rs ((Γ ⟹ Δ₁ ++ φ :: ψ :: Δ₂) :: G) →
      HLJ0rs ((Γ ⟹ Δ₁ ++ ψ :: φ :: Δ₂) :: G)

  /- ---- Cut ---- -/

  /-- `(cut)` Cut on the formula `δ`, combining `Γ₀ ⟹ δ :: Δ₀` and
  `δ :: Γ₁ ⟹ Δ₁`. -/
  | cut {Γ₀ Γ₁ Δ₀ Δ₁ : List Formula} {δ : Formula} {G : Hypersequent} :
      HLJ0rs ((Γ₀ ⟹ δ :: Δ₀) :: G) →
      HLJ0rs ((δ :: Γ₁ ⟹ Δ₁) :: G) →
      HLJ0rs ((Γ₀ ++ Γ₁ ⟹ Δ₀ ++ Δ₁) :: G)

  /- ---- Logical rules ---- -/

  /-- `(∧₁-L)`. -/
  | andL₁ {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0rs ((φ₁ :: Γ ⟹ Δ) :: G) → HLJ0rs (((φ₁ ⋀ φ₂) :: Γ ⟹ Δ) :: G)

  /-- `(∧₂-L)`. -/
  | andL₂ {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0rs ((φ₂ :: Γ ⟹ Δ) :: G) → HLJ0rs (((φ₁ ⋀ φ₂) :: Γ ⟹ Δ) :: G)

  /-- `(∧-R)`. -/
  | andR {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0rs ((Γ ⟹ φ₁ :: Δ) :: G) →
      HLJ0rs ((Γ ⟹ φ₂ :: Δ) :: G) →
      HLJ0rs ((Γ ⟹ (φ₁ ⋀ φ₂) :: Δ) :: G)

  /-- `(∨-L)`. -/
  | orL {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0rs ((φ₁ :: Γ ⟹ Δ) :: G) →
      HLJ0rs ((φ₂ :: Γ ⟹ Δ) :: G) →
      HLJ0rs (((φ₁ ⋁ φ₂) :: Γ ⟹ Δ) :: G)

  /-- `(∨₁-R)`. -/
  | orR₁ {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0rs ((Γ ⟹ φ₁ :: Δ) :: G) → HLJ0rs ((Γ ⟹ (φ₁ ⋁ φ₂) :: Δ) :: G)

  /-- `(∨₂-R)`. -/
  | orR₂ {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0rs ((Γ ⟹ φ₂ :: Δ) :: G) → HLJ0rs ((Γ ⟹ (φ₁ ⋁ φ₂) :: Δ) :: G)

  /-- `(→-L)`. -/
  | impL {φ ψ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0rs ((Γ ⟹ φ :: Δ) :: G) →
      HLJ0rs ((ψ :: Γ ⟹ Δ) :: G) →
      HLJ0rs (((φ ⇨ ψ) :: Γ ⟹ Δ) :: G)

  /-- `(→-R⁰)` Implication-right restricted to a single conclusion. -/
  | impR {φ ψ : Formula} {Γ : List Formula} {G : Hypersequent} :
      HLJ0rs ((φ :: Γ ⟹ [ψ]) :: G) → HLJ0rs ((Γ ⟹ [φ ⇨ ψ]) :: G)

  /- ---- Extension rule ---- -/

  /-- `(rs)` ★ Right-splitting: split the head succedent `Δ₁ ++ Δ₂`
  into two components, duplicating the antecedent `Γ`. Algebraically
  `(γ → δ₁ ∨ δ₂) ≤ (γ → δ₁) ∨ (γ → δ₂)`, equivalent to the linearity
  axiom `LIN`. `Δ₁` is explicit because the split position is not
  determined by the conclusion alone. -/
  | rs (Δ₁ : List Formula) {Γ : List Formula} {Δ₂ : List Formula}
       {G : Hypersequent} :
      HLJ0rs ((Γ ⟹ Δ₁ ++ Δ₂) :: G) →
      HLJ0rs ((Γ ⟹ Δ₁) :: (Γ ⟹ Δ₂) :: G)

end HypersequentCalculus
