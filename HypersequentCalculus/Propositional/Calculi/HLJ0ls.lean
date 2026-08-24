/-
The extension `HLJ⁰ + (ls)` of the base hypersequent calculus `HLJ⁰` by
the *left-splitting rule* `(ls)`.

This mirrors `HypersequentCalculus.Propositional.Calculi.HLJ0` exactly
(all 20 constructors are re-listed verbatim, with the head type renamed
from `HLJ0` to `HLJ0ls`) and adds one new constructor `ls`. Re-listing
rather than reusing `HLJ0` as a sub-relation is the simplest, most
transparent way to present a rule-set extension; a more economical
parametrised presentation is left for later.

## The rule `(ls)`

```
   Γ₁ ++ Γ₂ ⟹ Δ | G
  ───────────────────  (ls)
  Γ₁ ⟹ Δ | Γ₂ ⟹ Δ | G
```

`(ls)` is the dual of `(rs)`: it splits the *antecedent* of the head
component into two pieces `Γ₁`, `Γ₂`, duplicating the succedent `Δ`
across the two resulting components.

As with `(rs)`, the split position `Γ₁` is an *explicit* argument of
the constructor: the conclusion of `(ls)` does not determine on its
own how the antecedent `Γ₁ ++ Γ₂` of the premise was partitioned, so
the user of the rule must specify it.
-/

import HypersequentCalculus.Basic
import HypersequentCalculus.Propositional.Calculi.HLJ0

namespace HypersequentCalculus

open scoped HypersequentCalculus

/-- The hypersequent calculus `HLJ⁰ + (ls)`: `HLJ⁰` extended with the
left-splitting rule `(ls)`. `HLJ0ls G` means the hypersequent `G` is
derivable in this system. -/
inductive HLJ0ls : Hypersequent → Prop where

  /- ---- Axioms ---- -/

  /-- `(Id)`  `φ ⟹ φ`. -/
  | id (φ : Formula) :
      HLJ0ls [[φ] ⟹ [φ]]

  /-- `(Bot)`  `⊥ ⟹ φ`. -/
  | botL (φ : Formula) :
      HLJ0ls [[Formula.falsum] ⟹ [φ]]

  /- ---- External structural rules (hypersequent level) ---- -/

  /-- `(ew)` External weakening: adjoin a new component `S`. -/
  | ew (S : Sequent) {G : Hypersequent} :
      HLJ0ls G → HLJ0ls (S :: G)

  /-- `(ec)` External contraction: merge a duplicated component `S`. -/
  | ec {S : Sequent} {G : Hypersequent} :
      HLJ0ls (S :: S :: G) → HLJ0ls (S :: G)

  /-- `(ee)` External exchange: swap adjacent components `S`, `T`.
  `G` is the (explicit) list of components before the swapped pair. -/
  | ee (G : Hypersequent) {S T : Sequent} {H : Hypersequent} :
      HLJ0ls (G ++ S :: T :: H) → HLJ0ls (G ++ T :: S :: H)

  /- ---- Internal structural rules (sequent level; act on the head) ---- -/

  /-- `(iw-L)` Internal weakening (left): add `φ` to the antecedent. -/
  | iwL (φ : Formula) {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0ls ((Γ ⟹ Δ) :: G) → HLJ0ls ((φ :: Γ ⟹ Δ) :: G)

  /-- `(iw-R)` Internal weakening (right): add `ψ` to the succedent. -/
  | iwR (ψ : Formula) {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0ls ((Γ ⟹ Δ) :: G) → HLJ0ls ((Γ ⟹ ψ :: Δ) :: G)

  /-- `(ic-L)` Internal contraction (left). -/
  | icL {φ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0ls ((φ :: φ :: Γ ⟹ Δ) :: G) → HLJ0ls ((φ :: Γ ⟹ Δ) :: G)

  /-- `(ic-R)` Internal contraction (right). -/
  | icR {ψ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0ls ((Γ ⟹ ψ :: ψ :: Δ) :: G) → HLJ0ls ((Γ ⟹ ψ :: Δ) :: G)

  /-- `(ie-L)` Internal exchange (left): swap adjacent `φ`, `ψ` in the
  antecedent. `Γ₁` is the (explicit) prefix before the swapped pair. -/
  | ieL (Γ₁ : List Formula) {φ ψ : Formula} {Γ₂ Δ : List Formula}
        {G : Hypersequent} :
      HLJ0ls ((Γ₁ ++ φ :: ψ :: Γ₂ ⟹ Δ) :: G) →
      HLJ0ls ((Γ₁ ++ ψ :: φ :: Γ₂ ⟹ Δ) :: G)

  /-- `(ie-R)` Internal exchange (right): swap adjacent `φ`, `ψ` in the
  succedent. `Δ₁` is the (explicit) prefix before the swapped pair. -/
  | ieR (Δ₁ : List Formula) {φ ψ : Formula} {Γ Δ₂ : List Formula}
        {G : Hypersequent} :
      HLJ0ls ((Γ ⟹ Δ₁ ++ φ :: ψ :: Δ₂) :: G) →
      HLJ0ls ((Γ ⟹ Δ₁ ++ ψ :: φ :: Δ₂) :: G)

  /- ---- Cut ---- -/

  /-- `(cut)` Cut on the formula `δ`, combining `Γ₀ ⟹ δ :: Δ₀` and
  `δ :: Γ₁ ⟹ Δ₁`. -/
  | cut {Γ₀ Γ₁ Δ₀ Δ₁ : List Formula} {δ : Formula} {G : Hypersequent} :
      HLJ0ls ((Γ₀ ⟹ δ :: Δ₀) :: G) →
      HLJ0ls ((δ :: Γ₁ ⟹ Δ₁) :: G) →
      HLJ0ls ((Γ₀ ++ Γ₁ ⟹ Δ₀ ++ Δ₁) :: G)

  /- ---- Logical rules ---- -/

  /-- `(∧₁-L)`. -/
  | andL₁ {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0ls ((φ₁ :: Γ ⟹ Δ) :: G) → HLJ0ls (((φ₁ ⋀ φ₂) :: Γ ⟹ Δ) :: G)

  /-- `(∧₂-L)`. -/
  | andL₂ {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0ls ((φ₂ :: Γ ⟹ Δ) :: G) → HLJ0ls (((φ₁ ⋀ φ₂) :: Γ ⟹ Δ) :: G)

  /-- `(∧-R)`. -/
  | andR {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0ls ((Γ ⟹ φ₁ :: Δ) :: G) →
      HLJ0ls ((Γ ⟹ φ₂ :: Δ) :: G) →
      HLJ0ls ((Γ ⟹ (φ₁ ⋀ φ₂) :: Δ) :: G)

  /-- `(∨-L)`. -/
  | orL {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0ls ((φ₁ :: Γ ⟹ Δ) :: G) →
      HLJ0ls ((φ₂ :: Γ ⟹ Δ) :: G) →
      HLJ0ls (((φ₁ ⋁ φ₂) :: Γ ⟹ Δ) :: G)

  /-- `(∨₁-R)`. -/
  | orR₁ {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0ls ((Γ ⟹ φ₁ :: Δ) :: G) → HLJ0ls ((Γ ⟹ (φ₁ ⋁ φ₂) :: Δ) :: G)

  /-- `(∨₂-R)`. -/
  | orR₂ {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0ls ((Γ ⟹ φ₂ :: Δ) :: G) → HLJ0ls ((Γ ⟹ (φ₁ ⋁ φ₂) :: Δ) :: G)

  /-- `(→-L)`. -/
  | impL {φ ψ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0ls ((Γ ⟹ φ :: Δ) :: G) →
      HLJ0ls ((ψ :: Γ ⟹ Δ) :: G) →
      HLJ0ls (((φ ⇨ ψ) :: Γ ⟹ Δ) :: G)

  /-- `(→-R⁰)` Implication-right restricted to a single conclusion. -/
  | impR {φ ψ : Formula} {Γ : List Formula} {G : Hypersequent} :
      HLJ0ls ((φ :: Γ ⟹ [ψ]) :: G) → HLJ0ls ((Γ ⟹ [φ ⇨ ψ]) :: G)

  /- ---- Extension rule ---- -/

  /-- `(ls)` ★ Left-splitting, the dual of `(rs)`: split the head
  antecedent `Γ₁ ++ Γ₂` into two components, duplicating the succedent
  `Δ`. `Γ₁` is explicit because the split position is not determined
  by the conclusion alone. -/
  | ls (Γ₁ : List Formula) {Γ₂ : List Formula} {Δ : List Formula}
       {G : Hypersequent} :
      HLJ0ls ((Γ₁ ++ Γ₂ ⟹ Δ) :: G) →
      HLJ0ls ((Γ₁ ⟹ Δ) :: (Γ₂ ⟹ Δ) :: G)

end HypersequentCalculus
