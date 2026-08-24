/-
The extension `HLJ⁰ + (com)` of the base hypersequent calculus `HLJ⁰`
by Avron's *communication rule* `(com)`.

This mirrors `HypersequentCalculus.Propositional.Calculi.HLJ0` exactly
(all 20 constructors are re-listed verbatim, with the head type renamed
from `HLJ0` to `HLJ0com`) and adds one new constructor `com`. Re-listing
rather than reusing `HLJ0` as a sub-relation is the simplest, most
transparent way to present a rule-set extension; a more economical
parametrised presentation is left for later.

## The rule `(com)`

```
  Γ ++ Δ ⟹ Θ | G     Γ' ++ Δ' ⟹ Θ' | G
  ─────────────────────────────────────  (com)
  Γ ++ Δ' ⟹ Θ | Γ' ++ Δ ⟹ Θ' | G
```

`(com)` (Avron 1991) takes two premises, each a hypersequent whose head
sequent's antecedent has been split into two named parts (`Γ ++ Δ` and
`Γ' ++ Δ'` respectively), and produces a two-component hypersequent in
which the "movable" parts `Δ`, `Δ'` have been swapped between the two
premises' head sequents. Both premises share the tail `G`.

`HLJ⁰ + (com)` is sound and complete for Gödel–Dummett logic (GD)
(Avron 1991). Moreover `(com)` makes both `(rs)` and `(ls)` derivable
(Avron's Fact 1.3) — the communication rule alone subsumes the two
splitting rules `HLJ0rs.rs` and `HLJ0ls.ls`. We do not prove this
derivability here; it is stated only as motivation for `(com)`.
-/

import HypersequentCalculus.Basic
import HypersequentCalculus.Propositional.Calculi.HLJ0

namespace HypersequentCalculus

open scoped HypersequentCalculus

/-- The hypersequent calculus `HLJ⁰ + (com)`: `HLJ⁰` extended with
Avron's communication rule `(com)`. `HLJ0com G` means the hypersequent
`G` is derivable in this system. -/
inductive HLJ0com : Hypersequent → Prop where

  /- ---- Axioms ---- -/

  /-- `(Id)`  `φ ⟹ φ`. -/
  | id (φ : Formula) :
      HLJ0com [[φ] ⟹ [φ]]

  /-- `(Bot)`  `⊥ ⟹ φ`. -/
  | botL (φ : Formula) :
      HLJ0com [[Formula.falsum] ⟹ [φ]]

  /- ---- External structural rules (hypersequent level) ---- -/

  /-- `(ew)` External weakening: adjoin a new component `S`. -/
  | ew (S : Sequent) {G : Hypersequent} :
      HLJ0com G → HLJ0com (S :: G)

  /-- `(ec)` External contraction: merge a duplicated component `S`. -/
  | ec {S : Sequent} {G : Hypersequent} :
      HLJ0com (S :: S :: G) → HLJ0com (S :: G)

  /-- `(ee)` External exchange: swap adjacent components `S`, `T`.
  `G` is the (explicit) list of components before the swapped pair. -/
  | ee (G : Hypersequent) {S T : Sequent} {H : Hypersequent} :
      HLJ0com (G ++ S :: T :: H) → HLJ0com (G ++ T :: S :: H)

  /- ---- Internal structural rules (sequent level; act on the head) ---- -/

  /-- `(iw-L)` Internal weakening (left): add `φ` to the antecedent. -/
  | iwL (φ : Formula) {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0com ((Γ ⟹ Δ) :: G) → HLJ0com ((φ :: Γ ⟹ Δ) :: G)

  /-- `(iw-R)` Internal weakening (right): add `ψ` to the succedent. -/
  | iwR (ψ : Formula) {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0com ((Γ ⟹ Δ) :: G) → HLJ0com ((Γ ⟹ ψ :: Δ) :: G)

  /-- `(ic-L)` Internal contraction (left). -/
  | icL {φ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0com ((φ :: φ :: Γ ⟹ Δ) :: G) → HLJ0com ((φ :: Γ ⟹ Δ) :: G)

  /-- `(ic-R)` Internal contraction (right). -/
  | icR {ψ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0com ((Γ ⟹ ψ :: ψ :: Δ) :: G) → HLJ0com ((Γ ⟹ ψ :: Δ) :: G)

  /-- `(ie-L)` Internal exchange (left): swap adjacent `φ`, `ψ` in the
  antecedent. `Γ₁` is the (explicit) prefix before the swapped pair. -/
  | ieL (Γ₁ : List Formula) {φ ψ : Formula} {Γ₂ Δ : List Formula}
        {G : Hypersequent} :
      HLJ0com ((Γ₁ ++ φ :: ψ :: Γ₂ ⟹ Δ) :: G) →
      HLJ0com ((Γ₁ ++ ψ :: φ :: Γ₂ ⟹ Δ) :: G)

  /-- `(ie-R)` Internal exchange (right): swap adjacent `φ`, `ψ` in the
  succedent. `Δ₁` is the (explicit) prefix before the swapped pair. -/
  | ieR (Δ₁ : List Formula) {φ ψ : Formula} {Γ Δ₂ : List Formula}
        {G : Hypersequent} :
      HLJ0com ((Γ ⟹ Δ₁ ++ φ :: ψ :: Δ₂) :: G) →
      HLJ0com ((Γ ⟹ Δ₁ ++ ψ :: φ :: Δ₂) :: G)

  /- ---- Cut ---- -/

  /-- `(cut)` Cut on the formula `δ`, combining `Γ₀ ⟹ δ :: Δ₀` and
  `δ :: Γ₁ ⟹ Δ₁`. -/
  | cut {Γ₀ Γ₁ Δ₀ Δ₁ : List Formula} {δ : Formula} {G : Hypersequent} :
      HLJ0com ((Γ₀ ⟹ δ :: Δ₀) :: G) →
      HLJ0com ((δ :: Γ₁ ⟹ Δ₁) :: G) →
      HLJ0com ((Γ₀ ++ Γ₁ ⟹ Δ₀ ++ Δ₁) :: G)

  /- ---- Logical rules ---- -/

  /-- `(∧₁-L)`. -/
  | andL₁ {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0com ((φ₁ :: Γ ⟹ Δ) :: G) → HLJ0com (((φ₁ ⋀ φ₂) :: Γ ⟹ Δ) :: G)

  /-- `(∧₂-L)`. -/
  | andL₂ {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0com ((φ₂ :: Γ ⟹ Δ) :: G) → HLJ0com (((φ₁ ⋀ φ₂) :: Γ ⟹ Δ) :: G)

  /-- `(∧-R)`. -/
  | andR {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0com ((Γ ⟹ φ₁ :: Δ) :: G) →
      HLJ0com ((Γ ⟹ φ₂ :: Δ) :: G) →
      HLJ0com ((Γ ⟹ (φ₁ ⋀ φ₂) :: Δ) :: G)

  /-- `(∨-L)`. -/
  | orL {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0com ((φ₁ :: Γ ⟹ Δ) :: G) →
      HLJ0com ((φ₂ :: Γ ⟹ Δ) :: G) →
      HLJ0com (((φ₁ ⋁ φ₂) :: Γ ⟹ Δ) :: G)

  /-- `(∨₁-R)`. -/
  | orR₁ {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0com ((Γ ⟹ φ₁ :: Δ) :: G) → HLJ0com ((Γ ⟹ (φ₁ ⋁ φ₂) :: Δ) :: G)

  /-- `(∨₂-R)`. -/
  | orR₂ {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0com ((Γ ⟹ φ₂ :: Δ) :: G) → HLJ0com ((Γ ⟹ (φ₁ ⋁ φ₂) :: Δ) :: G)

  /-- `(→-L)`. -/
  | impL {φ ψ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0com ((Γ ⟹ φ :: Δ) :: G) →
      HLJ0com ((ψ :: Γ ⟹ Δ) :: G) →
      HLJ0com (((φ ⇨ ψ) :: Γ ⟹ Δ) :: G)

  /-- `(→-R⁰)` Implication-right restricted to a single conclusion. -/
  | impR {φ ψ : Formula} {Γ : List Formula} {G : Hypersequent} :
      HLJ0com ((φ :: Γ ⟹ [ψ]) :: G) → HLJ0com ((Γ ⟹ [φ ⇨ ψ]) :: G)

  /- ---- Extension rule ---- -/

  /-- `(com)` ★ Avron's communication rule (Avron 1991). From two
  premises whose head antecedents are each split into a "fixed" part
  (`Γ` resp. `Γ'`) and a "movable" part (`Δ` resp. `Δ'`), produces a
  two-component hypersequent with the movable parts swapped between
  the fixed parts. `HLJ⁰ + (com)` is sound and complete for
  Gödel–Dummett logic (GD); `(com)` makes both `(rs)` and `(ls)`
  derivable (Avron's Fact 1.3). -/
  | com {Γ Δ Θ Γ' Δ' Θ' : List Formula} {G : Hypersequent} :
      HLJ0com ((Γ ++ Δ ⟹ Θ) :: G) →
      HLJ0com ((Γ' ++ Δ' ⟹ Θ') :: G) →
      HLJ0com ((Γ ++ Δ' ⟹ Θ) :: (Γ' ++ Δ ⟹ Θ') :: G)

end HypersequentCalculus
