/-
The first-order hypersequent calculus `ForallHLJ0` (∀HLJ⁰).

Extends the propositional `HLJ0` with first-order quantifier rules
(∀-L, ∀-R, ∃-L, ∃-R).  The eigenvariable side-conditions for ∀-R and
∃-L use `notFreeInHypersequent` and membership in `freeVars` lists.
-/

import HypersequentCalculus.FirstOrder.Syntax.Sequent

namespace HypersequentCalculus

/-- The first-order hypersequent calculus `∀HLJ⁰`.  `ForallHLJ0 G` means the
first-order hypersequent `G` is derivable.  Propositional rules mirror `HLJ0`
but over `FOFormula`/`FOSequent`; quantifier rules are added. -/
inductive ForallHLJ0 : FOHypersequent → Prop where

  /- ---- Axioms ---- -/

  /-- `(Id)` -/
  | id (φ : FOFormula) :
      ForallHLJ0 [⟨[φ], [φ]⟩]

  /-- `(Bot)` -/
  | botL (φ : FOFormula) :
      ForallHLJ0 [⟨[FOFormula.falsum], [φ]⟩]

  /- ---- External structural rules ---- -/

  /-- `(ew)` External weakening. -/
  | ew (S : FOSequent) {G : FOHypersequent} :
      ForallHLJ0 G → ForallHLJ0 (S :: G)

  /-- `(ec)` External contraction. -/
  | ec {S : FOSequent} {G : FOHypersequent} :
      ForallHLJ0 (S :: S :: G) → ForallHLJ0 (S :: G)

  /-- `(ee)` External exchange. -/
  | ee (G : FOHypersequent) {S T : FOSequent} {H : FOHypersequent} :
      ForallHLJ0 (G ++ S :: T :: H) → ForallHLJ0 (G ++ T :: S :: H)

  /- ---- Internal structural rules ---- -/

  /-- `(iw-L)` Internal weakening (left). -/
  | iwL (φ : FOFormula) {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0 (⟨Γ, Δ⟩ :: G) → ForallHLJ0 (⟨φ :: Γ, Δ⟩ :: G)

  /-- `(iw-R)` Internal weakening (right). -/
  | iwR (ψ : FOFormula) {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0 (⟨Γ, Δ⟩ :: G) → ForallHLJ0 (⟨Γ, ψ :: Δ⟩ :: G)

  /-- `(ic-L)` Internal contraction (left). -/
  | icL {φ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0 (⟨φ :: φ :: Γ, Δ⟩ :: G) → ForallHLJ0 (⟨φ :: Γ, Δ⟩ :: G)

  /-- `(ic-R)` Internal contraction (right). -/
  | icR {ψ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0 (⟨Γ, ψ :: ψ :: Δ⟩ :: G) → ForallHLJ0 (⟨Γ, ψ :: Δ⟩ :: G)

  /-- `(ie-L)` Internal exchange (left). -/
  | ieL (Γ₁ : List FOFormula) {φ ψ : FOFormula} {Γ₂ Δ : List FOFormula}
        {G : FOHypersequent} :
      ForallHLJ0 (⟨Γ₁ ++ φ :: ψ :: Γ₂, Δ⟩ :: G) →
      ForallHLJ0 (⟨Γ₁ ++ ψ :: φ :: Γ₂, Δ⟩ :: G)

  /-- `(ie-R)` Internal exchange (right). -/
  | ieR (Δ₁ : List FOFormula) {φ ψ : FOFormula} {Γ Δ₂ : List FOFormula}
        {G : FOHypersequent} :
      ForallHLJ0 (⟨Γ, Δ₁ ++ φ :: ψ :: Δ₂⟩ :: G) →
      ForallHLJ0 (⟨Γ, Δ₁ ++ ψ :: φ :: Δ₂⟩ :: G)

  /- ---- Cut ---- -/

  /-- `(cut)` -/
  | cut {Γ₀ Γ₁ Δ₀ Δ₁ : List FOFormula} {δ : FOFormula} {G : FOHypersequent} :
      ForallHLJ0 (⟨Γ₀, δ :: Δ₀⟩ :: G) →
      ForallHLJ0 (⟨δ :: Γ₁, Δ₁⟩ :: G) →
      ForallHLJ0 (⟨Γ₀ ++ Γ₁, Δ₀ ++ Δ₁⟩ :: G)

  /- ---- Propositional logical rules ---- -/

  /-- `(∧₁-L)` -/
  | andL₁ {φ₁ φ₂ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0 (⟨φ₁ :: Γ, Δ⟩ :: G) →
      ForallHLJ0 (⟨FOFormula.and φ₁ φ₂ :: Γ, Δ⟩ :: G)

  /-- `(∧₂-L)` -/
  | andL₂ {φ₁ φ₂ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0 (⟨φ₂ :: Γ, Δ⟩ :: G) →
      ForallHLJ0 (⟨FOFormula.and φ₁ φ₂ :: Γ, Δ⟩ :: G)

  /-- `(∧-R)` -/
  | andR {φ₁ φ₂ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0 (⟨Γ, φ₁ :: Δ⟩ :: G) →
      ForallHLJ0 (⟨Γ, φ₂ :: Δ⟩ :: G) →
      ForallHLJ0 (⟨Γ, FOFormula.and φ₁ φ₂ :: Δ⟩ :: G)

  /-- `(∨-L)` -/
  | orL {φ₁ φ₂ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0 (⟨φ₁ :: Γ, Δ⟩ :: G) →
      ForallHLJ0 (⟨φ₂ :: Γ, Δ⟩ :: G) →
      ForallHLJ0 (⟨FOFormula.or φ₁ φ₂ :: Γ, Δ⟩ :: G)

  /-- `(∨₁-R)` -/
  | orR₁ {φ₁ φ₂ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0 (⟨Γ, φ₁ :: Δ⟩ :: G) →
      ForallHLJ0 (⟨Γ, FOFormula.or φ₁ φ₂ :: Δ⟩ :: G)

  /-- `(∨₂-R)` -/
  | orR₂ {φ₁ φ₂ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0 (⟨Γ, φ₂ :: Δ⟩ :: G) →
      ForallHLJ0 (⟨Γ, FOFormula.or φ₁ φ₂ :: Δ⟩ :: G)

  /-- `(→-L)` -/
  | impL {φ ψ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0 (⟨Γ, φ :: Δ⟩ :: G) →
      ForallHLJ0 (⟨ψ :: Γ, Δ⟩ :: G) →
      ForallHLJ0 (⟨FOFormula.imp φ ψ :: Γ, Δ⟩ :: G)

  /-- `(→-R⁰)` Implication-right restricted to single conclusion. -/
  | impR {φ ψ : FOFormula} {Γ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0 (⟨φ :: Γ, [ψ]⟩ :: G) →
      ForallHLJ0 (⟨Γ, [FOFormula.imp φ ψ]⟩ :: G)

  /- ---- Quantifier rules ---- -/

  /-- `(∀-R)` Universal generalisation on the right (single-succedent).
  The eigenvariable `x` must not be free in `G` or `Γ`. -/
  | forallR {x : Nat} {φ : FOFormula} {Γ : List FOFormula}
            {G : FOHypersequent} :
      ForallHLJ0 (⟨Γ, [φ]⟩ :: G) →
      notFreeInHypersequent x G →
      x ∉ (Γ.flatMap FOFormula.freeVars) →
      ForallHLJ0 (⟨Γ, [FOFormula.forall_ x φ]⟩ :: G)

  /-- `(∃-L)` Existential elimination on the left.
  The eigenvariable `x` must not be free in `G`, `Γ` (excluding the
  principal formula), or `Δ`. -/
  | existsL {x : Nat} {φ : FOFormula} {Γ Δ : List FOFormula}
            {G : FOHypersequent} :
      ForallHLJ0 (⟨φ :: Γ, Δ⟩ :: G) →
      notFreeInHypersequent x G →
      x ∉ (Γ.flatMap FOFormula.freeVars) →
      x ∉ (Δ.flatMap FOFormula.freeVars) →
      ForallHLJ0 (⟨FOFormula.exists_ x φ :: Γ, Δ⟩ :: G)

  /-- `(∀-L)` Universal instantiation on the left:
  substitute term `t` for variable `x` in `φ`. -/
  | forallL {x : Nat} {φ : FOFormula} {t : FOTerm}
            {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0 (⟨φ.subst x t :: Γ, Δ⟩ :: G) →
      ForallHLJ0 (⟨FOFormula.forall_ x φ :: Γ, Δ⟩ :: G)

  /-- `(∃-R)` Existential witness on the right:
  substitute term `t` for variable `x` in `φ`. -/
  | existsR {x : Nat} {φ : FOFormula} {t : FOTerm}
            {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0 (⟨Γ, φ.subst x t :: Δ⟩ :: G) →
      ForallHLJ0 (⟨Γ, FOFormula.exists_ x φ :: Δ⟩ :: G)

end HypersequentCalculus
