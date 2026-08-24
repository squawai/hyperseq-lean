/-
The base hypersequent calculus `HLJ⁰` for intuitionistic propositional
logic (INT), i.e. the system of Table 1.1 in Imamura–Matsumoto–Quawai.

This is a direct port of the verified prototype
`research/hyperseq-lean/lean/HLJ0.lean` onto the shared
`HypersequentCalculus.Basic` types (`Formula`, `Sequent`,
`Hypersequent`), using the project's scoped notation
(`⊥`, `⋀`, `⋁`, `⇨`, `∼`, `⟹`) instead of the prototype's ad-hoc one.

## Design decisions (ported from the prototype)

1. Every non-structural rule acts on the *head* component of the
   hypersequent (and, within a sequent, on the head of the antecedent
   or succedent). Rearranging components is entirely the job of the
   external exchange rule `ee`; rearranging formulas within a sequent
   is the job of the internal exchange rules `ieL`/`ieR`. This matches
   the way Table 1.1 is stated (rules act on the left-most component).
2. `impR` (the rule `→-R⁰`) is restricted to a single-conclusion
   premise and conclusion: the premise's succedent must be `[ψ]`
   alone, and the conclusion's succedent must be `[φ ⇨ ψ]` alone.
   This restriction is the defining feature of `HLJ⁰`: dropping it
   recovers the (multi-conclusion) classical calculus `HLK`.
3. `iwR` (internal weakening on the right) adds the new formula at the
   *head* of the succedent, matching the "act on the head" convention;
   the paper's right end is reachable via `ieR`.
-/

import HypersequentCalculus.Basic

namespace HypersequentCalculus

open scoped HypersequentCalculus

/-- The hypersequent calculus `HLJ⁰` for intuitionistic propositional
logic. `HLJ0 G` means the hypersequent `G` is derivable in `HLJ⁰`; each
constructor corresponds to one inference rule of Table 1.1. -/
inductive HLJ0 : Hypersequent → Prop where

  /- ---- Axioms ---- -/

  /-- `(Id)`  `φ ⟹ φ`. -/
  | id (φ : Formula) :
      HLJ0 [[φ] ⟹ [φ]]

  /-- `(Bot)`  `⊥ ⟹ φ`. -/
  | botL (φ : Formula) :
      HLJ0 [[Formula.falsum] ⟹ [φ]]

  /- ---- External structural rules (hypersequent level) ---- -/

  /-- `(ew)` External weakening: adjoin a new component `S`. -/
  | ew (S : Sequent) {G : Hypersequent} :
      HLJ0 G → HLJ0 (S :: G)

  /-- `(ec)` External contraction: merge a duplicated component `S`. -/
  | ec {S : Sequent} {G : Hypersequent} :
      HLJ0 (S :: S :: G) → HLJ0 (S :: G)

  /-- `(ee)` External exchange: swap adjacent components `S`, `T`.
  `G` is the (explicit) list of components before the swapped pair. -/
  | ee (G : Hypersequent) {S T : Sequent} {H : Hypersequent} :
      HLJ0 (G ++ S :: T :: H) → HLJ0 (G ++ T :: S :: H)

  /- ---- Internal structural rules (sequent level; act on the head) ---- -/

  /-- `(iw-L)` Internal weakening (left): add `φ` to the antecedent. -/
  | iwL (φ : Formula) {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0 ((Γ ⟹ Δ) :: G) → HLJ0 ((φ :: Γ ⟹ Δ) :: G)

  /-- `(iw-R)` Internal weakening (right): add `ψ` to the succedent. -/
  | iwR (ψ : Formula) {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0 ((Γ ⟹ Δ) :: G) → HLJ0 ((Γ ⟹ ψ :: Δ) :: G)

  /-- `(ic-L)` Internal contraction (left). -/
  | icL {φ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0 ((φ :: φ :: Γ ⟹ Δ) :: G) → HLJ0 ((φ :: Γ ⟹ Δ) :: G)

  /-- `(ic-R)` Internal contraction (right). -/
  | icR {ψ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0 ((Γ ⟹ ψ :: ψ :: Δ) :: G) → HLJ0 ((Γ ⟹ ψ :: Δ) :: G)

  /-- `(ie-L)` Internal exchange (left): swap adjacent `φ`, `ψ` in the
  antecedent. `Γ₁` is the (explicit) prefix before the swapped pair. -/
  | ieL (Γ₁ : List Formula) {φ ψ : Formula} {Γ₂ Δ : List Formula}
        {G : Hypersequent} :
      HLJ0 ((Γ₁ ++ φ :: ψ :: Γ₂ ⟹ Δ) :: G) →
      HLJ0 ((Γ₁ ++ ψ :: φ :: Γ₂ ⟹ Δ) :: G)

  /-- `(ie-R)` Internal exchange (right): swap adjacent `φ`, `ψ` in the
  succedent. `Δ₁` is the (explicit) prefix before the swapped pair. -/
  | ieR (Δ₁ : List Formula) {φ ψ : Formula} {Γ Δ₂ : List Formula}
        {G : Hypersequent} :
      HLJ0 ((Γ ⟹ Δ₁ ++ φ :: ψ :: Δ₂) :: G) →
      HLJ0 ((Γ ⟹ Δ₁ ++ ψ :: φ :: Δ₂) :: G)

  /- ---- Cut ---- -/

  /-- `(cut)` Cut on the formula `δ`, combining `Γ₀ ⟹ δ :: Δ₀` and
  `δ :: Γ₁ ⟹ Δ₁`. -/
  | cut {Γ₀ Γ₁ Δ₀ Δ₁ : List Formula} {δ : Formula} {G : Hypersequent} :
      HLJ0 ((Γ₀ ⟹ δ :: Δ₀) :: G) →
      HLJ0 ((δ :: Γ₁ ⟹ Δ₁) :: G) →
      HLJ0 ((Γ₀ ++ Γ₁ ⟹ Δ₀ ++ Δ₁) :: G)

  /- ---- Logical rules ---- -/

  /-- `(∧₁-L)`. -/
  | andL₁ {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0 ((φ₁ :: Γ ⟹ Δ) :: G) → HLJ0 (((φ₁ ⋀ φ₂) :: Γ ⟹ Δ) :: G)

  /-- `(∧₂-L)`. -/
  | andL₂ {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0 ((φ₂ :: Γ ⟹ Δ) :: G) → HLJ0 (((φ₁ ⋀ φ₂) :: Γ ⟹ Δ) :: G)

  /-- `(∧-R)`. -/
  | andR {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0 ((Γ ⟹ φ₁ :: Δ) :: G) →
      HLJ0 ((Γ ⟹ φ₂ :: Δ) :: G) →
      HLJ0 ((Γ ⟹ (φ₁ ⋀ φ₂) :: Δ) :: G)

  /-- `(∨-L)`. -/
  | orL {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0 ((φ₁ :: Γ ⟹ Δ) :: G) →
      HLJ0 ((φ₂ :: Γ ⟹ Δ) :: G) →
      HLJ0 (((φ₁ ⋁ φ₂) :: Γ ⟹ Δ) :: G)

  /-- `(∨₁-R)`. -/
  | orR₁ {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0 ((Γ ⟹ φ₁ :: Δ) :: G) → HLJ0 ((Γ ⟹ (φ₁ ⋁ φ₂) :: Δ) :: G)

  /-- `(∨₂-R)`. -/
  | orR₂ {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0 ((Γ ⟹ φ₂ :: Δ) :: G) → HLJ0 ((Γ ⟹ (φ₁ ⋁ φ₂) :: Δ) :: G)

  /-- `(→-L)`. -/
  | impL {φ ψ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0 ((Γ ⟹ φ :: Δ) :: G) →
      HLJ0 ((ψ :: Γ ⟹ Δ) :: G) →
      HLJ0 (((φ ⇨ ψ) :: Γ ⟹ Δ) :: G)

  /-- `(→-R⁰)` ★ The core of `HLJ⁰`: implication-right restricted to a
  single conclusion. The premise's succedent must be `[ψ]` alone, and
  the conclusion's succedent must be `[φ ⇨ ψ]` alone. Dropping this
  restriction (allowing an arbitrary side succedent `Δ` in both) gives
  the classical calculus `HLK`. -/
  | impR {φ ψ : Formula} {Γ : List Formula} {G : Hypersequent} :
      HLJ0 ((φ :: Γ ⟹ [ψ]) :: G) → HLJ0 ((Γ ⟹ [φ ⇨ ψ]) :: G)

/- ============================================================
   Worked examples: concrete derivations as Lean terms.
   ============================================================
-/

/-- Example 1: the identity `⟹ φ ⇨ φ`.

Proof figure:
```
       φ ⟹ φ        (Id)
    ───────────────
     ⟹ φ ⇨ φ         (→-R⁰)
```
-/
example (φ : Formula) : HLJ0 [[] ⟹ [φ ⇨ φ]] :=
  HLJ0.impR (HLJ0.id φ)

/-- Example 2: the `K` combinator `⟹ φ ⇨ (ψ ⇨ φ)`.

Proof figure:
```
     φ ⟹ φ           (Id)
  ─────────────
  ψ, φ ⟹ φ           (iw-L)
  ─────────────
  φ ⟹ ψ ⇨ φ          (→-R⁰)
  ─────────────
  ⟹ φ ⇨ ψ ⇨ φ         (→-R⁰)
```
-/
example (φ ψ : Formula) : HLJ0 [[] ⟹ [φ ⇨ ψ ⇨ φ]] :=
  HLJ0.impR (HLJ0.impR (HLJ0.iwL ψ (HLJ0.id φ)))

/-- Example 3: commutativity of conjunction `⟹ (φ ⋀ ψ) ⇨ (ψ ⋀ φ)`.

Proof figure:
```
  φ⋀ψ ⟹ ψ   (∧₂-L on Id ψ)   φ⋀ψ ⟹ φ   (∧₁-L on Id φ)
  ──────────────────────────────────────────────────
             φ⋀ψ ⟹ ψ⋀φ                  (∧-R)
             ──────────────
              ⟹ (φ⋀ψ) ⇨ (ψ⋀φ)          (→-R⁰)
```
-/
example (φ ψ : Formula) : HLJ0 [[] ⟹ [(φ ⋀ ψ) ⇨ (ψ ⋀ φ)]] :=
  HLJ0.impR
    (HLJ0.andR
      (HLJ0.andL₂ (HLJ0.id ψ))   -- φ⋀ψ ⟹ ψ
      (HLJ0.andL₁ (HLJ0.id φ)))  -- φ⋀ψ ⟹ φ

/-- Example 4: a practice derivation exercising external weakening.
Builds the two-component hypersequent `φ ⟹ φ | ψ ⟹ ψ` by first
deriving `ψ ⟹ ψ` with `(Id)` and then adjoining the component `φ ⟹ φ`
at the head with external weakening `(ew)`. -/
example (φ ψ : Formula) :
    HLJ0 [[φ] ⟹ [φ], [ψ] ⟹ [ψ]] :=
  HLJ0.ew ([φ] ⟹ [φ]) (HLJ0.id ψ)

end HypersequentCalculus
