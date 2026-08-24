/-
The ordinary (non-hypersequent) sequent calculus `LJ⁰` for intuitionistic
propositional logic, together with its classical counterpart `LK⁰`.

`LJ⁰` is obtained from the hypersequent calculus `HLJ⁰`
(`Propositional/Calculi/HLJ0.lean`, Imamura–Matsumoto–Quawai, Table 1.1) by
deleting the bystander component `| G` from every rule and dropping the
external structural rules `ew`, `ec`, `ee`, which only make sense at the
hypersequent level. What remains is a completely ordinary, single-sequent,
Maehara-style sequent calculus: every rule of `HLJ⁰` that acts on the (unique)
active sequent has a direct counterpart here, verbatim, minus the `G`.

Intuitionism enters exactly as it does in `HLJ⁰`: through the single-succedent
restriction on `impR`, whose premise and conclusion both have succedent a
singleton list. Removing that restriction gives the classical calculus `LK⁰`,
defined immediately below; `LJ0.toLK0` is the trivial embedding obtained by
structural induction on derivations.
-/

import HypersequentCalculus.Basic

namespace HypersequentCalculus

open scoped HypersequentCalculus

/-- The ordinary sequent calculus `LJ⁰` for intuitionistic propositional
logic (Maehara-style, multi-succedent, single-conclusion `impR`).

This is `HLJ⁰` with the bystander component `| G` erased from every rule and
the external structural rules `ew`, `ec`, `ee` removed (they are vacuous
without a bystander to act on). -/
inductive LJ0 : Sequent → Prop where
  /-- Identity axiom `φ ⟹ φ`. -/
  | id (φ : Formula) : LJ0 ([φ] ⟹ [φ])
  /-- `⊥` on the left proves anything. -/
  | botL (φ : Formula) : LJ0 ([⊥] ⟹ [φ])
  /-- Antecedent weakening. -/
  | iwL (φ : Formula) {Γ Δ} : LJ0 (Γ ⟹ Δ) → LJ0 (φ :: Γ ⟹ Δ)
  /-- Succedent weakening. -/
  | iwR (ψ : Formula) {Γ Δ} : LJ0 (Γ ⟹ Δ) → LJ0 (Γ ⟹ ψ :: Δ)
  /-- Antecedent contraction. -/
  | icL {φ : Formula} {Γ Δ} : LJ0 (φ :: φ :: Γ ⟹ Δ) → LJ0 (φ :: Γ ⟹ Δ)
  /-- Succedent contraction. -/
  | icR {ψ : Formula} {Γ Δ} : LJ0 (Γ ⟹ ψ :: ψ :: Δ) → LJ0 (Γ ⟹ ψ :: Δ)
  /-- Antecedent exchange at position `Γ₁`. -/
  | ieL (Γ₁ : List Formula) {φ ψ Γ₂ Δ} :
      LJ0 (Γ₁ ++ φ :: ψ :: Γ₂ ⟹ Δ) → LJ0 (Γ₁ ++ ψ :: φ :: Γ₂ ⟹ Δ)
  /-- Succedent exchange at position `Δ₁`. -/
  | ieR (Δ₁ : List Formula) {φ ψ Γ Δ₂} :
      LJ0 (Γ ⟹ Δ₁ ++ φ :: ψ :: Δ₂) → LJ0 (Γ ⟹ Δ₁ ++ ψ :: φ :: Δ₂)
  /-- Cut on the cut formula `δ`. -/
  | cut {Γ₀ Γ₁ Δ₀ Δ₁ : List Formula} {δ : Formula} :
      LJ0 (Γ₀ ⟹ δ :: Δ₀) → LJ0 (δ :: Γ₁ ⟹ Δ₁) →
      LJ0 (Γ₀ ++ Γ₁ ⟹ Δ₀ ++ Δ₁)
  /-- Left conjunction, first conjunct. -/
  | andL₁ {φ₁ φ₂ : Formula} {Γ Δ} :
      LJ0 (φ₁ :: Γ ⟹ Δ) → LJ0 ((φ₁ ⋀ φ₂) :: Γ ⟹ Δ)
  /-- Left conjunction, second conjunct. -/
  | andL₂ {φ₁ φ₂ : Formula} {Γ Δ} :
      LJ0 (φ₂ :: Γ ⟹ Δ) → LJ0 ((φ₁ ⋀ φ₂) :: Γ ⟹ Δ)
  /-- Right conjunction. -/
  | andR {φ₁ φ₂ : Formula} {Γ Δ} :
      LJ0 (Γ ⟹ φ₁ :: Δ) → LJ0 (Γ ⟹ φ₂ :: Δ) → LJ0 (Γ ⟹ (φ₁ ⋀ φ₂) :: Δ)
  /-- Left disjunction. -/
  | orL {φ₁ φ₂ : Formula} {Γ Δ} :
      LJ0 (φ₁ :: Γ ⟹ Δ) → LJ0 (φ₂ :: Γ ⟹ Δ) → LJ0 ((φ₁ ⋁ φ₂) :: Γ ⟹ Δ)
  /-- Right disjunction, first disjunct. -/
  | orR₁ {φ₁ φ₂ : Formula} {Γ Δ} :
      LJ0 (Γ ⟹ φ₁ :: Δ) → LJ0 (Γ ⟹ (φ₁ ⋁ φ₂) :: Δ)
  /-- Right disjunction, second disjunct. -/
  | orR₂ {φ₁ φ₂ : Formula} {Γ Δ} :
      LJ0 (Γ ⟹ φ₂ :: Δ) → LJ0 (Γ ⟹ (φ₁ ⋁ φ₂) :: Δ)
  /-- Left implication (two premises). -/
  | impL {φ ψ : Formula} {Γ Δ} :
      LJ0 (Γ ⟹ φ :: Δ) → LJ0 (ψ :: Γ ⟹ Δ) → LJ0 ((φ ⇨ ψ) :: Γ ⟹ Δ)
  /-- Right implication `(→-R⁰)`, with the single-succedent restriction that
  makes the calculus intuitionistic: the premise's succedent must be the
  singleton `[ψ]`. -/
  | impR {φ ψ : Formula} {Γ} :
      LJ0 (φ :: Γ ⟹ [ψ]) → LJ0 (Γ ⟹ [φ ⇨ ψ])

/-- The ordinary sequent calculus `LK⁰` for classical propositional logic:
identical to `LJ⁰` except that `impR` drops the single-succedent restriction,
allowing arbitrary side succedents `Δ` in both premise and conclusion. -/
inductive LK0 : Sequent → Prop where
  /-- Identity axiom `φ ⟹ φ`. -/
  | id (φ : Formula) : LK0 ([φ] ⟹ [φ])
  /-- `⊥` on the left proves anything. -/
  | botL (φ : Formula) : LK0 ([⊥] ⟹ [φ])
  /-- Antecedent weakening. -/
  | iwL (φ : Formula) {Γ Δ} : LK0 (Γ ⟹ Δ) → LK0 (φ :: Γ ⟹ Δ)
  /-- Succedent weakening. -/
  | iwR (ψ : Formula) {Γ Δ} : LK0 (Γ ⟹ Δ) → LK0 (Γ ⟹ ψ :: Δ)
  /-- Antecedent contraction. -/
  | icL {φ : Formula} {Γ Δ} : LK0 (φ :: φ :: Γ ⟹ Δ) → LK0 (φ :: Γ ⟹ Δ)
  /-- Succedent contraction. -/
  | icR {ψ : Formula} {Γ Δ} : LK0 (Γ ⟹ ψ :: ψ :: Δ) → LK0 (Γ ⟹ ψ :: Δ)
  /-- Antecedent exchange at position `Γ₁`. -/
  | ieL (Γ₁ : List Formula) {φ ψ Γ₂ Δ} :
      LK0 (Γ₁ ++ φ :: ψ :: Γ₂ ⟹ Δ) → LK0 (Γ₁ ++ ψ :: φ :: Γ₂ ⟹ Δ)
  /-- Succedent exchange at position `Δ₁`. -/
  | ieR (Δ₁ : List Formula) {φ ψ Γ Δ₂} :
      LK0 (Γ ⟹ Δ₁ ++ φ :: ψ :: Δ₂) → LK0 (Γ ⟹ Δ₁ ++ ψ :: φ :: Δ₂)
  /-- Cut on the cut formula `δ`. -/
  | cut {Γ₀ Γ₁ Δ₀ Δ₁ : List Formula} {δ : Formula} :
      LK0 (Γ₀ ⟹ δ :: Δ₀) → LK0 (δ :: Γ₁ ⟹ Δ₁) →
      LK0 (Γ₀ ++ Γ₁ ⟹ Δ₀ ++ Δ₁)
  /-- Left conjunction, first conjunct. -/
  | andL₁ {φ₁ φ₂ : Formula} {Γ Δ} :
      LK0 (φ₁ :: Γ ⟹ Δ) → LK0 ((φ₁ ⋀ φ₂) :: Γ ⟹ Δ)
  /-- Left conjunction, second conjunct. -/
  | andL₂ {φ₁ φ₂ : Formula} {Γ Δ} :
      LK0 (φ₂ :: Γ ⟹ Δ) → LK0 ((φ₁ ⋀ φ₂) :: Γ ⟹ Δ)
  /-- Right conjunction. -/
  | andR {φ₁ φ₂ : Formula} {Γ Δ} :
      LK0 (Γ ⟹ φ₁ :: Δ) → LK0 (Γ ⟹ φ₂ :: Δ) → LK0 (Γ ⟹ (φ₁ ⋀ φ₂) :: Δ)
  /-- Left disjunction. -/
  | orL {φ₁ φ₂ : Formula} {Γ Δ} :
      LK0 (φ₁ :: Γ ⟹ Δ) → LK0 (φ₂ :: Γ ⟹ Δ) → LK0 ((φ₁ ⋁ φ₂) :: Γ ⟹ Δ)
  /-- Right disjunction, first disjunct. -/
  | orR₁ {φ₁ φ₂ : Formula} {Γ Δ} :
      LK0 (Γ ⟹ φ₁ :: Δ) → LK0 (Γ ⟹ (φ₁ ⋁ φ₂) :: Δ)
  /-- Right disjunction, second disjunct. -/
  | orR₂ {φ₁ φ₂ : Formula} {Γ Δ} :
      LK0 (Γ ⟹ φ₂ :: Δ) → LK0 (Γ ⟹ (φ₁ ⋁ φ₂) :: Δ)
  /-- Left implication (two premises). -/
  | impL {φ ψ : Formula} {Γ Δ} :
      LK0 (Γ ⟹ φ :: Δ) → LK0 (ψ :: Γ ⟹ Δ) → LK0 ((φ ⇨ ψ) :: Γ ⟹ Δ)
  /-- Right implication, without the single-succedent restriction: `Δ` may be
  an arbitrary (possibly non-singleton) side succedent. -/
  | impR {φ ψ : Formula} {Γ Δ} :
      LK0 (φ :: Γ ⟹ ψ :: Δ) → LK0 (Γ ⟹ (φ ⇨ ψ) :: Δ)

/-- Every `LJ⁰`-derivation is an `LK⁰`-derivation: `LJ⁰` is (rule-for-rule) a
sub-calculus of `LK⁰`, since the two calculi share every rule except `impR`,
where the `LJ⁰` premise `φ :: Γ ⟹ [ψ]` is the special case `Δ = []` of the
`LK⁰` premise `φ :: Γ ⟹ ψ :: Δ`. The embedding is proved by a direct
structural induction on the derivation, translating each `LJ⁰` rule to the
identically-named `LK⁰` rule. -/
theorem LJ0.toLK0 {S : Sequent} (h : LJ0 S) : LK0 S := by
  induction h with
  | id φ => exact LK0.id φ
  | botL φ => exact LK0.botL φ
  | iwL φ _ ih => exact LK0.iwL φ ih
  | iwR ψ _ ih => exact LK0.iwR ψ ih
  | icL _ ih => exact LK0.icL ih
  | icR _ ih => exact LK0.icR ih
  | ieL Γ₁ _ ih => exact LK0.ieL Γ₁ ih
  | ieR Δ₁ _ ih => exact LK0.ieR Δ₁ ih
  | cut _ _ ih₁ ih₂ => exact LK0.cut ih₁ ih₂
  | andL₁ _ ih => exact LK0.andL₁ ih
  | andL₂ _ ih => exact LK0.andL₂ ih
  | andR _ _ ih₁ ih₂ => exact LK0.andR ih₁ ih₂
  | orL _ _ ih₁ ih₂ => exact LK0.orL ih₁ ih₂
  | orR₁ _ ih => exact LK0.orR₁ ih
  | orR₂ _ ih => exact LK0.orR₂ ih
  | impL _ _ ih₁ ih₂ => exact LK0.impL ih₁ ih₂
  | impR _ ih => exact LK0.impR ih

end HypersequentCalculus
