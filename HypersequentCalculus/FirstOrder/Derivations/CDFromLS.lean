/-
`∀HLJ⁰ + (ls) + (∀-Rms) ⊢ ⟹ CD`, where `CD φ ψ x` is the
*constant-domain axiom*

  `∀x(φ ∨ ψ) → (φ ∨ ∀xψ)`

(with the proviso that `x ∉ FV(φ)`).

The rule `(∀-Rms)` is the multi-succedent generalisation of `(∀-R)`:
it universally quantifies the head succedent while the eigenvariable
condition ranges over the *full* hypersequent context — including the
other components' succedents — rather than just the head component's
antecedent and the tail.

## The derivation (D1)

The key idea is to use `(ls)` to split ψ_x from φ into separate
components, then apply `(∀-Rms)` to quantify ψ_x in the component
that is free of `x`, and close with disjunction introduction and
external contraction.

The full derivation is carried out in `cd_derivable` below: a split
lemma `ψ ⟹ φ | φ ⟹ ψ` (via the conjunction pivot and `(ls)`, as in
`Propositional/Derivations/LINFromLS.lean`), lifted to
`A ⟹ ψ | A ⟹ φ` for `A = ∀x(φ ∨ ψ)` by `(∀-L)`, `(∨-L)` and cuts,
then closed by `(∀-Rms)`, `(∨-R)`, `(ec)` and `(→-R⁰)`.
-/

import HypersequentCalculus.FirstOrder.Calculi.ForallHLJ0

namespace HypersequentCalculus

/-- The first-order hypersequent calculus `∀HLJ⁰ + (ls) + (∀-Rms)`.
Copies every rule of `ForallHLJ0` and adds `(ls)` (left-splitting)
and `(∀-Rms)` (multi-succedent universal right). -/
inductive ForallHLJ0ls : FOHypersequent → Prop where

  /- ---- Axioms ---- -/

  /-- `(Id)` -/
  | id (φ : FOFormula) :
      ForallHLJ0ls [⟨[φ], [φ]⟩]

  /-- `(Bot)` -/
  | botL (φ : FOFormula) :
      ForallHLJ0ls [⟨[FOFormula.falsum], [φ]⟩]

  /- ---- External structural rules ---- -/

  /-- `(ew)` External weakening. -/
  | ew (S : FOSequent) {G : FOHypersequent} :
      ForallHLJ0ls G → ForallHLJ0ls (S :: G)

  /-- `(ec)` External contraction. -/
  | ec {S : FOSequent} {G : FOHypersequent} :
      ForallHLJ0ls (S :: S :: G) → ForallHLJ0ls (S :: G)

  /-- `(ee)` External exchange. -/
  | ee (G : FOHypersequent) {S T : FOSequent} {H : FOHypersequent} :
      ForallHLJ0ls (G ++ S :: T :: H) → ForallHLJ0ls (G ++ T :: S :: H)

  /- ---- Internal structural rules ---- -/

  /-- `(iw-L)` Internal weakening (left). -/
  | iwL (φ : FOFormula) {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0ls (⟨Γ, Δ⟩ :: G) → ForallHLJ0ls (⟨φ :: Γ, Δ⟩ :: G)

  /-- `(iw-R)` Internal weakening (right). -/
  | iwR (ψ : FOFormula) {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0ls (⟨Γ, Δ⟩ :: G) → ForallHLJ0ls (⟨Γ, ψ :: Δ⟩ :: G)

  /-- `(ic-L)` Internal contraction (left). -/
  | icL {φ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0ls (⟨φ :: φ :: Γ, Δ⟩ :: G) → ForallHLJ0ls (⟨φ :: Γ, Δ⟩ :: G)

  /-- `(ic-R)` Internal contraction (right). -/
  | icR {ψ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0ls (⟨Γ, ψ :: ψ :: Δ⟩ :: G) → ForallHLJ0ls (⟨Γ, ψ :: Δ⟩ :: G)

  /-- `(ie-L)` Internal exchange (left). -/
  | ieL (Γ₁ : List FOFormula) {φ ψ : FOFormula} {Γ₂ Δ : List FOFormula}
        {G : FOHypersequent} :
      ForallHLJ0ls (⟨Γ₁ ++ φ :: ψ :: Γ₂, Δ⟩ :: G) →
      ForallHLJ0ls (⟨Γ₁ ++ ψ :: φ :: Γ₂, Δ⟩ :: G)

  /-- `(ie-R)` Internal exchange (right). -/
  | ieR (Δ₁ : List FOFormula) {φ ψ : FOFormula} {Γ Δ₂ : List FOFormula}
        {G : FOHypersequent} :
      ForallHLJ0ls (⟨Γ, Δ₁ ++ φ :: ψ :: Δ₂⟩ :: G) →
      ForallHLJ0ls (⟨Γ, Δ₁ ++ ψ :: φ :: Δ₂⟩ :: G)

  /- ---- Cut ---- -/

  /-- `(cut)` -/
  | cut {Γ₀ Γ₁ Δ₀ Δ₁ : List FOFormula} {δ : FOFormula} {G : FOHypersequent} :
      ForallHLJ0ls (⟨Γ₀, δ :: Δ₀⟩ :: G) →
      ForallHLJ0ls (⟨δ :: Γ₁, Δ₁⟩ :: G) →
      ForallHLJ0ls (⟨Γ₀ ++ Γ₁, Δ₀ ++ Δ₁⟩ :: G)

  /- ---- Propositional logical rules ---- -/

  /-- `(∧₁-L)` -/
  | andL₁ {φ₁ φ₂ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0ls (⟨φ₁ :: Γ, Δ⟩ :: G) →
      ForallHLJ0ls (⟨FOFormula.and φ₁ φ₂ :: Γ, Δ⟩ :: G)

  /-- `(∧₂-L)` -/
  | andL₂ {φ₁ φ₂ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0ls (⟨φ₂ :: Γ, Δ⟩ :: G) →
      ForallHLJ0ls (⟨FOFormula.and φ₁ φ₂ :: Γ, Δ⟩ :: G)

  /-- `(∧-R)` -/
  | andR {φ₁ φ₂ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0ls (⟨Γ, φ₁ :: Δ⟩ :: G) →
      ForallHLJ0ls (⟨Γ, φ₂ :: Δ⟩ :: G) →
      ForallHLJ0ls (⟨Γ, FOFormula.and φ₁ φ₂ :: Δ⟩ :: G)

  /-- `(∨-L)` -/
  | orL {φ₁ φ₂ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0ls (⟨φ₁ :: Γ, Δ⟩ :: G) →
      ForallHLJ0ls (⟨φ₂ :: Γ, Δ⟩ :: G) →
      ForallHLJ0ls (⟨FOFormula.or φ₁ φ₂ :: Γ, Δ⟩ :: G)

  /-- `(∨₁-R)` -/
  | orR₁ {φ₁ φ₂ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0ls (⟨Γ, φ₁ :: Δ⟩ :: G) →
      ForallHLJ0ls (⟨Γ, FOFormula.or φ₁ φ₂ :: Δ⟩ :: G)

  /-- `(∨₂-R)` -/
  | orR₂ {φ₁ φ₂ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0ls (⟨Γ, φ₂ :: Δ⟩ :: G) →
      ForallHLJ0ls (⟨Γ, FOFormula.or φ₁ φ₂ :: Δ⟩ :: G)

  /-- `(→-L)` -/
  | impL {φ ψ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0ls (⟨Γ, φ :: Δ⟩ :: G) →
      ForallHLJ0ls (⟨ψ :: Γ, Δ⟩ :: G) →
      ForallHLJ0ls (⟨FOFormula.imp φ ψ :: Γ, Δ⟩ :: G)

  /-- `(→-R⁰)` Implication-right restricted to single conclusion. -/
  | impR {φ ψ : FOFormula} {Γ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0ls (⟨φ :: Γ, [ψ]⟩ :: G) →
      ForallHLJ0ls (⟨Γ, [FOFormula.imp φ ψ]⟩ :: G)

  /- ---- Quantifier rules ---- -/

  /-- `(∀-R)` Universal generalisation on the right (single-succedent).
  The eigenvariable `x` must not be free in `G` or `Γ`. -/
  | forallR {x : Nat} {φ : FOFormula} {Γ : List FOFormula}
            {G : FOHypersequent} :
      ForallHLJ0ls (⟨Γ, [φ]⟩ :: G) →
      notFreeInHypersequent x G →
      x ∉ (Γ.flatMap FOFormula.freeVars) →
      ForallHLJ0ls (⟨Γ, [FOFormula.forall_ x φ]⟩ :: G)

  /-- `(∃-L)` Existential elimination on the left. -/
  | existsL {x : Nat} {φ : FOFormula} {Γ Δ : List FOFormula}
            {G : FOHypersequent} :
      ForallHLJ0ls (⟨φ :: Γ, Δ⟩ :: G) →
      notFreeInHypersequent x G →
      x ∉ (Γ.flatMap FOFormula.freeVars) →
      x ∉ (Δ.flatMap FOFormula.freeVars) →
      ForallHLJ0ls (⟨FOFormula.exists_ x φ :: Γ, Δ⟩ :: G)

  /-- `(∀-L)` Universal instantiation on the left. -/
  | forallL {x : Nat} {φ : FOFormula} {t : FOTerm}
            {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0ls (⟨φ.subst x t :: Γ, Δ⟩ :: G) →
      ForallHLJ0ls (⟨FOFormula.forall_ x φ :: Γ, Δ⟩ :: G)

  /-- `(∃-R)` Existential witness on the right. -/
  | existsR {x : Nat} {φ : FOFormula} {t : FOTerm}
            {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0ls (⟨Γ, φ.subst x t :: Δ⟩ :: G) →
      ForallHLJ0ls (⟨Γ, FOFormula.exists_ x φ :: Δ⟩ :: G)

  /- ---- Extension rules ---- -/

  /-- `(ls)` Left-splitting: split the head antecedent into two
  components, duplicating the succedent. -/
  | ls (Γ₁ : List FOFormula) {Γ₂ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0ls (⟨Γ₁ ++ Γ₂, Δ⟩ :: G) →
      ForallHLJ0ls (⟨Γ₁, Δ⟩ :: ⟨Γ₂, Δ⟩ :: G)

  /-- `(∀-Rms)` Multi-succedent universal right: generalise the head
  succedent while the eigenvariable condition covers the full
  hypersequent tail (including other components' succedents). -/
  | forallR_ms {x : Nat} {φ : FOFormula} {Γ : List FOFormula}
               {G : FOHypersequent} :
      notFreeInHypersequent x (⟨Γ, []⟩ :: G) →
      ForallHLJ0ls (⟨Γ, [φ]⟩ :: G) →
      ForallHLJ0ls (⟨Γ, [FOFormula.forall_ x φ]⟩ :: G)

/-- The constant-domain axiom `CD(φ, ψ, x) := ∀x(φ ∨ ψ) → (φ ∨ ∀xψ)`. -/
def CD (φ ψ : FOFormula) (x : Nat) : FOFormula :=
  .imp (.forall_ x (.or φ ψ)) (.or φ (.forall_ x ψ))

/-- Substituting a variable for itself is the identity on terms. -/
theorem FOTerm.subst_var_self (x : Nat) :
    ∀ t : FOTerm, FOTerm.subst x (.var x) t = t
  | .var n => by
      simp only [FOTerm.subst]
      split
      · next h => rw [h]
      · rfl
  | .func f ts => by
      simp only [FOTerm.subst]
      congr 1
      have h : ∀ t ∈ ts, FOTerm.subst x (.var x) t = t := fun t ht =>
        FOTerm.subst_var_self x t
      rw [List.map_congr_left h]
      exact List.map_id' ts

/-- Substituting a variable for itself is the identity on formulas. -/
theorem FOFormula.subst_var_self (x : Nat) :
    ∀ φ : FOFormula, FOFormula.subst x (.var x) φ = φ
  | .rel r ts => by
      simp only [FOFormula.subst]
      congr 1
      have h : ∀ t ∈ ts, FOTerm.subst x (.var x) t = t := fun t _ =>
        FOTerm.subst_var_self x t
      rw [List.map_congr_left h]
      exact List.map_id' ts
  | .falsum => rfl
  | .and φ ψ => by
      simp only [FOFormula.subst]
      rw [subst_var_self x φ, subst_var_self x ψ]
  | .or φ ψ => by
      simp only [FOFormula.subst]
      rw [subst_var_self x φ, subst_var_self x ψ]
  | .imp φ ψ => by
      simp only [FOFormula.subst]
      rw [subst_var_self x φ, subst_var_self x ψ]
  | .forall_ y φ => by
      simp only [FOFormula.subst]
      split
      · rfl
      · rw [subst_var_self x φ]
  | .exists_ y φ => by
      simp only [FOFormula.subst]
      split
      · rfl
      · rw [subst_var_self x φ]

/-- `∀HLJ⁰ + (ls) + (∀-Rms)` proves the constant-domain axiom `CD`,
provided `x` is not free in `φ`. -/
theorem cd_derivable (φ ψ : FOFormula) (x : Nat)
    (hx : x ∉ φ.freeVars) :
    ForallHLJ0ls [⟨[], [CD φ ψ x]⟩] :=
  -- Abbreviation: `A := ∀x(φ ∨ ψ)`, the antecedent of `CD`.
  let A : FOFormula := .forall_ x (.or φ ψ)
  by
  -- ────────────────────────────────────────────────────────────────
  -- Stage 1: split lemma `ψ ⟹ φ | φ ⟹ ψ`, via the conjunction pivot
  -- `φ ⋀ ψ` and `(ls)` (same figure as `hlj0ls_com_pair` in
  -- `Propositional/Derivations/LINFromLS.lean`).
  -- ────────────────────────────────────────────────────────────────
  -- s1: `φ, ψ ⟹ φ⋀ψ` by (∧-R) on weakened identities.
  have s1 : ForallHLJ0ls [⟨[φ, ψ], [.and φ ψ]⟩] :=
    .andR
      (.ieL [] (.iwL ψ (.id φ)))   -- ψ, φ ⟹ φ  --(ieL)-->  φ, ψ ⟹ φ
      (.iwL φ (.id ψ))             -- φ, ψ ⟹ ψ
  -- s2: ★ (ls) splits the head antecedent `[φ, ψ]` into `[φ]` and `[ψ]`.
  have s2 : ForallHLJ0ls [⟨[φ], [.and φ ψ]⟩, ⟨[ψ], [.and φ ψ]⟩] := .ls [φ] s1
  -- s3: cut partner `φ⋀ψ ⟹ ψ`, padded with the second component.
  have s3 : ForallHLJ0ls [⟨[.and φ ψ], [ψ]⟩, ⟨[ψ], [.and φ ψ]⟩] :=
    .andL₂ (.ee [] (.ew ⟨[ψ], [.and φ ψ]⟩ (.id ψ)))
  -- s4: cut on `φ⋀ψ` gives `φ ⟹ ψ | ψ ⟹ φ⋀ψ`.
  have s4 : ForallHLJ0ls [⟨[φ], [ψ]⟩, ⟨[ψ], [.and φ ψ]⟩] := .cut s2 s3
  -- s5: swap the two components.
  have s5 : ForallHLJ0ls [⟨[ψ], [.and φ ψ]⟩, ⟨[φ], [ψ]⟩] := .ee [] s4
  -- s6: cut partner `φ⋀ψ ⟹ φ`, padded the same way.
  have s6 : ForallHLJ0ls [⟨[.and φ ψ], [φ]⟩, ⟨[φ], [ψ]⟩] :=
    .andL₁ (.ee [] (.ew ⟨[φ], [ψ]⟩ (.id φ)))
  -- split: second cut on `φ⋀ψ` reaches `ψ ⟹ φ | φ ⟹ ψ`.
  have split : ForallHLJ0ls [⟨[ψ], [φ]⟩, ⟨[φ], [ψ]⟩] := .cut s5 s6
  -- ────────────────────────────────────────────────────────────────
  -- Stage 2: lift to `A = ∀x(φ ∨ ψ)`, reaching `A ⟹ ψ | A ⟹ φ`.
  -- ────────────────────────────────────────────────────────────────
  -- `A ⟹ φ∨ψ` (instantiating `t := x`), in an arbitrary tail context.
  have hsub : FOFormula.subst x (.var x) (.or φ ψ) = .or φ ψ :=
    FOFormula.subst_var_self x _
  have h7 : ∀ S : FOSequent, ForallHLJ0ls [⟨[A], [.or φ ψ]⟩, S] := by
    intro S
    apply ForallHLJ0ls.forallL (t := .var x)
    rw [hsub]
    exact .ee [] (.ew S (.id (.or φ ψ)))
  -- h8: `φ ⟹ φ | φ ⟹ ψ` (identity padded with a weakened component).
  have h8 : ForallHLJ0ls [⟨[φ], [φ]⟩, ⟨[φ], [ψ]⟩] :=
    .ee [] (.ew ⟨[φ], [ψ]⟩ (.id φ))
  -- h9: (∨-L) on h8 and the split lemma: `φ∨ψ ⟹ φ | φ ⟹ ψ`.
  have h9 : ForallHLJ0ls [⟨[.or φ ψ], [φ]⟩, ⟨[φ], [ψ]⟩] := .orL h8 split
  -- h10: cut on `φ∨ψ` gives `A ⟹ φ | φ ⟹ ψ`.
  have h10 : ForallHLJ0ls [⟨[A], [φ]⟩, ⟨[φ], [ψ]⟩] :=
    .cut (h7 ⟨[φ], [ψ]⟩) h9
  -- h11: swap; also pad an identity on `ψ` with the new tail.
  have h11 : ForallHLJ0ls [⟨[φ], [ψ]⟩, ⟨[A], [φ]⟩] := .ee [] h10
  have h11b : ForallHLJ0ls [⟨[ψ], [ψ]⟩, ⟨[A], [φ]⟩] :=
    .ee [] (.ew ⟨[A], [φ]⟩ (.id ψ))
  -- h12: (∨-L) gives `φ∨ψ ⟹ ψ | A ⟹ φ`.
  have h12 : ForallHLJ0ls [⟨[.or φ ψ], [ψ]⟩, ⟨[A], [φ]⟩] := .orL h11 h11b
  -- h13: cut on `φ∨ψ` gives `A ⟹ ψ | A ⟹ φ`.
  have h13 : ForallHLJ0ls [⟨[A], [ψ]⟩, ⟨[A], [φ]⟩] :=
    .cut (h7 ⟨[A], [φ]⟩) h12
  -- ────────────────────────────────────────────────────────────────
  -- Stage 3: (∀-Rms), disjunction introduction, external contraction.
  -- ────────────────────────────────────────────────────────────────
  -- Eigenvariable condition: `x` is bound in `A` and not free in `φ`.
  have hA_fv : x ∉ A.freeVars := by
    intro h
    simp only [A, FOFormula.freeVars] at h
    have := (List.mem_filter.mp h).2
    simp at this
  have hfree : notFreeInHypersequent x [⟨[A], []⟩, ⟨[A], [φ]⟩] := by
    simp [notFreeInHypersequent, FOHypersequent.freeVars, FOSequent.freeVars]
    exact ⟨hA_fv, hx⟩
  -- h14: (∀-Rms) quantifies `ψ` in the head component.
  have h14 : ForallHLJ0ls [⟨[A], [.forall_ x ψ]⟩, ⟨[A], [φ]⟩] :=
    .forallR_ms hfree h13
  -- h15: (∨₂-R) then (∨₁-R) make both components `A ⟹ φ ∨ ∀xψ`.
  have h15 : ForallHLJ0ls
      [⟨[A], [.or φ (.forall_ x ψ)]⟩, ⟨[A], [.or φ (.forall_ x ψ)]⟩] :=
    .orR₁ (.ee [] (.orR₂ h14))
  -- (ec) merges the duplicate components, (→-R⁰) discharges `A`.
  exact .impR (.ec h15)

end HypersequentCalculus
