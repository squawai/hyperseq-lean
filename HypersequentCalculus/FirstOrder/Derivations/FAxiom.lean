/-
The F axiom and its derivability in `ForallHLJ0com`.

## ForallHLJ0com

The first-order hypersequent calculus `ForallHLJ0` extended with:
- Avron's communication rule `(com)` (from the propositional `HLJ0com`),
- A modified existential elimination rule `(exists-L_m)` that splits the
  eigenvariable side-condition across two sequent components.

## The F axiom

The F axiom schema is:
  `forall x. ((phi -> delta) | psi) -> ((exists x. phi -> delta) | psi)`
where `x` is not free in `delta` or `psi`.

This axiom is derivable in `ForallHLJ0com` but not valid in all linear
first-order Kripke models (i.e. it is not a theorem of `forall-INT + LIN`).
-/

import HypersequentCalculus.FirstOrder.Calculi.ForallHLJ0
import HypersequentCalculus.FirstOrder.Semantics.FOKripke
import HypersequentCalculus.FirstOrder.Derivations.CDFromLS

namespace HypersequentCalculus

-- ────────────────────────────────────────────────────────────────
-- ForallHLJ0com: ForallHLJ0 + (com) + (exists-L_m)
-- ────────────────────────────────────────────────────────────────

/-- The first-order hypersequent calculus `ForallHLJ0` extended with the
communication rule `(com)` and a modified existential-left rule `(exists-L_m)`
whose eigenvariable condition is split across two sequent components. -/
inductive ForallHLJ0com : FOHypersequent → Prop where

  /- ---- Axioms ---- -/

  | id (φ : FOFormula) :
      ForallHLJ0com [⟨[φ], [φ]⟩]

  | botL (φ : FOFormula) :
      ForallHLJ0com [⟨[FOFormula.falsum], [φ]⟩]

  /- ---- External structural rules ---- -/

  | ew (S : FOSequent) {G : FOHypersequent} :
      ForallHLJ0com G → ForallHLJ0com (S :: G)

  | ec {S : FOSequent} {G : FOHypersequent} :
      ForallHLJ0com (S :: S :: G) → ForallHLJ0com (S :: G)

  | ee (G : FOHypersequent) {S T : FOSequent} {H : FOHypersequent} :
      ForallHLJ0com (G ++ S :: T :: H) → ForallHLJ0com (G ++ T :: S :: H)

  /- ---- Internal structural rules ---- -/

  | iwL (φ : FOFormula) {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0com (⟨Γ, Δ⟩ :: G) → ForallHLJ0com (⟨φ :: Γ, Δ⟩ :: G)

  | iwR (ψ : FOFormula) {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0com (⟨Γ, Δ⟩ :: G) → ForallHLJ0com (⟨Γ, ψ :: Δ⟩ :: G)

  | icL {φ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0com (⟨φ :: φ :: Γ, Δ⟩ :: G) → ForallHLJ0com (⟨φ :: Γ, Δ⟩ :: G)

  | icR {ψ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0com (⟨Γ, ψ :: ψ :: Δ⟩ :: G) → ForallHLJ0com (⟨Γ, ψ :: Δ⟩ :: G)

  | ieL (Γ₁ : List FOFormula) {φ ψ : FOFormula} {Γ₂ Δ : List FOFormula}
        {G : FOHypersequent} :
      ForallHLJ0com (⟨Γ₁ ++ φ :: ψ :: Γ₂, Δ⟩ :: G) →
      ForallHLJ0com (⟨Γ₁ ++ ψ :: φ :: Γ₂, Δ⟩ :: G)

  | ieR (Δ₁ : List FOFormula) {φ ψ : FOFormula} {Γ Δ₂ : List FOFormula}
        {G : FOHypersequent} :
      ForallHLJ0com (⟨Γ, Δ₁ ++ φ :: ψ :: Δ₂⟩ :: G) →
      ForallHLJ0com (⟨Γ, Δ₁ ++ ψ :: φ :: Δ₂⟩ :: G)

  /- ---- Cut ---- -/

  | cut {Γ₀ Γ₁ Δ₀ Δ₁ : List FOFormula} {δ : FOFormula} {G : FOHypersequent} :
      ForallHLJ0com (⟨Γ₀, δ :: Δ₀⟩ :: G) →
      ForallHLJ0com (⟨δ :: Γ₁, Δ₁⟩ :: G) →
      ForallHLJ0com (⟨Γ₀ ++ Γ₁, Δ₀ ++ Δ₁⟩ :: G)

  /- ---- Propositional logical rules ---- -/

  | andL₁ {φ₁ φ₂ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0com (⟨φ₁ :: Γ, Δ⟩ :: G) →
      ForallHLJ0com (⟨FOFormula.and φ₁ φ₂ :: Γ, Δ⟩ :: G)

  | andL₂ {φ₁ φ₂ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0com (⟨φ₂ :: Γ, Δ⟩ :: G) →
      ForallHLJ0com (⟨FOFormula.and φ₁ φ₂ :: Γ, Δ⟩ :: G)

  | andR {φ₁ φ₂ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0com (⟨Γ, φ₁ :: Δ⟩ :: G) →
      ForallHLJ0com (⟨Γ, φ₂ :: Δ⟩ :: G) →
      ForallHLJ0com (⟨Γ, FOFormula.and φ₁ φ₂ :: Δ⟩ :: G)

  | orL {φ₁ φ₂ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0com (⟨φ₁ :: Γ, Δ⟩ :: G) →
      ForallHLJ0com (⟨φ₂ :: Γ, Δ⟩ :: G) →
      ForallHLJ0com (⟨FOFormula.or φ₁ φ₂ :: Γ, Δ⟩ :: G)

  | orR₁ {φ₁ φ₂ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0com (⟨Γ, φ₁ :: Δ⟩ :: G) →
      ForallHLJ0com (⟨Γ, FOFormula.or φ₁ φ₂ :: Δ⟩ :: G)

  | orR₂ {φ₁ φ₂ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0com (⟨Γ, φ₂ :: Δ⟩ :: G) →
      ForallHLJ0com (⟨Γ, FOFormula.or φ₁ φ₂ :: Δ⟩ :: G)

  | impL {φ ψ : FOFormula} {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0com (⟨Γ, φ :: Δ⟩ :: G) →
      ForallHLJ0com (⟨ψ :: Γ, Δ⟩ :: G) →
      ForallHLJ0com (⟨FOFormula.imp φ ψ :: Γ, Δ⟩ :: G)

  | impR {φ ψ : FOFormula} {Γ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0com (⟨φ :: Γ, [ψ]⟩ :: G) →
      ForallHLJ0com (⟨Γ, [FOFormula.imp φ ψ]⟩ :: G)

  /- ---- Quantifier rules ---- -/

  | forallR {x : Nat} {φ : FOFormula} {Γ : List FOFormula}
            {G : FOHypersequent} :
      ForallHLJ0com (⟨Γ, [φ]⟩ :: G) →
      notFreeInHypersequent x G →
      x ∉ (Γ.flatMap FOFormula.freeVars) →
      ForallHLJ0com (⟨Γ, [FOFormula.forall_ x φ]⟩ :: G)

  | existsL {x : Nat} {φ : FOFormula} {Γ Δ : List FOFormula}
            {G : FOHypersequent} :
      ForallHLJ0com (⟨φ :: Γ, Δ⟩ :: G) →
      notFreeInHypersequent x G →
      x ∉ (Γ.flatMap FOFormula.freeVars) →
      x ∉ (Δ.flatMap FOFormula.freeVars) →
      ForallHLJ0com (⟨FOFormula.exists_ x φ :: Γ, Δ⟩ :: G)

  | forallL {x : Nat} {φ : FOFormula} {t : FOTerm}
            {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0com (⟨φ.subst x t :: Γ, Δ⟩ :: G) →
      ForallHLJ0com (⟨FOFormula.forall_ x φ :: Γ, Δ⟩ :: G)

  | existsR {x : Nat} {φ : FOFormula} {t : FOTerm}
            {Γ Δ : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0com (⟨Γ, φ.subst x t :: Δ⟩ :: G) →
      ForallHLJ0com (⟨Γ, FOFormula.exists_ x φ :: Δ⟩ :: G)

  /- ---- Extension rules ---- -/

  /-- `(com)` Avron's communication rule, lifted to first-order sequents. -/
  | com {Γ Δ Θ Γ' Δ' Θ' : List FOFormula} {G : FOHypersequent} :
      ForallHLJ0com (⟨Γ ++ Δ, Θ⟩ :: G) →
      ForallHLJ0com (⟨Γ' ++ Δ', Θ'⟩ :: G) →
      ForallHLJ0com (⟨Γ ++ Δ', Θ⟩ :: ⟨Γ' ++ Δ, Θ'⟩ :: G)

  /-- `(exists-L_m)` Modified existential-left rule.
  The eigenvariable side-condition is split: `x` must not be free in
  the succedent `Δ` (first component) or the antecedent `Γ` (second
  component) or the tail `G`, but may be free in `φ`. -/
  | existsL_m {x : Nat} {φ : FOFormula} {Γ Δ : List FOFormula}
              {G : FOHypersequent} :
      notFreeInHypersequent x (⟨[], Δ⟩ :: ⟨Γ, []⟩ :: G) →
      ForallHLJ0com (⟨φ :: Γ, Δ⟩ :: G) →
      ForallHLJ0com (⟨FOFormula.exists_ x φ :: Γ, Δ⟩ :: G)

-- ────────────────────────────────────────────────────────────────
-- F axiom schema
-- ────────────────────────────────────────────────────────────────

/-- The F axiom schema:
  `forall x. ((phi -> delta) | psi) -> ((exists x. phi -> delta) | psi)`
where `x` is not free in `delta` or `psi`. -/
def FAxiom (φ δ ψ : FOFormula) (x : Nat) : FOFormula :=
  .imp (.forall_ x (.or (.imp φ δ) ψ))
       (.or (.imp (.exists_ x φ) δ) ψ)

-- ────────────────────────────────────────────────────────────────
-- Derivability in ForallHLJ0com
-- ────────────────────────────────────────────────────────────────

/-- Swap the two components of a two-component hypersequent (special
case of external exchange `ee`). -/
private theorem ForallHLJ0com.swap2 {S T : FOSequent}
    (h : ForallHLJ0com [S, T]) : ForallHLJ0com [T, S] :=
  ForallHLJ0com.ee [] (H := []) h

/-- The F axiom is derivable in `ForallHLJ0com` whenever the
eigenvariable condition is met.  The derivation is cut-free; it uses
the communication rule `(com)` and the modified existential-left rule
`(exists-L_m)`. -/
theorem f_axiom_derivable (φ δ ψ : FOFormula) (x : Nat)
    (hx_δ : x ∉ δ.freeVars) (hx_ψ : x ∉ ψ.freeVars) :
    ForallHLJ0com [⟨[], [FAxiom φ δ ψ x]⟩] := by
  -- Abbreviations (as plain terms):
  --   B  := (φ → δ) ∨ ψ
  --   A' := ∀x B
  --   E  := ∃x φ
  --   C  := (E → δ) ∨ ψ
  -- Step 1:  (φ→δ), φ ⟹ δ
  have step1 : ForallHLJ0com [⟨[.imp φ δ, φ], [δ]⟩] := by
    apply ForallHLJ0com.impL (Γ := [φ]) (Δ := [δ])
    · -- φ ⟹ φ, δ
      exact ForallHLJ0com.ieR [] (ForallHLJ0com.iwR δ (ForallHLJ0com.id φ))
    · -- δ, φ ⟹ δ
      exact ForallHLJ0com.ieL [] (ForallHLJ0com.iwL φ (ForallHLJ0com.id δ))
  -- Step 3:  (φ→δ) ⟹ ψ | φ, ψ ⟹ δ   by (com) on (id ψ) and step 1
  have step3 : ForallHLJ0com [⟨[.imp φ δ], [ψ]⟩, ⟨[φ, ψ], [δ]⟩] :=
    ForallHLJ0com.com (Γ := []) (Δ := [ψ]) (Θ := [ψ])
      (Γ' := [φ]) (Δ' := [.imp φ δ]) (Θ' := [δ])
      (ForallHLJ0com.id ψ) (ForallHLJ0com.ieL [] step1)
  -- Reorder the second component:  (φ→δ) ⟹ ψ | ψ, φ ⟹ δ
  have step3' : ForallHLJ0com [⟨[.imp φ δ], [ψ]⟩, ⟨[ψ, φ], [δ]⟩] :=
    ForallHLJ0com.swap2 (ForallHLJ0com.ieL [] (ForallHLJ0com.swap2 step3))
  -- Step 4:  ψ ⟹ ψ | ψ, φ ⟹ δ
  have step4 : ForallHLJ0com [⟨[ψ], [ψ]⟩, ⟨[ψ, φ], [δ]⟩] :=
    ForallHLJ0com.swap2
      (ForallHLJ0com.ew ⟨[ψ, φ], [δ]⟩ (ForallHLJ0com.id ψ))
  -- Step 5:  B ⟹ ψ | ψ, φ ⟹ δ
  have step5 : ForallHLJ0com
      [⟨[.or (.imp φ δ) ψ], [ψ]⟩, ⟨[ψ, φ], [δ]⟩] :=
    ForallHLJ0com.orL step3' step4
  -- Step 6:  (φ→δ), φ ⟹ δ | B ⟹ ψ
  have step6 : ForallHLJ0com
      [⟨[.imp φ δ, φ], [δ]⟩, ⟨[.or (.imp φ δ) ψ], [ψ]⟩] :=
    ForallHLJ0com.swap2
      (ForallHLJ0com.ew ⟨[.or (.imp φ δ) ψ], [ψ]⟩ step1)
  -- Step 7:  B, φ ⟹ δ | B ⟹ ψ
  have step7 : ForallHLJ0com
      [⟨[.or (.imp φ δ) ψ, φ], [δ]⟩, ⟨[.or (.imp φ δ) ψ], [ψ]⟩] :=
    ForallHLJ0com.orL step6 (ForallHLJ0com.swap2 step5)
  -- Step 8:  ∀-L (t := x) on both components:  A', φ ⟹ δ | A' ⟹ ψ
  have step8a : ForallHLJ0com
      [⟨[.forall_ x (.or (.imp φ δ) ψ), φ], [δ]⟩,
       ⟨[.or (.imp φ δ) ψ], [ψ]⟩] := by
    apply ForallHLJ0com.forallL (t := .var x)
    rw [FOFormula.subst_var_self]
    exact step7
  have step8b : ForallHLJ0com
      [⟨[.forall_ x (.or (.imp φ δ) ψ)], [ψ]⟩,
       ⟨[.forall_ x (.or (.imp φ δ) ψ), φ], [δ]⟩] := by
    apply ForallHLJ0com.forallL (t := .var x)
    rw [FOFormula.subst_var_self]
    exact ForallHLJ0com.swap2 step8a
  -- Reorder the head:  φ, A' ⟹ δ | A' ⟹ ψ
  have step8 : ForallHLJ0com
      [⟨[φ, .forall_ x (.or (.imp φ δ) ψ)], [δ]⟩,
       ⟨[.forall_ x (.or (.imp φ δ) ψ)], [ψ]⟩] :=
    ForallHLJ0com.ieL [] (ForallHLJ0com.swap2 step8b)
  -- Step 9:  ∃-L_m (eigenvariable x):  ∃xφ, A' ⟹ δ | A' ⟹ ψ
  have step9 : ForallHLJ0com
      [⟨[.exists_ x φ, .forall_ x (.or (.imp φ δ) ψ)], [δ]⟩,
       ⟨[.forall_ x (.or (.imp φ δ) ψ)], [ψ]⟩] := by
    apply ForallHLJ0com.existsL_m (x := x)
    · -- eigenvariable condition: x not free in δ, A', ψ
      simp [notFreeInHypersequent, FOHypersequent.freeVars,
            FOSequent.freeVars, FOFormula.freeVars, List.mem_filter,
            hx_δ, hx_ψ]
    · exact step8
  -- Step 10:  →-R:  A' ⟹ (∃xφ → δ) | A' ⟹ ψ
  have step10 : ForallHLJ0com
      [⟨[.forall_ x (.or (.imp φ δ) ψ)], [.imp (.exists_ x φ) δ]⟩,
       ⟨[.forall_ x (.or (.imp φ δ) ψ)], [ψ]⟩] :=
    ForallHLJ0com.impR step9
  -- Step 11:  ∨-R on both components:  A' ⟹ C | A' ⟹ C
  have step11 : ForallHLJ0com
      [⟨[.forall_ x (.or (.imp φ δ) ψ)],
        [.or (.imp (.exists_ x φ) δ) ψ]⟩,
       ⟨[.forall_ x (.or (.imp φ δ) ψ)],
        [.or (.imp (.exists_ x φ) δ) ψ]⟩] :=
    ForallHLJ0com.orR₂ (φ₁ := .imp (.exists_ x φ) δ)
      (ForallHLJ0com.swap2 (ForallHLJ0com.orR₁ (φ₂ := ψ) step10))
  -- Step 12:  (ec) then →-R:  ⟹ F
  exact ForallHLJ0com.impR (ForallHLJ0com.ec step11)

-- ────────────────────────────────────────────────────────────────
-- Non-validity in INT + LIN
-- ────────────────────────────────────────────────────────────────

/-!
The countermodel `M₀` is a two-world linear model:

- worlds: `w₀ = false ≤ w₁ = true`;
- domains: `D w₀ = Unit` (a single element `a`), `D w₁ = Bool`
  (`a = false` and a fresh element `b = true`);
- valuation: `p = rel 0` holds only of `b` at `w₁`; `d = rel 1` never
  holds; `s = rel 2` holds only at `w₁`.

Then `∀x((p x → d) ∨ s)` is forced at `w₀` (at `w₀` the only element
`a` never satisfies `p`, so `p a → d` holds; at `w₁` the disjunct `s`
holds), but `(∃x p x → d) ∨ s` is not (`s` fails at `w₀`, and at `w₁`
the witness `b` gives `∃x p x` while `d` still fails).
-/

/-- Domains of the countermodel: one element at `w₀ = false`, two
elements at `w₁ = true`. -/
private def D₀ : Bool → Type
  | false => Unit
  | true => Bool

/-- Domain embeddings of the countermodel: the single element of
`D₀ false` is sent to `false ∈ D₀ true`. -/
private def embed₀ : {u v : Bool} → (u = true → v = true) → D₀ u → D₀ v
  | false, false, _, d => d
  | false, true, _, _ => false
  | true, true, _, d => d
  | true, false, h, _ => Bool.noConfusion (h rfl)

/-- Valuation of the countermodel: `rel 0` (i.e. `p`) holds exactly of
`true ∈ D₀ true` at world `true`; `rel 1` (i.e. `d`) never holds;
`rel 2` (i.e. `s`) holds exactly at world `true`. -/
private def val₀ : (w : Bool) → Nat → List (D₀ w) → Prop
  | false, _, _ => False
  | true, n, args => (n = 0 ∧ args = [true]) ∨ n = 2

/-- The two-world linear countermodel to the F axiom. -/
private def M₀ : FOKripkeModel where
  W := Bool
  le u v := u = true → v = true
  refl _ h := h
  trans h₁ h₂ h := h₂ (h₁ h)
  D := D₀
  inhab w := match w with
    | false => ⟨()⟩
    | true => ⟨false⟩
  embed := embed₀
  embed_refl {w} d := by cases w <;> rfl
  embed_trans {u v w} huv hvw d := by
    cases u <;> cases v <;> cases w <;>
      first
        | rfl
        | exact Bool.noConfusion (huv rfl)
        | exact Bool.noConfusion (hvw rfl)
  funInterp w := match w with
    | false => fun _ _ => ()
    | true => fun _ _ => false
  funInterpMono {u v} h f args := by
    cases u <;> cases v <;> first | rfl | exact Bool.noConfusion (h rfl)
  val := val₀
  valMono {u v} h n args hval := by
    cases u
    · exact hval.elim
    · cases v
      · exact Bool.noConfusion (h rfl)
      · have hm : List.map (embed₀ h) args = args := by
          rw [List.map_congr_left
            (fun d _ => rfl : ∀ d ∈ args, embed₀ h d = d)]
          exact List.map_id' args
        show val₀ true n (List.map (embed₀ h) args)
        rw [hm]
        exact hval

/-- The root assignment of the countermodel (the domain at `w₀` is a
single point). -/
private def σ₀ : FOAssignment M₀ false := fun _ => ()

/-- The F axiom (for a concrete instance) is not valid in all linear
first-order Kripke models, i.e. it is not a theorem of `forall-INT + LIN`. -/
theorem f_not_valid_int_lin :
    ∃ M : FOKripkeModel, M.isLinear ∧
    ∃ w σ, ¬ FOForce M w σ (FAxiom (.rel 0 [.var 0]) (.rel 1 []) (.rel 2 []) 0) := by
  refine ⟨M₀, ?_, false, σ₀, ?_⟩
  · -- linearity
    intro u v
    cases u
    · exact Or.inl (fun h => Bool.noConfusion h)
    · exact Or.inr (fun _ => rfl)
  · -- the F axiom fails at the root world
    intro hF
    have h00 : M₀.le false false := fun h => h
    have h01 : M₀.le false true := fun _ => rfl
    -- the antecedent ∀x((p x → d) ∨ s) is forced at w₀
    have hA : FOForce M₀ false (σ₀.lift h00)
        (.forall_ 0 (.or (.imp (.rel 0 [.var 0]) (.rel 1 [])) (.rel 2 []))) := by
      simp only [FOForce]
      intro v hv d
      cases v
      · -- at w₀: the left disjunct (p x → d) holds vacuously
        refine Or.inl ?_
        intro v' hv' hp
        cases v'
        · -- p never holds at w₀
          exact hp.elim
        · -- at w₁ the lifted element is a = false, and p a fails
          simp [evalTerms, evalTerm, FOAssignment.lift, M₀, val₀,
                embed₀] at hp
          -- hp : [false] = [true]  (at type D₀ true)
          injection hp with h1 _
          exact Bool.noConfusion h1
      · -- at w₁: the right disjunct s holds
        exact Or.inr (Or.inr rfl)
    -- hence the succedent (∃x p x → d) ∨ s would be forced at w₀
    have hC := hF false h00 hA
    simp only [FOForce] at hC
    rcases hC with himp | hs
    · -- the implication branch: at w₁, ∃x p x holds (witness b = true),
      -- but d fails at w₁
      have hd := himp true h01 ⟨true, by
        simp [evalTerms, evalTerm, FOAssignment.update, M₀, val₀]
        rfl⟩
      simp [evalTerms, M₀, val₀] at hd
    · -- the s branch fails at w₀
      simp [M₀, val₀] at hs

end HypersequentCalculus
