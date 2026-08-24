/-
Kripke soundness of `HLJ⁰ + (com)` (`Propositional/Calculi/HLJ0com.lean`)
with respect to *linear* Kripke models, i.e. Theorem 2.3 (2) of
Imamura–Matsumoto–Quawai, propositional version:

  `HLJ⁰+(com) ⊢ G`  implies  `G` is `HValid` in every Kripke model whose
  accessibility order is total (linear).

The induction skeleton is identical to `GDSoundnessRS.lean` for the 20
shared constructors of `HLJ⁰`; the only genuinely new case is `com`,
discharged by the semantic key lemma `com_semantic` below.

`LIN`, `hlj0com_com_pair`, and `hlj0com_proves_lin` are imported from
`Propositional/Derivations/LIN.lean` and
`Propositional/Derivations/LINFromCom.lean`.
-/

import HypersequentCalculus.Basic
import HypersequentCalculus.Propositional.Calculi.HLJ0com
import HypersequentCalculus.Propositional.Semantics.Kripke
import HypersequentCalculus.Propositional.Derivations.LIN
import HypersequentCalculus.Propositional.Derivations.LINFromCom

namespace HypersequentCalculus

open scoped HypersequentCalculus

/- ============================================================
   §1 The semantic key lemma `com_semantic`
   ============================================================ -/

/-- **The semantic content of `(com)`.** In a *linear* Kripke model
(`htot`: any two worlds are comparable), if `Γ ++ Δ ⟹ Θ` and
`Γ' ++ Δ' ⟹ Θ'` are both valid at `w`, then already one of
`Γ ++ Δ' ⟹ Θ`, `Γ' ++ Δ ⟹ Θ'` is valid at `w`. This is the
Kripke-semantic incarnation of Avron's communication rule `(com)`.

Proof sketch: case on whether `Γ ++ Δ' ⟹ Θ` is valid at `w`. If not,
classically extract a counterexample world `v₁ ≥ w` forcing all of
`Γ ++ Δ'` but none of `Θ`. Then for *any* `v ≥ w` forcing `Γ' ++ Δ`,
linearity (`htot v v₁`) compares `v` and `v₁`:
* if `v ≤ v₁`: monotonicity carries `ForceAll v Δ` to `v₁`, giving
  `ForceAll v₁ (Γ ++ Δ)` (since `v₁` already forces `Γ`). Apply the
  first premise `h₁` at `v₁` to get `ForceSome v₁ Θ`, contradicting
  `¬ ForceSome v₁ Θ`;
* if `v₁ ≤ v`: monotonicity carries `ForceAll v₁ Δ'` to `v`, giving
  `ForceAll v (Γ' ++ Δ')`. Apply the second premise `h₂` at `v` to
  get `ForceSome v Θ'`. Done. -/
theorem com_semantic {M : KripkeModel}
    (htot : ∀ u v : M.W, M.le u v ∨ M.le v u)
    {w : M.W} {Γ Δ Θ Γ' Δ' Θ' : List Formula}
    (h₁ : ValidAt M w (Γ ++ Δ ⟹ Θ))
    (h₂ : ValidAt M w (Γ' ++ Δ' ⟹ Θ')) :
    ValidAt M w (Γ ++ Δ' ⟹ Θ) ∨ ValidAt M w (Γ' ++ Δ ⟹ Θ') := by
  cases Classical.em (ValidAt M w (Γ ++ Δ' ⟹ Θ)) with
  | inl h => exact Or.inl h
  | inr h =>
    -- Classically extract a counterexample world `v₁ ≥ w` forcing all
    -- of `Γ ++ Δ'` but none of `Θ`.
    have hex : ∃ v, M.le w v ∧ ForceAll M v (Γ ++ Δ') ∧ ¬ ForceSome M v Θ := by
      apply Classical.byContradiction
      intro hne
      apply h
      intro v hwv hΓΔ'
      apply Classical.byContradiction
      intro hnd
      exact hne ⟨v, hwv, hΓΔ', hnd⟩
    obtain ⟨v₁, hwv₁, hΓΔ'₁, hnΘ₁⟩ := hex
    refine Or.inr ?_
    intro v hwv hΓ'Δ
    cases htot v v₁ with
    | inl hvv₁ =>   -- `v ≤ v₁`
      -- ForceAll v₁ Δ by mono from ForceAll v Δ
      have hΔ₁ : ForceAll M v₁ Δ := fun φ hφ =>
        Force.mono hvv₁ φ (hΓ'Δ φ (List.mem_append.mpr (Or.inr hφ)))
      -- ForceAll v₁ Γ from the Γ part of Γ ++ Δ' at v₁
      have hΓ₁ : ForceAll M v₁ Γ := fun φ hφ =>
        hΓΔ'₁ φ (List.mem_append.mpr (Or.inl hφ))
      -- ForceAll v₁ (Γ ++ Δ)
      have hΓΔ₁ : ForceAll M v₁ (Γ ++ Δ) := fun φ hφ =>
        match List.mem_append.mp hφ with
        | Or.inl hm => hΓ₁ φ hm
        | Or.inr hm => hΔ₁ φ hm
      -- Apply h₁ at v₁ to get ForceSome v₁ Θ
      exact absurd (h₁ v₁ hwv₁ hΓΔ₁) hnΘ₁
    | inr hv₁v =>   -- `v₁ ≤ v`
      -- ForceAll v Δ' by mono from ForceAll v₁ Δ'
      have hΔ'v : ForceAll M v Δ' := fun φ hφ =>
        Force.mono hv₁v φ (hΓΔ'₁ φ (List.mem_append.mpr (Or.inr hφ)))
      -- ForceAll v Γ' from the Γ' part of Γ' ++ Δ at v
      have hΓ'v : ForceAll M v Γ' := fun φ hφ =>
        hΓ'Δ φ (List.mem_append.mpr (Or.inl hφ))
      -- ForceAll v (Γ' ++ Δ')
      have hΓ'Δ'v : ForceAll M v (Γ' ++ Δ') := fun φ hφ =>
        match List.mem_append.mp hφ with
        | Or.inl hm => hΓ'v φ hm
        | Or.inr hm => hΔ'v φ hm
      -- Apply h₂ at v to get ForceSome v Θ'
      exact h₂ v hwv hΓ'Δ'v

/- ============================================================
   §2 Soundness of `HLJ⁰+(com)` for linear Kripke models
   ============================================================ -/

/-- **Kripke soundness of `HLJ⁰+(com)` for linear models** (Theorem 2.3
(2), propositional version): every `HLJ⁰+(com)`-derivable hypersequent
`G` is `HValid` in every Kripke model `M` whose accessibility relation
is total (`htot`).

Proved by structural induction on the derivation, mirroring
`HLJ0rs.sound` (`Propositional/Soundness/GDSoundnessRS.lean`)
component-wise. The only new case, `com`, is discharged by
`com_semantic`. -/
theorem HLJ0com.sound {G : Hypersequent} (h : HLJ0com G) :
    ∀ M : KripkeModel, (∀ u v : M.W, M.le u v ∨ M.le v u) → HValid M G := by
  induction h with
  | id φ =>
    intro M _ w
    exact ⟨_, .head _, fun v _ hΓ => ⟨φ, .head _, hΓ φ (.head _)⟩⟩
  | botL φ =>
    intro M _ w
    exact ⟨_, .head _, fun v _ hΓ => False.elim (hΓ Formula.falsum (.head _))⟩
  | ew S _ ih =>
    intro M htot w
    obtain ⟨T, hm, hT⟩ := ih M htot w
    exact ⟨T, .tail _ hm, hT⟩
  | ec _ ih =>
    intro M htot w
    exact existsMem_contract (ih M htot w)
  | ee G _ ih =>
    intro M htot w
    obtain ⟨T, hm, hT⟩ := ih M htot w
    exact ⟨T, mem_swap hm, hT⟩
  | iwL φ _ ih =>
    intro M htot w
    refine liftHeadP ?_ (ih M htot w)
    intro hP v hv hΓ
    exact hP v hv (fun x hx => hΓ x (.tail _ hx))
  | iwR ψ _ ih =>
    intro M htot w
    refine liftHeadP ?_ (ih M htot w)
    intro hP v hv hΓ
    obtain ⟨x, hm, hx⟩ := hP v hv hΓ
    exact ⟨x, .tail _ hm, hx⟩
  | icL _ ih =>
    intro M htot w
    refine liftHeadP ?_ (ih M htot w)
    intro hP v hv hΓ
    exact hP v hv (fun x hx =>
      match x, hx with
      | _, .head _ => hΓ _ (.head _)
      | y, .tail _ hx' => hΓ y hx')
  | icR _ ih =>
    intro M htot w
    refine liftHeadP ?_ (ih M htot w)
    intro hP v hv hΓ
    exact existsMem_contract (hP v hv hΓ)
  | ieL Γ₁ _ ih =>
    intro M htot w
    refine liftHeadP ?_ (ih M htot w)
    intro hP v hv hΓ
    exact hP v hv (fun x hx => hΓ x (mem_swap hx))
  | ieR Δ₁ _ ih =>
    intro M htot w
    refine liftHeadP ?_ (ih M htot w)
    intro hP v hv hΓ
    obtain ⟨x, hm, hx⟩ := hP v hv hΓ
    exact ⟨x, mem_swap hm, hx⟩
  | cut _ _ ih₁ ih₂ =>
    intro M htot w
    refine liftHead₂P ?_ (ih₁ M htot w) (ih₂ M htot w)
    intro h₁ h₂ v hv hΓ
    match h₁ v hv (fun x hx => hΓ x (List.mem_append.mpr (Or.inl hx))) with
    | ⟨x, .tail _ hm, hx⟩ =>
        exact ⟨x, List.mem_append.mpr (Or.inl hm), hx⟩
    | ⟨_, .head _, hδ⟩ =>
        obtain ⟨x, hm, hx⟩ := h₂ v hv (fun y hy =>
            match y, hy with
            | _, .head _ => hδ
            | y, .tail _ hy' => hΓ y (List.mem_append.mpr (Or.inr hy')))
        exact ⟨x, List.mem_append.mpr (Or.inr hm), hx⟩
  | andL₁ _ ih =>
    intro M htot w
    refine liftHeadP ?_ (ih M htot w)
    intro hP v hv hΓ
    exact hP v hv (fun x hx =>
      match x, hx with
      | _, .head _ => (hΓ _ (.head _)).1
      | y, .tail _ hx' => hΓ y (.tail _ hx'))
  | andL₂ _ ih =>
    intro M htot w
    refine liftHeadP ?_ (ih M htot w)
    intro hP v hv hΓ
    exact hP v hv (fun x hx =>
      match x, hx with
      | _, .head _ => (hΓ _ (.head _)).2
      | y, .tail _ hx' => hΓ y (.tail _ hx'))
  | andR _ _ ih₁ ih₂ =>
    intro M htot w
    refine liftHead₂P ?_ (ih₁ M htot w) (ih₂ M htot w)
    intro h₁ h₂ v hv hΓ
    match h₁ v hv hΓ with
    | ⟨x, .tail _ hm, hx⟩ => exact ⟨x, .tail _ hm, hx⟩
    | ⟨_, .head _, ha⟩ =>
      match h₂ v hv hΓ with
      | ⟨x, .tail _ hm, hx⟩ => exact ⟨x, .tail _ hm, hx⟩
      | ⟨_, .head _, hb⟩ => exact ⟨_, .head _, ⟨ha, hb⟩⟩
  | orL _ _ ih₁ ih₂ =>
    intro M htot w
    refine liftHead₂P ?_ (ih₁ M htot w) (ih₂ M htot w)
    intro h₁ h₂ v hv hΓ
    cases hΓ _ (.head _) with
    | inl ha =>
      exact h₁ v hv (fun x hx =>
        match x, hx with
        | _, .head _ => ha
        | y, .tail _ hx' => hΓ y (.tail _ hx'))
    | inr hb =>
      exact h₂ v hv (fun x hx =>
        match x, hx with
        | _, .head _ => hb
        | y, .tail _ hx' => hΓ y (.tail _ hx'))
  | orR₁ _ ih =>
    intro M htot w
    refine liftHeadP ?_ (ih M htot w)
    intro hP v hv hΓ
    match hP v hv hΓ with
    | ⟨_, .head _, hx⟩ => exact ⟨_, .head _, Or.inl hx⟩
    | ⟨x, .tail _ hm, hx⟩ => exact ⟨x, .tail _ hm, hx⟩
  | orR₂ _ ih =>
    intro M htot w
    refine liftHeadP ?_ (ih M htot w)
    intro hP v hv hΓ
    match hP v hv hΓ with
    | ⟨_, .head _, hx⟩ => exact ⟨_, .head _, Or.inr hx⟩
    | ⟨x, .tail _ hm, hx⟩ => exact ⟨x, .tail _ hm, hx⟩
  | impL _ _ ih₁ ih₂ =>
    intro M htot w
    refine liftHead₂P ?_ (ih₁ M htot w) (ih₂ M htot w)
    intro h₁ h₂ v hv hΓ
    match h₁ v hv (fun x hx => hΓ x (.tail _ hx)) with
    | ⟨x, .tail _ hm, hx⟩ => exact ⟨x, hm, hx⟩
    | ⟨_, .head _, hφ⟩ =>
      have hψ := hΓ _ (.head _) v (M.refl v) hφ
      exact h₂ v hv (fun x hx =>
        match x, hx with
        | _, .head _ => hψ
        | y, .tail _ hx' => hΓ y (.tail _ hx'))
  | impR _ ih =>
    intro M htot w
    refine liftHeadP ?_ (ih M htot w)
    intro hP v hwv hΓ
    refine ⟨_, .head _, ?_⟩
    intro u hvu hφ
    match hP u (M.trans hwv hvu) (fun x hx =>
        match x, hx with
        | _, .head _ => hφ
        | y, .tail _ hx' => Force.mono hvu y (hΓ y hx')) with
    | ⟨_, .head _, hψ⟩ => exact hψ
    | ⟨_, .tail _ hm, _⟩ => exact nomatch hm
  | com _ _ ih₁ ih₂ =>
    intro M htot w
    -- ih₁ gives a witness in (Γ ++ Δ ⟹ Θ) :: G
    -- ih₂ gives a witness in (Γ' ++ Δ' ⟹ Θ') :: G
    -- goal: ∃ S ∈ (Γ ++ Δ' ⟹ Θ) :: (Γ' ++ Δ ⟹ Θ') :: G, ValidAt M w S
    obtain ⟨S₁, hS₁, hpS₁⟩ := ih₁ M htot w
    obtain ⟨S₂, hS₂, hpS₂⟩ := ih₂ M htot w
    rcases List.mem_cons.mp hS₁ with rfl | hS₁G
    · -- S₁ is the head (Γ ++ Δ ⟹ Θ)
      rcases List.mem_cons.mp hS₂ with rfl | hS₂G
      · -- S₂ is the head (Γ' ++ Δ' ⟹ Θ'): apply com_semantic
        cases com_semantic htot hpS₁ hpS₂ with
        | inl h => exact ⟨_, .head _, h⟩
        | inr h => exact ⟨_, .tail _ (.head _), h⟩
      · -- S₂ is in G: bystander
        exact ⟨S₂, .tail _ (.tail _ hS₂G), hpS₂⟩
    · -- S₁ is in G: bystander
      exact ⟨S₁, .tail _ (.tail _ hS₁G), hpS₁⟩

/- ============================================================
   §3 Corollary: `LIN` is valid on every linear Kripke model
   ============================================================ -/

/-- **Corollary**: `LIN φ ψ` is forced at every world of every linear
Kripke model, i.e. `LIN` is GD-valid. Obtained by composing the
derivation `hlj0com_proves_lin` with the soundness theorem
`HLJ0com.sound`. -/
theorem LIN_valid_on_linear_com (M : KripkeModel)
    (htot : ∀ u v : M.W, M.le u v ∨ M.le v u)
    (φ ψ : Formula) (w : M.W) : Force M w (LIN φ ψ) := by
  match (hlj0com_proves_lin φ ψ).sound M htot w with
  | ⟨_, .head _, hS⟩ =>
    match hS w (M.refl w) (fun x hx => nomatch hx) with
    | ⟨_, .head _, hf⟩ => exact hf
    | ⟨_, .tail _ hm, _⟩ => exact nomatch hm
  | ⟨_, .tail _ hm, _⟩ => exact nomatch hm

end HypersequentCalculus
