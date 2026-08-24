/-
Kripke soundness of `HLJ⁰ + (ls)` (`Propositional/Calculi/HLJ0ls.lean`)
with respect to *linear* Kripke models, i.e. Theorem 2.6 (propositional
version):

  `HLJ⁰+(ls) ⊢ G`  implies  `G` is `HValid` in every Kripke model whose
  accessibility order is total (linear).

This is the dual of `GDSoundnessRS.lean`, which treats the right-splitting
rule `(rs)`. The induction skeleton is identical; the only genuinely new
case is `ls`, discharged by the semantic key lemma `ls_semantic` below.

`LIN`, `hlj0ls_com_pair`, and `hlj0ls_proves_lin` are imported from
`Propositional/Derivations/LIN.lean` and
`Propositional/Derivations/LINFromLS.lean`.
-/

import HypersequentCalculus.Basic
import HypersequentCalculus.Propositional.Calculi.HLJ0ls
import HypersequentCalculus.Propositional.Semantics.Kripke
import HypersequentCalculus.Propositional.Derivations.LIN
import HypersequentCalculus.Propositional.Derivations.LINFromLS

namespace HypersequentCalculus

open scoped HypersequentCalculus

/- ============================================================
   §1 The semantic key lemma `ls_semantic`
   ============================================================ -/

/-- **The semantic content of `(ls)`.** In a *linear* Kripke model
(`htot`: any two worlds are comparable), if `Γ₁ ++ Γ₂ ⟹ Δ` is valid at
`w`, then already one of `Γ₁ ⟹ Δ`, `Γ₂ ⟹ Δ` is valid at `w`. This is
the dual of `rs_semantic` (which splits the succedent); here we split
the antecedent.

The proof is genuinely classical at the meta level (`Classical.em`,
`Classical.byContradiction`) even though the object-level system
`HLJ⁰+(ls)` remains intuitionistic.

Proof sketch: case on whether `Γ₁ ⟹ Δ` is valid at `w`. If not,
classically extract a counterexample world `v₁ ≥ w` forcing all of
`Γ₁` but none of `Δ`. Then for *any* `v ≥ w` forcing `Γ₂`, linearity
(`htot v v₁`) compares `v` and `v₁`:
* if `v ≤ v₁`: monotonicity gives `ForceAll v₁ Γ₂`, so `ForceAll v₁
  (Γ₁ ++ Γ₂)` holds; the hypothesis at `v₁` yields `ForceSome v₁ Δ`,
  contradicting the counterexample;
* if `v₁ ≤ v`: monotonicity gives `ForceAll v Γ₁`, so `ForceAll v
  (Γ₁ ++ Γ₂)` holds; the hypothesis at `v` yields `ForceSome v Δ`
  directly. -/
theorem ls_semantic {M : KripkeModel}
    (htot : ∀ u v : M.W, M.le u v ∨ M.le v u)
    {w : M.W} {Γ₁ Γ₂ Δ : List Formula}
    (h : ValidAt M w (Γ₁ ++ Γ₂ ⟹ Δ)) :
    ValidAt M w (Γ₁ ⟹ Δ) ∨ ValidAt M w (Γ₂ ⟹ Δ) := by
  cases Classical.em (ValidAt M w (Γ₁ ⟹ Δ)) with
  | inl h₁ => exact Or.inl h₁
  | inr h₁ =>
    -- Classically unfold the failure of `ValidAt M w (Γ₁ ⟹ Δ)` into an
    -- explicit counterexample world `v₁`.
    have hex : ∃ v, M.le w v ∧ ForceAll M v Γ₁ ∧ ¬ ForceSome M v Δ := by
      apply Classical.byContradiction
      intro hne
      apply h₁
      intro v hwv hΓ
      apply Classical.byContradiction
      intro hnd
      exact hne ⟨v, hwv, hΓ, hnd⟩
    obtain ⟨v₁, hwv₁, hΓ₁, hnΔ⟩ := hex
    refine Or.inr ?_
    intro v hwv hΓ₂
    cases htot v v₁ with
    | inl hvv₁ =>   -- `v ≤ v₁`
      exact absurd (h v₁ hwv₁ (fun x hx =>
        (List.mem_append.mp hx).elim (hΓ₁ x) (ForceAll.mono hvv₁ hΓ₂ x))) hnΔ
    | inr hv₁v =>   -- `v₁ ≤ v`
      exact h v hwv (fun x hx =>
        (List.mem_append.mp hx).elim (ForceAll.mono hv₁v hΓ₁ x) (hΓ₂ x))

/- ============================================================
   §2 Soundness of `HLJ⁰+(ls)` for linear Kripke models
   ============================================================ -/

/-- **Kripke soundness of `HLJ⁰+(ls)` for linear models** (Theorem 2.6,
propositional version): every `HLJ⁰+(ls)`-derivable hypersequent `G` is
`HValid` in every Kripke model `M` whose accessibility relation is total
(`htot`).

Proved by structural induction on the derivation, mirroring
`HLJ0rs.sound` (`Propositional/Soundness/GDSoundnessRS.lean`)
component-wise. The only new case, `ls`, is discharged by
`ls_semantic`. -/
theorem HLJ0ls.sound {G : Hypersequent} (h : HLJ0ls G) :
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
  | ls Γ₁ _ ih =>
    intro M htot w
    match ih M htot w with
    | ⟨S, .tail _ hm, hS⟩ => exact ⟨S, .tail _ (.tail _ hm), hS⟩
    | ⟨_, .head _, hS⟩ =>
      cases ls_semantic htot hS with
      | inl h₁ => exact ⟨_, .head _, h₁⟩
      | inr h₂ => exact ⟨_, .tail _ (.head _), h₂⟩

/- ============================================================
   §3 Corollary: `LIN` is valid on every linear Kripke model
   ============================================================
   `LIN`, `hlj0ls_com_pair`, and `hlj0ls_proves_lin` are imported from
   `Propositional/Derivations/LIN.lean` and
   `Propositional/Derivations/LINFromLS.lean`.
-/

/-- **Corollary**: `LIN φ ψ` is forced at every world of every linear
Kripke model, i.e. `LIN` is GD-valid. Obtained by composing the
derivation `hlj0ls_proves_lin` with the soundness theorem
`HLJ0ls.sound` — the proof-theoretic route (`⊢ ⟹ LIN` + soundness),
rather than a direct semantic argument. -/
theorem LIN_valid_on_linear_ls (M : KripkeModel)
    (htot : ∀ u v : M.W, M.le u v ∨ M.le v u)
    (φ ψ : Formula) (w : M.W) : Force M w (LIN φ ψ) := by
  match (hlj0ls_proves_lin φ ψ).sound M htot w with
  | ⟨_, .head _, hS⟩ =>
    match hS w (M.refl w) (fun x hx => nomatch hx) with
    | ⟨_, .head _, hf⟩ => exact hf
    | ⟨_, .tail _ hm, _⟩ => exact nomatch hm
  | ⟨_, .tail _ hm, _⟩ => exact nomatch hm

end HypersequentCalculus
