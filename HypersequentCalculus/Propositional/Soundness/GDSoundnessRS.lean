/-
Kripke soundness of `HLJ⁰ + (rs)` (`Propositional/Calculi/HLJ0rs.lean`)
with respect to *linear* Kripke models, i.e. Theorem 2.3 (1) of
Imamura–Matsumoto–Quawai, propositional version:

  `HLJ⁰+(rs) ⊢ G`  implies  `G` is `HValid` in every Kripke model whose
  accessibility order is total (linear).

Ported from the verified prototype
`research/hyperseq-lean/lean/GD_soundness_1.lean` (§6–§8) to the module
layout of this library, reusing `ValidAt`/`HValid` from
`Propositional/Semantics/Kripke.lean` and the generic list-membership
lemmas `liftHeadP`/`liftHead₂P`/`mem_swap`/`existsMem_contract` from
`Basic/ListLemmas.lean`.

The induction skeleton is identical to `LJ0Sound.lean`
(`Propositional/Soundness/LJ0Sound.lean`) once every underlying
sequent-level judgement is upgraded from `SeqValid` to `ValidAt M w`
(needed, as in `LJ0Sound.lean`'s `impR` case, to soundly interpret
`impR⁰` inside a nonempty hypersequent context `G`); the only genuinely
new case is `rs`, discharged by the semantic key lemma `rs_semantic`
below.

`LIN`, `hlj0rs_com_pair`, and `hlj0rs_proves_lin` are imported from
`Propositional/Derivations/LIN.lean` and
`Propositional/Derivations/LINFromRS.lean`.
-/

import HypersequentCalculus.Basic
import HypersequentCalculus.Propositional.Calculi.HLJ0rs
import HypersequentCalculus.Propositional.Semantics.Kripke
import HypersequentCalculus.Propositional.Derivations.LIN
import HypersequentCalculus.Propositional.Derivations.LINFromRS

namespace HypersequentCalculus

open scoped HypersequentCalculus

/- ============================================================
   §1 The semantic key lemma `rs_semantic`
   ============================================================ -/

/-- **The semantic content of `(rs)`.** In a *linear* Kripke model
(`htot`: any two worlds are comparable), if `Γ ⟹ Δ₁ ++ Δ₂` is valid at
`w`, then already one of `Γ ⟹ Δ₁`, `Γ ⟹ Δ₂` is valid at `w`. This is
the Kripke-semantic incarnation of the Diener–McKubre-Jordens
inequality `(γ → δ₁ ∨ δ₂) ≤ (γ → δ₁) ∨ (γ → δ₂)` that underlies
linearity (`LIN`).

The proof is genuinely classical at the meta level (`Classical.em`,
`Classical.byContradiction`) even though the object-level system
`HLJ⁰+(rs)` remains intuitionistic — a standard "classical
metatheory / intuitionistic object theory" split made explicit by the
types here.

Proof sketch: case on whether `Γ ⟹ Δ₁` is valid at `w`. If not,
classically extract a counterexample world `v₁ ≥ w` forcing all of
`Γ` but none of `Δ₁`. Then for *any* `v ≥ w` forcing `Γ`, linearity
(`htot v v₁`) compares `v` and `v₁`:
* if `v ≤ v₁`: the witness from `Γ ⟹ Δ₁++Δ₂` at `v` is either already
  in `Δ₂` (done) or in `Δ₁`, in which case `Force.mono` carries it to
  `v₁`, contradicting `v₁`'s counterexample property;
* if `v₁ ≤ v`: run the same argument at `v₁` instead, then carry the
  `Δ₂`-witness at `v₁` up to `v` by `Force.mono`. -/
theorem rs_semantic {M : KripkeModel}
    (htot : ∀ u v : M.W, M.le u v ∨ M.le v u)
    {w : M.W} {Γ Δ₁ Δ₂ : List Formula}
    (h : ValidAt M w (Γ ⟹ Δ₁ ++ Δ₂)) :
    ValidAt M w (Γ ⟹ Δ₁) ∨ ValidAt M w (Γ ⟹ Δ₂) := by
  cases Classical.em (ValidAt M w (Γ ⟹ Δ₁)) with
  | inl h₁ => exact Or.inl h₁
  | inr h₁ =>
    -- Classically unfold the failure of `ValidAt M w (Γ ⟹ Δ₁)` into an
    -- explicit counterexample world `v₁`.
    have hex : ∃ v, M.le w v ∧ ForceAll M v Γ ∧ ¬ ForceSome M v Δ₁ := by
      apply Classical.byContradiction
      intro hne
      apply h₁
      intro v hwv hΓ
      apply Classical.byContradiction
      intro hnd
      exact hne ⟨v, hwv, hΓ, hnd⟩
    obtain ⟨v₁, hwv₁, hΓ₁, hnΔ₁⟩ := hex
    refine Or.inr ?_
    intro v hwv hΓ
    cases htot v v₁ with
    | inl hvv₁ =>   -- `v ≤ v₁`
      obtain ⟨x, hm, hx⟩ := h v hwv hΓ
      cases List.mem_append.mp hm with
      | inr h2 => exact ⟨x, h2, hx⟩
      | inl h1 => exact absurd ⟨x, h1, Force.mono hvv₁ x hx⟩ hnΔ₁
    | inr hv₁v =>   -- `v₁ ≤ v`
      obtain ⟨x, hm, hx⟩ := h v₁ hwv₁ hΓ₁
      cases List.mem_append.mp hm with
      | inl h1 => exact absurd ⟨x, h1, hx⟩ hnΔ₁
      | inr h2 => exact ⟨x, h2, Force.mono hv₁v x hx⟩

/- ============================================================
   §2 Soundness of `HLJ⁰+(rs)` for linear Kripke models
   ============================================================ -/

/-- **Kripke soundness of `HLJ⁰+(rs)` for linear models** (Theorem 2.3
(1), propositional version): every `HLJ⁰+(rs)`-derivable hypersequent
`G` is `HValid` in every Kripke model `M` whose accessibility relation
is total (`htot`).

Proved by structural induction on the derivation, mirroring
`LJ0.sound` (`Propositional/Soundness/LJ0Sound.lean`) component-wise
via `liftHeadP`/`liftHead₂P` for the sequent-level rules and the
membership lemmas `mem_swap`/`existsMem_contract` for the
hypersequent-level structural rules. The only new case, `rs`, is
discharged by `rs_semantic`. -/
theorem HLJ0rs.sound {G : Hypersequent} (h : HLJ0rs G) :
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
  | rs Δ₁ _ ih =>
    intro M htot w
    match ih M htot w with
    | ⟨S, .tail _ hm, hS⟩ => exact ⟨S, .tail _ (.tail _ hm), hS⟩
    | ⟨_, .head _, hS⟩ =>
      cases rs_semantic htot hS with
      | inl h₁ => exact ⟨_, .head _, h₁⟩
      | inr h₂ => exact ⟨_, .tail _ (.head _), h₂⟩

/- ============================================================
   §3 Corollary: `LIN` is valid on every linear Kripke model
   ============================================================
   `LIN`, `hlj0rs_com_pair` (Remark 3.5's building block), and
   `hlj0rs_proves_lin` (Theorem 2.1 (1)) are imported from
   `Propositional/Derivations/LIN.lean` and
   `Propositional/Derivations/LINFromRS.lean`.
-/

/-- **Corollary**: `LIN φ ψ` is forced at every world of every linear
Kripke model, i.e. `LIN` is GD-valid. Obtained by composing the
derivation `hlj0rs_proves_lin` with the soundness theorem
`HLJ0rs.sound` — the proof-theoretic route of the paper (`⊢ ⟹ LIN` +
soundness), rather than a direct semantic argument. -/
theorem LIN_valid_on_linear (M : KripkeModel)
    (htot : ∀ u v : M.W, M.le u v ∨ M.le v u)
    (φ ψ : Formula) (w : M.W) : Force M w (LIN φ ψ) := by
  match (hlj0rs_proves_lin φ ψ).sound M htot w with
  | ⟨_, .head _, hS⟩ =>
    match hS w (M.refl w) (fun x hx => nomatch hx) with
    | ⟨_, .head _, hf⟩ => exact hf
    | ⟨_, .tail _ hm, _⟩ => exact nomatch hm
  | ⟨_, .tail _ hm, _⟩ => exact nomatch hm

end HypersequentCalculus
