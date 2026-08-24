/-
Kripke soundness of the ordinary (non-hypersequent) sequent calculus
`LJ⁰` (`Propositional/Calculi/LJ0.lean`) with respect to the Kripke
semantics of `Propositional/Semantics/Kripke.lean`.

Ported from the verified prototype
`research/hyperseq-lean/lean/Kripke_remark35.lean` (§6, `LJ0.sound`)
to the module layout of this library: every rule of `LJ⁰` is checked
to preserve `SeqValid` under a structural induction on the derivation,
using the membership-level bookkeeping lemmas of
`Basic/ListLemmas.lean` and the monotonicity lemma `Force.mono` of
`Semantics/Kripke.lean`.
-/

import HypersequentCalculus.Basic
import HypersequentCalculus.Propositional.Calculi.LJ0
import HypersequentCalculus.Propositional.Semantics.Kripke

namespace HypersequentCalculus

open scoped HypersequentCalculus

/-- **Kripke soundness of `LJ⁰`**: every `LJ⁰`-derivable sequent `S` is
valid in every Kripke model `M`, i.e. `SeqValid M S` holds.

Proved by structural induction on the derivation `h : LJ0 S`. Each
rule of `LJ0.lean` is matched by a case here:

* `id`/`botL` are the two axioms, discharged directly.
* `iwL`/`iwR` (weakening) and `icL`/`icR` (contraction) manipulate the
  `ForceAll`/`ForceSome` witness via `.head`/`.tail` case splits on
  list membership.
* `ieL`/`ieR` (exchange) use `mem_swap`.
* `cut` splits on whether the witness produced by the induction
  hypothesis for the first premise is the cut formula `δ` itself (in
  which case it is fed into the second premise) or already lies in
  `Δ₀` (in which case it is carried through via `List.mem_append`).
* `andL₁`/`andL₂`, `andR`, `orL`, `orR₁`/`orR₂`, `impL` implement the
  usual truth-conditions for `∧`, `∨`, `→`.
* `impR` is the case where intuitionism is visible: see the docstring
  of that case below for the connection between the semantic clause
  for `→` and the single-succedent restriction of the calculus. -/
theorem LJ0.sound {S : Sequent} (h : LJ0 S) :
    ∀ M : KripkeModel, SeqValid M S := by
  induction h with
  | id φ =>
    intro M w h
    exact ⟨φ, .head _, h φ (.head _)⟩
  | botL φ =>
    intro M w h
    exact False.elim (h .falsum (.head _))
  | iwL φ _ ih =>
    intro M w h
    exact ih M w (fun x hx => h x (.tail _ hx))
  | iwR ψ _ ih =>
    intro M w h
    match ih M w h with
    | ⟨x, hm, hx⟩ => exact ⟨x, .tail _ hm, hx⟩
  | icL _ ih =>
    intro M w h
    exact ih M w (fun x hx =>
      match hx with
      | .head _ => h _ (.head _)
      | .tail _ hx' => h x hx')
  | icR _ ih =>
    intro M w h
    exact existsMem_contract (ih M w h)
  | ieL Γ₁ _ ih =>
    intro M w h
    exact ih M w (fun x hx => h x (mem_swap hx))
  | ieR Δ₁ _ ih =>
    intro M w h
    match ih M w h with
    | ⟨x, hm, hx⟩ => exact ⟨x, mem_swap hm, hx⟩
  | cut _ _ ih₁ ih₂ =>
    intro M w h
    match ih₁ M w (fun x hx => h x (List.mem_append.mpr (Or.inl hx))) with
    | ⟨x, .tail _ hm, hx⟩ =>
        exact ⟨x, List.mem_append.mpr (Or.inl hm), hx⟩
    | ⟨_, .head _, hδ⟩ =>
        match ih₂ M w (fun x hx =>
            match hx with
            | .head _ => hδ
            | .tail _ hx' => h x (List.mem_append.mpr (Or.inr hx'))) with
        | ⟨x, hm, hx⟩ => exact ⟨x, List.mem_append.mpr (Or.inr hm), hx⟩
  | andL₁ _ ih =>
    intro M w h
    exact ih M w (fun x hx =>
      match hx with
      | .head _ => (h _ (.head _)).1
      | .tail _ hx' => h x (.tail _ hx'))
  | andL₂ _ ih =>
    intro M w h
    exact ih M w (fun x hx =>
      match hx with
      | .head _ => (h _ (.head _)).2
      | .tail _ hx' => h x (.tail _ hx'))
  | andR _ _ ih₁ ih₂ =>
    intro M w h
    match ih₁ M w h with
    | ⟨x, .tail _ hm, hx⟩ => exact ⟨x, .tail _ hm, hx⟩
    | ⟨_, .head _, h₁⟩ =>
      match ih₂ M w h with
      | ⟨x, .tail _ hm, hx⟩ => exact ⟨x, .tail _ hm, hx⟩
      | ⟨_, .head _, h₂⟩ => exact ⟨_, .head _, ⟨h₁, h₂⟩⟩
  | orL _ _ ih₁ ih₂ =>
    intro M w h
    cases h _ (.head _) with
    | inl h₁ =>
      exact ih₁ M w (fun x hx =>
        match hx with
        | .head _ => h₁
        | .tail _ hx' => h x (.tail _ hx'))
    | inr h₂ =>
      exact ih₂ M w (fun x hx =>
        match hx with
        | .head _ => h₂
        | .tail _ hx' => h x (.tail _ hx'))
  | orR₁ _ ih =>
    intro M w h
    match ih M w h with
    | ⟨_, .head _, hx⟩ => exact ⟨_, .head _, Or.inl hx⟩
    | ⟨x, .tail _ hm, hx⟩ => exact ⟨x, .tail _ hm, hx⟩
  | orR₂ _ ih =>
    intro M w h
    match ih M w h with
    | ⟨_, .head _, hx⟩ => exact ⟨_, .head _, Or.inr hx⟩
    | ⟨x, .tail _ hm, hx⟩ => exact ⟨x, .tail _ hm, hx⟩
  | impL _ _ ih₁ ih₂ =>
    intro M w h
    match ih₁ M w (fun x hx => h x (.tail _ hx)) with
    | ⟨x, .tail _ hm, hx⟩ => exact ⟨x, hm, hx⟩
    | ⟨_, .head _, hφ⟩ =>
      have hψ := h _ (.head _) w (M.refl w) hφ
      exact ih₂ M w (fun x hx =>
        match hx with
        | .head _ => hψ
        | .tail _ hx' => h x (.tail _ hx'))
  /- **`impR`**: this is the case where the intuitionistic character of
  `LJ⁰` becomes visible on the semantic side.

  The goal after `refine ⟨_, .head _, ?_⟩` is exactly the forcing
  clause for `→`:

      ∀ v, M.le w v → Force M v φ → Force M v ψ

  i.e. universal quantification over every world `v` accessible from
  the current world `w`. This is *not* an artefact of the proof; it
  is forced (pun intended) by the shape of the rule itself. The
  premise of `impR` is `LJ0 (φ :: Γ ⟹ [ψ])`, whose succedent is the
  **singleton** `[ψ]` — this is precisely the single-succedent
  restriction that makes `LJ⁰` intuitionistic rather than classical
  (cf. `LK0.impR`, where the premise's succedent may carry an
  arbitrary side context `Δ`). Because the succedent has no room for
  any formula besides `ψ`, the induction hypothesis at a world `v`
  can only ever hand back a witness for `ψ` itself (`ForceSome` over
  `[ψ]` has exactly one possible member) — never a disjunctive
  side-formula to fall back on. Consequently the only way to
  discharge the implication is to verify, for *every* accessible `v`,
  that forcing `φ` at `v` (lifted from the antecedent `Γ` at `w` via
  `Force.mono`, since `ForceAll` must also hold at `v`, not just at
  `w`) yields `ψ` at `v`. The semantic `∀ v, w ≤ v → …` quantifier and
  the proof-theoretic restriction to a singleton succedent are thus
  two faces of the same constraint: both exist to prevent the rule
  from "escaping" into a side-formula instead of genuinely
  discharging the implication. -/
  | impR _ ih =>
    intro M w h
    refine ⟨_, .head _, ?_⟩
    intro v hwv hφ
    match ih M v (fun x hx =>
        match hx with
        | .head _ => hφ
        | .tail _ hx' => Force.mono hwv x (h x hx')) with
    | ⟨_, .head _, hψ⟩ => exact hψ
    | ⟨_, .tail _ hm, _⟩ => exact nomatch hm

end HypersequentCalculus
