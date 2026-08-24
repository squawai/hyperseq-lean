/-
Strong soundness of the hypersequent calculus `HLJ⁰`: extracting a
single `LJ⁰`-derivable component from an `HLJ⁰`-derivation of a
hypersequent (Imamura–Matsumoto–Quawai, Theorem 3.4, propositional
fragment).

    HLJ⁰ ⊢ S₁ | ⋯ | Sₙ  implies  ∃ i, LJ⁰ ⊢ Sᵢ

Ported from the verified prototype
`research/hyperseq-lean/lean/HLJ0_strong_soundness.lean` to the module
layout of this library: the auxiliary membership-lifting lemmas
(`liftHeadP`, `liftHead₂P`, `existsMem_contract`, `mem_swap`) now live
in `Basic/ListLemmas.lean` (stated for an arbitrary predicate `pr` on
an arbitrary list type, rather than being re-proved here for `LJ0`
specifically), and the calculi themselves are `Propositional.Calculi.HLJ0`
/ `Propositional.Calculi.LJ0`.

This is the first genuinely **meta**-theoretic result in the
development: earlier files construct individual derivations (an
object-level activity), whereas this theorem is a structural induction
over *all* `HLJ⁰`-derivations, extracting from each one an ordinary
`LJ⁰`-derivation of one of its components. The proof is a direct
translation of the paper's argument: at every inference rule, the
induction hypothesis supplies a witness component together with its
`LJ⁰`-derivation; either that witness is a genuine bystander untouched
by the rule (carried over unchanged via `List.Mem.tail`), or it is the
component the rule actually acts on (in which case the corresponding
`LJ⁰` rule is applied once to the witness's derivation, via
`List.Mem.head`).

Crucially — and this is the content of the paper's remark that the
extraction procedure "does not increase the complexity of the
proof" — **every case below applies at most one `LJ⁴` rule**: each
case is either a bystander case (no `LJ0` rule applied at all) or
applies the single `LJ0` rule corresponding to the `HLJ0` rule being
eliminated (never more than once, and never combined with any other
rule). The extracted `LJ⁰`-derivation is thus no more complex, rule
for rule, than the original `HLJ⁰`-derivation restricted to the
surviving component.
-/

import HypersequentCalculus.Basic
import HypersequentCalculus.Propositional.Calculi.HLJ0
import HypersequentCalculus.Propositional.Calculi.LJ0

namespace HypersequentCalculus

open scoped HypersequentCalculus

/-- **Strong soundness of `HLJ⁰`** (Theorem 3.4, propositional
fragment): every `HLJ⁰`-derivable hypersequent `G` has at least one
component `S ∈ G` that is derivable in the ordinary sequent calculus
`LJ⁰`.

Proved by structural induction on the derivation `h : HLJ0 G`, using
the lifting lemmas of `Basic/ListLemmas.lean`. Each case corresponds to
one `HLJ⁰` rule:

* `id`/`botL` (axioms): the witness is the unique component itself,
  `⟨_, .head _, LJ0.id φ⟩` / `⟨_, .head _, LJ0.botL φ⟩`.
* `ew` (external weakening): the witness supplied by the induction
  hypothesis for `G` is carried over into `S :: G` via `.tail _`;
  no `LJ⁰` rule is applied.
* `ec` (external contraction): `existsMem_contract` folds a witness in
  the duplicated component `S :: S :: G` into a witness in `S :: G`.
* `ee` (external exchange): `mem_swap` transports membership across
  the swap of two adjacent components.
* The single-premise logical/internal-structural rules `iwL`, `iwR`,
  `icL`, `icR`, `ieL`, `ieR`, `andL₁`, `andL₂`, `orR₁`, `orR₂`, `impR`
  are all handled uniformly by `liftHeadP`, fed the identically-named
  `LJ⁰` rule.
* The two-premise rules `andR`, `orL`, `impL`, `cut` are handled
  uniformly by `liftHead₂P`, fed the identically-named `LJ⁰` rule. -/
theorem HLJ0.strongSoundness {G : Hypersequent} (h : HLJ0 G) :
    ∃ S ∈ G, LJ0 S := by
  induction h with
  | id φ => exact ⟨_, .head _, LJ0.id φ⟩
  | botL φ => exact ⟨_, .head _, LJ0.botL φ⟩
  | ew S _ ih =>
    match ih with
    | ⟨T, hm, hT⟩ => exact ⟨T, .tail _ hm, hT⟩
  | ec _ ih => exact existsMem_contract ih
  | ee G _ ih =>
    match ih with
    | ⟨T, hm, hT⟩ => exact ⟨T, mem_swap hm, hT⟩
  | iwL φ _ ih => exact liftHeadP (LJ0.iwL φ) ih
  | iwR ψ _ ih => exact liftHeadP (LJ0.iwR ψ) ih
  | icL _ ih => exact liftHeadP LJ0.icL ih
  | icR _ ih => exact liftHeadP LJ0.icR ih
  | ieL Γ₁ _ ih => exact liftHeadP (LJ0.ieL Γ₁) ih
  | ieR Δ₁ _ ih => exact liftHeadP (LJ0.ieR Δ₁) ih
  | cut _ _ ih₁ ih₂ => exact liftHead₂P LJ0.cut ih₁ ih₂
  | andL₁ _ ih => exact liftHeadP LJ0.andL₁ ih
  | andL₂ _ ih => exact liftHeadP LJ0.andL₂ ih
  | andR _ _ ih₁ ih₂ => exact liftHead₂P LJ0.andR ih₁ ih₂
  | orL _ _ ih₁ ih₂ => exact liftHead₂P LJ0.orL ih₁ ih₂
  | orR₁ _ ih => exact liftHeadP LJ0.orR₁ ih
  | orR₂ _ ih => exact liftHeadP LJ0.orR₂ ih
  | impL _ _ ih₁ ih₂ => exact liftHead₂P LJ0.impL ih₁ ih₂
  | impR _ ih => exact liftHeadP LJ0.impR ih

/-- **Corollary** (two-component case): if `HLJ⁰` derives the
two-component hypersequent `⟹ φ | ⟹ ψ`, then `LJ⁰` derives `⟹ φ` or
`LJ⁰` derives `⟹ ψ`.

Follows from `strongSoundness` by case analysis on `List.Mem`: the
witness component is either the first (`.head`), the second
(`.tail _ .head`), or — impossibly, since the tail of the two-element
list is empty — a member of `[]` (`.tail _ (.tail _ h)`, discharged by
`nomatch`/`cases`). -/
theorem HLJ0.componentwise {φ ψ : Formula}
    (h : HLJ0 [[] ⟹ [φ], [] ⟹ [ψ]]) :
    LJ0 ([] ⟹ [φ]) ∨ LJ0 ([] ⟹ [ψ]) := by
  match h.strongSoundness with
  | ⟨S, hm, hS⟩ =>
    cases hm with
    | head => exact Or.inl hS
    | tail _ h' =>
      cases h' with
      | head => exact Or.inr hS
      | tail _ h'' => cases h''

end HypersequentCalculus
