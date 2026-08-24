/-
Remark 3.5 of Imamura–Matsumoto–Quawai, and the two Corollary-3.3-type
non-admissibility results it drives: `HLJ⁰ + (rs)` (resp. `+ (ls)`)
lacks strong soundness, and consequently the rule `(rs)` (resp. `(ls)`)
is not admissible in the base calculus `HLJ⁰`.

The whole file turns on a single witness hypersequent

    p ⟹ q | q ⟹ p          (p := atom 0, q := atom 1)

which is `HLJ0rs`-derivable (`hlj0rs_com_pair`, `LINFromRS.lean`) yet
has *neither* component `LJ0`-derivable (`not_LJ0_pq`/`not_LJ0_qp`,
`Countermodels.lean`, via the two-world countermodel `M₀`). This single
fact packs three distinct payloads:

* **(A) `remark35`.** The conjunction of the three facts above, stated
  together exactly as in the paper's Remark 3.5.
* **(B) `hlj0rs_not_strongly_sound`.** `HLJ⁰ + (rs)` cannot enjoy the
  strong-soundness property that `HLJ⁰` itself enjoys
  (`HLJ0.strongSoundness`, `StrongSoundness.lean`): a hypersequent can
  be `HLJ0rs`-derivable while *no* component is `LJ0`-derivable. This
  is **direct**: (A) already exhibits the witness hypersequent and the
  failure of both components, so refuting the universal
  strong-soundness statement is a one-line application of (A) to the
  witness.
* **(C) `rs_not_admissible_in_HLJ0`.** The structural rule `(rs)` is
  not *admissible* in the un-extended calculus `HLJ⁰` — i.e. `HLJ⁰`
  cannot simulate `(rs)`-steps by some other combination of its own
  rules. This is **indirect**, and goes through `HLJ0.strongSoundness`
  (which is a fact about `HLJ⁰` alone, not `HLJ0rs`): if `(rs)` were
  admissible in `HLJ⁰`, the entire derivation of `hlj0rs_com_pair`
  could be replayed inside `HLJ⁰` (`com_pair_of_rs_admissible`, a
  line-by-line replay of `LINFromRS.lean`'s proof with the single
  `.rs` step replaced by an application of the admissibility
  hypothesis), yielding `HLJ0` of the witness hypersequent. But
  `HLJ⁰`'s strong soundness would then force one of the two components
  to be `LJ0`-derivable (`com_pair_not_HLJ0`), contradicting
  `not_LJ0_pq`/`not_LJ0_qp`. So (B) is a direct corollary of (A) alone,
  while (C) additionally needs `HLJ0.strongSoundness` as the bridge
  from a hypothetical admissibility of `(rs)` back down to `HLJ⁰`.

The same argument runs dually for the left-splitting rule `(ls)`
(`ls_not_admissible_in_HLJ0`, via `com_pair_of_ls_admissible`, replaying
`LINFromLS.lean`'s proof instead).
-/

import HypersequentCalculus.Basic
import HypersequentCalculus.Propositional.Calculi.HLJ0
import HypersequentCalculus.Propositional.Calculi.LJ0
import HypersequentCalculus.Propositional.Derivations.LINFromRS
import HypersequentCalculus.Propositional.Soundness.StrongSoundness
import HypersequentCalculus.Propositional.MetaTheorems.Countermodels

namespace HypersequentCalculus

open scoped HypersequentCalculus

/- ============================================================
   (A) Remark 3.5
   ============================================================ -/

/-- **Remark 3.5.** The witness hypersequent `p ⟹ q | q ⟹ p` (for
independent atoms `p = atom 0`, `q = atom 1`) is `HLJ0rs`-derivable,
yet neither of its two components is `LJ0`-derivable on its own. -/
theorem remark35 :
    HLJ0rs [[Formula.atom 0] ⟹ [Formula.atom 1],
            [Formula.atom 1] ⟹ [Formula.atom 0]] ∧
    ¬ LJ0 ([Formula.atom 0] ⟹ [Formula.atom 1]) ∧
    ¬ LJ0 ([Formula.atom 1] ⟹ [Formula.atom 0]) :=
  ⟨hlj0rs_com_pair (Formula.atom 0) (Formula.atom 1), not_LJ0_pq, not_LJ0_qp⟩

/- ============================================================
   (B) `HLJ⁰ + (rs)` is not strongly sound
   ============================================================ -/

/-- **(B), direct from (A).** `HLJ⁰ + (rs)` lacks the strong-soundness
property enjoyed by `HLJ⁰` itself: it is *not* the case that every
`HLJ0rs`-derivable hypersequent has some `LJ0`-derivable component. The
witness of `remark35` refutes the universal statement outright: it is
`HLJ0rs`-derivable, but neither component is `LJ0`-derivable, so no
component of it can be the promised `LJ0`-derivable one. -/
theorem hlj0rs_not_strongly_sound :
    ¬ ∀ G : Hypersequent, HLJ0rs G → ∃ S ∈ G, LJ0 S := by
  intro h
  obtain ⟨hrs, hpq, hqp⟩ := remark35
  match h _ hrs with
  | ⟨S, hm, hS⟩ =>
    cases hm with
    | head => exact hpq hS
    | tail _ h' =>
      cases h' with
      | head => exact hqp hS
      | tail _ h'' => cases h''

/- ============================================================
   Intermediate lemma: the witness is not `HLJ0`-derivable either
   ============================================================ -/

/-- **Intermediate lemma.** The witness hypersequent `p ⟹ q | q ⟹ p` is
not derivable in the *un-extended* calculus `HLJ⁰` (a fortiori it is
not derivable there, since `HLJ⁰` is weaker than `HLJ⁰ + (rs)`, but the
point of stating it independently is that the proof goes through
`HLJ0.strongSoundness` rather than through `HLJ0rs`). If it were
`HLJ0`-derivable, strong soundness would produce an `LJ0`-derivation of
one of its two components, contradicting `not_LJ0_pq`/`not_LJ0_qp`. -/
theorem com_pair_not_HLJ0 :
    ¬ HLJ0 [[Formula.atom 0] ⟹ [Formula.atom 1],
            [Formula.atom 1] ⟹ [Formula.atom 0]] := by
  intro h
  match h.strongSoundness with
  | ⟨S, hm, hS⟩ =>
    cases hm with
    | head => exact not_LJ0_pq hS
    | tail _ h' =>
      cases h' with
      | head => exact not_LJ0_qp hS
      | tail _ h'' => cases h''

/- ============================================================
   (C) `(rs)` is not admissible in `HLJ⁰`
   ============================================================ -/

/-- If `(rs)` *were* admissible in `HLJ⁰`, then `hlj0rs_com_pair`'s
derivation of `φ ⟹ ψ | ψ ⟹ φ` could be replayed step by step inside
`HLJ⁰`: every step of that derivation other than the single `(rs)`
application (`LINFromRS.lean`'s `hB`) is already an `HLJ⁰` rule, and
the `(rs)` step itself is replaced by an application of the assumed
admissibility hypothesis `h_rs`. This is exactly that replay. -/
theorem com_pair_of_rs_admissible
    (h_rs : ∀ (Γ Δ₁ Δ₂ : List Formula) (G : Hypersequent),
        HLJ0 ((Γ ⟹ Δ₁ ++ Δ₂) :: G) →
        HLJ0 ((Γ ⟹ Δ₁) :: (Γ ⟹ Δ₂) :: G))
    (φ ψ : Formula) :
    HLJ0 [[φ] ⟹ [ψ], [ψ] ⟹ [φ]] := by
  -- hA: φ∨ψ ⟹ φ, ψ  (∨-L, exactly as in `hlj0rs_com_pair`).
  have hA : HLJ0 [[φ ⋁ ψ] ⟹ [φ, ψ]] :=
    .orL
      (.ieR [] (.iwR ψ (.id φ)))
      (.iwR φ (.id ψ))
  -- hB: the assumed `(rs)`-admissibility, in place of `.rs [φ] hA`.
  have hB : HLJ0 [[φ ⋁ ψ] ⟹ [φ], [φ ⋁ ψ] ⟹ [ψ]] :=
    h_rs [φ ⋁ ψ] [φ] [ψ] [] hA
  -- hC: the cut partner `ψ ⟹ φ∨ψ`, padded as in `hlj0rs_com_pair`.
  have hC : HLJ0 [[ψ] ⟹ [φ ⋁ ψ], [φ ⋁ ψ] ⟹ [ψ]] :=
    .orR₂ (.ee [] (.ew ([φ ⋁ ψ] ⟹ [ψ]) (.id ψ)))
  -- hD: cut on `δ = φ∨ψ` between hC's head and hB's first component.
  have hD : HLJ0 [[ψ] ⟹ [φ], [φ ⋁ ψ] ⟹ [ψ]] := .cut hC hB
  -- hE: swap the two components.
  have hE : HLJ0 [[φ ⋁ ψ] ⟹ [ψ], [ψ] ⟹ [φ]] := .ee [] hD
  -- hF: the cut partner `φ ⟹ φ∨ψ`, padded the same way.
  have hF : HLJ0 [[φ] ⟹ [φ ⋁ ψ], [ψ] ⟹ [φ]] :=
    .orR₁ (.ee [] (.ew ([ψ] ⟹ [φ]) (.id φ)))
  -- hG: a second cut on `δ = φ∨ψ` reaches the target `φ ⟹ ψ | ψ ⟹ φ`.
  exact .cut hF hE

/-- **(C).** The right-splitting rule `(rs)` is not admissible in
`HLJ⁰`: there is no way to derive `Γ ⟹ Δ₁ | Γ ⟹ Δ₂ | G` from
`Γ ⟹ Δ₁ ++ Δ₂ | G` using only `HLJ⁰`'s own rules, uniformly in all
instances. Proved **indirectly**, via `HLJ0.strongSoundness`: were
`(rs)` admissible, `com_pair_of_rs_admissible` would replay the
`hlj0rs_com_pair` derivation inside `HLJ⁰` and produce
`HLJ0 (p ⟹ q | q ⟹ p)`, contradicting `com_pair_not_HLJ0`. -/
theorem rs_not_admissible_in_HLJ0 :
    ¬ ∀ (Γ Δ₁ Δ₂ : List Formula) (G : Hypersequent),
        HLJ0 ((Γ ⟹ Δ₁ ++ Δ₂) :: G) →
        HLJ0 ((Γ ⟹ Δ₁) :: (Γ ⟹ Δ₂) :: G) := fun h_rs =>
  com_pair_not_HLJ0 (com_pair_of_rs_admissible h_rs (Formula.atom 0) (Formula.atom 1))

/- ============================================================
   (ls)-dual: `(ls)` is not admissible in `HLJ⁰` either
   ============================================================ -/

/-- Dual of `com_pair_of_rs_admissible`, replaying `hlj0ls_com_pair`'s
proof (`LINFromLS.lean`) inside `HLJ⁰` with the single `(ls)` step
replaced by the assumed admissibility hypothesis `h_ls`. -/
theorem com_pair_of_ls_admissible
    (h_ls : ∀ (Γ₁ Γ₂ Δ : List Formula) (G : Hypersequent),
        HLJ0 ((Γ₁ ++ Γ₂ ⟹ Δ) :: G) →
        HLJ0 ((Γ₁ ⟹ Δ) :: (Γ₂ ⟹ Δ) :: G))
    (φ ψ : Formula) :
    HLJ0 [[φ] ⟹ [ψ], [ψ] ⟹ [φ]] := by
  -- hA: φ, ψ ⟹ φ⋀ψ  (∧-R, exactly as in `hlj0ls_com_pair`).
  have hA : HLJ0 [[φ, ψ] ⟹ [φ ⋀ ψ]] :=
    .andR
      (.ieL [] (.iwL ψ (.id φ)))
      (.iwL φ (.id ψ))
  -- hB: the assumed `(ls)`-admissibility, in place of `.ls [φ] hA`.
  have hB : HLJ0 [[φ] ⟹ [φ ⋀ ψ], [ψ] ⟹ [φ ⋀ ψ]] :=
    h_ls [φ] [ψ] [φ ⋀ ψ] [] hA
  -- hC: the cut partner `φ⋀ψ ⟹ ψ`, padded as in `hlj0ls_com_pair`.
  have hC : HLJ0 [[φ ⋀ ψ] ⟹ [ψ], [ψ] ⟹ [φ ⋀ ψ]] :=
    .andL₂ (.ee [] (.ew ([ψ] ⟹ [φ ⋀ ψ]) (.id ψ)))
  -- hD: cut on `δ = φ⋀ψ` between hB's head and hC's head.
  have hD : HLJ0 [[φ] ⟹ [ψ], [ψ] ⟹ [φ ⋀ ψ]] := .cut hB hC
  -- hE: swap the two components.
  have hE : HLJ0 [[ψ] ⟹ [φ ⋀ ψ], [φ] ⟹ [ψ]] := .ee [] hD
  -- hF: the cut partner `φ⋀ψ ⟹ φ`, padded the same way.
  have hF : HLJ0 [[φ ⋀ ψ] ⟹ [φ], [φ] ⟹ [ψ]] :=
    .andL₁ (.ee [] (.ew ([φ] ⟹ [ψ]) (.id φ)))
  -- hG: a second cut on `δ = φ⋀ψ` reaches `ψ ⟹ φ | φ ⟹ ψ`.
  have hG : HLJ0 [[ψ] ⟹ [φ], [φ] ⟹ [ψ]] := .cut hE hF
  -- swap once more to match `com_pair_of_rs_admissible`'s order.
  exact .ee [] hG

/-- **(ls)-dual of (C).** The left-splitting rule `(ls)` is not
admissible in `HLJ⁰` either, by the same indirect argument as
`rs_not_admissible_in_HLJ0`, replaying `hlj0ls_com_pair` instead of
`hlj0rs_com_pair`. -/
theorem ls_not_admissible_in_HLJ0 :
    ¬ ∀ (Γ₁ Γ₂ Δ : List Formula) (G : Hypersequent),
        HLJ0 ((Γ₁ ++ Γ₂ ⟹ Δ) :: G) →
        HLJ0 ((Γ₁ ⟹ Δ) :: (Γ₂ ⟹ Δ) :: G) := fun h_ls =>
  com_pair_not_HLJ0 (com_pair_of_ls_admissible h_ls (Formula.atom 0) (Formula.atom 1))

end HypersequentCalculus
