/-
Embeddings and relationships between the calculi of
`Propositional/Calculi/`: `HLJ⁰`, `HLJ⁰+(rs)`, `HLJ⁰+(ls)`, `HLJ⁰+(com)`,
and the single-sequent calculus `LJ⁰`.

Since `HLJ0rs`, `HLJ0ls`, `HLJ0com` are each presented (following
`HLJ0rs.lean`/`HLJ0ls.lean`/`HLJ0com.lean`'s own design note) by
re-listing *all* of `HLJ⁰`'s constructors verbatim and adding one extra
rule, the base embeddings `HLJ0.toRS`/`HLJ0.toLS`/`HLJ0.toCom` are
immediate: translate each `HLJ0` constructor to the identically-named
constructor of the target calculus by structural induction on the
derivation, exactly as `LJ0.toLK0` (`Propositional/Calculi/LJ0.lean`)
embeds `LJ⁰` into `LK⁰`.

## Fact 1.3 (Avron): what we do and do not formalize here

Avron's Fact 1.3 states that, in the presence of `(com)`, the rules
`(rs)` and `(ls)` become *derivable*. Read as a blanket admissible-rule
statement —

```
HLJ0com ((Γ ⟹ Δ₁ ++ Δ₂) :: G) → HLJ0com ((Γ ⟹ Δ₁) :: (Γ ⟹ Δ₂) :: G)
```

for *arbitrary* `Γ`, `Δ₁`, `Δ₂`, and (crucially) an arbitrary bystander
`G` given only as an opaque derivation — this is a genuine
proof-theoretic admissibility/invertibility theorem: `(com)`'s own
conclusion never changes the succedent side `Θ`/`Θ'` it is handed
(only the antecedent's "movable" part moves), so no fixed finite
combination of `(com)`, `cut`, and the structural rules can peel `Δ₁`
and `Δ₂` apart from a fully opaque hypothesis about *one* component
`Γ ⟹ Δ₁ ++ Δ₂ :: G`; instead one must induct on *how that hypersequent
was itself derived* (mirroring an invertibility lemma in a
cut-elimination argument), a substantially larger undertaking than the
rest of this file.

What *is* directly constructible from `(com)` — and is exactly the
instance Avron's Fact 1.3 is invoked for throughout this project
(`Derivations/LINFromCom.lean`'s `hlj0com_com_pair`, reused by
`Soundness/GDSoundnessRS.lean` and cited by Remark 3.5) — is the
concrete two-component witness `φ ⟹ ψ | ψ ⟹ φ`, built directly from the
two identity axioms `φ ⟹ φ`, `ψ ⟹ ψ` via a single `(com)` step with no
cut at all. We formalize *that* below as `HLJ0com.rs_pair` /
`HLJ0com.ls_pair` (both produce the same target hypersequent, since
`(com)` subsumes the "splitting content" of `(rs)` and `(ls)` alike in
this instance), and leave the general admissible-rule form, together
with the induced embeddings `HLJ0rs.toCom`/`HLJ0ls.toCom` (which would
need exactly that general form in their own `rs`/`ls` case), as a
documented gap.

## Resulting semi-order of calculus strength

Write `Thm(𝒞)` for the set of hypersequents derivable in calculus `𝒞`.
The embeddings proved in this file give:

```
        LJ⁰  ↪  HLJ⁰  ↪  HLJ⁰+(rs)
                      ↪  HLJ⁰+(ls)
                      ↪  HLJ⁰+(com)
```

(`LJ0.toHLJ0`, `HLJ0.toRS`, `HLJ0.toLS`, `HLJ0.toCom`), i.e. `HLJ⁰` is
the common lower bound of the three one-rule extensions, each of which
in turn is sound and complete for Gödel–Dummett logic (GD) — by
`Soundness/GDSoundnessRS.lean` for `HLJ⁰+(rs)`, and by the analogous
(not yet formalized here) results for `HLJ⁰+(ls)`/`HLJ⁰+(com)` — so
that, at the level of the *logic proved* (as opposed to the derivation
system itself),

```
GD = Thm(HLJ⁰+(com)) = Thm(HLJ⁰+(rs)) = Thm(HLJ⁰+(ls)),
```

with `HLJ⁰+(com)` the strongest *system* of the three (Fact 1.3: it
alone reaches the `(rs)`/`(ls)` "splitting pair" `φ⟹ψ|ψ⟹φ` without
needing either splitting rule as primitive), while `HLJ⁰` alone proves
only INT (strictly less than GD, `(rs)`/`(ls)`/`(com)` being genuinely
GD-specific additions).
-/

import HypersequentCalculus.Basic
import HypersequentCalculus.Propositional.Calculi.HLJ0
import HypersequentCalculus.Propositional.Calculi.HLJ0rs
import HypersequentCalculus.Propositional.Calculi.HLJ0ls
import HypersequentCalculus.Propositional.Calculi.HLJ0com
import HypersequentCalculus.Propositional.Calculi.LJ0

namespace HypersequentCalculus

open scoped HypersequentCalculus

/- ============================================================
   §1 `HLJ⁰` embeds into each one-rule extension
   ============================================================ -/

/-- `HLJ⁰` embeds into `HLJ⁰+(rs)`: every `HLJ⁰`-derivable hypersequent
is `HLJ⁰+(rs)`-derivable. Proved by structural induction, translating
each `HLJ0` constructor to the identically-named `HLJ0rs` constructor
(`HLJ0rs` re-lists every `HLJ0` rule verbatim before adding `(rs)`). -/
theorem HLJ0.toRS {G : Hypersequent} (h : HLJ0 G) : HLJ0rs G := by
  induction h with
  | id φ => exact HLJ0rs.id φ
  | botL φ => exact HLJ0rs.botL φ
  | ew S _ ih => exact HLJ0rs.ew S ih
  | ec _ ih => exact HLJ0rs.ec ih
  | ee G _ ih => exact HLJ0rs.ee G ih
  | iwL φ _ ih => exact HLJ0rs.iwL φ ih
  | iwR ψ _ ih => exact HLJ0rs.iwR ψ ih
  | icL _ ih => exact HLJ0rs.icL ih
  | icR _ ih => exact HLJ0rs.icR ih
  | ieL Γ₁ _ ih => exact HLJ0rs.ieL Γ₁ ih
  | ieR Δ₁ _ ih => exact HLJ0rs.ieR Δ₁ ih
  | cut _ _ ih₁ ih₂ => exact HLJ0rs.cut ih₁ ih₂
  | andL₁ _ ih => exact HLJ0rs.andL₁ ih
  | andL₂ _ ih => exact HLJ0rs.andL₂ ih
  | andR _ _ ih₁ ih₂ => exact HLJ0rs.andR ih₁ ih₂
  | orL _ _ ih₁ ih₂ => exact HLJ0rs.orL ih₁ ih₂
  | orR₁ _ ih => exact HLJ0rs.orR₁ ih
  | orR₂ _ ih => exact HLJ0rs.orR₂ ih
  | impL _ _ ih₁ ih₂ => exact HLJ0rs.impL ih₁ ih₂
  | impR _ ih => exact HLJ0rs.impR ih

/-- `HLJ⁰` embeds into `HLJ⁰+(ls)`, dually to `HLJ0.toRS`. -/
theorem HLJ0.toLS {G : Hypersequent} (h : HLJ0 G) : HLJ0ls G := by
  induction h with
  | id φ => exact HLJ0ls.id φ
  | botL φ => exact HLJ0ls.botL φ
  | ew S _ ih => exact HLJ0ls.ew S ih
  | ec _ ih => exact HLJ0ls.ec ih
  | ee G _ ih => exact HLJ0ls.ee G ih
  | iwL φ _ ih => exact HLJ0ls.iwL φ ih
  | iwR ψ _ ih => exact HLJ0ls.iwR ψ ih
  | icL _ ih => exact HLJ0ls.icL ih
  | icR _ ih => exact HLJ0ls.icR ih
  | ieL Γ₁ _ ih => exact HLJ0ls.ieL Γ₁ ih
  | ieR Δ₁ _ ih => exact HLJ0ls.ieR Δ₁ ih
  | cut _ _ ih₁ ih₂ => exact HLJ0ls.cut ih₁ ih₂
  | andL₁ _ ih => exact HLJ0ls.andL₁ ih
  | andL₂ _ ih => exact HLJ0ls.andL₂ ih
  | andR _ _ ih₁ ih₂ => exact HLJ0ls.andR ih₁ ih₂
  | orL _ _ ih₁ ih₂ => exact HLJ0ls.orL ih₁ ih₂
  | orR₁ _ ih => exact HLJ0ls.orR₁ ih
  | orR₂ _ ih => exact HLJ0ls.orR₂ ih
  | impL _ _ ih₁ ih₂ => exact HLJ0ls.impL ih₁ ih₂
  | impR _ ih => exact HLJ0ls.impR ih

/-- `HLJ⁰` embeds into `HLJ⁰+(com)`. -/
theorem HLJ0.toCom {G : Hypersequent} (h : HLJ0 G) : HLJ0com G := by
  induction h with
  | id φ => exact HLJ0com.id φ
  | botL φ => exact HLJ0com.botL φ
  | ew S _ ih => exact HLJ0com.ew S ih
  | ec _ ih => exact HLJ0com.ec ih
  | ee G _ ih => exact HLJ0com.ee G ih
  | iwL φ _ ih => exact HLJ0com.iwL φ ih
  | iwR ψ _ ih => exact HLJ0com.iwR ψ ih
  | icL _ ih => exact HLJ0com.icL ih
  | icR _ ih => exact HLJ0com.icR ih
  | ieL Γ₁ _ ih => exact HLJ0com.ieL Γ₁ ih
  | ieR Δ₁ _ ih => exact HLJ0com.ieR Δ₁ ih
  | cut _ _ ih₁ ih₂ => exact HLJ0com.cut ih₁ ih₂
  | andL₁ _ ih => exact HLJ0com.andL₁ ih
  | andL₂ _ ih => exact HLJ0com.andL₂ ih
  | andR _ _ ih₁ ih₂ => exact HLJ0com.andR ih₁ ih₂
  | orL _ _ ih₁ ih₂ => exact HLJ0com.orL ih₁ ih₂
  | orR₁ _ ih => exact HLJ0com.orR₁ ih
  | orR₂ _ ih => exact HLJ0com.orR₂ ih
  | impL _ _ ih₁ ih₂ => exact HLJ0com.impL ih₁ ih₂
  | impR _ ih => exact HLJ0com.impR ih

/- ============================================================
   §2 Fact 1.3 (Avron): the concrete `(rs)`/`(ls)` witness from `(com)`
   ============================================================ -/

/-- The two-component hypersequent `φ ⟹ ψ | ψ ⟹ φ` — exactly the
"splitting pair" that `(rs)` (via `hlj0rs_com_pair` in
`Derivations/LINFromRS.lean`) and `(ls)` (via `hlj0ls_com_pair` in
`Derivations/LINFromLS.lean`) each need as the pivot of their `⟹ LIN`
derivation — is already `HLJ0com`-derivable from the two identity
axioms `φ ⟹ φ`, `ψ ⟹ ψ` by a *single* `(com)` step, with no cut and no
genuine use of `(rs)`/`(ls)` as primitives. This is the concrete
instance of Avron's Fact 1.3 formalized here (see the module docstring
for why the fully general admissible-rule form is left as a gap). -/
theorem HLJ0com.rs_pair (φ ψ : Formula) :
    HLJ0com [[φ] ⟹ [ψ], [ψ] ⟹ [φ]] := by
  have hCom : HLJ0com [[ψ] ⟹ [φ], [φ] ⟹ [ψ]] :=
    .com (Γ := []) (Δ := [φ]) (Θ := [φ]) (Γ' := []) (Δ' := [ψ]) (Θ' := [ψ])
      (.id φ) (.id ψ)
  exact .ee [] hCom

/-- The dual statement for `(ls)`: `(com)` reaches the same "splitting
pair" `φ ⟹ ψ | ψ ⟹ φ` that `(ls)` needs. Stated as a separate lemma
(rather than a bare alias) to mirror the two-name signature suggested
by Fact 1.3 (`(com)` subsumes `(rs)` *and* `(ls)`); the proof is
identical to `HLJ0com.rs_pair` since `(com)` does not distinguish a
"right-splitting" from a "left-splitting" flavour of this instance. -/
theorem HLJ0com.ls_pair (φ ψ : Formula) :
    HLJ0com [[φ] ⟹ [ψ], [ψ] ⟹ [φ]] :=
  HLJ0com.rs_pair φ ψ

/- ============================================================
   §3 `LJ⁰` embeds into `HLJ⁰` as a singleton hypersequent
   ============================================================ -/

/-- `LJ⁰` embeds into `HLJ⁰` as the derivability of the singleton
hypersequent `[S]`. Proved by structural induction, translating each
`LJ0` rule to the identically-named `HLJ0` rule instantiated at the
empty bystander `G := []` throughout (`LJ⁰` is exactly `HLJ⁰` with the
bystander `| G` erased, per `LJ0.lean`'s module docstring, so every
`HLJ0` rule specializes to its `LJ0` counterpart at `G := []`, and this
theorem is the precise converse translation). -/
theorem LJ0.toHLJ0 {S : Sequent} (h : LJ0 S) : HLJ0 [S] := by
  induction h with
  | id φ => exact HLJ0.id φ
  | botL φ => exact HLJ0.botL φ
  | iwL φ _ ih => exact HLJ0.iwL φ ih
  | iwR ψ _ ih => exact HLJ0.iwR ψ ih
  | icL _ ih => exact HLJ0.icL ih
  | icR _ ih => exact HLJ0.icR ih
  | ieL Γ₁ _ ih => exact HLJ0.ieL Γ₁ ih
  | ieR Δ₁ _ ih => exact HLJ0.ieR Δ₁ ih
  | cut _ _ ih₁ ih₂ => exact HLJ0.cut ih₁ ih₂
  | andL₁ _ ih => exact HLJ0.andL₁ ih
  | andL₂ _ ih => exact HLJ0.andL₂ ih
  | andR _ _ ih₁ ih₂ => exact HLJ0.andR ih₁ ih₂
  | orL _ _ ih₁ ih₂ => exact HLJ0.orL ih₁ ih₂
  | orR₁ _ ih => exact HLJ0.orR₁ ih
  | orR₂ _ ih => exact HLJ0.orR₂ ih
  | impL _ _ ih₁ ih₂ => exact HLJ0.impL ih₁ ih₂
  | impR _ ih => exact HLJ0.impR ih

end HypersequentCalculus
