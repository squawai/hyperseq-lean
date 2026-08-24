/-
Cut elimination for the hypersequent calculus `HLJ⁰`.

This module defines:

1. `HLJ0cf` — the cut-free fragment of `HLJ⁰` (identical rules minus `cut`).
2. `HLJ0cf.toHLJ0` — embedding: every cut-free derivation is a derivation.
3. `Formula.complexity` — formula complexity measure (the induction measure
   for the cut formula in the Gentzen–Dragalin argument).
4. `LJ0cf` — the cut-free fragment of the ordinary sequent calculus `LJ⁰`,
   together with admissible structural rules (permutation, weakening,
   contraction) needed by the cut-elimination procedure.
5. `HLJ0.cutElimination` — the cut-elimination theorem.

## Proof architecture

Cut elimination for the *base* hypersequent calculus `HLJ⁰` (no
communication rule) does **not** need a hypersequent-level Gentzen–Dragalin
procedure. The reason is `HLJ0.strongSoundness` (Theorem 3.4): a hypersequent
is `HLJ⁰`-derivable iff one of its components is `LJ⁰`-derivable, because no
rule of the base system transfers formulas *between* components. The proof of
`HLJ0.cutElimination` therefore factors as

    HLJ0 G
      ─(strongSoundness; already proved, including the cut case)→ ∃ S ∈ G, LJ0 S
      ─(LJ0.cutElimination; Gentzen–Dragalin on the single-sequent core)→ LJ0cf S
      ─(LJ0cf.toHLJ0cf)→ HLJ0cf [S]
      ─(HLJ0cf.ofComponent; external weakening + external permutation)→ HLJ0cf G

The genuinely hypersequent-specific content is the last arrow: re-embedding a
single cut-free component into an arbitrary hypersequent containing it, which
requires the *admissibility of external permutation* (`HLJ0cf.perm`, derived
from `ee` by induction on `List.Perm`) on top of external weakening `ew`.

This collapse is special to the base system. For extensions such as
`HLJ⁰+(com)` the communication rule links components, strong soundness fails,
and a genuine hypersequent-level cut-elimination procedure (Avron's method:
pushing cuts above `ew`/`ec`/`ee` with a multi-component mix) becomes
necessary. That is why the single-sequent core `LJ0cf.cutAdmissible` is
isolated here as an explicit lemma: it is exactly the part that survives
unchanged in any such extension.

The single-sequent core is the cut-admissibility lemma for the
multi-succedent (Maehara–Dragalin style) intuitionistic calculus `LJ⁰`.
Its proof is a double induction: an outer strong induction on the complexity
of the cut formula, and inner structural inductions on the two derivations,
with the intuitionistically delicate `impR` case handled Dragalin-style
(the cut is pushed into the right derivation only when the left premise's
succedent is the singleton `[δ]`, which is forced by `impR`'s
single-succedent restriction; for `⋀`/`⋁` cut formulas one uses left-rule
inversion on the right premise instead of ever pushing into it).
-/

import HypersequentCalculus.Basic
import HypersequentCalculus.Propositional.Calculi.HLJ0
import HypersequentCalculus.Propositional.Calculi.LJ0
import HypersequentCalculus.Propositional.Soundness.StrongSoundness

namespace HypersequentCalculus

open scoped HypersequentCalculus

/-! ## Formula complexity -/

/-- Complexity (logical depth) of a formula.  Used as the induction measure
for the cut formula in cut-elimination proofs. -/
def Formula.complexity : Formula → Nat
  | .atom _ => 0
  | .falsum => 0
  | .and φ ψ => max φ.complexity ψ.complexity + 1
  | .or φ ψ => max φ.complexity ψ.complexity + 1
  | .imp φ ψ => max φ.complexity ψ.complexity + 1

/-! ## Cut-free HLJ⁰ -/

/-- The cut-free fragment `HLJ⁰cf` of the hypersequent calculus `HLJ⁰`.
Every constructor is identical to the corresponding `HLJ0` constructor
except that `cut` is omitted. -/
inductive HLJ0cf : Hypersequent → Prop where

  /- ---- Axioms ---- -/

  /-- `(Id)`  `φ ⟹ φ`. -/
  | id (φ : Formula) :
      HLJ0cf [[φ] ⟹ [φ]]

  /-- `(Bot)`  `⊥ ⟹ φ`. -/
  | botL (φ : Formula) :
      HLJ0cf [[Formula.falsum] ⟹ [φ]]

  /- ---- External structural rules (hypersequent level) ---- -/

  /-- `(ew)` External weakening: adjoin a new component `S`. -/
  | ew (S : Sequent) {G : Hypersequent} :
      HLJ0cf G → HLJ0cf (S :: G)

  /-- `(ec)` External contraction: merge a duplicated component `S`. -/
  | ec {S : Sequent} {G : Hypersequent} :
      HLJ0cf (S :: S :: G) → HLJ0cf (S :: G)

  /-- `(ee)` External exchange: swap adjacent components `S`, `T`. -/
  | ee (G : Hypersequent) {S T : Sequent} {H : Hypersequent} :
      HLJ0cf (G ++ S :: T :: H) → HLJ0cf (G ++ T :: S :: H)

  /- ---- Internal structural rules (sequent level) ---- -/

  /-- `(iw-L)` Internal weakening (left): add `φ` to the antecedent. -/
  | iwL (φ : Formula) {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0cf ((Γ ⟹ Δ) :: G) → HLJ0cf ((φ :: Γ ⟹ Δ) :: G)

  /-- `(iw-R)` Internal weakening (right): add `ψ` to the succedent. -/
  | iwR (ψ : Formula) {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0cf ((Γ ⟹ Δ) :: G) → HLJ0cf ((Γ ⟹ ψ :: Δ) :: G)

  /-- `(ic-L)` Internal contraction (left). -/
  | icL {φ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0cf ((φ :: φ :: Γ ⟹ Δ) :: G) → HLJ0cf ((φ :: Γ ⟹ Δ) :: G)

  /-- `(ic-R)` Internal contraction (right). -/
  | icR {ψ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0cf ((Γ ⟹ ψ :: ψ :: Δ) :: G) → HLJ0cf ((Γ ⟹ ψ :: Δ) :: G)

  /-- `(ie-L)` Internal exchange (left): swap adjacent `φ`, `ψ` in the
  antecedent. -/
  | ieL (Γ₁ : List Formula) {φ ψ : Formula} {Γ₂ Δ : List Formula}
        {G : Hypersequent} :
      HLJ0cf ((Γ₁ ++ φ :: ψ :: Γ₂ ⟹ Δ) :: G) →
      HLJ0cf ((Γ₁ ++ ψ :: φ :: Γ₂ ⟹ Δ) :: G)

  /-- `(ie-R)` Internal exchange (right): swap adjacent `φ`, `ψ` in the
  succedent. -/
  | ieR (Δ₁ : List Formula) {φ ψ : Formula} {Γ Δ₂ : List Formula}
        {G : Hypersequent} :
      HLJ0cf ((Γ ⟹ Δ₁ ++ φ :: ψ :: Δ₂) :: G) →
      HLJ0cf ((Γ ⟹ Δ₁ ++ ψ :: φ :: Δ₂) :: G)

  /- ---- Logical rules ---- -/

  /-- `(∧₁-L)`. -/
  | andL₁ {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0cf ((φ₁ :: Γ ⟹ Δ) :: G) → HLJ0cf (((φ₁ ⋀ φ₂) :: Γ ⟹ Δ) :: G)

  /-- `(∧₂-L)`. -/
  | andL₂ {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0cf ((φ₂ :: Γ ⟹ Δ) :: G) → HLJ0cf (((φ₁ ⋀ φ₂) :: Γ ⟹ Δ) :: G)

  /-- `(∧-R)`. -/
  | andR {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0cf ((Γ ⟹ φ₁ :: Δ) :: G) →
      HLJ0cf ((Γ ⟹ φ₂ :: Δ) :: G) →
      HLJ0cf ((Γ ⟹ (φ₁ ⋀ φ₂) :: Δ) :: G)

  /-- `(∨-L)`. -/
  | orL {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0cf ((φ₁ :: Γ ⟹ Δ) :: G) →
      HLJ0cf ((φ₂ :: Γ ⟹ Δ) :: G) →
      HLJ0cf (((φ₁ ⋁ φ₂) :: Γ ⟹ Δ) :: G)

  /-- `(∨₁-R)`. -/
  | orR₁ {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0cf ((Γ ⟹ φ₁ :: Δ) :: G) → HLJ0cf ((Γ ⟹ (φ₁ ⋁ φ₂) :: Δ) :: G)

  /-- `(∨₂-R)`. -/
  | orR₂ {φ₁ φ₂ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0cf ((Γ ⟹ φ₂ :: Δ) :: G) → HLJ0cf ((Γ ⟹ (φ₁ ⋁ φ₂) :: Δ) :: G)

  /-- `(→-L)`. -/
  | impL {φ ψ : Formula} {Γ Δ : List Formula} {G : Hypersequent} :
      HLJ0cf ((Γ ⟹ φ :: Δ) :: G) →
      HLJ0cf ((ψ :: Γ ⟹ Δ) :: G) →
      HLJ0cf (((φ ⇨ ψ) :: Γ ⟹ Δ) :: G)

  /-- `(→-R⁰)` The core of `HLJ⁰`: implication-right restricted to a
  single conclusion. -/
  | impR {φ ψ : Formula} {Γ : List Formula} {G : Hypersequent} :
      HLJ0cf ((φ :: Γ ⟹ [ψ]) :: G) → HLJ0cf ((Γ ⟹ [φ ⇨ ψ]) :: G)

/-! ## Embedding: cut-free into full system -/

/-- Every cut-free derivation is a derivation in the full system `HLJ⁰`.
Proof by straightforward induction on the cut-free derivation. -/
theorem HLJ0cf.toHLJ0 {G : Hypersequent} (h : HLJ0cf G) : HLJ0 G := by
  induction h with
  | id φ => exact HLJ0.id φ
  | botL φ => exact HLJ0.botL φ
  | ew S _ ih => exact HLJ0.ew S ih
  | ec _ ih => exact HLJ0.ec ih
  | ee G _ ih => exact HLJ0.ee G ih
  | iwL φ _ ih => exact HLJ0.iwL φ ih
  | iwR ψ _ ih => exact HLJ0.iwR ψ ih
  | icL _ ih => exact HLJ0.icL ih
  | icR _ ih => exact HLJ0.icR ih
  | ieL Γ₁ _ ih => exact HLJ0.ieL Γ₁ ih
  | ieR Δ₁ _ ih => exact HLJ0.ieR Δ₁ ih
  | andL₁ _ ih => exact HLJ0.andL₁ ih
  | andL₂ _ ih => exact HLJ0.andL₂ ih
  | andR _ _ ih₁ ih₂ => exact HLJ0.andR ih₁ ih₂
  | orL _ _ ih₁ ih₂ => exact HLJ0.orL ih₁ ih₂
  | orR₁ _ ih => exact HLJ0.orR₁ ih
  | orR₂ _ ih => exact HLJ0.orR₂ ih
  | impL _ _ ih₁ ih₂ => exact HLJ0.impL ih₁ ih₂
  | impR _ ih => exact HLJ0.impR ih

/-! ## Admissible external structural rules for `HLJ0cf`

The re-embedding step of the main theorem needs to move a component to an
arbitrary position of a hypersequent. `ee` only swaps *adjacent*
components, so we first derive the admissibility of arbitrary external
permutations by induction on `List.Perm`. -/

/-- Auxiliary form of external-permutation admissibility, generalized over
an untouched prefix `K` so that the `cons` case of the `List.Perm`
induction goes through (the permuted head is absorbed into the prefix). -/
theorem HLJ0cf.permAppend {G G' : Hypersequent} (hp : G.Perm G') :
    ∀ K : Hypersequent, HLJ0cf (K ++ G) → HLJ0cf (K ++ G') := by
  induction hp with
  | nil => exact fun _ h => h
  | cons x _ ih =>
    intro K h
    have := ih (K ++ [x]) (by simpa [List.append_assoc] using h)
    simpa [List.append_assoc] using this
  | swap x y l =>
    -- `List.Perm.swap : (y :: x :: l).Perm (x :: y :: l)` is exactly `ee K`.
    exact fun K h => HLJ0cf.ee K h
  | trans _ _ ih₁ ih₂ => exact fun K h => ih₂ K (ih₁ K h)

/-- **Admissibility of external permutation** in cut-free `HLJ⁰`: the
components of a derivable hypersequent may be rearranged arbitrarily. -/
theorem HLJ0cf.perm {G G' : Hypersequent} (hp : G.Perm G')
    (h : HLJ0cf G) : HLJ0cf G' :=
  HLJ0cf.permAppend hp [] h

/-- Iterated external weakening: adjoin a whole list of new components. -/
theorem HLJ0cf.ewMany (H : Hypersequent) {G : Hypersequent}
    (h : HLJ0cf G) : HLJ0cf (H ++ G) := by
  induction H with
  | nil => exact h
  | cons S H ih => exact HLJ0cf.ew S ih

/-- A cut-free derivable component may be embedded into any hypersequent
containing it: from `HLJ0cf [S]` and `S ∈ G` conclude `HLJ0cf G`. This is
the hypersequent-specific step of the cut-elimination theorem (external
weakening to adjoin the bystander components, then external permutation
to move `S` into place). -/
theorem HLJ0cf.ofComponent {S : Sequent} {G : Hypersequent}
    (hmem : S ∈ G) (h : HLJ0cf [S]) : HLJ0cf G := by
  have h₁ : HLJ0cf (G.erase S ++ [S]) := HLJ0cf.ewMany _ h
  exact HLJ0cf.perm
    ((List.perm_append_singleton S (G.erase S)).trans
      (List.perm_cons_erase hmem).symm) h₁

/-! ## Cut-free LJ⁰ -/

/-- The cut-free fragment `LJ⁰cf` of the ordinary sequent calculus `LJ⁰`
(`Propositional/Calculi/LJ0.lean`): identical constructors minus `cut`.
This is the single-sequent core on which the Gentzen–Dragalin procedure
actually operates (see the module docstring). -/
inductive LJ0cf : Sequent → Prop where
  /-- Identity axiom `φ ⟹ φ`. -/
  | id (φ : Formula) : LJ0cf ([φ] ⟹ [φ])
  /-- `⊥` on the left proves anything. -/
  | botL (φ : Formula) : LJ0cf ([⊥] ⟹ [φ])
  /-- Antecedent weakening. -/
  | iwL (φ : Formula) {Γ Δ} : LJ0cf (Γ ⟹ Δ) → LJ0cf (φ :: Γ ⟹ Δ)
  /-- Succedent weakening. -/
  | iwR (ψ : Formula) {Γ Δ} : LJ0cf (Γ ⟹ Δ) → LJ0cf (Γ ⟹ ψ :: Δ)
  /-- Antecedent contraction. -/
  | icL {φ : Formula} {Γ Δ} : LJ0cf (φ :: φ :: Γ ⟹ Δ) → LJ0cf (φ :: Γ ⟹ Δ)
  /-- Succedent contraction. -/
  | icR {ψ : Formula} {Γ Δ} : LJ0cf (Γ ⟹ ψ :: ψ :: Δ) → LJ0cf (Γ ⟹ ψ :: Δ)
  /-- Antecedent exchange at position `Γ₁`. -/
  | ieL (Γ₁ : List Formula) {φ ψ Γ₂ Δ} :
      LJ0cf (Γ₁ ++ φ :: ψ :: Γ₂ ⟹ Δ) → LJ0cf (Γ₁ ++ ψ :: φ :: Γ₂ ⟹ Δ)
  /-- Succedent exchange at position `Δ₁`. -/
  | ieR (Δ₁ : List Formula) {φ ψ Γ Δ₂} :
      LJ0cf (Γ ⟹ Δ₁ ++ φ :: ψ :: Δ₂) → LJ0cf (Γ ⟹ Δ₁ ++ ψ :: φ :: Δ₂)
  /-- Left conjunction, first conjunct. -/
  | andL₁ {φ₁ φ₂ : Formula} {Γ Δ} :
      LJ0cf (φ₁ :: Γ ⟹ Δ) → LJ0cf ((φ₁ ⋀ φ₂) :: Γ ⟹ Δ)
  /-- Left conjunction, second conjunct. -/
  | andL₂ {φ₁ φ₂ : Formula} {Γ Δ} :
      LJ0cf (φ₂ :: Γ ⟹ Δ) → LJ0cf ((φ₁ ⋀ φ₂) :: Γ ⟹ Δ)
  /-- Right conjunction. -/
  | andR {φ₁ φ₂ : Formula} {Γ Δ} :
      LJ0cf (Γ ⟹ φ₁ :: Δ) → LJ0cf (Γ ⟹ φ₂ :: Δ) →
      LJ0cf (Γ ⟹ (φ₁ ⋀ φ₂) :: Δ)
  /-- Left disjunction. -/
  | orL {φ₁ φ₂ : Formula} {Γ Δ} :
      LJ0cf (φ₁ :: Γ ⟹ Δ) → LJ0cf (φ₂ :: Γ ⟹ Δ) →
      LJ0cf ((φ₁ ⋁ φ₂) :: Γ ⟹ Δ)
  /-- Right disjunction, first disjunct. -/
  | orR₁ {φ₁ φ₂ : Formula} {Γ Δ} :
      LJ0cf (Γ ⟹ φ₁ :: Δ) → LJ0cf (Γ ⟹ (φ₁ ⋁ φ₂) :: Δ)
  /-- Right disjunction, second disjunct. -/
  | orR₂ {φ₁ φ₂ : Formula} {Γ Δ} :
      LJ0cf (Γ ⟹ φ₂ :: Δ) → LJ0cf (Γ ⟹ (φ₁ ⋁ φ₂) :: Δ)
  /-- Left implication (two premises). -/
  | impL {φ ψ : Formula} {Γ Δ} :
      LJ0cf (Γ ⟹ φ :: Δ) → LJ0cf (ψ :: Γ ⟹ Δ) →
      LJ0cf ((φ ⇨ ψ) :: Γ ⟹ Δ)
  /-- Right implication with the single-succedent restriction. -/
  | impR {φ ψ : Formula} {Γ} :
      LJ0cf (φ :: Γ ⟹ [ψ]) → LJ0cf (Γ ⟹ [φ ⇨ ψ])

/-- Every cut-free `LJ⁰`-derivation is an `LJ⁰`-derivation. -/
theorem LJ0cf.toLJ0 {S : Sequent} (h : LJ0cf S) : LJ0 S := by
  induction h with
  | id φ => exact LJ0.id φ
  | botL φ => exact LJ0.botL φ
  | iwL φ _ ih => exact LJ0.iwL φ ih
  | iwR ψ _ ih => exact LJ0.iwR ψ ih
  | icL _ ih => exact LJ0.icL ih
  | icR _ ih => exact LJ0.icR ih
  | ieL Γ₁ _ ih => exact LJ0.ieL Γ₁ ih
  | ieR Δ₁ _ ih => exact LJ0.ieR Δ₁ ih
  | andL₁ _ ih => exact LJ0.andL₁ ih
  | andL₂ _ ih => exact LJ0.andL₂ ih
  | andR _ _ ih₁ ih₂ => exact LJ0.andR ih₁ ih₂
  | orL _ _ ih₁ ih₂ => exact LJ0.orL ih₁ ih₂
  | orR₁ _ ih => exact LJ0.orR₁ ih
  | orR₂ _ ih => exact LJ0.orR₂ ih
  | impL _ _ ih₁ ih₂ => exact LJ0.impL ih₁ ih₂
  | impR _ ih => exact LJ0.impR ih

/-- Every cut-free `LJ⁰`-derivation is a cut-free `HLJ⁰`-derivation of the
corresponding one-component hypersequent (instantiate the bystander
context `G` of every `HLJ0cf` rule with `[]`). -/
theorem LJ0cf.toHLJ0cf {S : Sequent} (h : LJ0cf S) : HLJ0cf [S] := by
  induction h with
  | id φ => exact HLJ0cf.id φ
  | botL φ => exact HLJ0cf.botL φ
  | iwL φ _ ih => exact HLJ0cf.iwL φ ih
  | iwR ψ _ ih => exact HLJ0cf.iwR ψ ih
  | icL _ ih => exact HLJ0cf.icL ih
  | icR _ ih => exact HLJ0cf.icR ih
  | ieL Γ₁ _ ih => exact HLJ0cf.ieL Γ₁ ih
  | ieR Δ₁ _ ih => exact HLJ0cf.ieR Δ₁ ih
  | andL₁ _ ih => exact HLJ0cf.andL₁ ih
  | andL₂ _ ih => exact HLJ0cf.andL₂ ih
  | andR _ _ ih₁ ih₂ => exact HLJ0cf.andR ih₁ ih₂
  | orL _ _ ih₁ ih₂ => exact HLJ0cf.orL ih₁ ih₂
  | orR₁ _ ih => exact HLJ0cf.orR₁ ih
  | orR₂ _ ih => exact HLJ0cf.orR₂ ih
  | impL _ _ ih₁ ih₂ => exact HLJ0cf.impL ih₁ ih₂
  | impR _ ih => exact HLJ0cf.impR ih

/-! ## Admissible structural rules for `LJ0cf`

The Gentzen–Dragalin procedure constantly rearranges antecedents and
succedents; we therefore derive once and for all the admissibility of
arbitrary permutations (from the adjacent-exchange rules `ieL`/`ieR`),
of iterated weakening, and of list-level contraction. -/

/-- Auxiliary antecedent-permutation admissibility, generalized over an
untouched prefix `Ξ` (same technique as `HLJ0cf.permAppend`). -/
theorem LJ0cf.permLAppend {Γ Γ' : List Formula} (hp : Γ.Perm Γ') :
    ∀ (Ξ Δ : List Formula),
      LJ0cf (Ξ ++ Γ ⟹ Δ) → LJ0cf (Ξ ++ Γ' ⟹ Δ) := by
  induction hp with
  | nil => exact fun _ _ h => h
  | cons x _ ih =>
    intro Ξ Δ h
    have := ih (Ξ ++ [x]) Δ (by simpa [List.append_assoc] using h)
    simpa [List.append_assoc] using this
  | swap x y l => exact fun Ξ _ h => LJ0cf.ieL Ξ h
  | trans _ _ ih₁ ih₂ => exact fun Ξ Δ h => ih₂ Ξ Δ (ih₁ Ξ Δ h)

/-- **Admissibility of antecedent permutation** in `LJ⁰cf`. -/
theorem LJ0cf.permL {Γ Γ' Δ : List Formula} (hp : Γ.Perm Γ')
    (h : LJ0cf (Γ ⟹ Δ)) : LJ0cf (Γ' ⟹ Δ) :=
  LJ0cf.permLAppend hp [] Δ h

/-- Auxiliary succedent-permutation admissibility. -/
theorem LJ0cf.permRAppend {Δ Δ' : List Formula} (hp : Δ.Perm Δ') :
    ∀ (Ξ Γ : List Formula),
      LJ0cf (Γ ⟹ Ξ ++ Δ) → LJ0cf (Γ ⟹ Ξ ++ Δ') := by
  induction hp with
  | nil => exact fun _ _ h => h
  | cons x _ ih =>
    intro Ξ Γ h
    have := ih (Ξ ++ [x]) Γ (by simpa [List.append_assoc] using h)
    simpa [List.append_assoc] using this
  | swap x y l => exact fun Ξ _ h => LJ0cf.ieR Ξ h
  | trans _ _ ih₁ ih₂ => exact fun Ξ Γ h => ih₂ Ξ Γ (ih₁ Ξ Γ h)

/-- **Admissibility of succedent permutation** in `LJ⁰cf`. -/
theorem LJ0cf.permR {Γ Δ Δ' : List Formula} (hp : Δ.Perm Δ')
    (h : LJ0cf (Γ ⟹ Δ)) : LJ0cf (Γ ⟹ Δ') :=
  LJ0cf.permRAppend hp [] Γ h

/-- Iterated antecedent weakening: prepend a whole list `Ξ`. -/
theorem LJ0cf.weakL (Ξ : List Formula) {Γ Δ : List Formula}
    (h : LJ0cf (Γ ⟹ Δ)) : LJ0cf (Ξ ++ Γ ⟹ Δ) := by
  induction Ξ with
  | nil => exact h
  | cons φ Ξ ih => exact LJ0cf.iwL φ ih

/-- Iterated succedent weakening: prepend a whole list `Ξ`. -/
theorem LJ0cf.weakR (Ξ : List Formula) {Γ Δ : List Formula}
    (h : LJ0cf (Γ ⟹ Δ)) : LJ0cf (Γ ⟹ Ξ ++ Δ) := by
  induction Ξ with
  | nil => exact h
  | cons ψ Ξ ih => exact LJ0cf.iwR ψ ih

/-- Iterated antecedent weakening at the *tail* (append, rather than
prepend, a whole list `Ξ`): derived from `weakL` by permuting the
prepended block back to the end. Needed by the `botL`/`id`-vs-arbitrary-
context cases of cut-admissibility, where the bystander antecedent `Γ₁`
of the *other* premise must be adjoined after a fixed head formula. -/
theorem LJ0cf.weakLTail (Ξ : List Formula) {Γ Δ : List Formula}
    (h : LJ0cf (Γ ⟹ Δ)) : LJ0cf (Γ ++ Ξ ⟹ Δ) :=
  LJ0cf.permL List.perm_append_comm (LJ0cf.weakL Ξ h)

/-- Iterated succedent weakening at the *tail* (append, rather than
prepend, a whole list `Ξ`); the succedent analogue of `weakLTail`. -/
theorem LJ0cf.weakRTail (Ξ : List Formula) {Γ Δ : List Formula}
    (h : LJ0cf (Γ ⟹ Δ)) : LJ0cf (Γ ⟹ Δ ++ Ξ) :=
  LJ0cf.permR List.perm_append_comm (LJ0cf.weakR Ξ h)

/-- List-level antecedent contraction, generalized over an untouched
prefix `Ξ`: a duplicated block `Γ ++ Γ` may be contracted to `Γ`. -/
theorem LJ0cf.contractLAppend {Δ : List Formula} :
    ∀ (Γ Ξ : List Formula), LJ0cf (Ξ ++ Γ ++ Γ ⟹ Δ) → LJ0cf (Ξ ++ Γ ⟹ Δ) := by
  intro Γ
  induction Γ with
  | nil => intro Ξ h; simpa using h
  | cons φ Γ' ih =>
    intro Ξ h
    -- Move both copies of `φ` to the head, contract, and recurse with the
    -- surviving `φ` absorbed into the prefix.
    have h₁ : LJ0cf (φ :: φ :: (Ξ ++ Γ' ++ Γ') ⟹ Δ) :=
      -- `Ξ ++ (φ::Γ') ++ (φ::Γ')  ~  φ :: ((Ξ ++ φ::Γ') ++ Γ')
      --                           ~  φ :: φ :: ((Ξ ++ Γ') ++ Γ')`.
      LJ0cf.permL
        (List.perm_middle.trans ((List.perm_middle.append_right Γ').cons φ)) h
    have h₂ : LJ0cf ((φ :: Ξ) ++ Γ' ++ Γ' ⟹ Δ) := LJ0cf.icL h₁
    have h₃ : LJ0cf ((φ :: Ξ) ++ Γ' ⟹ Δ) := ih (φ :: Ξ) h₂
    exact LJ0cf.permL (List.perm_middle.symm) h₃

/-- **Admissibility of block contraction (antecedent)**: `Γ ++ Γ ⟹ Δ`
yields `Γ ⟹ Δ`. -/
theorem LJ0cf.contractL {Γ Δ : List Formula}
    (h : LJ0cf (Γ ++ Γ ⟹ Δ)) : LJ0cf (Γ ⟹ Δ) :=
  LJ0cf.contractLAppend Γ [] h

/-- List-level succedent contraction, generalized over an untouched
prefix `Ξ`. -/
theorem LJ0cf.contractRAppend {Γ : List Formula} :
    ∀ (Δ Ξ : List Formula), LJ0cf (Γ ⟹ Ξ ++ Δ ++ Δ) → LJ0cf (Γ ⟹ Ξ ++ Δ) := by
  intro Δ
  induction Δ with
  | nil => intro Ξ h; simpa using h
  | cons ψ Δ' ih =>
    intro Ξ h
    have h₁ : LJ0cf (Γ ⟹ ψ :: ψ :: (Ξ ++ Δ' ++ Δ')) :=
      LJ0cf.permR
        (List.perm_middle.trans ((List.perm_middle.append_right Δ').cons ψ)) h
    have h₂ : LJ0cf (Γ ⟹ (ψ :: Ξ) ++ Δ' ++ Δ') := LJ0cf.icR h₁
    have h₃ : LJ0cf (Γ ⟹ (ψ :: Ξ) ++ Δ') := ih (ψ :: Ξ) h₂
    exact LJ0cf.permR (List.perm_middle.symm) h₃

/-- **Admissibility of block contraction (succedent)**: `Γ ⟹ Δ ++ Δ`
yields `Γ ⟹ Δ`. -/
theorem LJ0cf.contractR {Γ Δ : List Formula}
    (h : LJ0cf (Γ ⟹ Δ ++ Δ)) : LJ0cf (Γ ⟹ Δ) :=
  LJ0cf.contractRAppend Δ [] h

/-- Every `LJ⁰cf`-derivable sequent has a **nonempty succedent** (used in
the `botL` case of the cut-admissibility argument: `⊥, Γ ⟹ Δ` can only
be re-derived from `botL` when `Δ` has a head to weaken from). -/
theorem LJ0cf.succNonempty {S : Sequent} (h : LJ0cf S) : S.succ ≠ [] := by
  induction h with
  | id φ => simp
  | botL φ => simp
  | iwL _ _ ih => exact ih
  | iwR _ _ _ => simp
  | icL _ ih => exact ih
  | icR _ _ => simp
  | ieL _ _ ih => exact ih
  | ieR _ _ _ => simp
  | andL₁ _ ih => exact ih
  | andL₂ _ ih => exact ih
  | andR _ _ _ _ => simp
  | orL _ _ ih₁ _ => exact ih₁
  | orR₁ _ _ => simp
  | orR₂ _ _ => simp
  | impL _ _ _ ih₂ => exact ih₂
  | impR _ _ => simp

/-! ## Multiset bookkeeping helpers

The Gentzen–Dragalin procedure tracks *marked occurrences* of the cut
formula `δ` inside antecedents/succedents up to permutation, via
decompositions `Γ.Perm (List.replicate n δ ++ Γ')` with `δ ∉ Γ'`. The
helpers below manipulate such decompositions. Permutations between lists
built from `++`/`::`/`replicate` over opaque blocks are discharged by
counting occurrences (`List.perm_iff_count`), packaged as the
`perm_count` tactic macro. -/

/-- Discharge a `List.Perm` goal between lists built from `++`, `::` and
`List.replicate` by counting occurrences of each formula. -/
local macro "perm_count" : tactic =>
  `(tactic|
    (refine List.perm_iff_count.mpr fun _a => ?_
     simp [List.count_append, List.count_cons, List.count_replicate]
     try omega))

/-- The head of a cons either is a marked occurrence of `δ` (absorb it
into the replicate part) or belongs to the unmarked rest (split it off). -/
theorem perm_replicate_cons_cases {δ a : Formula} {l Δ : List Formula} {n : Nat}
    (hp : (a :: l).Perm (List.replicate n δ ++ Δ)) (hδ : δ ∉ Δ) :
    (a = δ ∧ ∃ m, n = m + 1 ∧ l.Perm (List.replicate m δ ++ Δ)) ∨
    (a ≠ δ ∧ ∃ Δ', Δ.Perm (a :: Δ') ∧ δ ∉ Δ' ∧
      l.Perm (List.replicate n δ ++ Δ')) := by
  by_cases haδ : a = δ
  · subst haδ
    refine Or.inl ⟨rfl, ?_⟩
    cases n with
    | zero => exact absurd (hp.mem_iff.mp (List.Mem.head _)) (by simpa using hδ)
    | succ m =>
      rw [List.replicate_succ] at hp
      exact ⟨m, rfl, hp.cons_inv⟩
  · refine Or.inr ⟨haδ, ?_⟩
    have hmem : a ∈ List.replicate n δ ++ Δ := hp.mem_iff.mp (List.Mem.head _)
    have haΔ : a ∈ Δ := by
      rcases List.mem_append.mp hmem with h | h
      · exact absurd (List.eq_of_mem_replicate h) haδ
      · exact h
    have hnotrep : a ∉ List.replicate n δ :=
      fun h => haδ (List.eq_of_mem_replicate h)
    have hl : l.Perm ((List.replicate n δ ++ Δ).erase a) :=
      (List.cons_perm_iff_perm_erase.mp hp).2
    rw [List.erase_append_right _ hnotrep] at hl
    exact ⟨Δ.erase a, List.perm_cons_erase haΔ,
      fun hmem' => hδ (List.mem_of_mem_erase hmem'), hl⟩

/-- Marked-occurrence decomposition of a singleton. -/
theorem perm_replicate_singleton {δ χ : Formula} {Γ' : List Formula} {n : Nat}
    (hp : [χ].Perm (List.replicate n δ ++ Γ')) (hδ : δ ∉ Γ') :
    (χ = δ ∧ n = 1 ∧ Γ' = []) ∨ (χ ≠ δ ∧ n = 0 ∧ Γ' = [χ]) := by
  rcases perm_replicate_cons_cases hp hδ with
    ⟨heq, m, hn, hl⟩ | ⟨hne, Δ', hΔ', hδ', hl⟩
  · left
    have hlen := hl.length_eq
    simp [List.length_append, List.length_replicate] at hlen
    obtain ⟨hm, hΓ⟩ : m = 0 ∧ Γ'.length = 0 := by omega
    exact ⟨heq, by omega, List.eq_nil_of_length_eq_zero hΓ⟩
  · right
    have hlen := hl.length_eq
    simp [List.length_append, List.length_replicate] at hlen
    obtain ⟨hn0, hΔlen⟩ : n = 0 ∧ Δ'.length = 0 := by omega
    subst hn0
    rw [List.eq_nil_of_length_eq_zero hΔlen] at hΔ'
    exact ⟨hne, rfl, List.perm_singleton.mp hΔ'⟩

/-- Canonical marked decomposition: every list splits (up to permutation)
into the replicate of its `δ`-occurrences and its `δ`-free part. -/
theorem perm_replicate_filter (δ : Formula) (Γ : List Formula) :
    Γ.Perm (List.replicate (Γ.count δ) δ ++ Γ.filter (fun x => !(x == δ))) := by
  have h := List.filter_append_perm (fun x => x == δ) Γ
  rw [List.filter_beq] at h
  exact h.symm

/-- The `δ`-free part is indeed `δ`-free. -/
theorem not_mem_filter_ne (δ : Formula) (Γ : List Formula) :
    δ ∉ Γ.filter (fun x => !(x == δ)) := by
  intro h
  have := (List.mem_filter.mp h).2
  simp at this

/-- Canonical marked decomposition of a list with an explicit `δ` head. -/
theorem head_replicate_filter (δ : Formula) (Γ : List Formula) :
    (δ :: Γ).Perm
      (List.replicate (Γ.count δ + 1) δ ++ Γ.filter (fun x => !(x == δ))) := by
  have h := perm_replicate_filter δ (δ :: Γ)
  simpa [List.filter_cons] using h

/-- Push a fresh (unmarked) head `χ` into the unmarked part of a
decomposition. -/
theorem perm_cons_into {δ χ : Formula} {Γt Γ'' : List Formula} {n : Nat}
    (hl : Γt.Perm (List.replicate n δ ++ Γ'')) :
    (χ :: Γt).Perm (List.replicate n δ ++ (χ :: Γ'')) :=
  (hl.cons χ).trans List.perm_middle.symm

/-- Nonmembership in a cons from head-inequality and tail-nonmembership. -/
theorem not_mem_cons_of {δ χ : Formula} {Γ : List Formula}
    (h₁ : χ ≠ δ) (h₂ : δ ∉ Γ) : δ ∉ χ :: Γ := by
  intro hmem
  rcases List.mem_cons.mp hmem with h | h
  · exact h₁ h.symm
  · exact h₂ h

/-- From `Γ'.Perm (χ :: Γ'')` : `(Γ₀ ++ Γ').Perm (χ :: (Γ₀ ++ Γ''))`. -/
theorem perm_append_cons_of {Γ' Γ'' : List Formula} (Γ₀ : List Formula)
    {χ : Formula} (h : Γ'.Perm (χ :: Γ'')) :
    (Γ₀ ++ Γ').Perm (χ :: (Γ₀ ++ Γ'')) :=
  (h.append_left Γ₀).trans List.perm_middle

/-! ### Complexity comparisons and constructor inequalities -/

theorem Formula.complexity_lt_and_left (φ₁ φ₂ : Formula) :
    φ₁.complexity < (φ₁ ⋀ φ₂).complexity :=
  Nat.lt_succ_of_le (Nat.le_max_left _ _)

theorem Formula.complexity_lt_and_right (φ₁ φ₂ : Formula) :
    φ₂.complexity < (φ₁ ⋀ φ₂).complexity :=
  Nat.lt_succ_of_le (Nat.le_max_right _ _)

theorem Formula.complexity_lt_or_left (φ₁ φ₂ : Formula) :
    φ₁.complexity < (φ₁ ⋁ φ₂).complexity :=
  Nat.lt_succ_of_le (Nat.le_max_left _ _)

theorem Formula.complexity_lt_or_right (φ₁ φ₂ : Formula) :
    φ₂.complexity < (φ₁ ⋁ φ₂).complexity :=
  Nat.lt_succ_of_le (Nat.le_max_right _ _)

theorem Formula.complexity_lt_imp_left (φ ψ : Formula) :
    φ.complexity < (φ ⇨ ψ).complexity :=
  Nat.lt_succ_of_le (Nat.le_max_left _ _)

theorem Formula.complexity_lt_imp_right (φ ψ : Formula) :
    ψ.complexity < (φ ⇨ ψ).complexity :=
  Nat.lt_succ_of_le (Nat.le_max_right _ _)

/-- A conjunction differs from its own left conjunct (by complexity). -/
theorem Formula.and_ne_left (φ₁ φ₂ : Formula) : φ₁ ⋀ φ₂ ≠ φ₁ := by
  intro h
  have hlt := Formula.complexity_lt_and_left φ₁ φ₂
  rw [h] at hlt
  exact Nat.lt_irrefl _ hlt

/-- A conjunction differs from its own right conjunct. -/
theorem Formula.and_ne_right (φ₁ φ₂ : Formula) : φ₁ ⋀ φ₂ ≠ φ₂ := by
  intro h
  have hlt := Formula.complexity_lt_and_right φ₁ φ₂
  rw [h] at hlt
  exact Nat.lt_irrefl _ hlt

/-- A disjunction differs from its own left disjunct. -/
theorem Formula.or_ne_left (φ₁ φ₂ : Formula) : φ₁ ⋁ φ₂ ≠ φ₁ := by
  intro h
  have hlt := Formula.complexity_lt_or_left φ₁ φ₂
  rw [h] at hlt
  exact Nat.lt_irrefl _ hlt

/-- A disjunction differs from its own right disjunct. -/
theorem Formula.or_ne_right (φ₁ φ₂ : Formula) : φ₁ ⋁ φ₂ ≠ φ₂ := by
  intro h
  have hlt := Formula.complexity_lt_or_right φ₁ φ₂
  rw [h] at hlt
  exact Nat.lt_irrefl _ hlt

/-- An implication differs from its own consequent. -/
theorem Formula.imp_ne_right (φ ψ : Formula) : φ ⇨ ψ ≠ ψ := by
  intro h
  have hlt := Formula.complexity_lt_imp_right φ ψ
  rw [h] at hlt
  exact Nat.lt_irrefl _ hlt

/-! ### Derived structural moves for `LJ0cf` -/

/-- Contract a duplicated block `X` located (up to permutation) after a
prefix `Ξ` in the antecedent. -/
theorem LJ0cf.contractLOf (Ξ X : List Formula) {Γ Δ : List Formula}
    (hp : Γ.Perm (Ξ ++ X ++ X)) (h : LJ0cf (Γ ⟹ Δ)) : LJ0cf (Ξ ++ X ⟹ Δ) :=
  LJ0cf.contractLAppend X Ξ (LJ0cf.permL hp h)

/-- Contract a duplicated block `X` located (up to permutation) after a
prefix `Ξ` in the succedent. -/
theorem LJ0cf.contractROf (Ξ X : List Formula) {Γ Δ : List Formula}
    (hp : Δ.Perm (Ξ ++ X ++ X)) (h : LJ0cf (Γ ⟹ Δ)) : LJ0cf (Γ ⟹ Ξ ++ X) :=
  LJ0cf.contractRAppend X Ξ (LJ0cf.permR hp h)

/-- Weaken-back (Gentzen's trick): reintroduce by weakening a formula `ρ`
whose auxiliary occurrence was absorbed as a marked occurrence. -/
theorem LJ0cf.iwLInto {ρ : Formula} {Γ₀ Γ' Γ'' Δ : List Formula}
    (hΓ : Γ'.Perm (ρ :: Γ'')) (h : LJ0cf (Γ₀ ++ Γ'' ⟹ Δ)) :
    LJ0cf (Γ₀ ++ Γ' ⟹ Δ) :=
  LJ0cf.permL (perm_append_cons_of Γ₀ hΓ).symm (LJ0cf.iwL ρ h)

/-- Restore a rule's principal formula `ρ` (rebuilt at the head) to its
permuted position inside `Γ'`. -/
theorem LJ0cf.headInto {ρ : Formula} {Γ₀ Γ' Γ'' Δ : List Formula}
    (hΓ : Γ'.Perm (ρ :: Γ''))
    (h : LJ0cf (ρ :: (Γ₀ ++ Γ'') ⟹ Δ)) : LJ0cf (Γ₀ ++ Γ' ⟹ Δ) :=
  LJ0cf.permL (perm_append_cons_of Γ₀ hΓ).symm h

/-! ## Cut admissibility for `LJ⁰cf` (the Gentzen–Dragalin core) -/

/-- **Cut admissibility for cut-free `LJ⁰`**: the single-sequent core of
the cut-elimination theorem. This is the Gentzen–Dragalin double
induction — outer strong induction on `δ.complexity`, inner structural
inductions on the two derivations — and is the remaining open lemma of
this module (see `challenge-cut-elimination.md` at the repository root for the
worked-out proof plan and its decomposition into sub-lemmas). -/
theorem LJ0cf.cutAdmissible {Γ₀ Γ₁ Δ₀ Δ₁ : List Formula} {δ : Formula}
    (h₁ : LJ0cf (Γ₀ ⟹ δ :: Δ₀)) (h₂ : LJ0cf (δ :: Γ₁ ⟹ Δ₁)) :
    LJ0cf (Γ₀ ++ Γ₁ ⟹ Δ₀ ++ Δ₁) := by
  sorry

/-- **Cut elimination for `LJ⁰`**: every `LJ⁰`-derivation can be made
cut-free. Straightforward induction on the derivation, with the `cut`
case discharged by `LJ0cf.cutAdmissible`. -/
theorem LJ0.cutElimination {S : Sequent} (h : LJ0 S) : LJ0cf S := by
  induction h with
  | id φ => exact LJ0cf.id φ
  | botL φ => exact LJ0cf.botL φ
  | iwL φ _ ih => exact LJ0cf.iwL φ ih
  | iwR ψ _ ih => exact LJ0cf.iwR ψ ih
  | icL _ ih => exact LJ0cf.icL ih
  | icR _ ih => exact LJ0cf.icR ih
  | ieL Γ₁ _ ih => exact LJ0cf.ieL Γ₁ ih
  | ieR Δ₁ _ ih => exact LJ0cf.ieR Δ₁ ih
  | cut _ _ ih₁ ih₂ => exact LJ0cf.cutAdmissible ih₁ ih₂
  | andL₁ _ ih => exact LJ0cf.andL₁ ih
  | andL₂ _ ih => exact LJ0cf.andL₂ ih
  | andR _ _ ih₁ ih₂ => exact LJ0cf.andR ih₁ ih₂
  | orL _ _ ih₁ ih₂ => exact LJ0cf.orL ih₁ ih₂
  | orR₁ _ ih => exact LJ0cf.orR₁ ih
  | orR₂ _ ih => exact LJ0cf.orR₂ ih
  | impL _ _ ih₁ ih₂ => exact LJ0cf.impL ih₁ ih₂
  | impR _ ih => exact LJ0cf.impR ih

/-! ## Cut elimination for `HLJ⁰` -/

/-- **Cut elimination for `HLJ⁰`**: every derivable hypersequent has a
cut-free derivation.

Proof (see the module docstring for the architecture): by
`HLJ0.strongSoundness` some component `S ∈ G` is `LJ⁰`-derivable; by
`LJ0.cutElimination` it is cut-free `LJ⁰`-derivable; `LJ0cf.toHLJ0cf`
turns this into a cut-free `HLJ⁰`-derivation of the one-component
hypersequent `[S]`; finally `HLJ0cf.ofComponent` re-embeds `S` into `G`
by external weakening and external permutation. Only the last step uses
hypersequent-level (external) structural rules; this collapse onto a
single component is available precisely because the base system `HLJ⁰`
has no rule connecting distinct components. -/
theorem HLJ0.cutElimination {G : Hypersequent} (h : HLJ0 G) : HLJ0cf G := by
  obtain ⟨S, hmem, hS⟩ := h.strongSoundness
  exact HLJ0cf.ofComponent hmem (LJ0cf.toHLJ0cf hS.cutElimination)

end HypersequentCalculus
