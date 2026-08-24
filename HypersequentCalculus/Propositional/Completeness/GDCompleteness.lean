/-
Completeness of Godel-Dummett logic (GD) with respect to linear
Kripke models via the Hilbert-style axiomatisation `HilbGD`.

GD = INT + LIN, where `LIN phi psi := (phi => psi) \/ (psi => phi)`
is Dummett's linearity axiom.  The completeness proof follows the
canonical-model construction for *intermediate* logics:

1. Define `HilbGD` (Hilbert system for GD) with modus ponens.
2. Define provability from a finite list of assumptions (`ProvFrom`),
   prove weakening and the deduction theorem, and lift provability to
   arbitrary sets of assumptions (`SetProv`, by compactness: a proof
   uses only finitely many assumptions).
3. Define *prime theories*: deductively closed, consistent sets with
   the disjunction property.  (See `not_maximalConsistent` below for a
   machine-checked proof that the naive notion of a *maximal*
   consistent `List` of formulas is vacuous, and the comment there for
   why even set-based maximal consistency would be the wrong notion
   for an intermediate logic.)
4. Prove the prime-extension form of Lindenbaum's Lemma
   (`lindenbaum`) via Zorn's lemma: if `Γ ⊬ θ` then `Γ` extends to a
   prime theory avoiding `θ`.
5. Construct the canonical Kripke model *above a root prime theory
   `Θ`*: worlds are prime theories extending `Θ`, ordered by
   inclusion.  Because `Θ` is prime and contains every instance of
   `LIN φ ψ`, this cone is *linear* (`canonicalModel_linear`).
6. Prove the Truth Lemma (`truthLemma`): forcing in the canonical
   model coincides with membership.
7. Conclude completeness (`GD_completeness`): validity on all linear
   Kripke models implies provability in `HilbGD`.
-/

import HypersequentCalculus.Basic
import HypersequentCalculus.Propositional.Semantics.Kripke
import HypersequentCalculus.Propositional.Derivations.LIN
import Mathlib.Order.Zorn
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Push

namespace HypersequentCalculus

open scoped HypersequentCalculus

/-! ## Section 1: Hilbert system for GD -/

/-- The Hilbert-style axiom system for Godel-Dummett logic.
Axioms `ax1`--`ax9` are the standard axioms for intuitionistic
propositional logic (IPC); `axLIN` adds Dummett's linearity scheme
`(phi => psi) \/ (psi => phi)`. -/
inductive HilbGD : Formula → Prop where
  | ax1 {φ ψ}     : HilbGD (φ ⇨ ψ ⇨ φ)
  | ax2 {φ ψ χ}   : HilbGD ((φ ⇨ ψ ⇨ χ) ⇨ (φ ⇨ ψ) ⇨ (φ ⇨ χ))
  | ax3 {φ ψ}     : HilbGD ((φ ⋀ ψ) ⇨ φ)
  | ax4 {φ ψ}     : HilbGD ((φ ⋀ ψ) ⇨ ψ)
  | ax5 {φ ψ}     : HilbGD (φ ⇨ ψ ⇨ (φ ⋀ ψ))
  | ax6 {φ ψ}     : HilbGD (φ ⇨ (φ ⋁ ψ))
  | ax7 {φ ψ}     : HilbGD (ψ ⇨ (φ ⋁ ψ))
  | ax8 {φ ψ χ}   : HilbGD ((φ ⇨ χ) ⇨ (ψ ⇨ χ) ⇨ ((φ ⋁ ψ) ⇨ χ))
  | ax9 {φ}       : HilbGD (Formula.falsum ⇨ φ)
  | axLIN {φ ψ}   : HilbGD (LIN φ ψ)
  | mp {φ ψ}      : HilbGD (φ ⇨ ψ) → HilbGD φ → HilbGD ψ

/-- The identity theorem `φ ⇨ φ` (the `I` combinator, from `ax1`/`ax2`). -/
theorem HilbGD.id (φ : Formula) : HilbGD (φ ⇨ φ) :=
  have h1 : HilbGD ((φ ⇨ (φ ⇨ φ) ⇨ φ) ⇨ (φ ⇨ φ ⇨ φ) ⇨ (φ ⇨ φ)) := HilbGD.ax2
  have h2 : HilbGD (φ ⇨ (φ ⇨ φ) ⇨ φ) := HilbGD.ax1
  have h3 : HilbGD (φ ⇨ φ ⇨ φ) := HilbGD.ax1
  (h1.mp h2).mp h3

/-! ## Section 2: Provability from assumptions -/

/-- `ProvFrom Γ φ` means `φ` is provable in `HilbGD` from the
assumptions `Γ`, i.e. there exists a derivation of `φ` using
axioms of `HilbGD`, modus ponens, and members of `Γ` as additional
axioms.

This is the deductive closure: `Γ ⊢_GD φ`. -/
inductive ProvFrom : List Formula → Formula → Prop where
  | ax {Γ φ}   : HilbGD φ → ProvFrom Γ φ
  | hyp {Γ φ}  : φ ∈ Γ → ProvFrom Γ φ
  | mp {Γ φ ψ} : ProvFrom Γ (φ ⇨ ψ) → ProvFrom Γ φ → ProvFrom Γ ψ

/-- A list of formulas is *consistent* in `HilbGD` if it does not
prove `⊥`. -/
def Consistent (Γ : List Formula) : Prop :=
  ¬ ProvFrom Γ Formula.falsum

/-- Weakening: a proof from `Γ` is a proof from any `Δ ⊇ Γ`. -/
theorem ProvFrom.weaken {Γ Δ : List Formula} {φ : Formula}
    (h : ProvFrom Γ φ) : (∀ ψ ∈ Γ, ψ ∈ Δ) → ProvFrom Δ φ := by
  induction h with
  | ax hax => exact fun _ => .ax hax
  | hyp hmem => exact fun hsub => .hyp (hsub _ hmem)
  | mp _ _ ih₁ ih₂ => exact fun hsub => .mp (ih₁ hsub) (ih₂ hsub)

/-- Auxiliary form of the deduction theorem, stated with an equation
on the assumption list so that `induction` can be applied. -/
private theorem ProvFrom.imp_intro {Δ : List Formula} {ψ : Formula}
    (h : ProvFrom Δ ψ) :
    ∀ {φ : Formula} {Γ : List Formula}, Δ = φ :: Γ → ProvFrom Γ (φ ⇨ ψ) := by
  induction h with
  | ax hax =>
      intro φ Γ _
      exact .mp (.ax HilbGD.ax1) (.ax hax)
  | hyp hmem =>
      intro φ Γ heq
      subst heq
      rcases List.mem_cons.mp hmem with heq' | hmem'
      · subst heq'
        exact .ax (HilbGD.id _)
      · exact .mp (.ax HilbGD.ax1) (.hyp hmem')
  | mp _ _ ih₁ ih₂ =>
      intro φ Γ heq
      exact .mp (.mp (.ax HilbGD.ax2) (ih₁ heq)) (ih₂ heq)

/-- Deduction theorem for `ProvFrom`: `Γ ⊢ φ ⇨ ψ` iff `φ :: Γ ⊢ ψ`. -/
theorem ProvFrom.deduction {Γ : List Formula} {φ ψ : Formula} :
    ProvFrom Γ (φ ⇨ ψ) ↔ ProvFrom (φ :: Γ) ψ :=
  ⟨fun h => .mp (h.weaken fun _ hχ => List.mem_cons_of_mem _ hχ) (.hyp (by simp)),
   fun h => h.imp_intro rfl⟩

/-- A proof from the empty assumption list is a `HilbGD` theorem. -/
theorem ProvFrom.of_empty {Γ : List Formula} {φ : Formula}
    (h : ProvFrom Γ φ) : Γ = [] → HilbGD φ := by
  induction h with
  | ax hax => exact fun _ => hax
  | hyp hmem => rintro rfl; exact nomatch hmem
  | mp _ _ ih₁ ih₂ => exact fun hΓ => (ih₁ hΓ).mp (ih₂ hΓ)

/-! ## Section 2b: Why list-based maximal consistency is vacuous

The original skeleton of this file defined
`MaximalConsistent (Γ : List Formula) := Consistent Γ ∧ ∀ φ, φ ∈ Γ ∨
¬ Consistent (φ :: Γ)` and based the canonical model on it.  That
notion is *unsatisfiable*: adding any `HilbGD`-theorem to a consistent
list preserves consistency, so a maximal consistent list would have to
contain the infinitely many pairwise-distinct theorems
`atom n ⇨ atom n` — impossible for a finite list.  We record this as a
machine-checked theorem (`not_maximalConsistent`); in particular the
list-based Lindenbaum lemma of the original skeleton was refutable.

Moreover, even over `Set Formula` maximal consistency would be the
wrong notion for an intermediate logic: a maximal consistent set
contains `φ` or `∼φ` for every `φ`, hence every instance of excluded
middle, so distinct maximal sets are ⊆-incomparable and the resulting
canonical order is discrete — never linear.  The correct worlds are
*prime theories* (Section 3), and linearity holds on the cone above a
fixed root prime theory (Section 6). -/

/-- A list of formulas is *maximal consistent* if it is consistent and
for every formula `φ`, either `φ ∈ Γ` or `Γ ∪ {φ}` is inconsistent.
(Kept from the original skeleton; see `not_maximalConsistent`.) -/
def MaximalConsistent (Γ : List Formula) : Prop :=
  Consistent Γ ∧ ∀ φ : Formula, φ ∈ Γ ∨ ¬ Consistent (φ :: Γ)

/-- No finite list of formulas is maximal consistent: it would have to
contain the infinitely many distinct theorems `atom n ⇨ atom n`. -/
theorem not_maximalConsistent (Γ : List Formula) : ¬ MaximalConsistent Γ := by
  rintro ⟨hcon, hmax⟩
  have hthm : ∀ n : Nat, (Formula.atom n ⇨ Formula.atom n) ∈ Γ := by
    intro n
    rcases hmax (Formula.atom n ⇨ Formula.atom n) with h | h
    · exact h
    · exact absurd
        (fun hbot => hcon ((ProvFrom.deduction.mpr hbot).mp (.ax (HilbGD.id _))))
        h
  have hinj : Function.Injective
      (fun n : Nat => Formula.atom n ⇨ Formula.atom n) := by
    intro a b h
    simpa using h
  exact absurd (List.finite_toSet Γ)
    (Set.infinite_of_injective_forall_mem hinj
      (fun n => (hthm n : _ ∈ ({x | x ∈ Γ} : Set Formula))))

/-! ## Section 3: Provability from a set of assumptions, prime theories -/

/-- `SetProv Γ φ`: `φ` is provable from the (possibly infinite) set of
assumptions `Γ`, i.e. from some finite list of members of `Γ`.  This
builds compactness into the definition. -/
def SetProv (Γ : Set Formula) (φ : Formula) : Prop :=
  ∃ L : List Formula, (∀ ψ ∈ L, ψ ∈ Γ) ∧ ProvFrom L φ

theorem SetProv.of_mem {Γ : Set Formula} {φ : Formula} (h : φ ∈ Γ) :
    SetProv Γ φ :=
  ⟨[φ], by simpa using h, .hyp (by simp)⟩

theorem SetProv.ax {Γ : Set Formula} {φ : Formula} (h : HilbGD φ) :
    SetProv Γ φ :=
  ⟨[], fun _ hψ => (nomatch hψ), ProvFrom.ax h⟩

theorem SetProv.mono {Γ Δ : Set Formula} {φ : Formula} (hsub : Γ ⊆ Δ) :
    SetProv Γ φ → SetProv Δ φ
  | ⟨L, hL, hprov⟩ => ⟨L, fun ψ hψ => hsub (hL ψ hψ), hprov⟩

theorem SetProv.mp {Γ : Set Formula} {φ ψ : Formula}
    (h₁ : SetProv Γ (φ ⇨ ψ)) (h₂ : SetProv Γ φ) : SetProv Γ ψ := by
  obtain ⟨L₁, hL₁, hp₁⟩ := h₁
  obtain ⟨L₂, hL₂, hp₂⟩ := h₂
  exact ⟨L₁ ++ L₂,
    fun χ hχ => (List.mem_append.mp hχ).elim (hL₁ χ) (hL₂ χ),
    .mp (hp₁.weaken fun χ h => List.mem_append_left _ h)
        (hp₂.weaken fun χ h => List.mem_append_right _ h)⟩

/-- Deduction theorem, set version. -/
theorem SetProv.deduction {Γ : Set Formula} {φ ψ : Formula} :
    SetProv Γ (φ ⇨ ψ) ↔ SetProv (insert φ Γ) ψ := by
  constructor
  · intro h
    exact (h.mono (Set.subset_insert _ _)).mp (SetProv.of_mem (Set.mem_insert _ _))
  · rintro ⟨L, hL, hprov⟩
    refine ⟨L.filter (· ≠ φ), ?_, ?_⟩
    · intro χ hχ
      obtain ⟨hχL, hne⟩ := List.mem_filter.mp hχ
      have hne' : χ ≠ φ := by simpa using hne
      rcases Set.mem_insert_iff.mp (hL χ hχL) with h | h
      · exact absurd h hne'
      · exact h
    · refine ProvFrom.deduction.mpr (hprov.weaken ?_)
      intro χ hχ
      by_cases hc : χ = φ
      · simp [hc]
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hχ, by simpa using hc⟩)

/-- Cut: if `Γ ⊢ φ` and `Γ, φ ⊢ ψ` then `Γ ⊢ ψ`. -/
theorem SetProv.cut {Γ : Set Formula} {φ ψ : Formula}
    (h₁ : SetProv Γ φ) (h₂ : SetProv (insert φ Γ) ψ) : SetProv Γ ψ :=
  (SetProv.deduction.mpr h₂).mp h₁

/-- A *prime theory*: a deductively closed, consistent set of formulas
with the disjunction property.  These are the worlds of the canonical
model of an intermediate logic (they play the role that maximal
consistent sets play in classical logic). -/
structure PrimeTheory (Γ : Set Formula) : Prop where
  /-- `Γ` does not prove `⊥`. -/
  consistent : ¬ SetProv Γ Formula.falsum
  /-- `Γ` is deductively closed. -/
  closed : ∀ φ, SetProv Γ φ → φ ∈ Γ
  /-- The disjunction property: a disjunction in `Γ` has a disjunct in `Γ`. -/
  prime : ∀ φ ψ, (φ ⋁ ψ) ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ

/-! ### Key properties of prime theories

These replace the `MaximalConsistent.*` lemmas of the original
skeleton (which were vacuous, see `not_maximalConsistent`). -/

/-- In a prime theory, `φ ∈ Γ` iff `Γ ⊢ φ`. -/
theorem PrimeTheory.mem_iff_prov {Γ : Set Formula}
    (h : PrimeTheory Γ) (φ : Formula) :
    φ ∈ Γ ↔ SetProv Γ φ :=
  ⟨SetProv.of_mem, h.closed φ⟩

/-- `⊥` is never in a prime theory. -/
theorem PrimeTheory.falsum_not_mem {Γ : Set Formula} (h : PrimeTheory Γ) :
    Formula.falsum ∉ Γ :=
  fun hmem => h.consistent (SetProv.of_mem hmem)

/-- In a prime theory, `φ ⋀ ψ ∈ Γ` iff `φ ∈ Γ ∧ ψ ∈ Γ`. -/
theorem PrimeTheory.and_mem {Γ : Set Formula}
    (h : PrimeTheory Γ) (φ ψ : Formula) :
    (φ ⋀ ψ) ∈ Γ ↔ (φ ∈ Γ ∧ ψ ∈ Γ) := by
  constructor
  · intro hmem
    exact ⟨h.closed _ ((SetProv.ax HilbGD.ax3).mp (.of_mem hmem)),
           h.closed _ ((SetProv.ax HilbGD.ax4).mp (.of_mem hmem))⟩
  · rintro ⟨h₁, h₂⟩
    exact h.closed _ (((SetProv.ax HilbGD.ax5).mp (.of_mem h₁)).mp (.of_mem h₂))

/-- In a prime theory, `φ ⋁ ψ ∈ Γ` iff `φ ∈ Γ ∨ ψ ∈ Γ`. -/
theorem PrimeTheory.or_mem {Γ : Set Formula}
    (h : PrimeTheory Γ) (φ ψ : Formula) :
    (φ ⋁ ψ) ∈ Γ ↔ (φ ∈ Γ ∨ ψ ∈ Γ) := by
  constructor
  · exact h.prime φ ψ
  · rintro (h₁ | h₁)
    · exact h.closed _ ((SetProv.ax HilbGD.ax6).mp (.of_mem h₁))
    · exact h.closed _ ((SetProv.ax HilbGD.ax7).mp (.of_mem h₁))

/-- Modus ponens inside a prime theory. -/
theorem PrimeTheory.imp_mp {Γ : Set Formula} (h : PrimeTheory Γ)
    {φ ψ : Formula} (hmem : (φ ⇨ ψ) ∈ Γ) (hφ : φ ∈ Γ) : ψ ∈ Γ :=
  h.closed _ ((SetProv.of_mem hmem).mp (SetProv.of_mem hφ))

/-! ## Section 4: Lindenbaum's Lemma (prime-extension form) -/

/-- In a nonempty ⊆-chain of sets, any finite list of elements of the
union is contained in a single member of the chain. -/
private theorem exists_chain_member_of_finite {c : Set (Set Formula)}
    (hchain : IsChain (· ⊆ ·) c) {Δ₀ : Set Formula} (hΔ₀ : Δ₀ ∈ c) :
    ∀ L : List Formula, (∀ ψ ∈ L, ψ ∈ ⋃₀ c) → ∃ Δ ∈ c, ∀ ψ ∈ L, ψ ∈ Δ := by
  intro L
  induction L with
  | nil => exact fun _ => ⟨Δ₀, hΔ₀, fun ψ hψ => nomatch hψ⟩
  | cons χ L ih =>
      intro hL
      obtain ⟨Δ₁, hΔ₁c, hLΔ₁⟩ := ih (fun ψ hψ => hL ψ (List.mem_cons_of_mem _ hψ))
      obtain ⟨Δ₂, hΔ₂c, hχ⟩ := Set.mem_sUnion.mp (hL χ (by simp))
      rcases hchain.total hΔ₁c hΔ₂c with hsub | hsub
      · refine ⟨Δ₂, hΔ₂c, fun ψ hψ => ?_⟩
        rcases List.mem_cons.mp hψ with rfl | hψ'
        · exact hχ
        · exact hsub (hLΔ₁ ψ hψ')
      · refine ⟨Δ₁, hΔ₁c, fun ψ hψ => ?_⟩
        rcases List.mem_cons.mp hψ with rfl | hψ'
        · exact hsub hχ
        · exact hLΔ₁ ψ hψ'

/-- **Lindenbaum's Lemma** (prime-extension form): if `Γ ⊬ θ`, then
`Γ` extends to a prime theory `Δ` with `θ ∉ Δ`.

Proved with Zorn's lemma applied to the family of extensions of `Γ`
not proving `θ`; a maximal such extension is deductively closed (by
cut) and prime (by the case-analysis axiom `ax8`), and it is
consistent because `⊥ ⇨ θ` is an axiom (`ax9`).  Note that this
replaces the refutable list-based `lindenbaum` of the original
skeleton (cf. `not_maximalConsistent`). -/
theorem lindenbaum {Γ : Set Formula} {θ : Formula} (h : ¬ SetProv Γ θ) :
    ∃ Δ : Set Formula, PrimeTheory Δ ∧ Γ ⊆ Δ ∧ θ ∉ Δ := by
  have hzorn : ∃ Δ, Γ ⊆ Δ ∧
      Maximal (· ∈ {Δ : Set Formula | Γ ⊆ Δ ∧ ¬ SetProv Δ θ}) Δ := by
    refine zorn_subset_nonempty _ ?_ Γ ⟨subset_refl _, h⟩
    rintro c hcS hchain ⟨Δ₀, hΔ₀⟩
    refine ⟨⋃₀ c, ⟨(hcS hΔ₀).1.trans (Set.subset_sUnion_of_mem hΔ₀), ?_⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
    rintro ⟨L, hL, hprov⟩
    obtain ⟨Δ, hΔc, hLΔ⟩ := exists_chain_member_of_finite hchain hΔ₀ L hL
    exact (hcS hΔc).2 ⟨L, hLΔ, hprov⟩
  obtain ⟨Δ, hΓΔ, hmax⟩ := hzorn
  have hS : Γ ⊆ Δ ∧ ¬ SetProv Δ θ := hmax.1
  -- any formula outside Δ, when added, makes θ provable (by maximality)
  have hstep : ∀ {φ : Formula}, φ ∉ Δ → SetProv (insert φ Δ) θ := by
    intro φ hφ
    by_contra hns
    exact hφ ((hmax.2 ⟨hS.1.trans (Set.subset_insert _ _), hns⟩
      (Set.subset_insert _ _)) (Set.mem_insert _ _))
  have hclosed : ∀ φ, SetProv Δ φ → φ ∈ Δ := by
    intro φ hprov
    by_contra hφ
    exact hS.2 (SetProv.cut hprov (hstep hφ))
  refine ⟨Δ, ⟨fun hbot => hS.2 ((SetProv.ax HilbGD.ax9).mp hbot), hclosed, ?_⟩,
    hS.1, fun hθ => hS.2 (SetProv.of_mem hθ)⟩
  intro φ ψ hor
  by_contra hn
  obtain ⟨hn₁, hn₂⟩ := not_or.mp hn
  have h₁ : SetProv Δ (φ ⇨ θ) := SetProv.deduction.mpr (hstep hn₁)
  have h₂ : SetProv Δ (ψ ⇨ θ) := SetProv.deduction.mpr (hstep hn₂)
  exact hS.2 ((((SetProv.ax HilbGD.ax8).mp h₁).mp h₂).mp (SetProv.of_mem hor))

/-- Characterisation of implication in a prime theory via prime
extensions: `φ ⇨ ψ ∈ Γ` iff every prime extension of `Γ` containing
`φ` also contains `ψ`.  This is the semantic clause of `Force` for
`⇨`, and it replaces the (false, for intermediate logics) equivalence
`φ ⇨ ψ ∈ Γ ↔ (φ ∈ Γ → ψ ∈ Γ)` of the original skeleton. -/
theorem PrimeTheory.imp_mem {Γ : Set Formula}
    (h : PrimeTheory Γ) (φ ψ : Formula) :
    (φ ⇨ ψ) ∈ Γ ↔
      ∀ Δ : Set Formula, PrimeTheory Δ → Γ ⊆ Δ → φ ∈ Δ → ψ ∈ Δ := by
  constructor
  · intro hmem Δ hΔ hsub hφ
    exact hΔ.imp_mp (hsub hmem) hφ
  · intro hext
    by_contra hmem
    have hnp : ¬ SetProv Γ (φ ⇨ ψ) := fun hp => hmem (h.closed _ hp)
    have hnψ : ¬ SetProv (insert φ Γ) ψ := fun hp => hnp (SetProv.deduction.mpr hp)
    obtain ⟨Δ, hΔ, hsub, hψΔ⟩ := lindenbaum hnψ
    exact hψΔ (hext Δ hΔ ((Set.subset_insert _ _).trans hsub)
      (hsub (Set.mem_insert _ _)))

/-! ## Section 5: The canonical model -/

/-- A world in the canonical model above a root theory `Θ`: a prime
theory extending `Θ`. -/
structure CanonicalWorld (Θ : Set Formula) where
  /-- The underlying set of formulas. -/
  formulas : Set Formula
  /-- Proof that the set is a prime theory. -/
  isPrime : PrimeTheory formulas
  /-- The world extends the root theory. -/
  rootSub : Θ ⊆ formulas

/-- The canonical Kripke model for GD above the root theory `Θ`.
Worlds are prime theories extending `Θ`, ordered by inclusion.
The valuation assigns an atom `p_n` to world `w` iff `p_n ∈ w`.

**Key property**: when `Θ` is itself a prime theory, every world
contains `LIN φ ψ` via `Θ`, and primeness of `Θ` makes the inclusion
ordering on the cone *linear* (`canonicalModel_linear`).  This is why
the model is built above a root theory rather than on all prime
theories at once (globally, distinct cones are incomparable). -/
def canonicalModel (Θ : Set Formula) : KripkeModel where
  W := CanonicalWorld Θ
  le := fun w₁ w₂ => ∀ φ ∈ w₁.formulas, φ ∈ w₂.formulas
  refl := fun _w _φ hφ => hφ
  trans := fun {_u _v _w} huv hvw φ hφ => hvw φ (huv φ hφ)
  val := fun w n => Formula.atom n ∈ w.formulas
  mono := fun {_u _v n} huv hval => huv (Formula.atom n) hval

/-! ## Section 6: Linearity of the canonical model -/

/-- The canonical model above a *prime* root theory `Θ` is linear:
for any two worlds `w₁, w₂`, either `w₁ ≤ w₂` or `w₂ ≤ w₁`.

If `φ ∈ w₁ \ w₂`, then for any `ψ ∈ w₂` primeness of `Θ` applied to
the axiom `LIN φ ψ = (φ ⇨ ψ) ⋁ (ψ ⇨ φ)` puts one of the implications
in `Θ`, hence in both worlds; `ψ ⇨ φ ∈ w₂` would force `φ ∈ w₂`, so
`φ ⇨ ψ ∈ w₁` and therefore `ψ ∈ w₁`. -/
theorem canonicalModel_linear {Θ : Set Formula} (hΘ : PrimeTheory Θ) :
    ∀ u v : (canonicalModel Θ).W,
      (canonicalModel Θ).le u v ∨ (canonicalModel Θ).le v u := by
  intro u v
  by_cases huv : ∀ χ ∈ u.formulas, χ ∈ v.formulas
  · exact Or.inl huv
  · refine Or.inr ?_
    push Not at huv
    obtain ⟨φ, hφu, hφv⟩ := huv
    intro ψ hψv
    have hlin : ((φ ⇨ ψ) ⋁ (ψ ⇨ φ)) ∈ Θ :=
      hΘ.closed _ (SetProv.ax (HilbGD.axLIN (φ := φ) (ψ := ψ)))
    rcases hΘ.prime _ _ hlin with h | h
    · exact u.isPrime.imp_mp (u.rootSub h) hφu
    · exact absurd (v.isPrime.imp_mp (v.rootSub h) hψv) hφv

/-! ## Section 7: The Truth Lemma -/

/-- **Truth Lemma**: for any world `w` of the canonical model above
`Θ` and any formula `φ`, `w` forces `φ` iff `φ ∈ w`.

By structural induction on `φ`; the right-to-left direction of the
implication case uses `PrimeTheory.imp_mem`, i.e. the deduction
theorem plus Lindenbaum's lemma. -/
theorem truthLemma {Θ : Set Formula} (w : CanonicalWorld Θ) (φ : Formula) :
    Force (canonicalModel Θ) w φ ↔ φ ∈ w.formulas := by
  induction φ generalizing w with
  | atom n => exact Iff.rfl
  | falsum =>
      simp only [Force]
      exact iff_of_false (fun h => h) w.isPrime.falsum_not_mem
  | and φ ψ ihφ ihψ =>
      simp only [Force]
      rw [ihφ w, ihψ w]
      exact (w.isPrime.and_mem φ ψ).symm
  | or φ ψ ihφ ihψ =>
      simp only [Force]
      rw [ihφ w, ihψ w]
      exact (w.isPrime.or_mem φ ψ).symm
  | imp φ ψ ihφ ihψ =>
      simp only [Force]
      constructor
      · intro hforce
        refine (w.isPrime.imp_mem φ ψ).mpr fun Δ hΔ hsub hφΔ => ?_
        exact (ihψ ⟨Δ, hΔ, w.rootSub.trans hsub⟩).mp
          (hforce ⟨Δ, hΔ, w.rootSub.trans hsub⟩ hsub
            ((ihφ ⟨Δ, hΔ, w.rootSub.trans hsub⟩).mpr hφΔ))
      · intro hmem v hle hφv
        exact (ihψ v).mpr
          ((w.isPrime.imp_mem φ ψ).mp hmem v.formulas v.isPrime hle
            ((ihφ v).mp hφv))

/-! ## Section 8: Completeness -/

/-- Provability from the empty set of assumptions is `HilbGD`
theoremhood. -/
theorem SetProv.toHilbGD {φ : Formula}
    (h : SetProv (∅ : Set Formula) φ) : HilbGD φ := by
  obtain ⟨L, hL, hprov⟩ := h
  exact (hprov.weaken fun ψ hψ => False.elim (hL ψ hψ)).of_empty rfl

/-- **Completeness of GD with respect to linear Kripke models**:
if a formula `φ` is valid on every *linear* Kripke model (i.e. every
model whose accessibility relation is total), then `φ` is provable
in `HilbGD`.

Proof: if `φ` is unprovable then `∅ ⊬ φ`, so Lindenbaum's lemma gives
a prime theory `Δ` avoiding `φ`; the canonical model above `Δ` is
linear (`canonicalModel_linear`), and by the Truth Lemma its root
world does not force `φ` — contradicting validity. -/
theorem GD_completeness {φ : Formula}
    (hval : ∀ M : KripkeModel,
              (∀ u v : M.W, M.le u v ∨ M.le v u) →
              ∀ w : M.W, Force M w φ) :
    HilbGD φ := by
  by_contra hnp
  have hns : ¬ SetProv (∅ : Set Formula) φ := fun h => hnp h.toHilbGD
  obtain ⟨Δ, hΔprime, -, hφΔ⟩ := lindenbaum hns
  have hforce := hval (canonicalModel Δ) (canonicalModel_linear hΔprime)
    ⟨Δ, hΔprime, subset_refl _⟩
  exact hφΔ ((truthLemma ⟨Δ, hΔprime, subset_refl _⟩ φ).mp hforce)

/-- Completeness stated contrapositively: if `φ` is not provable in
`HilbGD`, then there exists a linear Kripke model with a world that
does not force `φ`. -/
theorem GD_completeness_contra {φ : Formula} (hnp : ¬ HilbGD φ) :
    ∃ M : KripkeModel,
      (∀ u v : M.W, M.le u v ∨ M.le v u) ∧
      ∃ w : M.W, ¬ Force M w φ := by
  have hns : ¬ SetProv (∅ : Set Formula) φ := fun h => hnp h.toHilbGD
  obtain ⟨Δ, hΔprime, -, hφΔ⟩ := lindenbaum hns
  exact ⟨canonicalModel Δ, canonicalModel_linear hΔprime,
    ⟨Δ, hΔprime, subset_refl _⟩,
    fun hforce => hφΔ ((truthLemma ⟨Δ, hΔprime, subset_refl _⟩ φ).mp hforce)⟩

end HypersequentCalculus
