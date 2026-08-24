# Open problem: cut admissibility for cut-free `LJ⁰`

*Status as of 2026-08-24. This file is a research invitation, not a claim of
results. It replaces an earlier Japanese-language version that described the
situation before the reduction in `CutElimination.lean` was completed.*

## What is proved and what is not

`Propositional/MetaTheorems/CutElimination.lean` contains exactly **one**
`sorry` in the whole library:

```lean
theorem LJ0cf.cutAdmissible {Γ₀ Γ₁ Δ₀ Δ₁ : List Formula} {δ : Formula}
    (h₁ : LJ0cf (Γ₀ ⟹ δ :: Δ₀)) (h₂ : LJ0cf (δ :: Γ₁ ⟹ Δ₁)) :
    LJ0cf (Γ₀ ++ Γ₁ ⟹ Δ₀ ++ Δ₁) := by
  sorry
```

Everything around it is machine-checked:

| Theorem | Status | Depends on the open lemma? |
|---|---|---|
| `LJ0.cutElimination : LJ0 S → LJ0cf S` | proved by induction on the derivation; the `cut` case is discharged by `LJ0cf.cutAdmissible` | yes (`sorryAx`) |
| `HLJ0.cutElimination : HLJ0 G → HLJ0cf G` | proved: `HLJ0.strongSoundness` collapses `G` onto a single `LJ⁰`-derivable component, `LJ0.cutElimination` removes cuts there, `LJ0cf.toHLJ0cf` and `HLJ0cf.ofComponent` re-embed it | yes (`sorryAx`) |
| `HLJ0.strongSoundness` (Theorem 3.4 of the paper) | proved, including the `cut` case | no |
| `HLJ0cf.perm`, `HLJ0cf.ewMany`, `HLJ0cf.ofComponent` (admissible external structural rules of cut-free `HLJ⁰`) | proved | no |
| `LJ0cf.permL/R`, `weakL/R`, `contractL/R` and their `…Append`/`…Tail`/`…Of` variants (admissible internal structural rules of cut-free `LJ⁰`) | proved | no |
| `Formula.complexity` with the strict-decrease lemmas for every connective, plus constructor-inequality lemmas | proved | no |
| multiset bookkeeping helpers (`perm_replicate_*`, `head_replicate_filter`, `LJ0cf.iwLInto`, `LJ0cf.headInto`, …) | proved | no |

So the accurate one-line summary is: **cut elimination for `LJ⁰`, and hence
for the base hypersequent calculus `HLJ⁰`, has been reduced to cut
admissibility for the cut-free single-sequent calculus `LJ⁰cf`, and every
step of the reduction is kernel-checked. Cut admissibility itself is open.**

`#print axioms` on a clean build (2026-08-05) reports `sorryAx` for
`LJ0cf.cutAdmissible`, `LJ0.cutElimination` and `HLJ0.cutElimination`, and
no `sorryAx` anywhere else.

## The calculus

`LJ⁰` (`Propositional/Calculi/LJ0.lean`) is the multi-succedent,
Maehara–Dragalin style intuitionistic sequent calculus on `List Formula`:

- axioms `id : [φ] ⟹ [φ]`, `botL : [⊥] ⟹ [φ]`;
- explicit internal structural rules `iwL/iwR` (weakening), `icL/icR`
  (contraction), `ieL/ieR` (exchange at an explicit position);
- `andL₁/andL₂/andR`, `orL/orR₁/orR₂`, `impL`;
- `impR` with the **single-succedent restriction**
  `φ :: Γ ⟹ [ψ]  ⊢  Γ ⟹ [φ ⇨ ψ]`;
- `cut : Γ₀ ⟹ δ :: Δ₀  and  δ :: Γ₁ ⟹ Δ₁  ⊢  Γ₀ ++ Γ₁ ⟹ Δ₀ ++ Δ₁`.

`LJ0cf` is the same inductive predicate minus `cut`. Formulas are
`atom`, `⊥`, `⋀`, `⋁`, `⇨` (no quantifiers, no negation primitive).

## Why this lemma is the whole difficulty

The base hypersequent calculus `HLJ⁰` has no rule that moves formulas
between components, so `HLJ0.strongSoundness` lets one forget the
hypersequent structure entirely. The only genuinely hypersequent-level
content of `HLJ0.cutElimination` is the re-embedding of a single cut-free
component into an arbitrary hypersequent, and that is already done.

The open lemma is therefore the classical Gentzen–Dragalin argument for a
multi-succedent intuitionistic calculus, nothing more and nothing less.
It is isolated as an explicit lemma on purpose: for extensions with a
communication rule (`HLJ⁰+(com)`, `HLJ⁰+(rs)`, …) strong soundness fails
and a real hypersequent-level procedure (Avron-style, with a
multi-component mix) becomes necessary, but the single-sequent core
survives unchanged in any such extension.

## Proof plan

Outer strong induction on `δ.complexity`; inner induction on the two
derivations `h₁`, `h₂` (measured by their heights, or equivalently by the
derivations themselves as inductive objects).

1. **Axiom cases.** If `h₁` or `h₂` is `id` or `botL`, the conclusion is
   obtained from the other premise by the admissible structural rules
   (`LJ0cf.weakL/R`, `permL/R`).
2. **Structural rules on either side (commutative cases).** Push the cut
   above the structural rule and apply the inner induction hypothesis;
   `ieL/ieR` are position-indexed, so the `…Append` variants of the
   permutation lemmas and the `perm_replicate_*` helpers are what make the
   bookkeeping go through when `δ` occurs several times.
3. **Non-principal logical rules.** Same pattern: the rule introduces a
   formula other than `δ`; commute and apply the inner hypothesis. The
   constructor-inequality lemmas (`Formula.and_ne_left`, …) are used to
   see that the introduced formula is not `δ`.
4. **Principal cases** (`δ` is the formula introduced last on both sides):
   - `δ = φ₁ ⋀ φ₂` with `andR` on the left and `andLᵢ` on the right: one cut
     on `φᵢ`, of strictly smaller complexity (`Formula.complexity_lt_and_*`).
   - `δ = φ₁ ⋁ φ₂` with `orRᵢ` on the left and `orL` on the right: one cut
     on `φᵢ`.
   - `δ = φ ⇨ ψ` with `impR` on the left and `impL` on the right. Because
     of the single-succedent restriction the left premise is
     `φ :: Γ₀ ⟹ [ψ]`, so `Δ₀ = []`. Cut first on `φ` (right premise
     `Γ₁ ⟹ φ :: Δ₁` against `φ :: Γ₀ ⟹ [ψ]`), then on `ψ` against
     `ψ :: Γ₁ ⟹ Δ₁`, and contract the duplicated `Γ₁` with
     `LJ0cf.contractLOf`. Both cuts are on formulas of smaller complexity.
5. **The intuitionistically delicate direction.** Dragalin's observation:
   the cut may be pushed *into the right derivation* only when the left
   premise's succedent is exactly `[δ]` (which is what `impR` forces).
   For `⋀`/`⋁` cut formulas, use left-rule inversion on the right premise
   instead of pushing into it. This is the reason the lemma is stated for
   arbitrary `Δ₀` rather than for the single-succedent fragment: the
   statement must be strong enough for the `impL` case.

The `perm_replicate_cons_cases`, `perm_replicate_singleton`,
`perm_replicate_filter`, `head_replicate_filter` and `LJ0cf.headInto`
lemmas already in the file were written for step 2 and are meant to be
reused; they handle the situation where the cut formula occurs `n` times
in a context and one occurrence has to be brought to the head.

## What would count as a solution

Replace the `sorry` by a proof and confirm that

```
#print axioms HypersequentCalculus.HLJ0.cutElimination
```

reports only `propext`, `Classical.choice`, `Quot.sound` (the last two
arrive through `strongSoundness`), with no `sorryAx`. A solution that
restructures the file (e.g. a height-indexed copy `LJ0cfh : Nat → Sequent →
Prop` with `LJ0cf ↔ ∃ n, LJ0cfh n`, or a `termination_by` on the
lexicographic pair `(δ.complexity, size h₁ + size h₂)`) is entirely
acceptable as long as the statement of `LJ0cf.cutAdmissible` is unchanged.

## References

- A. Avron, The method of hypersequents in the proof theory of propositional
  non-classical logics, 1996.
- A. G. Dragalin, *Mathematical Intuitionism: Introduction to Proof Theory*,
  AMS, 1988.
- A. S. Troelstra, H. Schwichtenberg, *Basic Proof Theory*, 2nd ed., CUP,
  2000, Ch. 4.
