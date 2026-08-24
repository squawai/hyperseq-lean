# Hypersequent Calculi — Lean 4 Formalizations

Lean 4 formalizations of hypersequent calculi for intermediate, modal and
fuzzy logics. The core is a machine-checked development of the
propositional part (§2–§3) of

> Takuma Imamura, Shuya Matsumoto, Shin Quawai,
> *Hypersequent Calculi for Intermediate Predicate Logics*
> (RIMS Kôkyûroku version),

together with extensions that go beyond the paper: a first-order layer, a
completeness proof for Gödel–Dummett logic, and standalone calculi for S5
and for fuzzy logics.

## Status at a glance

This section is written to match the honesty of the docstrings: it states
what is *proved*, not what is *intended*.

| Area | What is machine-checked | `sorry` |
|---|---|---|
| `Basic/` | Formulas, sequents, hypersequents, list lemmas, notation | 0 |
| `Propositional/Calculi/` | `LJ0`, `HLJ0` and the three variants `HLJ0rs`, `HLJ0ls`, `HLJ0com`; embeddings `HLJ0 → {rs, ls, com}` | 0 |
| `Propositional/Derivations/` | Derivability of Dummett's linearity axiom `LIN` in each variant | 0 |
| `Propositional/Semantics/` | Kripke semantics for the propositional language | 0 |
| `Propositional/Soundness/` | Soundness of `LJ0` and of all three hypersequent variants w.r.t. linear Kripke models; strong (componentwise) soundness of `HLJ0` | 0 |
| `Propositional/MetaTheorems/Countermodels.lean` | Counter-model constructions | 0 |
| `Propositional/MetaTheorems/Remark35.lean` | Remark 3.5 of the paper | 0 |
| `Propositional/MetaTheorems/CutElimination.lean` | Cut elimination for `LJ⁰` **reduced to a single admissibility lemma** — see below | **1** |
| `Propositional/Completeness/GDCompleteness.lean` | **Completeness of Gödel–Dummett logic w.r.t. linear Kripke models**, in full: Hilbert system `HilbGD`, deduction theorem, prime theories, Lindenbaum's lemma via Zorn, canonical model, Truth Lemma, `GD_completeness` | 0 |
| `FirstOrder/` | Terms, formulas, free variables, substitution, `ForallHLJ⁰`, first-order Kripke semantics with monotonicity; `cd_derivable`, `f_axiom_derivable`, `f_not_valid_int_lin` | 0 |
| `Modal/S5Hypersequent.lean` | The calculus `HS5` and Kripke semantics stubs (definitions only; soundness/completeness are future work) | 0 |
| `FuzzyLogic/FuzzyHypersequent.lean` | The calculi `HBL` and `HLuk` (definitions only; soundness/completeness are future work) | 0 |
| `Integration/FFLBridge.lean` | Bridge for the Formalized Formal Logic catalogue | 0 |

**Total: one `sorry` in the whole library.**

### The one open lemma

`Propositional/MetaTheorems/CutElimination.lean`:

```lean
theorem LJ0cf.cutAdmissible {Γ₀ Γ₁ Δ₀ Δ₁ : List Formula} {δ : Formula}
    (h₁ : LJ0cf (Γ₀ ⟹ δ :: Δ₀)) (h₂ : LJ0cf (δ :: Γ₁ ⟹ Δ₁)) :
    LJ0cf (Γ₀ ++ Γ₁ ⟹ Δ₀ ++ Δ₁) := by
  sorry
```

This is the Gentzen–Dragalin double induction: outer strong induction on
the complexity of the cut formula, inner structural inductions on the two
derivations.

**Please read the scope of the cut-elimination claim carefully.**
`LJ0.cutElimination` in the same file *is* proved by induction on the
derivation, but its `cut` case is discharged by the lemma above. So the
accurate statement is:

> Cut elimination for `LJ⁰` has been **reduced to cut admissibility for the
> cut-free fragment**, and every step of that reduction is machine-checked.
> Cut admissibility itself is not proved here.

Two further limits worth stating explicitly:

- **The hypersequent-level statement `HLJ0.cutElimination` is proved,
  but only conditionally.** It factors through `HLJ0.strongSoundness`
  (collapse onto a single component) and `LJ0.cutElimination`, so it
  inherits the open lemma: `#print axioms` reports `sorryAx` for
  `LJ0cf.cutAdmissible`, `LJ0.cutElimination`, and
  `HLJ0.cutElimination` alike. Until the admissibility lemma is
  closed, all three are machine-checked *reductions*, not
  unconditional theorems.
- `challenge-cut-elimination.md` describes this open problem and is a
  research invitation, not a claim of results. (An earlier companion file
  on Gödel–Dummett completeness has been retired: that problem is now
  solved in `Propositional/Completeness/GDCompleteness.lean`.)

### What we believe is new

`cd_derivable` (`FirstOrder/Derivations/CDFromLS.lean`) settles the
derivability of the constant-domain axiom **CD**, which the paper leaves
open as Problem 2.7. `f_axiom_derivable` and `f_not_valid_int_lin`
(`FirstOrder/Derivations/FAxiom.lean`) do the same for the **F** axiom and
exhibit a counter-model showing it is not valid over int/lin.

## Building

```sh
lake build
```

Requires the toolchain pinned in `lean-toolchain`
(`leanprover/lean4:v4.32.0-rc1`) and the Mathlib revision pinned in
`lake-manifest.json`.

> **Note on the dependency.** Earlier versions of this repository were
> Mathlib-free. That is no longer true: `Completeness/GDCompleteness.lean`
> uses Zorn's lemma for the prime-extension form of Lindenbaum's lemma and
> therefore imports Mathlib. It is the *only* file that does, so the rest
> of the library still reads as a self-contained development, but a build
> pulls Mathlib in.

## Trust base

- One `sorry`, located as described above. Every other theorem in the
  library is complete.
- `#print axioms` audit of the headline results, run 2026-08-05 against
  a clean checkout (toolchain `v4.32.0-rc1`, Mathlib pinned at
  `2dd99942`, full `lake build`: 697 jobs, no errors, the one expected
  `sorry` warning):

  | Theorem | Axioms |
  |---|---|
  | `cd_derivable` | `propext`, `Quot.sound` |
  | `f_axiom_derivable` | `propext`, `Quot.sound` |
  | `f_not_valid_int_lin` | `propext`, `Quot.sound` |
  | `GD_completeness` / `GD_completeness_contra` | `propext`, `Classical.choice`, `Quot.sound` |
  | `LJ0cf.cutAdmissible` | `sorryAx` |
  | `LJ0.cutElimination` | `sorryAx` |
  | `HLJ0.cutElimination` | `propext`, `sorryAx`, `Classical.choice`, `Quot.sound` |

  In particular the first-order results, including the answer to
  Problem 2.7, use no choice principles; `Classical.choice` enters the
  completeness proof through Zorn's lemma, as expected.

## Use of AI assistance

This formalization made substantial use of AI assistance (Claude and
Codex) for proof generation and mutual auditing. Every file in the
repository is nevertheless checked by the Lean kernel, which is what the
`sorry` count above reports. Readers should weigh the two facts together:
kernel-checked means kernel-checked, but the *statements* — that the
formalized definitions faithfully render the intended notions — carry the
same burden of human review as in any formalization, and that review is
ongoing.

## Credits

The paper and the results formalized here are joint work of:

- 今村拓真 (Takuma Imamura), RIMS, Kyoto University
- 松本宗哉 (Shuya Matsumoto), Keio University
- 川井新之介 (Shin Quawai), Ronkeisha

The Lean development in this repository was carried out by Quawai, with
the consent of the other two authors for its public release.

## License

MIT — see [LICENSE](./LICENSE).
