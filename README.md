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
| `Propositional/MetaTheorems/CutElimination.lean` | Cut admissibility and cut elimination for `LJ⁰` and the base `HLJ⁰` | 0 |
| `Propositional/Completeness/GDCompleteness.lean` | **Completeness of Gödel–Dummett logic w.r.t. linear Kripke models**, in full: Hilbert system `HilbGD`, deduction theorem, prime theories, Lindenbaum's lemma via Zorn, canonical model, Truth Lemma, `GD_completeness` | 0 |
| `FirstOrder/` | Terms, formulas, free variables, substitution, `ForallHLJ⁰`, first-order Kripke semantics with monotonicity; `cd_derivable`, `f_axiom_derivable`, `f_not_valid_int_lin` | 0 |
| `Modal/S5Hypersequent.lean` | The calculus `HS5` and Kripke semantics stubs (definitions only; soundness/completeness are future work) | 0 |
| `FuzzyLogic/FuzzyHypersequent.lean` | The calculi `HBL` and `HLuk` (definitions only; soundness/completeness are future work) | 0 |
| `Integration/FFLBridge.lean` | Bridge for the Formalized Formal Logic catalogue | 0 |

**Total: zero `sorry` declarations in the library.**

### Cut elimination

`LJ0cf.cutAdmissible` is proved by generalized mix: remove every
occurrence of the cut formula from the left succedent and right antecedent.
The outer induction is on `Formula.complexity`; the inner inductions are
on cut-free derivations. Conjunction and disjunction use left inversion;
implication uses a separate right-derivation induction that preserves
`impR`'s singleton succedent restriction. Context inclusion is derived
from the existing weakening, exchange, and contraction rules.

`LJ0.cutElimination` and `HLJ0.cutElimination` now have no `sorryAx`
dependency. The hypersequent theorem applies to the base `HLJ⁰` calculus;
it does not establish cut elimination for the communication extensions.
See [the implementation notes](challenge-cut-elimination.md).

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

- No `sorry` declarations remain. The cut module and its dependencies were
  compiled from source on 2026-10-08 with `v4.32.0-rc1`; the three cut
  theorems were re-audited and use `propext`, `Classical.choice`, and
  `Quot.sound`, with no `sorryAx`. This focused verification did not rerun
  the Mathlib-dependent full build.
- Other headline results below retain their 2026-08-05 audit against
  a clean checkout (toolchain `v4.32.0-rc1`, Mathlib pinned at
  `2dd99942`, full `lake build`: 697 jobs, no errors, the one expected
  `sorry` warning):

  | Theorem | Axioms |
  |---|---|
  | `cd_derivable` | `propext`, `Quot.sound` |
  | `f_axiom_derivable` | `propext`, `Quot.sound` |
  | `f_not_valid_int_lin` | `propext`, `Quot.sound` |
  | `GD_completeness` / `GD_completeness_contra` | `propext`, `Classical.choice`, `Quot.sound` |
  | `LJ0cf.cutAdmissible` (2026-10-08) | `propext`, `Classical.choice`, `Quot.sound` |
  | `LJ0.cutElimination` (2026-10-08) | `propext`, `Classical.choice`, `Quot.sound` |
  | `HLJ0.cutElimination` (2026-10-08) | `propext`, `Classical.choice`, `Quot.sound` |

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

Some of the material formalized here also appears in joint work by:

- 今村拓万 (Takuma Imamura), RIMS, Kyoto University
- 松本周也 (Shuya Matsumoto), Keio University
- 川井新之介 (Shin Quawai), Ronkeisha

The Lean development in this repository was carried out by Quawai.

## License

MIT — see [LICENSE](./LICENSE).
