# Cut admissibility for cut-free `LJ⁰`: implementation notes

Status: proved on 2026-10-08. This file previously described an open
problem; the implementation is now in
`HypersequentCalculus/Propositional/MetaTheorems/CutElimination.lean`.

## Result and scope

`LJ0cf.cutAdmissible`, `LJ0.cutElimination`, and `HLJ0.cutElimination`
compile with axioms `[propext, Classical.choice, Quot.sound]`, without
`sorryAx`. The hypersequent result is for the base `HLJ⁰` calculus, whose
strong soundness collapses a derivable hypersequent onto a derivable
component. No claim is made for the communication extensions.

## Proof architecture

The new helpers live in `HypersequentCalculus.CutReduction`.

1. `absorbL/R`, `thinL/R`, and `mono` derive context inclusion from
   weakening, exchange, and contraction. Contexts remain lists.
2. `erase` removes all occurrences of the selected formula. `CutProperty`
   states generalized mix for arbitrary left and right sequents, removing
   that formula from the left succedent and right antecedent.
3. `leftSubst` proves uniform left inversion by structural induction.
   `invAnd` replaces all antecedent conjunction occurrences with their
   two conjuncts; `invOrOne/Two` replaces all antecedent disjunction
   occurrences with the chosen disjunct.
4. `mixStep` inducts on the left derivation. The principal conjunction and
   disjunction cases use these inversions and strictly smaller formula
   mixes. Structural cases use all-occurrence deletion and `mono`, so
   contraction does not require recursion on an intermediate derivation.
5. In the principal implication case, `rightImp` inducts on the right
   derivation. The left derivation has a singleton succedent, allowing
   commutation through right `impR`. A principal `impL` uses mixes on the
   antecedent and consequent of the implication. `mono` contracts the
   duplicated contexts and restores their order.
6. `mix` uses `Nat.strongRecOn` on `Formula.complexity`, with the existing
   `Formula.complexity_lt_*` lemmas. The final wrapper weakens the mix
   result back to the original cut conclusion, including any bystander
   occurrences of the cut formula.

The previous `perm_replicate_*` bookkeeping helpers remain available,
but this implementation uses all-occurrence deletion instead of counts.

## Verification

The target module and all its dependencies were compiled from source
using the pinned Lean `v4.32.0-rc1`. A separate importing module audited:

```lean
#print axioms HypersequentCalculus.CutReduction.leftSubst
#print axioms HypersequentCalculus.CutReduction.rightImp
#print axioms HypersequentCalculus.CutReduction.mix
#print axioms HypersequentCalculus.LJ0cf.cutAdmissible
#print axioms HypersequentCalculus.LJ0.cutElimination
#print axioms HypersequentCalculus.HLJ0.cutElimination
```

All six report `[propext, Classical.choice, Quot.sound]` and no `sorryAx`.
No new axioms, unsafe code, or native evaluation are used. The proof
checks with the default heartbeat and recursion-depth limits.
The Mathlib-dependent full `lake build` was not rerun for this change.

## References

- A. Avron, The method of hypersequents in the proof theory of propositional
  non-classical logics, 1996.
- A. G. Dragalin, *Mathematical Intuitionism: Introduction to Proof Theory*,
  AMS, 1988.
- A. S. Troelstra, H. Schwichtenberg, *Basic Proof Theory*, 2nd ed., CUP,
  2000, Ch. 4.
