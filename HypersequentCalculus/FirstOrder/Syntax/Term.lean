/-
First-order terms.

`FOTerm` uses a nested inductive via `List FOTerm` in the `func`
constructor.  Lean 4 handles this transparently for `deriving`, but
recursive functions over `FOTerm` require explicit termination
arguments (see `FreeVars.lean`, `Substitution.lean`).
-/

import HypersequentCalculus.Basic

namespace HypersequentCalculus

/-- First-order terms: variables indexed by `Nat` and function symbols
applied to a list of argument terms. -/
inductive FOTerm : Type where
  | var : Nat → FOTerm
  | func : Nat → List FOTerm → FOTerm
  deriving Repr

end HypersequentCalculus
