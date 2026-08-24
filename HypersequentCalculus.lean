/-
Root module of the `HypersequentCalculus` library.

`lean_lib «HypersequentCalculus»` (see `lakefile.lean`) uses the
default glob, which requires a root module `HypersequentCalculus.lean`
importing (transitively) every submodule that should be part of the
`@[default_target]` build. This file simply re-exports the two
top-level submodules:

* `HypersequentCalculus.Propositional` — the propositional fragment
  (calculi, derivations, Kripke semantics, soundness, meta-theorems).
* `HypersequentCalculus.FirstOrder` — the first-order extension
  (currently a scaffold; see that file's doc comment).
-/

import HypersequentCalculus.Propositional
import HypersequentCalculus.FirstOrder
import HypersequentCalculus.Modal
import HypersequentCalculus.FuzzyLogic.FuzzyHypersequent
import HypersequentCalculus.Integration.FFLBridge
