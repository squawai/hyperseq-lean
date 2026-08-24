/-
Re-export of the `Propositional` module: hypersequent calculi for
propositional logic (calculi, derivations, Kripke semantics,
soundness, and meta-theorems).

The submodules under `Propositional/` (`Calculi/`, `Derivations/`,
`Semantics/`, `Soundness/`, `MetaTheorems/`) have since been ported
from the prototypes in `research/hyperseq-lean/lean/` (`HLJ0.lean`,
`HLJ0rs.lean`, `HLJ0_strong_soundness.lean`, `Kripke_remark35.lean`,
`GD_soundness_1.lean`). This file re-exports the five "leaf" modules
whose own import chains transitively cover every submodule of
`Propositional/`:

* `Soundness.GDSoundnessRS` → `Calculi.HLJ0rs`, `Semantics.Kripke`,
  `Derivations.LIN`, `Derivations.LINFromRS`
* `Soundness.StrongSoundness` → `Calculi.HLJ0`, `Calculi.LJ0`
* `Derivations.LINFromCom` → `Calculi.HLJ0com`
* `Derivations.LINFromLS` → `Calculi.HLJ0ls`
* `MetaTheorems.Countermodels` → `Calculi.LJ0`, `Semantics.Kripke`,
  `Soundness.LJ0Sound`
* `MetaTheorems.Remark35` → `Calculi.HLJ0`, `Calculi.LJ0`,
  `Derivations.LINFromRS`, `Soundness.StrongSoundness`,
  `MetaTheorems.Countermodels`
* `Calculi.Embeddings` → `Calculi.HLJ0`, `Calculi.HLJ0rs`,
  `Calculi.HLJ0ls`, `Calculi.HLJ0com`, `Calculi.LJ0`
* `Completeness.GDCompleteness` → `Semantics.Kripke`,
  `Derivations.LIN` (canonical-model completeness of `HilbGD`
  w.r.t. linear Kripke models; requires Mathlib for Zorn's lemma)
* `Soundness.GDSoundnessLS` → `Calculi.HLJ0ls`, `Semantics.Kripke`,
  `Derivations.LIN`, `Derivations.LINFromLS`
* `MetaTheorems.CutElimination` → `Calculi.HLJ0`, `Calculi.LJ0`,
  `Soundness.StrongSoundness` (contains the library's one `sorry`,
  `LJ0cf.cutAdmissible`; imported here so that `lake build` covers it)
-/

import HypersequentCalculus.Basic
import HypersequentCalculus.Propositional.Soundness.GDSoundnessRS
import HypersequentCalculus.Propositional.Soundness.StrongSoundness
import HypersequentCalculus.Propositional.Derivations.LINFromCom
import HypersequentCalculus.Propositional.Derivations.LINFromLS
import HypersequentCalculus.Propositional.MetaTheorems.Countermodels
import HypersequentCalculus.Propositional.MetaTheorems.Remark35
import HypersequentCalculus.Propositional.Calculi.Embeddings
import HypersequentCalculus.Propositional.Completeness.GDCompleteness
import HypersequentCalculus.Propositional.Soundness.GDSoundnessLS
import HypersequentCalculus.Propositional.MetaTheorems.CutElimination

namespace HypersequentCalculus

end HypersequentCalculus
