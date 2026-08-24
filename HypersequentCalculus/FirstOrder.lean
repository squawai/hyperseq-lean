/-
Re-export of the `FirstOrder` module: first-order extension of the
hypersequent calculus (syntax, calculi, semantics).
-/

import HypersequentCalculus.FirstOrder.Syntax.Term
import HypersequentCalculus.FirstOrder.Syntax.Formula
import HypersequentCalculus.FirstOrder.Syntax.FreeVars
import HypersequentCalculus.FirstOrder.Syntax.Substitution
import HypersequentCalculus.FirstOrder.Syntax.Sequent
import HypersequentCalculus.FirstOrder.Calculi.ForallHLJ0
import HypersequentCalculus.FirstOrder.Semantics.FOKripke
import HypersequentCalculus.FirstOrder.Derivations.CDFromLS
import HypersequentCalculus.FirstOrder.Derivations.FAxiom
