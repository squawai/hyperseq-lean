/-
A concrete countermodel `M₀` for `LJ⁰`, and the underivability results
it yields, ported from the verified prototype
`research/hyperseq-lean/lean/Kripke_remark35.lean` (§7, `M₀` and
`not_LJ0_pq`/`not_LJ0_qp`) to the module layout of this library.

**Methodological point.** Underivability — `¬ LJ0 S` — cannot be shown
by syntactic means alone: `LJ0` is an inductive family of derivation
rules, and there is no a priori bound on how a hypothetical derivation
of `S` might be built up, so no finite case analysis on `LJ0.rec` by
itself rules out `S` being derivable. What makes underivability
provable here is the combination of two ingredients from elsewhere in
this development:

* **soundness** (`LJ0.sound`, `Propositional/Soundness/LJ0Sound.lean`):
  every derivable sequent is valid in *every* Kripke model, and
* a single **countermodel** `M₀`: one concrete Kripke model in which
  the sequent in question fails to be valid.

Given both, a derivation of `S` would force `S` to be valid in `M₀` by
soundness, contradicting the failure of validity just exhibited. This
is the standard semantic route to underivability (the propositional
analogue of "no bijection exists" arguments via cardinality, or
non-theoremhood arguments via a falsifying valuation in classical
logic): soundness turns one countermodel into a blanket refutation of
*every* possible derivation, syntactic or not.
-/

import HypersequentCalculus.Basic
import HypersequentCalculus.Propositional.Calculi.LJ0
import HypersequentCalculus.Propositional.Semantics.Kripke
import HypersequentCalculus.Propositional.Soundness.LJ0Sound

namespace HypersequentCalculus

open scoped HypersequentCalculus

/- ============================================================
   The countermodel `M₀`
   ============================================================
   Two worlds, `true` and `false`, related only to themselves (the
   discrete preorder `le := Eq`, which is trivially reflexive and
   transitive). World `true` makes atom `0` (`p`) true and nothing
   else; world `false` makes atom `1` (`q`) true and nothing else.
   Since neither world sees the other, `p` and `q` are independent:
   `p` fails at `false` and `q` fails at `true`. One model thus
   supplies a countermodel in both directions at once.
-/

/-- The 2-point discrete countermodel: world `true` forces atom `0`
only, world `false` forces atom `1` only, and no world is accessible
from the other besides itself. -/
def M₀ : KripkeModel where
  W := Bool
  le := Eq
  refl := fun _ => rfl
  trans := fun h₁ h₂ => h₁.trans h₂
  val := fun w n => (w = true ∧ n = 0) ∨ (w = false ∧ n = 1)
  mono := fun h hv => h ▸ hv

/-- World `true` of `M₀` forces atom `0`. -/
theorem force_p_true : Force M₀ true (.atom 0) := Or.inl ⟨rfl, rfl⟩

/-- World `true` of `M₀` does not force atom `1`: the only way to force
it would require either `1 = 0` (impossible) or `true = false`
(impossible). -/
theorem not_force_q_true : ¬ Force M₀ true (.atom 1) := fun h =>
  h.elim
    (fun hc => Nat.noConfusion hc.2)
    (fun hc => Bool.noConfusion hc.1)

/-- World `false` of `M₀` forces atom `1`. -/
theorem force_q_false : Force M₀ false (.atom 1) := Or.inr ⟨rfl, rfl⟩

/-- World `false` of `M₀` does not force atom `0`, symmetrically to
`not_force_q_true`. -/
theorem not_force_p_false : ¬ Force M₀ false (.atom 0) := fun h =>
  h.elim
    (fun hc => Bool.noConfusion hc.1)
    (fun hc => Nat.noConfusion hc.2)

/- ============================================================
   Underivability of `p ⇒ q` and `q ⇒ p`
   ============================================================ -/

/-- **`LJ⁰ ⊬ p ⇒ q`.** If a derivation existed, `LJ0.sound` would make
`[p] ⟹ [q]` valid at every world of every Kripke model, in particular
at world `true` of `M₀`; but `true` forces the whole antecedent `[p]`
(via `force_p_true`) while forcing no formula of the succedent `[q]`
(by `not_force_q_true`), a contradiction. -/
theorem not_LJ0_pq : ¬ LJ0 ([Formula.atom 0] ⟹ [Formula.atom 1]) := by
  intro h
  have hs := h.sound M₀ true (fun x hx =>
    match x, hx with
    | _, .head _ => force_p_true
    | _, .tail _ hx' => nomatch hx')
  match hs with
  | ⟨_, .head _, hq⟩ => exact not_force_q_true hq
  | ⟨_, .tail _ hm, _⟩ => exact nomatch hm

/-- **`LJ⁰ ⊬ q ⇒ p`.** Symmetric to `not_LJ0_pq`, refuted at world
`false` of `M₀`. -/
theorem not_LJ0_qp : ¬ LJ0 ([Formula.atom 1] ⟹ [Formula.atom 0]) := by
  intro h
  have hs := h.sound M₀ false (fun x hx =>
    match x, hx with
    | _, .head _ => force_q_false
    | _, .tail _ hx' => nomatch hx')
  match hs with
  | ⟨_, .head _, hp⟩ => exact not_force_p_false hp
  | ⟨_, .tail _ hm, _⟩ => exact nomatch hm

/- ============================================================
   A general-purpose countermodel lemma
   ============================================================
   The pattern used for `not_LJ0_pq`/`not_LJ0_qp` — soundness plus a
   witness world refuting the sequent — is entirely generic in the
   sequent `S`. Packaging it once, as below, means future
   underivability results need only exhibit a model and a world, not
   re-derive the soundness contradiction argument each time.
-/

/-- **General countermodel lemma.** If some Kripke model `M` has a
world `w` that forces every formula of `S.ante` but forces no formula
of `S.succ`, then `S` is not `LJ0`-derivable.

This is the reusable core of the soundness-plus-countermodel argument:
any future underivability proof reduces to constructing `M` and `w`
with these two properties, exactly as `not_LJ0_pq`/`not_LJ0_qp` do for
`M₀`. -/
theorem LJ0.not_provable_of_countermodel {S : Sequent}
    (M : KripkeModel) (w : M.W)
    (hΓ : ForceAll M w S.ante) (hΔ : ¬ ForceSome M w S.succ) :
    ¬ LJ0 S := fun h => hΔ (h.sound M w hΓ)

end HypersequentCalculus
