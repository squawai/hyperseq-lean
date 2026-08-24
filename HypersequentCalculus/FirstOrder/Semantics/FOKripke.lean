/-
First-order Kripke semantics for intuitionistic predicate logic.

Extends the propositional Kripke model (`Propositional/Semantics/Kripke.lean`)
with increasing domains, variable assignments, and quantifier clauses.

A `FOKripkeModel` is a preorder of worlds with:
- a domain `D w` at each world `w`,
- monotone domain embeddings `embed : D u → D v` for `u ≤ v`,
- a function interpretation `funInterp` and a relation interpretation `val`,
  both monotone along the accessibility relation.

The forcing relation `FOForce` follows the standard BHK / Kripke
clauses for intuitionistic first-order logic:
- implication quantifies over all future worlds,
- universal quantification quantifies over all future worlds *and*
  all domain elements at those worlds,
- existential quantification witnesses from the current world's domain.
-/

import HypersequentCalculus.FirstOrder.Syntax.Sequent

namespace HypersequentCalculus

-- ────────────────────────────────────────────────────────────────
-- Model
-- ────────────────────────────────────────────────────────────────

/-- A first-order Kripke model for intuitionistic predicate logic. -/
structure FOKripkeModel : Type 1 where
  /-- The type of worlds. -/
  W : Type
  /-- Accessibility preorder. -/
  le : W → W → Prop
  /-- Reflexivity. -/
  refl : ∀ w, le w w
  /-- Transitivity. -/
  trans : ∀ {u v w}, le u v → le v w → le u w
  /-- Domain at each world (must be nonempty). -/
  D : W → Type
  /-- Every domain is inhabited. -/
  inhab : ∀ w, Inhabited (D w)
  /-- Domain embedding (increasing domains). -/
  embed : ∀ {u v}, le u v → D u → D v
  /-- Embedding preserves identity along reflexivity. -/
  embed_refl : ∀ {w} (d : D w), embed (refl w) d = d
  /-- Embedding composes along transitivity. -/
  embed_trans : ∀ {u v w} (huv : le u v) (hvw : le v w) (d : D u),
    embed hvw (embed huv d) = embed (trans huv hvw) d
  /-- Interpretation of function symbols at each world. -/
  funInterp : (w : W) → Nat → List (D w) → D w
  /-- Function interpretation commutes with embedding. -/
  funInterpMono : ∀ {u v} (h : le u v) (f : Nat) (args : List (D u)),
    embed h (funInterp u f args) = funInterp v f (args.map (embed h))
  /-- Interpretation of relation symbols at each world. -/
  val : (w : W) → Nat → List (D w) → Prop
  /-- Monotonicity of the valuation. -/
  valMono : ∀ {u v} (h : le u v) (n : Nat) (args : List (D u)),
    val u n args → val v n (args.map (embed h))

-- Provide `Inhabited` instances for domains.
instance (M : FOKripkeModel) (w : M.W) : Inhabited (M.D w) := M.inhab w

-- ────────────────────────────────────────────────────────────────
-- Assignments
-- ────────────────────────────────────────────────────────────────

/-- A variable assignment at world `w`: maps variable indices to domain
elements. -/
def FOAssignment (M : FOKripkeModel) (w : M.W) := Nat → M.D w

/-- Update an assignment at a single variable. -/
def FOAssignment.update {M : FOKripkeModel} {w : M.W}
    (σ : FOAssignment M w) (x : Nat) (d : M.D w) : FOAssignment M w :=
  fun n => if n = x then d else σ n

/-- Lift an assignment along an accessibility edge. -/
def FOAssignment.lift {M : FOKripkeModel} {u v : M.W}
    (σ : FOAssignment M u) (h : M.le u v) : FOAssignment M v :=
  fun n => M.embed h (σ n)

-- ────────────────────────────────────────────────────────────────
-- Term evaluation
-- ────────────────────────────────────────────────────────────────

/-- Evaluate a first-order term in a model at a world under an
assignment.  The nested inductive `func` case uses `List.map` with
a named function reference so that Lean's structural recursion checker
can verify termination. -/
def evalTerm (M : FOKripkeModel) (w : M.W) (σ : FOAssignment M w) :
    FOTerm → M.D w
  | .var n => σ n
  | .func f ts => M.funInterp w f (ts.map (evalTerm M w σ))

/-- Evaluate a list of terms (top-level wrapper). -/
def evalTerms (M : FOKripkeModel) (w : M.W) (σ : FOAssignment M w)
    (ts : List FOTerm) : List (M.D w) :=
  ts.map (evalTerm M w σ)

-- ────────────────────────────────────────────────────────────────
-- Forcing relation
-- ────────────────────────────────────────────────────────────────

/-- The forcing relation for first-order intuitionistic Kripke semantics.

- `rel n ts`: `w` forces the relation when the valuation holds on the
  evaluated argument terms.
- `falsum`: never forced.
- `and`/`or`: forced componentwise.
- `imp φ ψ`: at every future world, forcing `φ` entails forcing `ψ`.
- `forall_ x φ`: at every future world, for every domain element,
  forcing `φ` with `x` bound to that element.
- `exists_ x φ`: there exists a domain element at the current world
  such that `φ` is forced with `x` bound to it. -/
def FOForce (M : FOKripkeModel) (w : M.W) (σ : FOAssignment M w) :
    FOFormula → Prop
  | .rel n ts => M.val w n (evalTerms M w σ ts)
  | .falsum => False
  | .and φ ψ => FOForce M w σ φ ∧ FOForce M w σ ψ
  | .or φ ψ => FOForce M w σ φ ∨ FOForce M w σ ψ
  | .imp φ ψ => ∀ v (h : M.le w v),
      FOForce M v (σ.lift h) φ → FOForce M v (σ.lift h) ψ
  | .forall_ x φ => ∀ v (h : M.le w v) (d : M.D v),
      FOForce M v ((σ.lift h).update x d) φ
  | .exists_ x φ => ∃ d : M.D w, FOForce M w (σ.update x d) φ

-- ────────────────────────────────────────────────────────────────
-- Model properties
-- ────────────────────────────────────────────────────────────────

/-- A model has *constant domains* when every embedding is surjective,
i.e. no new domain elements appear at later worlds. -/
def FOKripkeModel.isConstantDomain (M : FOKripkeModel) : Prop :=
  ∀ u v, (h : M.le u v) → Function.Surjective (M.embed h)

/-- A model is *linear* when the accessibility relation is total. -/
def FOKripkeModel.isLinear (M : FOKripkeModel) : Prop :=
  ∀ u v : M.W, M.le u v ∨ M.le v u

-- ────────────────────────────────────────────────────────────────
-- Sequent / hypersequent validity
-- ────────────────────────────────────────────────────────────────

/-- `w` forces every formula in `Γ` under assignment `σ`. -/
def FOForceAll (M : FOKripkeModel) (w : M.W) (σ : FOAssignment M w)
    (Γ : List FOFormula) : Prop :=
  ∀ φ ∈ Γ, FOForce M w σ φ

/-- `w` forces some formula in `Δ` under assignment `σ`. -/
def FOForceSome (M : FOKripkeModel) (w : M.W) (σ : FOAssignment M w)
    (Δ : List FOFormula) : Prop :=
  ∃ φ ∈ Δ, FOForce M w σ φ

-- ────────────────────────────────────────────────────────────────
-- Monotonicity
-- ────────────────────────────────────────────────────────────────

/-- Term evaluation commutes with the domain embedding: evaluating a
term at `u` and embedding the result into `v` is the same as evaluating
at `v` under the lifted assignment. -/
theorem evalTerm_lift {M : FOKripkeModel} {u v : M.W} (h : M.le u v)
    (σ : FOAssignment M u) :
    ∀ t : FOTerm, M.embed h (evalTerm M u σ t) = evalTerm M v (σ.lift h) t
  | .var _ => by simp only [evalTerm, FOAssignment.lift]
  | .func f ts => by
    simp only [evalTerm, M.funInterpMono h, List.map_map]
    exact congrArg (M.funInterp v f)
      (List.map_congr_left fun t _ => evalTerm_lift h σ t)
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_ ∈ ts›
  simp only [FOTerm.func.sizeOf_spec]
  omega

/-- List-of-terms version of `evalTerm_lift`. -/
theorem evalTerms_lift {M : FOKripkeModel} {u v : M.W} (h : M.le u v)
    (σ : FOAssignment M u) (ts : List FOTerm) :
    (evalTerms M u σ ts).map (M.embed h) = evalTerms M v (σ.lift h) ts := by
  simp only [evalTerms, List.map_map]
  exact List.map_congr_left fun t _ => evalTerm_lift h σ t

/-- Lifting twice equals lifting along the composed edge. -/
theorem FOAssignment.lift_lift {M : FOKripkeModel} {u v w : M.W}
    (huv : M.le u v) (hvw : M.le v w) (σ : FOAssignment M u) :
    (σ.lift huv).lift hvw = σ.lift (M.trans huv hvw) :=
  funext fun n => M.embed_trans huv hvw (σ n)

/-- Lifting commutes with updating: updating then lifting is the same
as lifting then updating with the embedded element. -/
theorem FOAssignment.lift_update {M : FOKripkeModel} {u v : M.W}
    (h : M.le u v) (σ : FOAssignment M u) (x : Nat) (d : M.D u) :
    (σ.update x d).lift h = (σ.lift h).update x (M.embed h d) := by
  funext n
  simp only [FOAssignment.lift, FOAssignment.update]
  split <;> rfl

/-- Monotonicity (heredity) of forcing: if `u ≤ v` and `u` forces `φ`
under `σ`, then `v` forces `φ` under the lifted assignment `σ.lift h`.

The proof is by structural induction on `φ`, using `evalTerms_lift`
for the atomic case and `lift_lift` to compose accessibility edges in
the `imp` and `forall_` cases. -/
theorem FOForce.mono {M : FOKripkeModel} {u v : M.W} (huv : M.le u v)
    (σ : FOAssignment M u) :
    ∀ φ : FOFormula, FOForce M u σ φ → FOForce M v (σ.lift huv) φ := by
  intro φ
  induction φ generalizing u v huv σ with
  | rel n ts =>
    intro hval
    have := M.valMono huv n (evalTerms M u σ ts) hval
    rwa [evalTerms_lift] at this
  | falsum =>
    intro h
    exact h
  | and φ ψ ihφ ihψ =>
    intro ⟨h1, h2⟩
    exact ⟨ihφ huv σ h1, ihψ huv σ h2⟩
  | or φ ψ ihφ ihψ =>
    intro h
    cases h with
    | inl h1 => exact Or.inl (ihφ huv σ h1)
    | inr h2 => exact Or.inr (ihψ huv σ h2)
  | imp φ ψ ihφ ihψ =>
    intro himp w' hvw' hφ
    rw [FOAssignment.lift_lift] at hφ ⊢
    exact himp w' (M.trans huv hvw') hφ
  | forall_ x φ ihφ =>
    intro hall w' hvw' d
    rw [FOAssignment.lift_lift]
    exact hall w' (M.trans huv hvw') d
  | exists_ x φ ihφ =>
    intro ⟨d, hd⟩
    refine ⟨M.embed huv d, ?_⟩
    rw [← FOAssignment.lift_update]
    exact ihφ huv (σ.update x d) hd

end HypersequentCalculus
