/-
Kripke semantics for intuitionistic propositional logic, ported from
the verified prototypes `research/hyperseq-lean/lean/Kripke_remark35.lean`
(§5, `Force`/`Force.mono`) and `research/hyperseq-lean/lean/GD_soundness_1.lean`
(§6, `ValidAt`/`HValid`) to the module layout of this library.

A `KripkeModel` is a preordered set of "worlds" (information states)
equipped with a monotone valuation of atoms; `Force M w φ` reads
"`w` forces `φ`", with the implication clause quantifying over all
future worlds, as usual for intuitionistic Kripke semantics.
-/

import HypersequentCalculus.Basic

namespace HypersequentCalculus

/-- A Kripke model for intuitionistic propositional logic: a preorder
`(W, le)` of "worlds" together with a valuation `val` of atoms that is
monotone along `le` (information about atoms is never lost as the
world increases). -/
structure KripkeModel : Type 1 where
  /-- The type of worlds. -/
  W : Type
  /-- The accessibility preorder `u ≤ v` ("`v` extends the information
  of `u`"). -/
  le : W → W → Prop
  /-- `le` is reflexive. -/
  refl : ∀ w, le w w
  /-- `le` is transitive. -/
  trans : ∀ {u v w}, le u v → le v w → le u w
  /-- The valuation of atoms at each world. -/
  val : W → Nat → Prop
  /-- The valuation is monotone: once an atom is forced, it stays
  forced at every later world. -/
  mono : ∀ {u v n}, le u v → val u n → val v n

/-- The forcing relation `w ⊩ φ`, defined by recursion on `φ`.

Only the implication clause quantifies over other worlds: `w` forces
`φ ⇨ ψ` iff every accessible `v ≥ w` that forces `φ` also forces `ψ`.
This is the clause responsible for the "hereditary" character of
intuitionistic validity. -/
def Force (M : KripkeModel) : M.W → Formula → Prop
  | w, .atom n  => M.val w n
  | _, .falsum  => False
  | w, .and φ ψ => Force M w φ ∧ Force M w ψ
  | w, .or φ ψ  => Force M w φ ∨ Force M w ψ
  | w, .imp φ ψ => ∀ v, M.le w v → Force M v φ → Force M v ψ

/-- Monotonicity (heredity) of forcing: if `u ≤ v` and `u` forces `φ`,
then `v` forces `φ` as well, for every formula `φ`.

Proved by structural induction on `φ`. The implication case needs no
induction hypothesis at all — it is discharged by transitivity of
`le` alone, since the definition of `Force` for `imp` already
quantifies over *all* future worlds of its own accessibility point. -/
theorem Force.mono {M : KripkeModel} {u v : M.W} (huv : M.le u v) :
    ∀ φ : Formula, Force M u φ → Force M v φ := by
  intro φ
  induction φ with
  | atom n => exact fun h => M.mono huv h
  | falsum => exact fun h => h.elim
  | and φ ψ ihφ ihψ => exact fun h => ⟨ihφ h.1, ihψ h.2⟩
  | or φ ψ ihφ ihψ =>
      exact fun h => h.elim (fun h₁ => Or.inl (ihφ h₁)) (fun h₂ => Or.inr (ihψ h₂))
  | imp φ ψ _ _ =>
      exact fun h x hvx hφ => h x (M.trans huv hvx) hφ

/-- `w` forces every formula in the antecedent list `Γ`. -/
def ForceAll (M : KripkeModel) (w : M.W) (Γ : List Formula) : Prop :=
  ∀ φ ∈ Γ, Force M w φ

/-- `w` forces some formula in the succedent list `Δ`. -/
def ForceSome (M : KripkeModel) (w : M.W) (Δ : List Formula) : Prop :=
  ∃ φ ∈ Δ, Force M w φ

/-- Monotonicity of `ForceAll`: if `u ≤ v` and `u` forces every
formula of `Γ`, then so does `v`. -/
theorem ForceAll.mono {M : KripkeModel} {u v : M.W} (huv : M.le u v)
    {Γ : List Formula} (h : ForceAll M u Γ) : ForceAll M v Γ :=
  fun φ hφ => Force.mono huv φ (h φ hφ)

/-- Monotonicity of `ForceSome`: if `u ≤ v` and `u` forces some
formula of `Δ`, then so does `v`. -/
theorem ForceSome.mono {M : KripkeModel} {u v : M.W} (huv : M.le u v)
    {Δ : List Formula} (h : ForceSome M u Δ) : ForceSome M v Δ :=
  let ⟨φ, hφ, hforce⟩ := h
  ⟨φ, hφ, Force.mono huv φ hforce⟩

/-- Validity of a sequent `S = Γ ⟹ Δ` in a model `M`: at every world,
forcing the whole antecedent `Γ` entails forcing some formula of the
succedent `Δ`. This is the Kripke reading of `⋀Γ → ⋁Δ` used for the
soundness of the plain (non-hypersequent) calculus `LJ0`. -/
def SeqValid (M : KripkeModel) (S : Sequent) : Prop :=
  ∀ w : M.W, ForceAll M w S.ante → ForceSome M w S.succ

/-- Validity of a sequent `S` *at* a world `w`: not just at `w` itself,
but at every world `v` accessible from `w`.

This extra `∀ v, M.le w v → …` quantification (absent from `SeqValid`)
is exactly what is needed to state and prove the soundness of the
hypersequent rule `impR⁰` (`→`-introduction on the right) for
hypersequents with a nonempty side context `G`: the induction
hypothesis for the premise `(φ :: Γ ⟹ [ψ]) :: G` must be usable not
only at the current world `w`, but at every world `u` reached along
the way while verifying the implication clause of `Force` for
`φ ⇨ ψ`, i.e. at every `u` with `w ≤ v ≤ u` for some intermediate `v`.
`ValidAt` packages exactly this "valid from `w` onward" reading, so
that `Force.mono`/`trans` can bridge the two accessibility steps. -/
def ValidAt (M : KripkeModel) (w : M.W) (S : Sequent) : Prop :=
  ∀ v, M.le w v → ForceAll M v S.ante → ForceSome M v S.succ

/-- Validity of a hypersequent `G = Γ₁ ⟹ Δ₁ | ⋯ | Γₙ ⟹ Δₙ`: at every
world `w`, some component `S ∈ G` is valid at `w` (in the sense of
`ValidAt`). This is the direct formalisation of the disjunctive
translation `⋁ᵢ (⋀Γᵢ → ⋁Δᵢ)` used for the soundness of hypersequent
calculi such as `HLJ0` and `HLJ0rs`. -/
def HValid (M : KripkeModel) (G : Hypersequent) : Prop :=
  ∀ w : M.W, ∃ S ∈ G, ValidAt M w S

end HypersequentCalculus
