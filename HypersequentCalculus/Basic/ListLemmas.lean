/-
Auxiliary lemmas about `List α` used throughout the development
(e.g. for the structural rules of exchange, weakening, and
contraction on sequents and hypersequents).

These lemmas are stated for an arbitrary type `α` (in practice `α` will
be instantiated to `Formula` or `Sequent`) and an arbitrary predicate
`pr : α → Prop` (in practice `pr` will be "is derivable" or "is
Kripke-valid"), so that the same combinators can be reused both for the
propositional development and for any later first-order variant without
re-proving the underlying list-shuffling argument each time.

Only core `List` API (`List.mem_append`, `List.mem_cons`,
`List.Mem.head`, `List.Mem.tail`) is used, so this file has no
dependency on Mathlib.
-/

namespace HypersequentCalculus

universe u

variable {α : Type u} {pr : α → Prop}

/-- Swapping two adjacent elements of a list preserves membership.

If `x` occurs in `l₁ ++ a :: b :: l₂`, then `x` occurs in
`l₁ ++ b :: a :: l₂` as well: `x` is either in `l₁`, equal to `a`,
equal to `b`, or in `l₂`, and in every case it survives the swap of
`a` and `b`. This is the membership-level statement underlying the
exchange rule on sequents/hypersequents. -/
theorem mem_swap {l₁ l₂ : List α} {a b x : α}
    (h : x ∈ l₁ ++ a :: b :: l₂) : x ∈ l₁ ++ b :: a :: l₂ := by
  rcases List.mem_append.mp h with hl₁ | hab
  · exact List.mem_append.mpr (Or.inl hl₁)
  · rcases List.mem_cons.mp hab with hxa | hb
    · subst hxa
      exact List.mem_append.mpr (Or.inr (List.Mem.tail _ (List.Mem.head _)))
    · rcases List.mem_cons.mp hb with hxb | hl₂
      · subst hxb
        exact List.mem_append.mpr (Or.inr (List.Mem.head _))
      · exact List.mem_append.mpr
          (Or.inr (List.Mem.tail _ (List.Mem.tail _ hl₂)))

/-- Contracting a duplicated head element preserves an "exists a
witness satisfying `pr`" statement.

If some element of `a :: a :: l` (the two leading copies of `a`,
followed by the tail `l`) satisfies `pr`, then some element of the
contracted list `a :: l` satisfies `pr`: a witness equal to either
copy of `a` becomes a witness for the single remaining `a`, and a
witness in `l` is carried over unchanged. This is the existence-level
statement underlying the contraction rule on sequents/hypersequents. -/
theorem existsMem_contract {a : α} {l : List α} :
    (∃ x ∈ a :: a :: l, pr x) → ∃ x ∈ a :: l, pr x := by
  rintro ⟨x, hx, hpx⟩
  rcases List.mem_cons.mp hx with hxa | hx'
  · exact ⟨a, List.Mem.head _, hxa ▸ hpx⟩
  · rcases List.mem_cons.mp hx' with hxa | hxl
    · exact ⟨a, List.Mem.head _, hxa ▸ hpx⟩
    · exact ⟨x, List.Mem.tail _ hxl, hpx⟩

/-- Lifting a predicate-preserving witness through a single-premise
rule `P → C`.

Given a rule `rule : pr P → pr C` and a witness that some element of
`P :: G` satisfies `pr`, produce a witness that some element of
`C :: G` satisfies `pr`. The witness is found either:

* as the head `P`, in which case `rule` turns it into a witness `C`
  for the new head (this is the rule's own action on its premise), or
* somewhere in the bystander context `G`, in which case the very same
  witness is reused unchanged (the tail `G` is untouched by the rule).

This is the standard "single-premise induction step" pattern used
throughout the soundness/completeness proofs for the hypersequent
calculus: the interesting case is the head, everything else is
inherited. -/
theorem liftHeadP {P C : α} {G : List α}
    (rule : pr P → pr C) :
    (∃ S ∈ P :: G, pr S) → (∃ S ∈ C :: G, pr S) := by
  rintro ⟨S, hS, hpS⟩
  rcases List.mem_cons.mp hS with hSP | hSG
  · exact ⟨C, List.Mem.head _, rule (hSP ▸ hpS)⟩
  · exact ⟨S, List.Mem.tail _ hSG, hpS⟩

/-- Lifting predicate-preserving witnesses through a two-premise rule
`P₁ → P₂ → C`.

Given a rule `rule : pr P₁ → pr P₂ → pr C` together with a witness
for `P₁ :: G` and a witness for `P₂ :: G`, produce a witness for
`C :: G`. The proof case-splits on where each of the two incoming
witnesses lives:

* **Case i (bystander)**: if *either* witness lies in the shared
  context `G` rather than at the head, that witness is itself already
  a witness for `C :: G` (the tail is unaffected by the rule), so it
  is returned directly without touching `rule` at all.
* **Case ii (rule's own action)**: only when *both* witnesses are
  found at the heads `P₁` and `P₂` does the rule actually have to
  fire; `rule` combines them into a witness `C` for the new head.

This mirrors the two-premise induction step recurring in the
hypersequent calculus (e.g. for binary logical/structural rules): the
"boring" case where a bystander formula already does the job is
handled uniformly for either premise, and the "rule" case is isolated
to the single situation where both premises are exercised at once. -/
theorem liftHead₂P {P₁ P₂ C : α} {G : List α}
    (rule : pr P₁ → pr P₂ → pr C) :
    (∃ S ∈ P₁ :: G, pr S) → (∃ S ∈ P₂ :: G, pr S) →
    (∃ S ∈ C :: G, pr S) := by
  rintro ⟨S₁, hS₁, hpS₁⟩ ⟨S₂, hS₂, hpS₂⟩
  rcases List.mem_cons.mp hS₁ with hS₁P | hS₁G
  · rcases List.mem_cons.mp hS₂ with hS₂P | hS₂G
    · -- Case ii: both witnesses are the rule's own premises.
      exact ⟨C, List.Mem.head _, rule (hS₁P ▸ hpS₁) (hS₂P ▸ hpS₂)⟩
    · -- Case i: the second witness is a bystander in `G`.
      exact ⟨S₂, List.Mem.tail _ hS₂G, hpS₂⟩
  · -- Case i: the first witness is a bystander in `G`.
    exact ⟨S₁, List.Mem.tail _ hS₁G, hpS₁⟩

end HypersequentCalculus
