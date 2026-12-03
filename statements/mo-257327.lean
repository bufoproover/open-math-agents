import Mathlib

/-!
# Question on this extension of abelian topological groups

Source: https://mathoverflow.net/questions/257327
Credit: @bufoproover

Let G be a Hausdorff abelian topological group and N a closed subgroup.
Suppose N, with the subspace topology, is isomorphic as a topological group
to the additive group ℝ with its usual topology, and G/N, with the quotient
topology, is isomorphic as a topological group to ℝ^ω. Here ℝ^ω is the
product of copies of ℝ indexed by all natural numbers starting at zero,
with pointwise addition and the product topology.

Must G also be isomorphic as a topological group to ℝ^ω? The statement
asserts that it is. Each topological group isomorphism is an additive
equivalence that is continuous in both directions.
-/

namespace OMA.S_mo_257327

theorem main :
    ∀ (G : Type*) [AddCommGroup G] [TopologicalSpace G]
      [IsTopologicalAddGroup G] [T2Space G] (N : AddSubgroup G),
      IsClosed (N : Set G) →
      Nonempty (ContinuousAddEquiv ↥N ℝ) →
      Nonempty (ContinuousAddEquiv (G ⧸ N) (ℕ → ℝ)) →
      Nonempty (ContinuousAddEquiv G (ℕ → ℝ)) := by
  sorry

end OMA.S_mo_257327
