import Mathlib

/-!
# Fixed point set with non-empty interior

Source: https://mathoverflow.net/questions/302412
Credit: @bufoproover

Let G be an infinite compact separable Hausdorff metric group, and let H be a
closed subgroup. Give G/H the quotient topology on the left cosets gH, with G
acting by left multiplication. Assume this action is effective: the only
closed normal subgroup of G contained in H is the trivial subgroup.

For each closed subgroup K of G, its fixed point set in G/H is the closed set
of cosets fixed by every element of K. The question is when this set has
nonempty interior for K other than the trivial subgroup. The source allows
G/H to be assumed connected and discusses the Lie group case; the general
criterion below imposes neither restriction.

The criterion is that the fixed point set contain the entire orbit of some
coset x under some open normal subgroup U of G. That is, every element of K
must fix u • x for every u in U. The bottom subgroup denotes the subgroup
consisting only of the identity.
-/

namespace OMA.S_mo_302412

theorem main : (G : Type*) → [Group G] → [MetricSpace G] → [IsTopologicalGroup G] →
    [CompactSpace G] → [TopologicalSpace.SeparableSpace G] → [Infinite G] →
    (H : Subgroup G) → IsClosed (H : Set G) →
    (∀ N : Subgroup G, N.Normal → IsClosed (N : Set G) → N ≤ H → N = ⊥) →
    (K : Subgroup G) → IsClosed (K : Set G) → K ≠ ⊥ →
    ((interior (MulAction.fixedPoints (↥K) (G ⧸ H))).Nonempty ↔
      ∃ (U : OpenSubgroup G) (x : G ⧸ H),
        U.toSubgroup.Normal ∧
          MulAction.orbit (↥(U.toSubgroup)) x ⊆ MulAction.fixedPoints (↥K) (G ⧸ H)) := by
  sorry

end OMA.S_mo_302412
