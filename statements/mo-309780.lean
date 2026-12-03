import Mathlib

/-!
# Irreducible separators of compact manifolds

Source: https://mathoverflow.net/questions/309780
Credit: @bufoproover

A separator of a topological space X is a closed subset S whose complement
is disconnected. Here disconnected means that the complement is the disjoint
union of two nonempty relatively open sets, so an empty complement does not
count. A separator S is irreducible if every closed separator of X contained
in S is equal to S.

Let X be a nonempty compact connected Hausdorff topological n-manifold
without boundary, with n any natural number, including zero. The charts
take values in open subsets of Euclidean n-space, with coordinates indexed
by `Fin n`. No smoothness is assumed.

1. Must every closed separator of X contain a closed irreducible separator?
2. Must every irreducible separator have finitely many connected components
   in its subspace topology?

The statement asserts both affirmative answers. The source discusses first
homology as motivation for the second question, not as an extra hypothesis.
-/

namespace OMA.S_mo_309780

def IsSeparator {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  IsClosed S ∧ ¬ IsPreconnected Sᶜ

def IsIrreducibleSeparator {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  Minimal IsSeparator S

theorem main :
    ∀ (n : ℕ) (X : Type*) [TopologicalSpace X] [T2Space X]
      [CompactSpace X] [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X],
      (∀ S : Set X, IsSeparator S → ∃ C : Set X, C ⊆ S ∧ IsIrreducibleSeparator C) ∧
      (∀ S : Set X, IsIrreducibleSeparator S → Finite (ConnectedComponents ↥S)) := by
  sorry

end OMA.S_mo_309780
