import Mathlib

/-!
# Is every weakly 1-dimensional space embeddable in the plane?

Source: https://mathoverflow.net/questions/446994
Credit: @bufoproover

A separable metric space X of dimension exactly 1 is weakly 1-dimensional
if its dimensional kernel Λ(X), the set of points at which X is
1-dimensional, has a basis of clopen sets in its subspace topology.

Dimension means small inductive dimension. Dimension exactly 1 means
that X has a basis of open sets whose frontiers have clopen bases in
their subspace topologies, but X itself does not have a clopen basis.
The empty frontier is allowed. In a space of dimension exactly 1, X is
1-dimensional at x precisely when some open neighborhood of x contains
no clopen neighborhood of x in X.

Does every weakly 1-dimensional space embed into the plane? The proposed
answer is yes. An embedding means a homeomorphism onto its image in
ℝ × ℝ with the product topology; the image need not be closed.

The source notes that every 1-dimensional separable metric space embeds
in ℝ³, and that for the plane it suffices to consider the universal weakly
1-dimensional space E constructed by Jan van Mill and Roman Pol in
*Note on Weakly n-Dimensional Spaces*, Monatshefte für Mathematik 132
(2001), 25–33. Their construction uses the hyperspace of the Hilbert cube.
-/

namespace OMA.S_mo_446994

open TopologicalSpace

def hasClopenBasis (X : Type*) [TopologicalSpace X] : Prop :=
  IsTopologicalBasis {U : Set X | IsClopen U}

def dimensionalKernel (X : Type*) [TopologicalSpace X] : Set X :=
  {x | ¬ (∀ U : Set X, IsOpen U → x ∈ U →
    ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ U)}

theorem main :
    ∀ (X : Type*) [MetricSpace X] [SeparableSpace X],
      IsTopologicalBasis {U : Set X | IsOpen U ∧ hasClopenBasis (↥(frontier U))} →
      ¬ hasClopenBasis X →
      hasClopenBasis (↥(dimensionalKernel X)) →
      ∃ f : X → ℝ × ℝ, Topology.IsEmbedding f := by
  sorry

end OMA.S_mo_446994
