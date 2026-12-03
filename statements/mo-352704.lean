import Mathlib

/-!
# Equality of topologies on the space of positive Radon measures

Source: https://mathoverflow.net/questions/352704
Credit: @bufoproover

Let X be a locally compact Hausdorff space, and let C₀(X) be the Banach space
of real-valued continuous functions vanishing at infinity, with the supremum
norm. Let M(X) be its continuous dual, representing the finite Radon measures.
The positive finite Radon measures M⁺(X) are the functionals μ such that
μ(f) ≥ 0 for every pointwise nonnegative f in C₀(X).

On M(X), let w* be the weak-star topology relative to C₀(X), and let τ be the
topology of uniform convergence on norm-compact subsets of C₀(X). The source
notes that w* is coarser than τ and that τ also coincides with the topology of
uniform convergence on the terms of norm-null sequences.

Do w* and τ coincide on M⁺(X)? The statement asserts that they do: for every
net of positive finite Radon measures and every positive finite Radon measure
μ, pointwise convergence to μ on C₀(X) is equivalent to uniform convergence
to μ on every norm-compact subset of C₀(X). Nets are indexed by arbitrary
nonempty directed preorders and converge along their tail filters. In the
sequence formulation given by the source, the forward implication asks that
the supremum over n ∈ ℕ of |(μᵢ − μ)(fₙ)| tend to zero for every sequence of
pointwise nonnegative functions fₙ in C₀(X) with ‖fₙ‖ tending to zero. No
countability assumption is imposed on X.
-/

namespace OMA.S_mo_352704

open Filter

def IsPositive {X : Type*} [TopologicalSpace X]
    (μ : StrongDual ℝ (ZeroAtInftyContinuousMap X ℝ)) : Prop :=
  ∀ f : ZeroAtInftyContinuousMap X ℝ, (∀ x : X, 0 ≤ f x) → 0 ≤ μ f

theorem main : ∀ {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (μs : ι → StrongDual ℝ (ZeroAtInftyContinuousMap X ℝ))
    (μ : StrongDual ℝ (ZeroAtInftyContinuousMap X ℝ)),
    (∀ i, IsPositive (μs i)) → IsPositive μ →
    ((∀ f : ZeroAtInftyContinuousMap X ℝ,
        Tendsto (fun i => μs i f) atTop (nhds (μ f))) ↔
      (∀ K : Set (ZeroAtInftyContinuousMap X ℝ), IsCompact K →
        TendstoUniformlyOn (fun i f => μs i f) (fun f => μ f) atTop K)) := by
  sorry

end OMA.S_mo_352704
