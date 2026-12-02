import Mathlib

/-!
# Are planar Lipschitz curves countable unions of graphs?

Source: https://mathoverflow.net/questions/150100
Credit: @bufoproover

Let γ : [0, 1] → ℝ² be Lipschitz, where the closed real interval has its
inherited metric and the plane has its Euclidean metric. Do there exist
Borel (or Suslin) subsets Aᵢ of the plane and vectors vᵢ in the plane,
indexed by all natural numbers starting at zero, such that the union of
the Aᵢ is exactly the image of γ and, for every i, the projection
x ↦ x · vᵢ is injective on Aᵢ?

Borel refers to the Euclidean topology, and Suslin means analytic.
The pieces may overlap or be empty. The vectors may vary with i and have
no normalization or nonzero requirement. The union must cover every point
of the image, not just up to a set of one-dimensional Hausdorff measure zero.
-/

namespace OMA.S_mo_150100

def Claim : Prop :=
    ∀ γ : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2),
      (∃ K : NNReal, LipschitzWith K γ) →
      ∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin 2)))
        (v : ℕ → EuclideanSpace ℝ (Fin 2)),
        Set.range γ = (⋃ i, A i) ∧
          ∀ i, (@MeasurableSet _ (borel _) (A i) ∨ MeasureTheory.AnalyticSet (A i)) ∧
            Set.InjOn (fun x => @Inner.inner ℝ (EuclideanSpace ℝ (Fin 2)) _ x (v i))
              (A i)


theorem main : Claim := by
  sorry

end OMA.S_mo_150100
