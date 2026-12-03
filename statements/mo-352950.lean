import Mathlib

/-!
# Approximative extension of the autohomeomorphism of the complement of the trivial knot?

Source: https://mathoverflow.net/questions/352950
Credit: @bufoproover

Let S¹ be the unit circle in ℝ³, taken in the plane where coordinate 2
is zero, with coordinates indexed by 0, 1, and 2. Suppose h is a
homeomorphism from ℝ³ ∖ S¹ onto itself, with the subspace topology.
Although h need not extend across S¹, the question asks whether, for every
real ε > 0, there is a homeomorphism H from ℝ³ onto itself such that
H(x) = h(x) at every point whose Euclidean distance from S¹ is strictly
greater than ε. Distance to S¹ is the infimum of the distances to its
points. Equality is in ℝ³, and no agreement is required at distance at
most ε.
-/

namespace OMA.S_mo_352950

abbrev R3 := EuclideanSpace ℝ (Fin 3)

def unitCircle : Set R3 :=
  {x | x.ofLp 2 = 0 ∧ (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 = 1}

theorem main :
    ∀ (h : ↥(unitCircleᶜ) ≃ₜ ↥(unitCircleᶜ)) (ε : ℝ), 0 < ε →
      ∃ H : R3 ≃ₜ R3, ∀ x : ↥(unitCircleᶜ),
        ε < Metric.infDist x.val unitCircle → H x.val = (h x).val := by
  sorry

end OMA.S_mo_352950
