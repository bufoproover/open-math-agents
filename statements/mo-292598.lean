import Mathlib

/-!
# recursively convex plane curves

Source: https://mathoverflow.net/questions/292598
Credit: @bufoproover

Identify the plane with ℂ. Let u be a closed smooth curve on [0, 2π],
with its 2π-periodic extension smooth on ℝ. Require u(0) = 1 and
u(t + π) = −u(t) for every real t.

The formal question asks whether the trace of u is an ellipse if, for
every natural number n and every real t, the determinant of the nth
and (n + 1)st derivatives at t, in that order, is strictly positive.
Order zero means u itself, and derivatives are taken on the periodic
extension. For complex vectors z and w, the determinant is the imaginary
part of the product of the conjugate of z with w.

The conclusion means that the image of [0, 2π], including both endpoints,
is exactly the image of the unit circle under an invertible real affine
map. It does not prescribe a parametrization. This is the affirmative
form of the determinant question, with no separate convexity or
simplicity hypothesis.
-/

namespace OMA.S_mo_292598

open scoped ContDiff

theorem main : ∀ (u : ℝ → ℂ),
    ContDiff ℝ ∞ u →
    Function.Periodic u (2 * Real.pi) →
    u 0 = 1 →
    Function.Antiperiodic u Real.pi →
    (∀ (n : ℕ) (t : ℝ),
      0 < (star (iteratedDeriv n u t) * iteratedDeriv (n + 1) u t).im) →
    ∃ A : AffineEquiv ℝ ℂ ℂ,
      Set.image u (Set.Icc 0 (2 * Real.pi)) =
        Set.image (fun z : ℂ => A z) (Metric.sphere (0 : ℂ) 1) := by
  sorry

end OMA.S_mo_292598
