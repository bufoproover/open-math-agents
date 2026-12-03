import Mathlib

/-!
# density of distance between points in unit circles

Source: https://mathoverflow.net/questions/223289
Credit: @bufoproover

Let `a` and `b` be two points in the Euclidean plane. Choose `c` uniformly
from the circle of radius `r` centered at `a` and `d` uniformly from the
circle of the same radius centered at `b`. What is the density of the
Euclidean distance `X` between `c` and `d`, and is it hard to compute?
The questioner already knows the case `a = b` and clarified that the
samples come from the interiors, not the boundaries.

Take `r > 0` and allow all pairs of centers, including coincident centers.
Uniformity means normalized planar Lebesgue measure on each open disk.
The two choices are independent, so their joint law is the product measure.

Write `h = dist a b` and let `L(s)` be the overlap area of two radius-`r`
disks at separation `s`. For `0 ≤ s ≤ 2r`, this is
`2r² arccos(s / (2r)) - (s / 2) sqrt(4r² - s²)`; set it to zero outside
that range. For `x > 0`, the density is `x / (πr²)²` times the integral of
`L(sqrt(x² + h² - 2xh cos θ))` over `θ` from `0` to `2π` in radians.
Set the density to zero for `x ≤ 0`, fixing its value at zero.
The statement identifies the law of `X` with real Lebesgue measure
weighted by this density.
-/

namespace OMA.S_mo_223289

open MeasureTheory intervalIntegral

noncomputable def diskOverlap (r s : ℝ) : ℝ :=
  if 0 ≤ s ∧ s ≤ 2 * r then
    2 * r ^ 2 * Real.arccos (s / (2 * r)) -
      (s / 2) * Real.sqrt (4 * r ^ 2 - s ^ 2)
  else 0

noncomputable def distanceDensity (r h x : ℝ) : ENNReal :=
  if 0 < x then
    ENNReal.ofReal
      ((x / (Real.pi * r ^ 2) ^ 2) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          diskOverlap r (Real.sqrt (x ^ 2 + h ^ 2 - 2 * x * h * Real.cos θ))))
  else 0

theorem main :
    ∀ (a b : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r →
      Measure.map
        (fun (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) =>
          dist p.1 p.2)
        (Measure.prod (ProbabilityTheory.cond volume (Metric.ball a r))
          (ProbabilityTheory.cond volume (Metric.ball b r))) =
        (volume : Measure ℝ).withDensity (distanceDensity r (dist a b)) := by
  sorry

end OMA.S_mo_223289
