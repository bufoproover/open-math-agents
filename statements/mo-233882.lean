import Mathlib

/-!
# Distance to the level sets of an almost linear function

Source: https://mathoverflow.net/questions/233882
Credit: @bufoproover

Fix a dimension `n : ℕ`. For every real ε > 0 there is a real η > 0 such that
if `u : B(0, 2) → ℝ` is smooth and
* the integral of `|‖∇u‖² - 1|` over `B(0, 2)` is at most η, and
* the integral of `‖Hess u‖²` over `B(0, 2)` is at most η,

then the set of ordered pairs `(x, y)` in `B(0, 1) × B(0, 1)` for which
`||u(y) - u(x)| - d(y, {u = u(x)})| > ε` has measure strictly less than ε.

The balls are open Euclidean balls in `ℝⁿ`, with coordinates indexed by `Fin n`.
The radius `R` in the source definition of the level set is taken to be 2:
the distance is the infimum of the Euclidean distances from `y` to points
`z ∈ B(0, 2)` with `u(z) = u(x)`. This level set contains `x`.
The function is represented on the ambient space, but smoothness and derivatives
are taken on the domain ball, and values outside it play no role. The gradient
norm is the operator norm of the first Fréchet derivative, and the Hessian norm
is the Frobenius norm of the second Fréchet derivative in the standard orthonormal
basis. The integrals are nonnegative Lebesgue integrals and the pairs are
measured by unnormalized product Lebesgue measure.
-/

namespace OMA.S_mo_233882

open MeasureTheory
open scoped ContDiff Matrix.Norms.Frobenius

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def hessianMatrix {n : ℕ} (u : Point n → ℝ)
    (s : Set (Point n)) (x : Point n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    iteratedFDerivWithin ℝ 2 u s x
      ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]

theorem main :
    ∀ n : ℕ,
      let B₁ : Set (Point n) := Metric.ball 0 1
      let B₂ : Set (Point n) := Metric.ball 0 2
      ∀ ε : ℝ, 0 < ε →
        ∃ η : ℝ, 0 < η ∧
          ∀ u : Point n → ℝ,
            ContDiffOn ℝ ∞ u B₂ →
            lintegral (volume.restrict B₂)
              (fun x => ENNReal.ofReal (abs (‖fderivWithin ℝ u B₂ x‖ ^ 2 - 1))) ≤
                ENNReal.ofReal η →
            lintegral (volume.restrict B₂)
              (fun x => ENNReal.ofReal (‖hessianMatrix u B₂ x‖ ^ 2)) ≤
                ENNReal.ofReal η →
            volume {p : Point n × Point n |
              p.1 ∈ B₁ ∧ p.2 ∈ B₁ ∧
                ε < abs (abs (u p.2 - u p.1) -
                  Metric.infDist p.2 {z | z ∈ B₂ ∧ u z = u p.1})} <
              ENNReal.ofReal ε := by
  sorry

end OMA.S_mo_233882
