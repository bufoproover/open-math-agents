import Mathlib

/-!
# Properties of the solution of the heat equation

Source: https://mathoverflow.net/questions/223745
Credit: @bufoproover

Let u₀ be a nonnegative, smooth, compactly supported real function on ℝ².
Consider the standard solution u of the heat equation ∂ₜu − Δu = 0 for
t > 0 with u(x, 0) = u₀(x). At positive real times, u(x, t) is given by
integrating exp(−‖x − y‖² / (4t)) u₀(y) over y and multiplying by
1 / (4πt). The Lean definition extends u by u₀ at nonpositive times.
The problem uses the time derivative only at positive times.

Fix a smooth, compactly supported real function a on ℝ² satisfying
∫ a = 0 and ∫ a u₀ = C = ∫ a² for a real constant C > 0.
All spatial integrals are over the entire Euclidean plane with Lebesgue
measure, and the norm in the heat kernel is the Euclidean norm.

For t > 0, set f(t) = ∫ (u(x, t) − u₀(x)) ∂ₜu(x, t) dx
− ∫ ∂ₜu(x, t) a(x) dx. If t₀ > 0 and f(t₀) = 0, prove that f(t) < 0
for every 0 < t < t₀ and f(t) > 0 for every t > t₀. Under the
positive-zero assumption, the source also expects f(t) to tend to zero
as t tends to positive infinity.

The source asks for a sufficient condition on u₀, with a fixed, for
the existence of a positive zero, rather than assuming u₀ is constant.
The condition supplied here is ∫ a(x) Δu₀(x) dx > 0, where Δ is the
sum of the two spatial second partial derivatives.
-/

namespace OMA.S_mo_223745

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def heatSolution (u₀ : Plane → ℝ) (x : Plane) (t : ℝ) : ℝ :=
  if 0 < t then
    (1 / (4 * Real.pi * t)) *
      (∫ y, Real.exp (-(‖x - y‖ ^ 2 / (4 * t))) * u₀ y ∂volume)
  else u₀ x

noncomputable def heatFunctional (u₀ a : Plane → ℝ) (t : ℝ) : ℝ :=
  let ut (x : Plane) := deriv (heatSolution u₀ x) t
  (∫ x, (heatSolution u₀ x t - u₀ x) * ut x ∂volume) -
    (∫ x, ut x * a x ∂volume)

theorem main : ∀ (u₀ a : Plane → ℝ) (C : ℝ),
    ContDiff ℝ ∞ u₀ →
    HasCompactSupport u₀ →
    (∀ x, 0 ≤ u₀ x) →
    ContDiff ℝ ∞ a →
    HasCompactSupport a →
    0 < C →
    (∫ x, a x ∂volume) = 0 →
    (∫ x, a x * u₀ x ∂volume) = C →
    C = (∫ x, a x ^ 2 ∂volume) →
    let f := heatFunctional u₀ a
    (∀ t₀ : ℝ, 0 < t₀ → f t₀ = 0 →
      (∀ t : ℝ, 0 < t → t < t₀ → f t < 0) ∧
      (∀ t : ℝ, t₀ < t → 0 < f t) ∧
      Tendsto f atTop (nhds 0)) ∧
    (0 < (∫ x, a x * Laplacian.laplacian u₀ x ∂volume) →
      ∃ t₀ : ℝ, 0 < t₀ ∧ f t₀ = 0) := by
  sorry

end OMA.S_mo_223745
