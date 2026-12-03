import Mathlib

/-!
# Modified variational formulation of heat equation

Source: https://mathoverflow.net/questions/363229
Credit: @bufoproover

The source starts with the least-squares formulation of the heat equation:
minimize the spacetime integral of ‖uₜ − Δu‖² subject to the prescribed
boundary conditions. It then asks whether the minimizer of the modified
problem can be described explicitly, or failing that by a power series.

For a natural-number dimension n, with Euclidean coordinates indexed by
Fin n, fix a time-independent real-valued C² function f on ℝⁿ. Minimize
the integral of ‖uₜ(t,x) − Δₓu(t,x)‖² + ‖f(x) − u(t,x)‖² over all
positive times and all of ℝⁿ, among real-valued C^{1,2} functions u.
Here u, its first time derivative, and its first and second spatial
derivatives are jointly continuous; no mixed time-space derivatives
are required. The Laplacian acts only on the spatial slice. No initial
trace or other boundary condition is imposed in the modified problem.
The zero extension used to take time derivatives is evaluated only at
positive times and imposes no trace at zero.

The cost is the extended nonnegative Lebesgue integral with respect to
product measure. A solution must have finite cost and cost no greater
than that of any admissible competitor. The explicit description is
that a solution exists exactly when Δf vanishes everywhere, in which
case the unique solution is u(t,x) = f(x) at every positive time and
every spatial point.
-/

namespace OMA.S_mo_363229

open MeasureTheory
open scoped ENNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev PosTime := ↥(Set.Ioi (0 : ℝ))

noncomputable def timeSlice {n : ℕ} (u : PosTime → Space n → ℝ)
    (x : Space n) (t : ℝ) : ℝ :=
  if ht : 0 < t then u ⟨t, ht⟩ x else 0

def IsC12 {n : ℕ} (u : PosTime → Space n → ℝ) : Prop :=
  (∀ x, ContDiffOn ℝ 1 (timeSlice u x) (Set.Ioi 0)) ∧
  (∀ t, ContDiff ℝ 2 (u t)) ∧
  Continuous (fun p : PosTime × Space n => u p.1 p.2) ∧
  Continuous (fun p : PosTime × Space n => deriv (timeSlice u p.2) p.1.val) ∧
  Continuous (fun p : PosTime × Space n => fderiv ℝ (u p.1) p.2) ∧
  Continuous (fun p : PosTime × Space n => iteratedFDeriv ℝ 2 (u p.1) p.2)

noncomputable def cost {n : ℕ} (f : Space n → ℝ)
    (u : PosTime → Space n → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : PosTime × Space n,
    ENNReal.ofReal
      (‖deriv (timeSlice u p.2) p.1.val - Laplacian.laplacian (u p.1) p.2‖ ^ 2 +
        ‖f p.2 - u p.1 p.2‖ ^ 2)
    ∂((Measure.comap (Subtype.val : PosTime → ℝ) (volume : Measure ℝ)).prod
      (volume : Measure (Space n)))

theorem main :
    ∀ (n : ℕ) (f : Space n → ℝ), ContDiff ℝ 2 f →
      ∀ u : PosTime → Space n → ℝ,
        (IsC12 u ∧ cost f u < ⊤ ∧ IsMinOn (cost f) {v | IsC12 v} u) ↔
          ((∀ x, Laplacian.laplacian f x = 0) ∧ u = (fun _ x => f x)) := by
  sorry

end OMA.S_mo_363229
