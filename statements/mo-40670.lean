import Mathlib

/-!
# A non-elliptic PDE

Source: https://mathoverflow.net/questions/40670
Credit: @bufoproover

Given a smooth real-valued function σ on a compact complex surface X, does
there exist a smooth real-valued function ρ on all of X such that
\[
(\bar{\partial}\partial\rho)\wedge(\bar{\partial}\partial\rho)
+(\bar{\partial}\partial\rho)\wedge(\bar{\partial}\partial\sigma)
+(\bar{\partial}\partial\sigma)\wedge(\bar{\partial}\partial\sigma)=0
\]
pointwise? The existence question is stated affirmatively.

Here a complex surface is a Hausdorff, second-countable complex manifold of
complex dimension two, without boundary. No connectedness is required.
Smoothness means real C^∞, not holomorphicity. In each compatible holomorphic
chart the coordinates are indexed by 0 and 1, and the equation is tested at
each point of the chart target. The complex Hessian entry with indices i, j
is the coefficient of \(d\bar z_j\wedge dz_i\) in
\(\bar{\partial}\partial f\), using the source's normalization
\(\partial/\partial z_i=\partial/\partial x_i-\mathrm{i}\partial/\partial y_i\)
and its conjugate. The wedge products are represented by their coefficients
relative to \(d\bar z_0\wedge dz_0\wedge d\bar z_1\wedge dz_1\).

The source notes solvability in ℂ² for real-analytic σ and points out that
the linearization is not elliptic. The motivation is to give a trivial line
bundle a Hermitian metric with vanishing Chern character forms, not merely
vanishing cohomology classes.
-/

namespace OMA.S_mo_40670

open scoped ContDiff

noncomputable def complexHessian (f : (Fin 2 → ℂ) → ℝ)
    (s : Set (Fin 2 → ℂ)) (z : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j =>
    let d (v w : Fin 2 → ℂ) : ℂ :=
      Complex.ofReal (iteratedFDerivWithin ℝ 2 f s z ![v, w])
    let x (k : Fin 2) : Fin 2 → ℂ := Pi.single k 1
    let y (k : Fin 2) : Fin 2 → ℂ := Pi.single k Complex.I
    d (x i) (x j) + d (y i) (y j) +
      Complex.I * (d (x i) (y j) - d (y i) (x j))

noncomputable def wedgeCoeff (A B : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  A 0 0 * B 1 1 + A 1 1 * B 0 0 - A 0 1 * B 1 0 - A 1 0 * B 0 1

theorem main :
    ∀ (X : Type*) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [CompactSpace X] [ChartedSpace (Fin 2 → ℂ) X]
      [IsManifold (modelWithCornersSelf ℂ (Fin 2 → ℂ)) ω X] (σ : X → ℝ),
      ContMDiff (modelWithCornersSelf ℝ (Fin 2 → ℂ)) (modelWithCornersSelf ℝ ℝ) ∞ σ →
      ∃ ρ : X → ℝ,
        ContMDiff (modelWithCornersSelf ℝ (Fin 2 → ℂ)) (modelWithCornersSelf ℝ ℝ) ∞ ρ ∧
        ∀ e ∈ IsManifold.maximalAtlas (modelWithCornersSelf ℂ (Fin 2 → ℂ)) ω X,
          ∀ z ∈ e.target,
            let A := complexHessian (fun w => ρ (e.symm w)) e.target z
            let B := complexHessian (fun w => σ (e.symm w)) e.target z
            wedgeCoeff A A + wedgeCoeff A B + wedgeCoeff B B = 0 := by
  sorry

end OMA.S_mo_40670
