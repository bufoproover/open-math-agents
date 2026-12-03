import Mathlib

/-!
# An embedding question: Morrey spaces

Source: https://mathoverflow.net/questions/311581
Credit: @bufoproover

If u is in L¹ and its distributional gradient Du is in the dual of the
Hölder space C^α, must u belong to some Morrey space L^{1,δ}?

Work on ℝⁿ for each positive integer n, with coordinates indexed by
`Fin n` from 0 to n − 1, the Euclidean norm, and Lebesgue measure.
The function u is real-valued and 0 < α < 1. The dual hypothesis means
that the absolute value of the pairing −∫ u div φ is bounded by one
constant times the sum of the supremum norm and the α-Hölder seminorm
of φ for every smooth compactly supported vector field φ on ℝⁿ.

The affirmative conclusion is that there exist a real exponent δ > 0
and a finite constant C ≥ 0 such that the integral of |u| over the open
ball B(x,r) is at most C r^δ for every center x and every real radius
r > 0. No particular value of δ is prescribed.
-/

namespace OMA.S_mo_311581

open MeasureTheory

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def divergence {n : ℕ} (φ : E n → E n) (x : E n) : ℝ :=
  LinearMap.trace ℝ (E n) (fderiv ℝ φ x).toLinearMap

theorem main : ∀ (n : ℕ), 0 < n →
    ∀ (α : NNReal), 0 < α → α < 1 →
    ∀ (u : E n → ℝ), Integrable u volume →
    (∃ K : ℝ, 0 ≤ K ∧
      ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens (E n)) (E n) ⊤,
        |-(∫ x, u x * divergence (n := n) φ.toFun x ∂volume)| ≤
          K * ((⨆ x : E n, ‖φ.toFun x‖) + (nnHolderNorm α φ.toFun : ℝ))) →
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : E n) (r : ℝ), 0 < r →
        (∫ y in Metric.ball x r, |u y| ∂volume) ≤ C * Real.rpow r δ := by
  sorry

end OMA.S_mo_311581
