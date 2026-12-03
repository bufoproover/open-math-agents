import Mathlib

/-!
# Gaussian integral with Vandermonde determinant

Source: https://mathoverflow.net/questions/419174
Credit: @bufoproover

Find a closed form for the integral over all of ℝ^N of
`exp(-½ ∑ k, a_k x_k² + ∑ k, b_k x_k) Δ(x)` for arbitrary real coefficients
`a_k > 0` and `b_k`. The measure `d^N x` is product Lebesgue measure, with no
Gaussian normalization, and `Δ(x)` is the product of `x_i - x_j` over `i < j`,
not the product of the absolute differences.

The source indexes coordinates from 1 to N. Here `Fin N` indexes them from
0 to N - 1 in the same order. The closed form is the product of the factors
`√(2π/a_i) exp(b_i²/(2a_i))` times the determinant whose row `i`, column `j`
entry is the raw moment of order `N - 1 - j` of a Gaussian with mean `b_i/a_i`
and variance `1/a_i`. The moment of order `m` is given by the finite sum below,
with `r` running from 0 through `⌊m/2⌋` inclusive. Empty sums are zero, and
empty products and the empty determinant are one.
-/

namespace OMA.S_mo_419174

open MeasureTheory
open scoped BigOperators

noncomputable def gaussianRawMoment (m : ℕ) (μ a : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (m / 2 + 1),
    (Nat.factorial m : ℝ) * μ ^ (m - 2 * r) /
      ((Nat.factorial (m - 2 * r) : ℝ) * (Nat.factorial r : ℝ) * (2 * a) ^ r)

theorem main :
    ∀ (N : ℕ) (a b : Fin N → ℝ), (∀ i, 0 < a i) →
      (∫ x : Fin N → ℝ,
        Real.exp (-(1 / 2 : ℝ) * (∑ k : Fin N, a k * (x k) ^ 2) +
          (∑ k : Fin N, b k * x k)) *
          (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
            (x i - x j)) ∂volume) =
        (∏ i : Fin N, Real.sqrt (2 * Real.pi / a i) *
          Real.exp ((b i) ^ 2 / (2 * a i))) *
        Matrix.det (Matrix.of fun (i j : Fin N) =>
          gaussianRawMoment (N - 1 - j.val) (b i / a i) (a i)) := by
  sorry

end OMA.S_mo_419174
