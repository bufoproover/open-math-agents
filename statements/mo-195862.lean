import Mathlib

/-!
# counting how many boxes from a given Young tableau contribute to hook length made out of two YTs

Source: https://mathoverflow.net/questions/195862
Credit: @bufoproover

Let R be a Young diagram with weakly decreasing row lengths μ₁, …, μ_d,
and put μ_i = 0 for i > d. A box (i, j) has row i and column j, both
numbered from 1 in the source. Mathlib numbers them from 0, so the
source box (i, j) is represented by (i - 1, j - 1). The transpose Rᵗ
interchanges rows and columns. At any grid position (i, j), including
positions outside R, define the signed leg l_R(i, j) = μᵗ_j - i and
the signed arm a_R(i, j) = μ_i - j.

Let f_R(q) be the sum of q^(j-i) over 1 ≤ i ≤ d and 1 ≤ j ≤ μ_i.
For each integer k, let C_k(R₁, R₂) be the coefficient of q^k in the
integer Laurent polynomial
f_R₁(q) + f_R₂(q) + f_R₁(q) f_R₂(q) (q + q⁻¹ - 2).

The requested identity is that, for every pair of Young diagrams R₁
and R₂, the nested product over s in R₁ and t in R₂ of
1 / (1 - b (l_R₂(s) + a_R₁(s) + 1)) times
1 / (1 + b (l_R₁(t) + a_R₂(t) + 1))
equals the product over integer k of 1 / (1 + b k)^C_k(R₁, R₂ᵗ).
The left product takes both factors for each ordered pair of boxes,
as displayed in the source. The right product runs over the finite
support of the coefficients, with integer powers. Empty products
are 1. The equality is one of rational functions in the indeterminate
b over ℚ, not an equality of evaluations at poles.

The statement below records the requested identity as printed. It is
false: for R₁ = (2) and R₂ = (1), the right-hand Laurent polynomial
is q² + 1 + q⁻¹. Clearing denominators would give
(1 - 2b)(1 + b)² = (1 + 2b)(1 - b), which fails at b = 1/2.
-/

namespace OMA.S_mo_195862

open scoped BigOperators

def arm (R : YoungDiagram) (s : ℕ × ℕ) : ℤ :=
  (R.rowLen s.1 : ℤ) - (s.2 : ℤ) - 1

def leg (R : YoungDiagram) (s : ℕ × ℕ) : ℤ :=
  (R.colLen s.2 : ℤ) - (s.1 : ℤ) - 1

noncomputable def f (R : YoungDiagram) : LaurentPolynomial ℤ :=
  ∑ s ∈ R.cells, LaurentPolynomial.T ((s.2 : ℤ) - (s.1 : ℤ))

noncomputable def contentCoeffs (R₁ R₂ : YoungDiagram) : ℤ →₀ ℤ := by
  let p : LaurentPolynomial ℤ :=
    f R₁ + f R₂ + f R₁ * f R₂ *
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2)
  first
  | exact AddMonoidAlgebra.coeff p
  | exact p

theorem main : ∀ R₁ R₂ : YoungDiagram,
    let b : RatFunc ℚ := RatFunc.X
    let c := contentCoeffs R₁ R₂.transpose
    (∏ s ∈ R₁.cells, ∏ t ∈ R₂.cells,
      (1 / (1 - b * ↑(leg R₂ s + arm R₁ s + 1 : ℤ))) *
      (1 / (1 + b * ↑(leg R₁ t + arm R₂ t + 1 : ℤ)))) =
    (∏ k ∈ c.support, 1 / (1 + b * (k : RatFunc ℚ)) ^ (c k)) := by
  sorry

end OMA.S_mo_195862
