import Mathlib

/-!
# Laplace transform of power of zeta function

Source: https://mathoverflow.net/questions/414365
Credit: @bufoproover

Let s be a complex variable. Determine the region of absolute convergence of
the contour integral of Γ(z)^k ζ(z)^(2k) ((2πi)^k exp(−is))^(−z) from
1/2 − i∞ to 1/2 + i∞, multiplied by exp(is/2).

Take k to be a positive natural number. For each s, choose any logarithm L
satisfying exp(L) = (2πi)^k exp(−is), and interpret the power with exponent
−z as exp(−zL), using the same L along the entire contour. Parameterize the
contour upwards by z = 1/2 + it for t ∈ ℝ, so that dz = i dt. Absolute
convergence means that the resulting complex-valued integrand, including
the prefactor and the factor i from dz, is integrable with respect to
Lebesgue measure on ℝ. The claimed region is precisely |Im L| < kπ/2,
with equality excluded.
-/

namespace OMA.S_mo_414365

theorem main :
    ∀ (k : ℕ) (_hk : 0 < k) (s L : ℂ)
      (_hL : Complex.exp L =
        ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) ^ k * Complex.exp (-(Complex.I * s))),
      MeasureTheory.Integrable
        (fun t : ℝ =>
          let z : ℂ := 1 / 2 + (t : ℂ) * Complex.I
          Complex.exp (Complex.I * s / 2) *
            (Complex.Gamma z ^ k * riemannZeta z ^ (2 * k) *
              Complex.exp ((-z) * L)) * Complex.I)
        MeasureTheory.volume ↔ |L.im| < (k : ℝ) * Real.pi / 2 := by
  sorry

end OMA.S_mo_414365
