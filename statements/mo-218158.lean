import Mathlib

/-!
# Root Polylogarithm Dominance Questions

Source: https://mathoverflow.net/questions/218158
Credit: @bufoproover

Let ω = exp(2πi/3). For a real order t, Li_t(z) is the sum of
zⁿ / nᵗ over the positive integers n, indexed in Lean by n + 1 for
n : ℕ. The denominators use real powers, cast to ℂ. For a positive
integer k, let f_k(z; s) be 1/k times the real part of the principal
(s + 1)-st root of Li_{s+1}(z^k). The root uses the complex power
with exponent 1/(s + 1), with argument in (-π, π] for nonzero inputs
and root zero at zero.

Suppose c₂ is the unique positive real solution s of
f₁(ω; s) = f₃(1; s). The reported approximation c₂ ≈ 1.03 is not
an additional hypothesis. The conjecture is that for every real
s > c₂ and every real r with 0 < r < 1, one has
f₁(rω; s) > f₃(rω; s).
-/

namespace OMA.S_mo_218158

noncomputable def polylog (t : ℝ) (z : ℂ) : ℂ :=
  tsum fun n : ℕ =>
    z ^ (n + 1 : ℕ) / Complex.ofReal (Real.rpow ((n + 1 : ℕ) : ℝ) t)

noncomputable def f (k : ℕ) (z : ℂ) (s : ℝ) : ℝ :=
  (1 / (k : ℝ)) *
    (Complex.cpow (polylog (s + 1) (z ^ k)) (Complex.ofReal ((s + 1)⁻¹))).re

noncomputable def omega : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

theorem main :
    ∀ c₂ : ℝ, 0 < c₂ →
      f 1 omega c₂ = f 3 1 c₂ →
      (∀ t : ℝ, 0 < t → f 1 omega t = f 3 1 t → t = c₂) →
      ∀ s r : ℝ, c₂ < s → 0 < r → r < 1 →
        f 1 ((r : ℂ) * omega) s > f 3 ((r : ℂ) * omega) s := by
  sorry

end OMA.S_mo_218158
