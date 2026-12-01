import Mathlib

/-!
# Does the following inequality hold under Zygmund condition?

Source: https://mathoverflow.net/questions/162982
Credit: @bufoproover

Let f : ℝ → ℝ be continuous and let α > 1/2. Suppose there is a nonnegative
constant C such that, for every real x and every real δ with 0 < |δ| < 1,
|f(x + δ) + f(x - δ) - 2f(x)| ≤ C |δ| / (log (1 / |δ|))^α.
The zero increment is omitted because the expression on the right is taken
only at positive lengths. The logarithm is natural and its power is real.

The question asks whether there is a nonnegative constant K, uniform over
all intervals [a, c] of length L = c - a with 0 < L < 1, such that the
integral from a to c of the absolute difference of the following two
quantities is at most K L / (log (1 / L))^α:
the integral from a to x of f'(y)(y - a)/(x - a)^2, and the integral from
x to c of f'(y)(c - y)/(c - x)^2.

The statement asserts the affirmative answer. The absolute continuity and
Lᵖ regularity for p > 1 cited from Weiss and Zygmund are understood locally
and are not extra hypotheses. All integrals are with respect to Lebesgue
measure. Mathlib's `deriv` is zero where the derivative does not exist,
and the values of the outer integrand at the endpoints do not affect the
integral.
-/

namespace OMA.S_mo_162982

open MeasureTheory

def Claim : Prop :=
    ∀ (f : ℝ → ℝ) (α : ℝ), (1 / 2 : ℝ) < α →
    Continuous f →
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ x δ : ℝ, 0 < |δ| → |δ| < 1 →
        |f (x + δ) + f (x - δ) - 2 * f x| ≤
          C * (|δ| / Real.rpow (Real.log (1 / |δ|)) α)) →
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ a c : ℝ, 0 < c - a → c - a < 1 →
        (∫ x in a..c,
          |(∫ y in a..x, deriv f y * (y - a) / (x - a) ^ (2 : ℕ)) -
            (∫ y in x..c, deriv f y * (c - y) / (c - x) ^ (2 : ℕ))|) ≤
          K * ((c - a) / Real.rpow (Real.log (1 / (c - a))) α)


theorem main : Claim := by
  sorry

end OMA.S_mo_162982
