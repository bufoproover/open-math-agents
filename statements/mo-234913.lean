import Mathlib

/-!
# Evaluating an integral of a periodic function. It's positive?

Source: https://mathoverflow.net/questions/234913
Credit: @bufoproover

For real numbers x > 0 and t > 0, let I_t(x) be the integral of
exp(−cosh(u)²/(2x)) exp(−u²/(2t)) cos(πu/(2t)) cosh(u)
over all real u, with respect to Lebesgue measure. Show that I_t(x) is
strictly positive for every such x and t.
-/

namespace OMA.S_mo_234913

open MeasureTheory

theorem main : ∀ (x t : ℝ), 0 < x → 0 < t →
    0 < (∫ u : ℝ,
      Real.exp (-((Real.cosh u) ^ 2) / (2 * x)) *
        Real.exp (-(u ^ 2) / (2 * t)) *
        Real.cos (Real.pi * u / (2 * t)) *
        Real.cosh u ∂volume) := by
  sorry

end OMA.S_mo_234913
