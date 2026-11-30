import Mathlib

/-!
# Summability of ratios of moments a weight

Source: https://mathoverflow.net/questions/183058
Credit: @bufoproover

Let `w` be a probability density on `[0, 1]`: it is Lebesgue integrable and
nonnegative almost everywhere on that interval, and its integral there is one.
For each natural number `n`, let `m n` be the Lebesgue integral of `t^n * w t`
over `[0, 1]`, using natural-number powers, so that `m 0 = 1`. All moments
are positive, so the denominators are nonzero.

The source asks for a necessary and sufficient condition for convergence of
the series with terms `(m (2*k) - 2*m (2*k+1) + m (2*k+2)) / m (2*k+1)`,
or for sufficient and necessary conditions separately. It gives the
normalized densities `c_α * (1-t)^α` for `α > -1` as examples.

The criterion stated here is summability of the squared deficits
`(1 - m (n+1) / m n)^2` of the successive moment ratios. Both series start
at index zero, and convergence means `Summable` over the reals.
-/

namespace OMA.S_mo_183058

open MeasureTheory

def Claim : Prop :=
    ∀ (w : ℝ → ℝ),
      IntegrableOn w (Set.Icc (0 : ℝ) 1) →
      (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ w t) →
      (∫ t in Set.Icc (0 : ℝ) 1, w t) = 1 →
      let m : ℕ → ℝ := fun n => ∫ t in Set.Icc (0 : ℝ) 1, t ^ n * w t
      Summable (fun k : ℕ =>
        (m (2 * k) - 2 * m (2 * k + 1) + m (2 * k + 2)) / m (2 * k + 1)) ↔
      Summable (fun n : ℕ => (1 - m (n + 1) / m n) ^ (2 : ℕ))


theorem main : Claim := by
  sorry

end OMA.S_mo_183058
