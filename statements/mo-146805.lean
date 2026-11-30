import Mathlib

/-!
# An integral inequality

Source: https://mathoverflow.net/questions/146805
Credit: @bufoproover

Let g : ℝ → ℝ be bounded and differentiable everywhere, and write g′ for
its derivative. The source presents the bound for n = 1 as already shown
and asks for the following extension: for every positive integer n and every
real w,
  |w ∫₀¹ ∫ℝ tⁿ g′(tw + x √(1 − t²)) exp(−x²/2) dx dt|
    ≤ 8 √π sup_{x ∈ ℝ} |g(x)|.
The source suggests deducing the extension from the n = 1 bound.

Here n ranges over the natural numbers strictly greater than zero, and both
integrals are Lebesgue integrals. The inner integral must exist as a finite
integral for almost every t in [0, 1], and the resulting function of t must
be integrable over [0, 1]. These existence requirements are part of the
claim, not additional hypotheses. The interval integral uses (0, 1], which
differs from [0, 1] only by a Lebesgue null set.
-/

namespace OMA.S_mo_146805

open MeasureTheory

noncomputable def integrand (g : ℝ → ℝ) (n : ℕ) (w t x : ℝ) : ℝ :=
  t ^ n * deriv g (t * w + x * Real.sqrt (1 - t ^ 2)) *
    Real.exp (-(x ^ 2) / 2)

def Claim : Prop :=
    ∀ g : ℝ → ℝ, BddAbove (Set.range (fun x => |g x|)) →
      Differentiable ℝ g → ∀ n : ℕ, 0 < n → ∀ w : ℝ,
        let inner : ℝ → ℝ := fun t => ∫ x, integrand g n w t x
        (∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
          Integrable (integrand g n w t) volume) ∧
        IntervalIntegrable inner volume 0 1 ∧
        |w * (∫ t in (0 : ℝ)..1, inner t)| ≤
          8 * Real.sqrt Real.pi * (⨆ x : ℝ, |g x|)


theorem main : Claim := by
  sorry

end OMA.S_mo_146805
