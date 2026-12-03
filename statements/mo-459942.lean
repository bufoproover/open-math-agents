import Mathlib

/-!
# On the decay of a supersolution of a Sturm Liouville eigenvalue problem

Source: https://mathoverflow.net/questions/459942
Credit: @bufoproover

Consider the Sturm–Liouville equation
`d/dx [(x² + 1)^(3/2) φ′(x)] + √(1 + x²) φ(x) = 0`, or equivalently
`(1 + x²) φ″(x) + 3x φ′(x) + φ(x) = 0` on all of `ℝ` (Eq 1).
Its solution space is spanned by `(1 + x²)^(-1/2)` and
`(1 + x²)^(-1/2) arsinh(x)`.

Does Eq 1 admit a real-valued `C²` supersolution `u` on `ℝ` for which a
single real constant `C > 0` satisfies
`(1/C) u(x) ≤ 1/(x² + 1) ≤ C u(x)` for every real `x`?
The question also allows a distributional supersolution in place of a
`C²` one. The expected answer is negative in both cases.

Here a classical supersolution makes the left-hand side of Eq 1
nonpositive at every point. In the distributional version, `u` is
locally integrable for Lebesgue measure and satisfies the same pointwise
comparison as a representative. The supersolution inequality means that
the distribution given by the left-hand side of Eq 1 pairs nonpositively
with every nonnegative smooth compactly supported real test function on
`ℝ`. For a test function `ψ`, the pairing is the integral of `u` times
`((1 + x²) ψ)″ - (3x ψ)′ + ψ`.
-/

namespace OMA.S_mo_459942

open MeasureTheory

def HasDecayComparison (u : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, (1 / C) * u x ≤ 1 / (x ^ 2 + 1) ∧
      1 / (x ^ 2 + 1) ≤ C * u x

theorem main :
    (¬ (∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧
      (∀ x : ℝ, (1 + x ^ 2) * iteratedDeriv 2 u x +
        3 * x * deriv u x + u x ≤ 0) ∧
      HasDecayComparison u)) ∧
    (¬ (∃ u : ℝ → ℝ, LocallyIntegrable u volume ∧
      (∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤,
        (∀ x : ℝ, 0 ≤ ψ x) →
          (∫ x : ℝ, u x *
            (iteratedDeriv 2 (fun y : ℝ => (1 + y ^ 2) * ψ y) x -
              deriv (fun y : ℝ => 3 * y * ψ y) x + ψ x)) ≤ 0) ∧
      HasDecayComparison u)) := by
  sorry

end OMA.S_mo_459942
