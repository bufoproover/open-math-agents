import Mathlib

/-!
# The stochastic approximation algorithm of Robbins-Monro

Source: https://mathoverflow.net/questions/392409
Credit: @bufoproover

Let `M : ℝ → ℝ` and `α : ℝ` be such that `M(x) = α` has a unique
solution. For each real `x`, let `Y(x)` have cumulative distribution
function `H(y | x) = P(Y(x) ≤ y)` and finite expectation `M(x)`. The
input specifies the Borel probability law of `Y(x)` separately for
each `x`; no measurability in `x` is assumed.

Fix real step sizes `aₙ`, indexed by `n ≥ 1`, with `∑ aₙ² < ∞`, and
start `X₁` at an arbitrary real constant. Do there exist real random
variables `Xₙ` and `Yₙ` on a common probability space such that
`Xₙ₊₁ - Xₙ = aₙ (α - Yₙ)` and `P(Yₙ ≤ y | Xₙ) = H(y | Xₙ)` for every
`n ≥ 1` and every real `y`? If so, how can the draws be constructed
explicitly? The statement records the proposed existence, not a
convergence claim.

Lean index `0` corresponds to source index `1`. Initialization and
recursion are pointwise. For each step and threshold, the conditional
CDF is compared almost everywhere under the law of the current
iterate, and only that iterate is conditioned on.

The explicit construction uses the product of uniform probabilities
on `[0,1]`. At step `n`, it applies the lower quantile of a Borel
probability kernel `K n` at `Xₙ` to the fresh coordinate `uₙ`. The
quantile is `inf {y | uₙ ≤ cdf (K n Xₙ) y}` for `0 < uₙ < 1` and is
set to zero at the two null endpoints. These kernels are witnesses,
not assumptions on the input family. An arbitrary solution would
supply them by taking regular conditional laws at each step;
resampling from these laws preserves the successive iterate laws.

The parenthetical conditional-expectation question asks whether there
can be a sub-σ-algebra `F` and a real random variable `Z` for which no
integrable real random variable `Y` satisfies `E[Y | F] = Z` almost
surely. The second conjunct states this possibility.
-/

namespace OMA.S_mo_392409

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

noncomputable def lowerQuantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then sInf {y : ℝ | u ≤ cdf μ y} else 0

theorem main :
    (∀ (M : ℝ → ℝ) (α : ℝ) (law : ℝ → ProbabilityMeasure ℝ),
      (∃! x : ℝ, M x = α) →
      (∀ x : ℝ,
        Integrable (fun y : ℝ => y) (law x : Measure ℝ) ∧
          M x = (∫ y : ℝ, y ∂(law x : Measure ℝ))) →
      ∀ a : ℕ → ℝ, Summable (fun n => (a n) ^ 2) →
      ∀ x₁ : ℝ,
        let P : Measure (ℕ → ↥unitInterval) :=
          Measure.infinitePi (fun _ : ℕ => (volume : Measure ↥unitInterval))
        ∃ (K : ℕ → Kernel ℝ ℝ) (X Y : ℕ → (ℕ → ↥unitInterval) → ℝ),
          (∀ n, IsMarkovKernel (K n)) ∧
          (∀ n, Measurable (X n)) ∧
          (∀ n, Measurable (Y n)) ∧
          (∀ u, X 0 u = x₁) ∧
          (∀ n u, Y n u = lowerQuantile (K n (X n u)) (u n : ℝ)) ∧
          (∀ n u, X (n + 1) u - X n u = a n * (α - Y n u)) ∧
          (∀ (n : ℕ) (y : ℝ),
            ∀ᵐ x ∂(Measure.map (X n) P),
              cdf (condDistrib (Y n) (X n) P x) y = cdf (K n x) y ∧
              cdf (K n x) y = cdf (law x : Measure ℝ) y)) ∧
    (∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (P : Measure Ω) (F : MeasurableSpace Ω) (Z : Ω → ℝ),
        IsProbabilityMeasure P ∧ F ≤ m ∧ Measurable Z ∧
          ¬ (∃ Y : Ω → ℝ,
            Measurable Y ∧ Integrable Y P ∧ (condExp F P Y =ᵐ[P] Z))) := by
  sorry

end OMA.S_mo_392409
