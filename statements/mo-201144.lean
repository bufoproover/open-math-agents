import Mathlib

/-!
# About trigonometric series of the Lip α class

Source: https://mathoverflow.net/questions/201144
Credit: @bufoproover

Suppose the sine series f(x) = ∑_{n=1}^∞ aₙ sin(nx) belongs to Lip α,
where 0 < α < 1. If each aₙ is replaced by |aₙ|, does the resulting
series g(x) = ∑_{n=1}^∞ |aₙ| sin(nx) belong to Lip β for an exponent
0 < β < 1 depending only on α? For 1/2 < α < 1, the tail estimates
cited in the source give β = α - 1/2. The question is whether a strictly
better exponent can be guaranteed.

The statement gives the negative answer: for each α in (0, 1), no β
in (0, 1) with β > α - 1/2 works for every such sine series. In particular,
if α ≤ 1/2, no positive β is guaranteed.

The coefficients are real, and the coefficient at index 0 is unused.
Both series are interpreted as limits of the partial sums from n = 1
through n = N, in that order, at every real x. Lip γ means a global
γ-Hölder bound on ℝ. The sums are 2π-periodic by virtue of the sine
expansions, so periodicity is not a separate hypothesis.
-/

namespace OMA.S_mo_201144

def IsSineSeriesSum (a : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ,
    Filter.Tendsto
      (fun N : ℕ => (Finset.Icc 1 N).sum (fun n => a n * Real.sin ((n : ℝ) * x)))
      Filter.atTop (nhds (f x))

theorem main :
    ∀ α : NNReal, 0 < α → α < 1 →
      ¬ ∃ β : NNReal, 0 < β ∧ β < 1 ∧ (α : ℝ) - 1 / 2 < (β : ℝ) ∧
        (∀ (a : ℕ → ℝ) (f : ℝ → ℝ),
          IsSineSeriesSum a f → MemHolder α f →
            ∃ g : ℝ → ℝ, IsSineSeriesSum (fun n => |a n|) g ∧ MemHolder β g) := by
  sorry

end OMA.S_mo_201144
