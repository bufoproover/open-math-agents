import Mathlib

/-!
# Show that the absolute value of this function is twice differentiable except on a set of Lebesgue measure 0

Source: https://mathoverflow.net/questions/330682
Credit: @bufoproover

Let `f : ℝ → ℝ` be three times continuously differentiable and strictly positive,
with integral 1 over the whole real line with respect to Lebesgue measure.
Put `g = log ∘ f` and assume that `g′ = f′ / f` is globally Lipschitz.
The source notes that this implies `f′(t) → 0` as `|t| → ∞`.

For each positive integer `n`, each `x ∈ ℝⁿ`, and each fixed `cₙ > 0`, set
`s(z₁, y₂, …, yₙ) = g(x₁ + cₙ z₁) - g(x₁) + ∑_{i=2}^n (g(yᵢ) - g(xᵢ))`
and `h = exp ∘ s - 1`. Equivalently, `h` is the product of
`f(x₁ + cₙ z₁) / f(x₁)` and the ratios `f(yᵢ) / f(xᵢ)` for `2 ≤ i ≤ n`,
minus 1. All the arguments of `h` range over the reals. Lean represents the
source coordinates `1, …, n` by `0, …, n - 1` in `Fin n`. For `n = 1` the
sum is empty and the product over the remaining coordinates is 1.

The source observes that for a differentiable real function `u`, the set
where `u(a) = 0` and `u′(a) ≠ 0` is countable. Off that set the derivative of
`|u|` is `u(a) / |u(a)|` times `u′(a)` when `u(a) ≠ 0`, and is zero
when `u(a) = u′(a) = 0`. It asks whether there is a Borel set `N′ ⊆ ℝⁿ`
of product Lebesgue measure zero such that `|h|` is twice partially
differentiable in `z₁` at every point outside `N′`.

The theorem states the affirmative assertion as posed, using the ordinary
second derivative: with the other coordinates fixed, the slice must have a
first derivative throughout an open interval containing `z₁`, and that
derivative must be differentiable at `z₁`. The interval need not avoid `N′`.
This is distinct from asking for `HasDerivWithinAt` on the set where the first
derivative exists. The relative version holds, but the ordinary assertion
admits fat Cantor set counterexamples.
-/

namespace OMA.S_mo_330682

open MeasureTheory
open scoped NNReal

theorem main :
    ∀ (f : ℝ → ℝ),
      ContDiff ℝ 3 f →
      (∀ t : ℝ, 0 < f t) →
      (∫ t, f t ∂volume) = 1 →
      (∃ K : ℝ≥0, LipschitzWith K (deriv (fun t : ℝ => Real.log (f t)))) →
      ∀ (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (c : ℝ), 0 < c →
        let i₁ : Fin n := ⟨0, hn⟩
        let g : ℝ → ℝ := fun t => Real.log (f t)
        let s : (Fin n → ℝ) → ℝ := fun p =>
          g (x i₁ + c * p i₁) - g (x i₁) +
            Finset.sum (Finset.univ.erase i₁) (fun i => g (p i) - g (x i))
        let h : (Fin n → ℝ) → ℝ := fun p => Real.exp (s p) - 1
        ∃ N' : Set (Fin n → ℝ), MeasurableSet N' ∧ volume N' = 0 ∧
          ∀ p : Fin n → ℝ, p ∉ N' →
            let q : ℝ → ℝ := fun t => abs (h (Function.update p i₁ t))
            ∃ a b : ℝ, p i₁ ∈ Set.Ioo a b ∧
              (∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ q t) ∧
              DifferentiableAt ℝ (deriv q) (p i₁) := by
  sorry

end OMA.S_mo_330682
