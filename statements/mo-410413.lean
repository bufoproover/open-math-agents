import Mathlib

/-!
# Strange convexity condition

Source: https://mathoverflow.net/questions/410413
Credit: @bufoproover

For f : ℝ → ℝ and a positive finite natural number n, characterize when
there is a bijection h from (0, ∞) onto itself such that, for every s > 0
and every k from 0 through n inclusive, the second derivative in s of
the kth derivative in t of f(h(s)t), evaluated at t = −1, exists and is
strictly positive. The same h must work for all those orders for the
given n; no single h is required to work for every n.

We use the equivalent expression Aₖ(h(s)), where Aₖ(x) = xᵏ f⁽ᵏ⁾(−x)
and the zeroth derivative is the function itself. Derivatives are
classical pointwise derivatives: f has derivatives through order n on
(−∞, 0), and each Aₖ ∘ h has two successive derivatives on (0, ∞).
The second derivatives need not be continuous. In Lean, h is defined on
ℝ, but only its restriction to (0, ∞) matters. No regularity of h is
assumed in the original condition.

The characterization to prove is that f has the indicated derivatives,
every Aₖ is continuously differentiable on (0, ∞), and there is one
positive continuous density w on (0, ∞) such that every quotient Aₖ′/w
is differentiable there with strictly positive derivative. Exactly one
of the integrals of w over (0, 1) and (1, ∞) must be finite, where
finiteness means Lebesgue integrability on the indicated interval.
-/

namespace OMA.S_mo_410413

noncomputable def profile (f : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  x ^ k * iteratedDeriv k f (-x)

def HasDerivatives (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ j : ℕ, j < n → ∀ x : ℝ, x < 0 →
    DifferentiableAt ℝ (iteratedDeriv j f) x

def Admissible (f : ℝ → ℝ) (n : ℕ) : Prop :=
  HasDerivatives f n ∧
    ∃ h : ℝ → ℝ,
      Set.BijOn h (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ)) ∧
        ∀ s : ℝ, 0 < s → ∀ k : ℕ, k ≤ n →
          let B := fun u : ℝ => profile f k (h u)
          DifferentiableAt ℝ B s ∧
            DifferentiableAt ℝ (deriv B) s ∧
            0 < iteratedDeriv 2 B s

def DensityCriterion (f : ℝ → ℝ) (n : ℕ) : Prop :=
  HasDerivatives f n ∧
    (∀ k : ℕ, k ≤ n → ContDiffOn ℝ 1 (profile f k) (Set.Ioi (0 : ℝ))) ∧
    ∃ w : ℝ → ℝ,
      ContinuousOn w (Set.Ioi (0 : ℝ)) ∧
      (∀ x : ℝ, 0 < x → 0 < w x) ∧
      (MeasureTheory.IntegrableOn w (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume ↔
        ¬ MeasureTheory.IntegrableOn w (Set.Ioi (1 : ℝ)) MeasureTheory.volume) ∧
      (∀ k : ℕ, k ≤ n → ∀ x : ℝ, 0 < x →
        let q := fun u : ℝ => deriv (profile f k) u / w u
        DifferentiableAt ℝ q x ∧ 0 < deriv q x)

theorem main :
    ∀ (f : ℝ → ℝ) (n : ℕ), 0 < n → (Admissible f n ↔ DensityCriterion f n) := by
  sorry

end OMA.S_mo_410413
