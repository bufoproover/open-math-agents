import Mathlib

/-!
# Can we approximate harmonic maps which are a.e. orientation-preserving with maps which preserve orientation globally?

Source: https://mathoverflow.net/questions/330947
Credit: @bufoproover

For each natural number n ≥ 2, let Dⁿ be the closed unit ball centered at
zero in Euclidean ℝⁿ. Let f : Dⁿ → ℝⁿ be smooth on the closed ball and
real-analytic and harmonic on its interior. Suppose det df > 0 almost
everywhere for Lebesgue measure restricted to Dⁿ. Is there a sequence
of harmonic maps wₖ : Dⁿ → ℝⁿ with det dwₖ > 0 at every point of Dⁿ,
including its boundary, such that wₖ converges to f in W¹,²(Dⁿ, ℝⁿ)?

The sequence is indexed by k ∈ ℕ starting at zero, with n held fixed.
Harmonic maps on the closed ball are understood in the same sense for
f and wₖ: smooth on the closed ball, and real-analytic and componentwise
harmonic on the interior. The maps are represented by ambient functions
whose values outside the ball are irrelevant. Smoothness and Fréchet
derivatives on the closed ball are taken within the ball. Strong W¹,²
convergence means L² convergence of the maps and of their first
Fréchet derivatives, both for restricted Lebesgue measure. The theorem
states the affirmative form of the question.
-/

namespace OMA.S_mo_330947

open Filter MeasureTheory
open scoped ContDiff Topology

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev D (n : ℕ) : Set (E n) := Metric.closedBall 0 1

noncomputable def ballMeasure (n : ℕ) : Measure (E n) :=
  volume.restrict (D n)

def SmoothHarmonic {n : ℕ} (f : E n → E n) : Prop :=
  ContDiffOn ℝ ∞ f (D n) ∧
    AnalyticOnNhd ℝ f (interior (D n)) ∧
    InnerProductSpace.HarmonicOnNhd f (interior (D n))

noncomputable def ballDeriv {n : ℕ} (f : E n → E n) :
    E n → (E n →L[ℝ] E n) :=
  fderivWithin ℝ f (D n)

noncomputable def jacobian {n : ℕ} (f : E n → E n) (x : E n) : ℝ :=
  (ballDeriv f x).det

theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ (f : E n → E n),
      SmoothHarmonic f →
      (∀ᵐ x ∂(ballMeasure n), 0 < jacobian f x) →
      ∃ w : ℕ → E n → E n,
        (∀ k, SmoothHarmonic (w k) ∧
          ∀ x ∈ D n, 0 < jacobian (w k) x) ∧
        Tendsto (fun k => eLpNorm (fun x => w k x - f x) 2 (ballMeasure n))
          atTop (𝓝 0) ∧
        Tendsto
          (fun k => eLpNorm (fun x => ballDeriv (w k) x - ballDeriv f x) 2
            (ballMeasure n))
          atTop (𝓝 0) := by
  sorry

end OMA.S_mo_330947
