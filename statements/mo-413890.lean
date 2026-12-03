import Mathlib

/-!
# Is there a characterization of tempered functions whose Fourier transforms are also tempered functions?

Source: https://mathoverflow.net/questions/413890
Credit: @bufoproover

A tempered function on ℝⁿ is a locally integrable function whose associated
distribution is tempered. A related Math Stack Exchange question asks how to
characterize tempered functions themselves. The question here is which tempered
functions also have a tempered function as their Fourier transform. This is not
automatic: in positive dimension the constant function 1 transforms to the Dirac
distribution at the origin.

The characterization uses any smooth compactly supported cutoff χ that equals 1
in a neighborhood of the origin. For a tempered function f, let F_R be the
ordinary Fourier transform of x ↦ χ(x / R) f(x), for real R > 0. The
distributional Fourier transform of f is represented by a locally integrable
function if and only if F_R is Cauchy in L¹ on every bounded open ball as R tends
to infinity. Thus for each ball and each ε > 0, the integral over that ball of
‖F_R - F_S‖ must be less than ε whenever both R and S exceed a common threshold.

Here n is a natural number and the coordinates are indexed by Fin n, from 0
through n - 1. Functions and tests are complex-valued, the measure is Lebesgue
measure, and the forward Fourier kernel is exp(-2πi x·ξ). A locally integrable
function represents a tempered distribution if their pairings agree on every
smooth compactly supported test, without complex conjugation. These tests are
encoded as Schwartz functions with compact support. Representatives are understood
up to equality almost everywhere.
-/

namespace OMA.S_mo_413890

open MeasureTheory
open scoped FourierTransform

abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Represents {n : ℕ} (f : Rn n → ℂ) (T : TemperedDistribution (Rn n) ℂ) : Prop :=
  LocallyIntegrable f volume ∧
    ∀ φ : SchwartzMap (Rn n) ℂ, HasCompactSupport (⇑φ) →
      T φ = (∫ x, f x * φ x ∂volume)

theorem main :
    ∀ (n : ℕ) (f : Rn n → ℂ) (T : TemperedDistribution (Rn n) ℂ)
      (χ : SchwartzMap (Rn n) ℂ),
      Represents f T →
      HasCompactSupport (⇑χ) →
      (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.ball (0 : Rn n) δ, χ x = 1) →
      let F : ℝ → Rn n → ℂ := fun R =>
        𝓕 (fun x : Rn n => χ (R⁻¹ • x) * f x)
      (∃ g : Rn n → ℂ, Represents g (𝓕 T)) ↔
        ∀ (a : Rn n) (r : ℝ), 0 < r →
          ∀ ε : ℝ, 0 < ε →
            ∃ A : ℝ, 0 < A ∧
              ∀ R S : ℝ, A ≤ R → A ≤ S →
                (∫ ξ in Metric.ball a r, ‖F R ξ - F S ξ‖ ∂volume) < ε := by
  sorry

end OMA.S_mo_413890
