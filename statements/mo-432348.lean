import Mathlib

/-!
# Epidemic modelling: expectation of time of infection given the distribution of transmission and recovery

Source: https://mathoverflow.net/questions/432348
Credit: @bufoproover

An infected individual attempts to transmit the disease to a healthy neighbour at a
random time after infection with density ψ_inf. The recovery time has density ψ_rec.
Both are nonnegative Lebesgue densities of unit integral on [0, ∞); values at negative
times are ignored. The recovery survival function Ψ_rec at τ is the integral of ψ_rec
over times in [0, ∞) strictly greater than τ.

The density for transmission before recovery is ψ_inf(τ) Ψ_rec(τ). The source asks
whether the integral of τ ψ_inf(τ) Ψ_rec(τ) over [0, ∞) can be expressed in terms of
the marginal moments, and, if not, whether the integral I of ψ_inf(τ) Ψ_rec(τ) over
[0, ∞) can be so expressed. The first integral is taken as displayed, without dividing
by I.

The negative answer is stated by a single counterexample: two pairs of densities
have equal transmission-attempt moments and equal recovery moments, with all
moments finite in both pairs, but both displayed integrals differ between the
pairs. The moments are raw power moments of every natural order, including zero.
-/

namespace OMA.S_mo_432348

open MeasureTheory

def IsTimeDensity (f : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, 0 ≤ f t) ∧
    IntegrableOn f (Set.Ici (0 : ℝ)) ∧
    (∫ t in Set.Ici (0 : ℝ), f t) = 1

noncomputable def timeMeasure (f : ℝ → ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))).withDensity
    (fun t => ENNReal.ofReal (f t))

noncomputable def survival (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Set.Ioi t ∩ Set.Ici (0 : ℝ), f s

def SameFiniteMoments (f g : ℝ → ℝ) : Prop :=
  ∀ n : ℕ,
    Integrable (fun t : ℝ => t ^ n) (timeMeasure f) ∧
    Integrable (fun t : ℝ => t ^ n) (timeMeasure g) ∧
    ProbabilityTheory.moment id n (timeMeasure f) =
      ProbabilityTheory.moment id n (timeMeasure g)

theorem main :
    ∃ (inf₁ rec₁ inf₂ rec₂ : ℝ → ℝ),
      IsTimeDensity inf₁ ∧ IsTimeDensity rec₁ ∧
      IsTimeDensity inf₂ ∧ IsTimeDensity rec₂ ∧
      SameFiniteMoments inf₁ inf₂ ∧ SameFiniteMoments rec₁ rec₂ ∧
      (∫ t in Set.Ici (0 : ℝ), t * inf₁ t * survival rec₁ t) ≠
        (∫ t in Set.Ici (0 : ℝ), t * inf₂ t * survival rec₂ t) ∧
      (∫ t in Set.Ici (0 : ℝ), inf₁ t * survival rec₁ t) ≠
        (∫ t in Set.Ici (0 : ℝ), inf₂ t * survival rec₂ t) := by
  sorry

end OMA.S_mo_432348
