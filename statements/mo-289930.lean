import Mathlib

/-!
# Stochastic dominance, coupling

Source: https://mathoverflow.net/questions/289930
Credit: @bufoproover

Let X and Y be positive random variables on a probability space Ω with
probability measure μ. Suppose that μ({ω | X(ω) > x}) ≤ μ({ω | Y(ω) > x})
for every real x. Can one remove a set of measure zero from Ω and couple
X and Y on the remaining probability space so that Y = X + Z for some
positive random variable Z?

Random variables are measurable and real-valued. Positivity means strict
positivity at every point of the variable's domain. The removed set is
measurable and null for the common sample-space measure μ. The remaining
space is the subtype of a measurable set s with μ-null complement, equipped
with the restriction of μ. A coupling on this space consists of copies X'
and Y' whose marginal laws are those of X and Y, respectively. Both the
positivity of Z and the equality Y' = X' + Z must hold at every point of s.

The theorem states the affirmative formulation of the question.
-/

namespace OMA.S_mo_289930

open MeasureTheory

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (X Y : Ω → ℝ),
      Measurable X →
      Measurable Y →
      (∀ ω : Ω, 0 < X ω) →
      (∀ ω : Ω, 0 < Y ω) →
      (∀ x : ℝ, μ {ω | x < X ω} ≤ μ {ω | x < Y ω}) →
      ∃ s : Set Ω,
        MeasurableSet s ∧ μ (sᶜ) = 0 ∧
          (let ν : Measure s := Measure.comap (Subtype.val : s → Ω) (μ.restrict s)
           ∃ X' Y' Z : s → ℝ,
             Measurable X' ∧ Measurable Y' ∧ Measurable Z ∧
             Measure.map X' ν = Measure.map X μ ∧
             Measure.map Y' ν = Measure.map Y μ ∧
             (∀ ω : s, 0 < Z ω) ∧
             (∀ ω : s, Y' ω = X' ω + Z ω)) := by
  sorry

end OMA.S_mo_289930
