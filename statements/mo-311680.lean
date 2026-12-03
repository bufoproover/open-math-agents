import Mathlib

/-!
# Lebesgue density theorem for doubling uniformly covering collections of subsets

Source: https://mathoverflow.net/questions/311680
Credit: @bufoproover

Let `Z` be a compact metric space and `m` a Borel probability measure on `Z`,
not assumed to be doubling. Let `Ω` be a family of open balls, recorded as
pairs of a center and a positive real radius. Suppose there are positive real
constants `K`, `D`, and `C` such that:

a) If `(x₁, r₁)` and `(x₂, r₂)` belong to `Ω` and `r₂ > r₁ / K`, then
`m(B(x₂, r₂)) ≥ D * m(B(x₁, r₁))`.

b) For every `r > 0`, the balls in `Ω` with radii in the closed interval
`[C * r, C⁻¹ * r]` cover `Z`.

c) At every `x ∈ Z` there are balls in `Ω` centered at `x` with arbitrarily
small positive radii.

Must it follow that for every Borel measurable set `S ⊆ Z`, for
`m`-almost every `a` in `S`, the limsup of
`m(B(a, r) ∩ S) / m(B(a, r))` as `r` tends to zero through positive radii
with `(a, r) ∈ Ω` is `1`? Almost everywhere in `S` is taken with respect to
the restriction of `m` to `S`. The measures in the quotient are taken as
real numbers; at points in the support of `m`, the denominator is positive.
-/

namespace OMA.S_mo_311680

open Filter MeasureTheory

theorem main :
    ∀ (Z : Type*) [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
      (m : Measure Z) [IsProbabilityMeasure m] (Ω : Set (Z × ℝ)),
      (∀ p ∈ Ω, 0 < p.2) →
      (∃ K D C : ℝ, 0 < K ∧ 0 < D ∧ 0 < C ∧
        (∀ (x₁ x₂ : Z) (r₁ r₂ : ℝ),
          (x₁, r₁) ∈ Ω → (x₂, r₂) ∈ Ω → r₁ / K < r₂ →
            ENNReal.ofReal D * m (Metric.ball x₁ r₁) ≤ m (Metric.ball x₂ r₂)) ∧
        (∀ (r : ℝ), 0 < r → ∀ z : Z,
          ∃ (x : Z) (s : ℝ), (x, s) ∈ Ω ∧ C * r ≤ s ∧ s ≤ C⁻¹ * r ∧
            z ∈ Metric.ball x s) ∧
        (∀ (x : Z) (ε : ℝ), 0 < ε →
          ∃ r : ℝ, 0 < r ∧ r < ε ∧ (x, r) ∈ Ω)) →
      ∀ S : Set Z, MeasurableSet S →
        ∀ᵐ a ∂(m.restrict S),
          Filter.limsup
            (fun r : ℝ => (m (Metric.ball a r ∩ S)).toReal / (m (Metric.ball a r)).toReal)
            (nhdsWithin (0 : ℝ) {r : ℝ | 0 < r ∧ (a, r) ∈ Ω}) = 1 := by
  sorry

end OMA.S_mo_311680
