import Mathlib

/-!
# When does A-A avoid A?

Source: https://mathoverflow.net/questions/390226
Credit: @bufoproover

Motivated by the observed avoidance of the positive imaginary parts of the
nontrivial zeros of the Riemann zeta function by their pairwise differences,
the question asks for necessary and sufficient conditions on a discrete set
`A` of strictly positive real numbers. Discreteness means that every point
of `A` is isolated in the subspace topology.

For positive real numbers `s` and `t`, sample uniformly from the finite set
of ordered pairs `(a₁, a₂)` in `A × A` satisfying `a₂ - a₁ < s` and
`a₁ < a₂ < t`. The empirical probability measure on `ℝ` is the law of
`a₂ - a₁`, so pairs yielding the same gap each contribute their own mass.
For each fixed `s > 0`, the sampling set must be nonempty for all sufficiently
large `t`. The point mass at zero is only a placeholder where uniform
sampling is not defined and does not affect the limit.

For every fixed `s > 0`, as the real parameter `t` tends to positive infinity,
the empirical measures must converge weakly to a probability measure with a
nonnegative continuous density with respect to Lebesgue measure. The density
is defined and continuous on all of `ℝ`, including at the cutoff, and must be
zero at every point of `A`. Under these conventions the classification is
empty: no such set satisfies the property.
-/

namespace OMA.S_mo_390226

open Filter MeasureTheory

def gapPairs (A : Set ℝ) (s t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 - p.1 < s ∧ p.1 < p.2 ∧ p.2 < t}

noncomputable def gapLaw (A : Set ℝ) (s t : ℝ) : ProbabilityMeasure ℝ := by
  classical
  by_cases h : (gapPairs A s t).Finite ∧ (gapPairs A s t).Nonempty
  · have hp : IsProbabilityMeasure (ProbabilityTheory.uniformOn (gapPairs A s t)) := by
      apply ProbabilityTheory.uniformOn_isProbabilityMeasure <;>
        first | exact h.1 | exact h.2 | exact h.1.measurableSet
    have hm : Measurable (fun p : ℝ × ℝ => p.2 - p.1) :=
      measurable_snd.sub measurable_fst
    refine ⟨Measure.map (fun p : ℝ × ℝ => p.2 - p.1)
      (ProbabilityTheory.uniformOn (gapPairs A s t)), ⟨?_⟩⟩
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
    exact hp.measure_univ
  · exact ⟨Measure.dirac (0 : ℝ), inferInstance⟩

def HasGapAvoidance (A : Set ℝ) : Prop :=
  ∀ s : ℝ, 0 < s →
    (∀ t : ℝ, 0 < t → (gapPairs A s t).Finite) ∧
    (∀ᶠ t in atTop, (gapPairs A s t).Nonempty) ∧
    ∃ (μ : ProbabilityMeasure ℝ) (f : ℝ → ℝ),
      Tendsto (gapLaw A s) atTop (nhds μ) ∧
      Continuous f ∧
      (∀ x : ℝ, 0 ≤ f x) ∧
      (μ : Measure ℝ) = (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x)) ∧
      (∀ a ∈ A, f a = 0)

theorem main : ∀ A : Set ℝ, A ⊆ Set.Ioi 0 → DiscreteTopology A → (HasGapAvoidance A ↔ False) := by
  sorry

end OMA.S_mo_390226
