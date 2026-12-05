import Mathlib

/-!
# Metric ($f$-divergence) on space of probability measures that satisfies pythagorean theorem

Source: https://mathoverflow.net/questions/348715
Credit: @bufoproover

Let E be a Polish space and P(E) the space of Borel probability measures on E
with the topology of weak convergence. Motivated by the Pythagorean inequality
for relative entropy, does there exist a metric d on P(E) such that for every
nonempty weakly compact convex subset Q of P(E) and every θ in P(E), there is a
minimizer p in Q of μ ↦ d(μ, θ) over Q satisfying
d(p, θ)² + d(μ, p)² ≤ d(μ, θ)² for every μ in Q?

The same metric must work for all Q and θ. Metrizing weak convergence is a
preference, not a requirement, and d need not be an f-divergence. Compactness
is taken in the weak topology regardless of the choice of d. Convexity means
closure under mixtures of the underlying measures with nonnegative weights
summing to one. The formal statement uses extended nonnegative real weights;
the sum condition forces them to be finite. The set Q is nonempty because
the requested projection must belong to Q.
-/

namespace OMA.S_mo_348715

open MeasureTheory

theorem main :
    ∀ (E : Type*) [TopologicalSpace E] [PolishSpace E]
      [MeasurableSpace E] [BorelSpace E],
    let weakTopology : TopologicalSpace (ProbabilityMeasure E) := inferInstance
    ∃ m : MetricSpace (ProbabilityMeasure E),
      let d := @dist (ProbabilityMeasure E) m.toPseudoMetricSpace.toDist
      ∀ Q : Set (ProbabilityMeasure E), Q.Nonempty →
        @IsCompact (ProbabilityMeasure E) weakTopology Q →
        Convex ENNReal ((fun μ : ProbabilityMeasure E => (μ : Measure E)) '' Q) →
        ∀ θ : ProbabilityMeasure E,
          ∃ p ∈ Q, IsMinOn (fun μ => d μ θ) Q p ∧
            ∀ μ ∈ Q, d p θ ^ 2 + d μ p ^ 2 ≤ d μ θ ^ 2 := by
  sorry

end OMA.S_mo_348715
