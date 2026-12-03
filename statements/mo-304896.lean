import Mathlib

/-!
# Closedness of the set of probability measures anihilating a measurable function

Source: https://mathoverflow.net/questions/304896
Credit: @bufoproover

Let X be a compact metrizable topological space and let f be a bounded,
real-valued Borel function on X. Let P(X) be the set of all probability measures
on the Borel σ-algebra of X, and let Z(f) consist of those μ in P(X) for which
the Bochner integral of f over all of X against μ is zero.

What is the most general condition on f ensuring that Z(f) is closed in the
weak* topology on P(X) inherited from the dual of C(X)? We use Mathlib's weak
topology on probability measures, which tests convergence by integration
against bounded continuous real-valued functions. On compact X, every
continuous real-valued function is bounded.

The source notes that Z(f) is closed when f is continuous or when f is the
pointwise limit of an increasing sequence of nonnegative continuous functions.
In contrast, the indicator of a nonopen Borel set gives a nonclosed Z(f), as
seen by taking Dirac measures along a sequence in the complement converging
to a point in the set.

If f takes both a strictly negative and a strictly positive value, Z(f) is
closed exactly when f is continuous. Otherwise, Z(f) is closed exactly when
the zero set of f is closed in X. Boundedness and the sign conditions are
pointwise, and no nonemptiness assumption is made on X.
-/

namespace OMA.S_mo_304896

open MeasureTheory

theorem main : ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : X → ℝ), Measurable f → Bornology.IsBounded (Set.range f) →
    let mixed : Prop := ∃ x y : X, f x < 0 ∧ 0 < f y
    IsClosed {μ : ProbabilityMeasure X | (∫ x, f x ∂(μ : Measure X)) = 0} ↔
      (mixed → Continuous f) ∧ (¬ mixed → IsClosed {x : X | f x = 0}) := by
  sorry

end OMA.S_mo_304896
