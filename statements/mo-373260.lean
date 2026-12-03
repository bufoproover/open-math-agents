import Mathlib

/-!
# Relative compactness of a family of probability measures and relative compactness & sequential compactness of sets

Source: https://mathoverflow.net/questions/373260
Credit: @bufoproover

Let X be any metric space, with no separability or completeness assumption.
Equip X with its Borel σ-algebra, and let P(X) be the space of all Borel
probability measures on X with the weak convergence topology.

For an arbitrary subset M of P(X), does relative compactness in Billingsley's
sense agree with relative compactness in the topological sense? That is, is
the closure of M in P(X) compact if and only if every sequence in M has a
weakly convergent subsequence with limit in P(X)?

Sequences are indexed by the natural numbers starting at zero, and a
subsequence is selected by a strictly increasing map from the natural numbers
to themselves. The limit need not belong to M, unlike in the definition of
sequential compactness of M.
-/

namespace OMA.S_mo_373260

open MeasureTheory Filter

theorem main :
    ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (M : Set (ProbabilityMeasure X)),
      IsCompact (closure M) ↔
        ∀ u : ℕ → ProbabilityMeasure X, (∀ n, u n ∈ M) →
          ∃ (μ : ProbabilityMeasure X) (φ : ℕ → ℕ),
            StrictMono φ ∧ Tendsto (u ∘ φ) atTop (nhds μ) := by
  sorry

end OMA.S_mo_373260
