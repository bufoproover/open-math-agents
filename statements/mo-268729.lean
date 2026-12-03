import Mathlib

/-!
# Order of independent random variables

Source: https://mathoverflow.net/questions/268729
Credit: @bufoproover

Let p range over families of nonnegative real numbers indexed by the six
permutations π of {1, 2, 3}, with the six entries summing to 1. What are
necessary and sufficient conditions for there to be independent real-valued
random variables X₁, X₂, X₃ such that p π is the probability of
X_{π(1)} < X_{π(2)} < X_{π(3)} for every π?

In Lean, the indices 1, 2, 3 are represented by 0, 1, 2 in Fin 3.
The random variables are represented by the coordinate projections under
the product of their three Borel probability laws on ℝ. The laws need not
be identical or continuous. The comparisons are strict, so ties count
toward none of the six probabilities.

The finite criterion is that there exist 21 positions, ordered from 0 to 20,
with each of the three labels occurring exactly seven times, and a
nonnegative real weight at each position. The weights at the positions of
each label must sum to 1; zero weights are allowed. For every π, the entry
p π must equal the sum of the products of the three weights over all strictly
increasing triples of positions whose labels are π 0, π 1, π 2 in that order.
-/

namespace OMA.S_mo_268729

open MeasureTheory
open scoped BigOperators

def Realizable (p : Equiv.Perm (Fin 3) → ℝ) : Prop :=
  ∃ μ : Fin 3 → ProbabilityMeasure ℝ,
    ∀ π : Equiv.Perm (Fin 3),
      p π = (Measure.pi (fun i : Fin 3 => (μ i : Measure ℝ))).real
        {x : Fin 3 → ℝ | x (π 0) < x (π 1) ∧ x (π 1) < x (π 2)}

def FiniteCriterion (p : Equiv.Perm (Fin 3) → ℝ) : Prop :=
  ∃ (label : Fin 21 → Fin 3) (w : Fin 21 → ℝ),
    (∀ i : Fin 3, (Finset.univ.filter (fun j => label j = i)).card = 7) ∧
    (∀ j : Fin 21, 0 ≤ w j) ∧
    (∀ i : Fin 3, (Finset.univ.filter (fun j => label j = i)).sum w = 1) ∧
    ∀ π : Equiv.Perm (Fin 3),
      p π =
        (Finset.univ.filter (fun t : Fin 3 → Fin 21 =>
          t 0 < t 1 ∧ t 1 < t 2 ∧
          label (t 0) = π 0 ∧ label (t 1) = π 1 ∧ label (t 2) = π 2)).sum
          (fun t => w (t 0) * w (t 1) * w (t 2))

theorem main :
    ∀ p : Equiv.Perm (Fin 3) → ℝ,
      (∀ π, 0 ≤ p π) →
      (∑ π, p π) = 1 →
      (Realizable p ↔ FiniteCriterion p) := by
  sorry

end OMA.S_mo_268729
