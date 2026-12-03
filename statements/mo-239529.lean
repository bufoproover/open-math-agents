import Mathlib

/-!
# Convexity of truncated expectation

Source: https://mathoverflow.net/questions/239529
Credit: @bufoproover

Let k and n be positive integers with k ≤ n, and let P be the set of
vectors x in the closed unit cube [0, 1]^n whose coordinates sum to k.
For x in P, let X₁, …, Xₙ be mutually independent Bernoulli random
variables with Pr[Xᵢ = 1] = xᵢ and Pr[Xᵢ = 0] = 1 - xᵢ. Put
X = X₁ + ⋯ + Xₙ and f(x) = E[min(X, k)]. Is f convex on P?

The remaining claim is joint convexity for n ≥ 5 and 2 ≤ k ≤ n - 2.
The cases k = 1, k = n - 1, k = n, and n ≤ 4 are settled. Convexity
is required along every segment in P, including segments on its boundary.

The coordinates are indexed by Fin n, with index i representing coordinate
i + 1 in the source. The expectation is the sum over all subsets S of
Fin n, including the empty and full subsets. The summand is min(|S|, k)
times the product of xᵢ over i in S and of 1 - xᵢ over i outside S;
empty products are 1.
-/

namespace OMA.S_mo_239529

open scoped BigOperators

def parameterSet (n k : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ i, x i) = (k : ℝ)}

noncomputable def truncatedExpectation {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
    (↑(min S.card k) : ℝ) *
      (∏ i ∈ S, x i) *
      (∏ i ∈ Finset.univ \ S, (1 - x i))

theorem main :
    ∀ (k n : ℕ), 5 ≤ n → 2 ≤ k → k + 2 ≤ n →
      ConvexOn ℝ (parameterSet n k) (truncatedExpectation k) := by
  sorry

end OMA.S_mo_239529
