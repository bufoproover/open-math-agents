import Mathlib

/-!
# System of Equations Upper Bound

Source: https://mathoverflow.net/questions/108295
Credit: @bufoproover

Let n be a positive integer. Let d₁ ≥ ⋯ ≥ dₙ be positive integers with
2 ≤ dᵢ ≤ n − 1, and let r₁, …, rₙ be positive real numbers. For each
i from 1 through n, require dᵢ to equal the sum of rᵢrⱼ / (1 + rᵢrⱼ)
over all j from 1 through n, including j = i. The degrees are cast to
real numbers in these equations.

Require the total degree to be even. For each integer k with 1 ≤ k ≤ n,
require the sum of the first k degrees to be strictly less than k(k − 1)
plus the sum of min(dᵢ, k) over i from k + 1 through n. This last sum is
zero when k = n. A Lean index i : Fin n represents position i.val + 1
in the source, so the two sums use i.val < k and k ≤ i.val, respectively.

Does there exist a single real constant c, independent of n, the degrees,
and the positive real solution, such that every coordinate of every such
solution is at most n^c? The theorem states the affirmative, with no
additional degree conditions.
-/

namespace OMA.S_mo_108295

open scoped BigOperators

def Claim : Prop :=
    ∃ c : ℝ, ∀ (n : ℕ), 0 < n →
      ∀ (d : Fin n → ℕ) (r : Fin n → ℝ),
        Antitone d →
        (∀ i, 2 ≤ d i ∧ d i ≤ n - 1) →
        (∀ i, 0 < r i) →
        (∀ i, (d i : ℝ) =
          ∑ j : Fin n, (r i * r j) / (1 + r i * r j)) →
        Even (∑ i : Fin n, d i) →
        (∀ k : ℕ, 1 ≤ k → k ≤ n →
          (∑ i ∈ (Finset.univ.filter (fun i : Fin n => i.val < k)), d i) <
            k * (k - 1) +
              (∑ i ∈ (Finset.univ.filter (fun i : Fin n => k ≤ i.val)), min (d i) k)) →
        ∀ i, r i ≤ Real.rpow (n : ℝ) c


theorem main : Claim := by
  sorry

end OMA.S_mo_108295
