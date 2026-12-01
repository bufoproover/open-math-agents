import Mathlib

/-!
# Probability $k$ bins are non-empty.

Source: https://mathoverflow.net/questions/131324
Credit: @bufoproover

In the Bloom filter model, place `N = n * k` balls independently and uniformly
into `m` bins. Independently of the placements, a query makes `k` independent
uniform draws from the bins, with replacement. It succeeds if every bin it
draws contains at least one ball. What is the exact success probability, and,
for fixed `m` and `n`, which `k` minimize it, without assuming that the
occupancies of the bins are independent?

The parameters `m`, `n`, and `k` are positive integers, with no restriction
`k ≤ m`. Bins, balls, and query draws are indexed from zero. Each outcome is
a pair of functions assigning bins to balls and to query draws, respectively.
All such pairs are equally likely, and success means that the range of the
query function is contained in the range of the placement function.

An exact answer gives the probability by summing over the possible occupied
bin counts `j` from `0` through `m`. For `m = 1`, every positive `k` minimizes
the probability. For `m > 1`, the minimizing values are exactly those that
minimize the formula on `1 ≤ k ≤ m * m`, with all ties retained. Here a
global minimizer is compared with every positive integer query length, using
`n` times that query length as the number of balls in each comparison.
-/

namespace OMA.S_mo_131324

open scoped BigOperators

abbrev Trial (m n k : ℕ) :=
  (Fin (n * k) → Fin m) × (Fin k → Fin m)

noncomputable def successProbability (m n k : ℕ) : ℚ := by
  classical
  let successes : Finset (Trial m n k) :=
    Finset.univ.filter (fun a => Set.range a.2 ⊆ Set.range a.1)
  exact (successes.card : ℚ) / (Fintype.card (Trial m n k) : ℚ)

def occupancyFormula (m n k : ℕ) : ℚ :=
  let count : ℕ :=
    ∑ j ∈ Finset.range (m + 1),
      Nat.descFactorial m j * Nat.stirlingSecond (n * k) j * j ^ k
  (count : ℚ) / (m : ℚ) ^ (n * k + k)

def Claim : Prop :=
    ∀ (m n : ℕ), 0 < m → 0 < n →
      (∀ k : ℕ, 0 < k → successProbability m n k = occupancyFormula m n k) ∧
      (∀ k : ℕ, 0 < k →
        ((∀ l : ℕ, 0 < l → successProbability m n k ≤ successProbability m n l) ↔
          m = 1 ∨
            (k ≤ m * m ∧
              ∀ l : ℕ, 0 < l → l ≤ m * m →
                occupancyFormula m n k ≤ occupancyFormula m n l)))


theorem main : Claim := by
  sorry

end OMA.S_mo_131324
