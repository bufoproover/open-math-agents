import Mathlib

/-!
# Consecutive integers with no large prime factors

Source: https://mathoverflow.net/questions/103885
Credit: @bufoproover

Fix two positive real constants C₁ and C₂, not necessarily equal. Let k be a
sufficiently large positive integer and let A be a positive integer with
C₁ exp(2^k) ≤ A ≤ C₂ exp(2^k) and no prime divisor greater than 2^k.
For a positive integer y₀ < A, consider the products Pₛ of the k factors
y₀ + A s + i, indexed by the integers i from 1 through k, for integer indices
s from 0 through 2^k − 1. The question is whether there is always at least
one such s for which every prime divisor of Pₛ is at most 2^k.

The negative answer is that, for every sufficiently large k and every
admissible A, there is a y₀ in the stated range for which no such s exists.
The threshold for k may depend on C₁ and C₂, and no existence of an
admissible A is assumed.
-/

namespace OMA.S_mo_103885

open scoped BigOperators

def Claim : Prop :=
    ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ →
      ∃ K : ℕ, 0 < K ∧
        ∀ k : ℕ, K ≤ k →
          ∀ A : ℕ, 0 < A →
            C₁ * Real.exp ((2 ^ k : ℕ) : ℝ) ≤ (A : ℝ) →
            (A : ℝ) ≤ C₂ * Real.exp ((2 ^ k : ℕ) : ℝ) →
            (∀ p : ℕ, Nat.Prime p → p ∣ A → p ≤ 2 ^ k) →
            ∃ y₀ : ℕ, 0 < y₀ ∧ y₀ < A ∧
              ¬ (∃ s : ℕ, s < 2 ^ k ∧
                ∀ p : ℕ, Nat.Prime p →
                  p ∣ (∏ i ∈ Finset.Icc 1 k, (y₀ + A * s + i)) →
                  p ≤ 2 ^ k)


theorem main : Claim := by
  sorry

end OMA.S_mo_103885
