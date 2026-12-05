import Mathlib

/-!
# A236024: Record values in A236022.

Source: https://oeis.org/A236024
Credit: @bufoproover

A236022 orders all composite natural numbers n by increasing values of
γ(n) = log₂(n + 1) − log_{τ(n)}(σ(n)), where σ(n) is the sum of the positive
divisors of n (A000203) and τ(n) is their number (A000005). A composite is a
natural number greater than 1 that is not prime. The source does not specify
how to break ties in γ; here the smaller number comes first.

A term is a record if it is strictly greater than every term before it, so
the first term is a record. The statement compares values in this order
directly, without using numerical sequence indices.

The conjecture is that the record values are exactly 10 and the squares of
all primes (A001248).
-/

namespace OMA.S_oeis_a236024

def IsComposite (n : ℕ) : Prop :=
  1 < n ∧ ¬ Nat.Prime n

noncomputable def gammaDeviation (n : ℕ) : ℝ :=
  Real.logb 2 ((n : ℝ) + 1) -
    Real.logb (↑(ArithmeticFunction.sigma 0 n) : ℝ)
      (↑(ArithmeticFunction.sigma 1 n) : ℝ)

def Precedes (m n : ℕ) : Prop :=
  gammaDeviation m < gammaDeviation n ∨
    (gammaDeviation m = gammaDeviation n ∧ m < n)

def IsRecord (n : ℕ) : Prop :=
  IsComposite n ∧ ∀ m : ℕ, IsComposite m → Precedes m n → m < n

def Claim : Prop :=
    ∀ n : ℕ, IsRecord n ↔ n = 10 ∨ (∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2)


theorem main : Claim := by
  sorry

end OMA.S_oeis_a236024
