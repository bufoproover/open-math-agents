import Mathlib

/-!
# probability of non-existence of a sum subset

Source: https://mathoverflow.net/questions/150524
Credit: @bufoproover

Choose a list of n distinct integers uniformly from the open interval
(−2^n, 2^n). For a fixed integer b with |b| < 2^n, what is the probability
that no subset of the list sums to b? As n tends to infinity, is this
probability 1/2 ± ε, ε, or 1 − ε, with ε tending to zero?

The length n is a natural number, and list positions are indexed by `Fin n`
from zero. Each injective tuple with entries in the interval is equally
likely. The target b is fixed before the draw and may equal a list entry.
A solution is a nonempty finite set of positions whose entries sum to b,
so the empty subset does not count even when b = 0. The probability is
the number of tuples with no solution divided by the total number of tuples.
The 1 − ε alternative is stated as convergence to 1 uniformly over all
allowed targets.
-/

namespace OMA.S_mo_150524

noncomputable def allowedIntegers (n : ℕ) : Finset ℤ :=
  Finset.Ioo (-((2 : ℤ) ^ n)) ((2 : ℤ) ^ n)

noncomputable def sampleSpace (n : ℕ) : Finset (Fin n → ℤ) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin n => allowedIntegers n)).filter
    (fun a => Function.Injective a)

noncomputable def noSubsetSumProbability (n : ℕ) (b : ℤ) : ℝ := by
  classical
  exact
    ((sampleSpace n |>.filter
      (fun a => ∀ s : Finset (Fin n), s.Nonempty → Finset.sum s a ≠ b)).card : ℝ) /
      ((sampleSpace n).card : ℝ)

def Claim : Prop :=
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ b : ℤ, b ∈ allowedIntegers n → |noSubsetSumProbability n b - 1| < ε


theorem main : Claim := by
  sorry

end OMA.S_mo_150524
