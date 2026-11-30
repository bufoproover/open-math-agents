import Mathlib

/-!
# Euler series with milder divergence

Source: https://mathoverflow.net/questions/198419
Credit: @bufoproover

The harmonic sum through n minus ln n tends to the Euler–Mascheroni constant,
and the sum of the reciprocals of the primes p ≤ n minus ln ln n tends to the
Mertens constant. Can this pattern be continued one step further?

Does there exist a set S of positive natural numbers and a real constant γ₃
such that the sum of 1/k over k in S with 1 ≤ k ≤ n, minus ln ln ln n,
tends to γ₃ as n tends to infinity through the natural numbers?

The cutoff is inclusive, and each selected index is counted once. Reciprocals
are taken in ℝ, and ln is the natural logarithm. Mathlib's total real logarithm
agrees with the usual logarithm on all the arguments for sufficiently large n.
-/

namespace OMA.S_mo_198419

def Claim : Prop :=
    ∃ (S : Set ℕ) (γ₃ : ℝ),
      S ⊆ Set.Ioi (0 : ℕ) ∧
        Filter.Tendsto
          (fun n : ℕ =>
            Finset.sum
                (@Finset.filter ℕ (fun k => k ∈ S)
                  (fun k => Classical.propDecidable (k ∈ S)) (Finset.Icc 1 n))
                (fun k => 1 / (k : ℝ)) -
              Real.log (Real.log (Real.log (n : ℝ))))
          Filter.atTop (nhds γ₃)


theorem main : Claim := by
  sorry

end OMA.S_mo_198419
