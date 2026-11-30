import Mathlib

/-!
# Concentration of weighted random chirp

Source: https://mathoverflow.net/questions/180445
Credit: @bufoproover

Let u be uniform on [0, 1], with law given by Lebesgue measure restricted to
that interval. For a fixed vector x in ℂ^n of Euclidean norm 1, the source
asks whether the probability that the modulus of the sum of xₖ exp(2πiuk²)
is at least (log n)^α is at most 1 / n^β for some positive real exponents
α and β. The logarithm is natural, and the sum runs over the zero-based
indices k = 0, …, n − 1, represented by Fin n. The vector is deterministic
and fixed before drawing u.

The bound is false: for every pair of positive real exponents α and β
and every natural cutoff N, there is a dimension n > N and a fixed unit
vector in that dimension for which the stated probability is strictly
greater than 1 / n^β. Equality at the threshold is included in the event.
-/

namespace OMA.S_mo_180445

open MeasureTheory
open scoped BigOperators

def Claim : Prop :=
    ∀ (α β : ℝ), 0 < α → 0 < β → ∀ N : ℕ,
      ∃ n : ℕ, N < n ∧
        ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧
          ENNReal.ofReal (1 / Real.rpow (n : ℝ) β) <
            ((volume : Measure ℝ).restrict (Set.Icc 0 1))
              {u : ℝ | Real.rpow (Real.log (n : ℝ)) α ≤
                ‖∑ k : Fin n, x k *
                  Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I *
                    (u : ℂ) * (k.val : ℂ) ^ (2 : ℕ))‖}


theorem main : Claim := by
  sorry

end OMA.S_mo_180445
