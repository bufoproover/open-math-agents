import Mathlib

/-!
# Short Diophantine definition of the sum-of-divisors function (using less than 100 variables)?

Source: https://mathoverflow.net/questions/291045
Credit: @bufoproover

Is there a single polynomial p with integer coefficients such that, for every
nonnegative integer c and every positive integer n, c is the sum of all
positive divisors of n if and only if there exist nonnegative integers
x₁, …, x₁₀₀ with p(c, n, x₁, …, x₁₀₀) = 0?

The sum counts each positive divisor once, including n itself, and is taken
over `Nat.divisors n`. The inputs and witnesses are cast to integers for
evaluation. The polynomial has slots 0 through 101: c and n occupy slots
0 and 1, and xⱼ occupies slot j + 1 for 1 ≤ j ≤ 100. The witness tuple is
indexed from 0, so its entry j − 1 is xⱼ. As in the displayed question, there
are 100 witness slots, and the polynomial is allowed to ignore some of them.
-/

namespace OMA.S_mo_291045

theorem main :
    ∃ p : MvPolynomial (Fin 102) ℤ,
      ∀ c n : ℕ, 0 < n →
        (c = Finset.sum (Nat.divisors n) (fun d => d) ↔
          ∃ x : Fin 100 → ℕ,
            MvPolynomial.eval
              (@Fin.cons 101 (fun _ => ℤ) (c : ℤ)
                (@Fin.cons 100 (fun _ => ℤ) (n : ℤ) (fun i => (x i : ℤ)))) p = 0) := by
  sorry

end OMA.S_mo_291045
