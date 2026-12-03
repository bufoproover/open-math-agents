import Mathlib

/-!
# Two-term recurrence relation

Source: https://mathoverflow.net/questions/382934
Credit: @bufoproover

Let λ be a complex number of norm one, and let λ* denote its complex
conjugate. Consider complex sequences a and b satisfying, for every integer n,
the recurrences
  a(n + 1) = λ a(n - 1) + λ* a(n) + λ* n b(n),
  b(n + 1) = λ* b(n - 1) + λ b(n) - λ n a(n).
In the products on the right, n is cast from the integers to the complex numbers.

The question is whether there are nonzero initial data for which both sequences
tend to zero as n tends to positive infinity and as n tends to negative infinity.
For a given λ, the admissible initial data are the quadruples
(a(0), b(0), a(1), b(1)) realized by such sequences. Nonzero means that at
least one of the four entries is nonzero. The source observes that if both
sequences have finite limits, those limits must be zero and both sequences are o(n).

The range ‖1 − λ^3‖ ≤ 1 is already excluded. The remaining question, stated
affirmatively, is whether some unit-norm λ with ‖1 − λ^3‖ > 1 admits a
nonzero quadruple.
-/

namespace OMA.S_mo_382934

open scoped ComplexConjugate

def admissibleInitialData (lam : ℂ) : Set (ℂ × ℂ × ℂ × ℂ) :=
  {x | ∃ a b : ℤ → ℂ,
    x = (a 0, b 0, a 1, b 1) ∧
    (∀ n : ℤ,
      a (n + 1) = lam * a (n - 1) + conj lam * a n + conj lam * (n : ℂ) * b n ∧
      b (n + 1) = conj lam * b (n - 1) + lam * b n - lam * (n : ℂ) * a n) ∧
    Filter.Tendsto a Filter.atTop (nhds 0) ∧
    Filter.Tendsto a Filter.atBot (nhds 0) ∧
    Filter.Tendsto b Filter.atTop (nhds 0) ∧
    Filter.Tendsto b Filter.atBot (nhds 0)}

theorem main :
    ∃ lam : ℂ, ‖lam‖ = 1 ∧ 1 < ‖1 - lam ^ 3‖ ∧
      ∃ x ∈ admissibleInitialData lam, x ≠ (0, 0, 0, 0) := by
  sorry

end OMA.S_mo_382934
