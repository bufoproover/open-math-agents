import Mathlib

/-!
# Question on globally convergent formulas for the Riemann zeta function $\zeta(s)$

Source: https://mathoverflow.net/questions/425056
Credit: @bufoproover

Can the complex exponentiation in formula (2) be moved from the inner sum to
the outer sum, as formula (3) does for formula (1)?

For each nonnegative integer cutoff $K$, formula (2) sums over $0 \le n \le K+1$
and $0 \le k \le n$, with both endpoints included. Its summand is
$\binom{n}{k}(-1)^k / ((n+1)(k+1)^{s-1})$, and the whole sum is multiplied by
$1/(s-1)$. The comparison is for every complex $s \ne 1$, where that prefactor
is defined. Powers of the positive base $k+1$ use the principal complex
logarithm, and $(-1)^k$ uses a natural-number exponent.

The affirmative answer is an exact equality before taking the limit: sum over
$k$ from $0$ through $K+1$, using the power $(k+1)^{1-s}$ once per outer term.
The coefficient multiplying $(-1)^k(k+1)^{1-s}$ is the sum of
$\binom{n}{k}/(n+1)$ over $n$ from $k$ through $K+1$, and the prefactor is unchanged.
-/

namespace OMA.S_mo_425056

open scoped BigOperators

theorem main :
    ∀ (K : ℕ) (s : ℂ), s ≠ 1 →
      (1 / (s - 1)) *
          (∑ n ∈ Finset.Icc 0 (K + 1),
            (1 / ((n : ℂ) + 1)) *
              (∑ k ∈ Finset.Icc 0 n,
                (Nat.choose n k : ℂ) *
                  ((-1 : ℂ) ^ k / Complex.cpow ((k : ℂ) + 1) (s - 1))))
        =
      (1 / (s - 1)) *
          (∑ k ∈ Finset.Icc 0 (K + 1),
            (-1 : ℂ) ^ k * Complex.cpow ((k : ℂ) + 1) (1 - s) *
              (∑ n ∈ Finset.Icc k (K + 1),
                (Nat.choose n k : ℂ) / ((n : ℂ) + 1))) := by
  sorry

end OMA.S_mo_425056
