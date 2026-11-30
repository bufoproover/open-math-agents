import Mathlib

/-!
# A set with not too many integers of the form $\alpha \beta^n + r$

Source: https://mathoverflow.net/questions/147431
Credit: @bufoproover

The source proposes the unshifted assertion for $\alpha\beta^n$, suggesting the
squarefree positive integers and $N=2$. It asks whether $\alpha\beta^n$ can be
replaced by $\alpha\beta^n+r$ for a fixed rational number $r$.

The affirmative assertion is that for each fixed rational $r$ there are a set
$Q$ of positive integers and a positive integer bound $N$, independent of
$\alpha$ and $\beta$, such that $Q$ has positive asymptotic density and, for
every pair of rational numbers $\alpha,\beta$, at most $N$ positive integer
exponents $n$ satisfy $\alpha\beta^n+r\in Q$. Positive asymptotic density means
that the number of elements of $Q$ in $\{1,\ldots,x\}$ divided by $x$ tends to a
strictly positive real limit as $x$ tends to infinity through the natural
numbers. Membership is tested by casting elements of $Q$ to the rationals.
The bound counts exponents, not distinct values, and constant sequences are
not excluded.
-/

namespace OMA.S_mo_147431

def Claim : Prop :=
    ∀ r : ℚ,
      ∃ (Q : Set ℕ) (N : ℕ), Q ⊆ Set.Ioi 0 ∧ 0 < N ∧
        (∃ d : ℝ, 0 < d ∧
          Filter.Tendsto
            (fun x : ℕ => ((Q ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ))
            Filter.atTop (nhds d)) ∧
        ∀ α β : ℚ,
          Set.encard {n : ℕ | 0 < n ∧ ∃ q ∈ Q, α * β ^ n + r = (q : ℚ)} ≤
            (N : ENat)


theorem main : Claim := by
  sorry

end OMA.S_mo_147431
