import Mathlib

/-!
# Asymptotic expansion of a sequence given by an integral with reciprocal Gamma function

Source: https://mathoverflow.net/questions/211156
Credit: @bufoproover

Find the asymptotic expansion of the positive sequence
\(I_n=-\int_0^1 n^{x-1}/\Gamma(x-1)\,dx\) as the positive integer \(n\)
tends to infinity. The source gives an upper estimate on the scale
\(1/\log n\), observes that the sequence appears to decay faster, and asks
for at least the leading term.

The integral is a real interval integral over \([0,1]\), with real
exponentiation and the reciprocal Gamma function extended by zero at its
poles. Mathlib's convention for division by zero gives these endpoint
values. The logarithm is natural. The functions are defined on all
natural numbers in Lean; the values at \(n=0,1\) do not affect the
asymptotic assertion.

With \(t=1-x\), put \(f(t)=-1/\Gamma(-t)\). The full expansion means
that for every integer \(m\geq 0\), subtracting the terms
\(f^{(k)}(0)/(\log n)^{k+1}\) for \(k=0,\ldots,m\) leaves a remainder
of order \(O(1/(\log n)^{m+2})\). The derivative of order zero is
\(f\) itself. No convergence of an infinite series is asserted.
-/

namespace OMA.S_mo_211156

open MeasureTheory

noncomputable def I (n : ℕ) : ℝ :=
  -(∫ x in (0 : ℝ)..1, Real.rpow (n : ℝ) (x - 1) / Real.Gamma (x - 1))

noncomputable def f (t : ℝ) : ℝ :=
  -(1 / Real.Gamma (-t))

theorem main : ∀ m : ℕ,
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ =>
        I n - (Finset.range (m + 1)).sum
          (fun k => iteratedDeriv k f 0 / (Real.log (n : ℝ)) ^ (k + 1)))
      (fun n : ℕ => 1 / (Real.log (n : ℝ)) ^ (m + 2)) := by
  sorry

end OMA.S_mo_211156
