import Mathlib

/-!
# On infinite sum containing logarithmic derivative of Zeta function and Möbius function:

Source: https://mathoverflow.net/questions/386245
Credit: @bufoproover

Let ζ be the Riemann zeta function, ζ′ its complex derivative, and μ the
Möbius function. Consider
F(s) = ∑_{m≥1} μ(m) ∑_{n≥1} exp(-n/2) ζ′(mns) / (n ζ(mns)).
Both indices range over the positive integers, with the n-sum taken first.

The source asks to compute the residue at s = 1/2 of
(∫ F(s) ds + (1/(4e) - 1/(2√e)) log(s - 1/2)) / (s - 1/2)^2
and guesses that it is zero. Here e = exp(1), √e is its positive square
root, and the integral is a local complex primitive on a slit neighborhood.
Neither the additive constant of the primitive nor the choice of logarithm
branch affects the residue.

Write c = 1/(4e) - 1/(2√e). After logarithmic cancellation, the requested
residue is G(1/2), where G is the holomorphic extension at 1/2 of
F(s) + c/(s - 1/2). The statement computes this value as a convergent
series rather than assuming the guess. Group the terms by d = mn and put
a(d) = ∑_{n∣d} μ(d/n) exp(-n/2) / n, summed over positive divisors.
The d = 1 contribution is exp(-1/2)(γ + log(8π) + π/2)/2, where γ is
the Euler–Mascheroni constant. The regularized d = 2 contribution is
γ a(2), and the remaining terms are a(d) ζ′(d/2)/ζ(d/2) for every d ≥ 3.

In Lean the original sums use m = i + 1 and n = j + 1, and the remaining
series uses d = k + 3, with i, j, and k ranging over all natural numbers.
-/

namespace OMA.S_mo_386245

open scoped BigOperators

noncomputable def F (s : ℂ) : ℂ :=
  ∑' i : ℕ, (ArithmeticFunction.moebius (i + 1) : ℂ) *
    (∑' j : ℕ,
      let m := ((i + 1 : ℕ) : ℂ)
      let n := ((j + 1 : ℕ) : ℂ)
      Complex.exp (-n / 2) * logDeriv riemannZeta (m * n * s) / n)

noncomputable def logCorrection : ℂ :=
  Complex.ofReal (1 / (4 * Real.exp 1) - 1 / (2 * Real.sqrt (Real.exp 1)))

noncomputable def a (d : ℕ) : ℂ :=
  ∑ n ∈ d.divisors,
    (ArithmeticFunction.moebius (d / n) : ℂ) * Complex.exp (-(n : ℂ) / 2) / (n : ℂ)

theorem main :
    ∃ G : ℂ → ℂ,
      AnalyticAt ℂ G (1 / 2) ∧
      Filter.EventuallyEq (nhdsWithin (1 / 2 : ℂ) {s : ℂ | s ≠ 1 / 2})
        G (fun s => F s + logCorrection / (s - 1 / 2)) ∧
      G (1 / 2) =
        Complex.ofReal
          (Real.exp (-(1 / 2)) *
            (Real.eulerMascheroniConstant + Real.log (8 * Real.pi) + Real.pi / 2) / 2) +
        a 2 * Complex.ofReal Real.eulerMascheroniConstant +
        (∑' k : ℕ, a (k + 3) * logDeriv riemannZeta (((k + 3 : ℕ) : ℂ) / 2)) := by
  sorry

end OMA.S_mo_386245
