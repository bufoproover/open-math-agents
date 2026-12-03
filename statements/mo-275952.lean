import Mathlib

/-!
# Series representation of multiplication of two modified Bessel function

Source: https://mathoverflow.net/questions/275952
Credit: @bufoproover

Watson gives a series for the product of ordinary Bessel functions
`J_μ(az) J_ν(bz)` in terms of Gauss hypergeometric functions `₂F₁`. What is
the corresponding series for `I_μ(az) K_ν(bz)`, the product of modified
Bessel functions of different kinds? The case `ν = n` for an integer `n`
is of particular interest. ([mathoverflow.net](https://mathoverflow.net/questions/275952/series-representation-of-multiplication-of-two-modified-bessel-function))

The orders and parameters are complex. Both `az` and `bz` lie off the
nonpositive real axis, and powers of `az/2` and `bz/2` use the principal
logarithm of each argument separately. No relation between `a` and `b`
is required. The functions `I` and `K` use the normalizations of DLMF
10.25.2 and 10.27.4–5, with the removable order limit for `K` at every
integer, including zero and negative integers. ([dlmf.nist.gov](https://dlmf.nist.gov/10.25.ii))

For auxiliary order `s`, let `T_k(s)` be the kth summand of the product
expansion for `I_μ(az) I_s(bz)`, including both principal powers and
`z^(2k)`. Its coefficient uses `₂F₁(-k, -s-k; μ+1; a²/b²)`, which
terminates at index `k`. At a Gamma pole in the coefficient formula,
use the finite Cauchy-product sum over `j = 0, ..., k`, with reciprocal
Gamma zero at the poles. ([leanprover-community.github.io](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/OrdinaryHypergeometric.html))

The requested series runs over `k = 0, 1, 2, ...` and must converge to
the product. At noninteger order its terms are `T_k(-ν) - T_k(ν)`
multiplied by `π/(2 sin(πν))`. At integer order `n`, its terms are
the sum of the complex order derivatives of `T_k` at `-n` and `n`,
multiplied by `(-1)^(n+1)/2`. ([dlmf.nist.gov](https://dlmf.nist.gov/10.27.E6))
-/

namespace OMA.S_mo_275952

open scoped BigOperators

noncomputable def iCoeff (s : ℂ) (j : ℕ) : ℂ :=
  ((j.factorial : ℂ) * Complex.Gamma (s + (j : ℂ) + 1))⁻¹

noncomputable def modifiedI (s w : ℂ) : ℂ :=
  Complex.cpow (w / 2) s *
    (∑' j : ℕ, iCoeff s j * (w ^ (2 : ℕ) / 4) ^ j)

noncomputable def modifiedK (ν w : ℂ) : ℂ := by
  classical
  exact
    if ∃ n : ℤ, ν = (n : ℂ) then
      -(deriv (fun s => modifiedI s w) (-ν) + deriv (fun s => modifiedI s w) ν) /
        (2 * Complex.cos ((Real.pi : ℂ) * ν))
    else
      (Real.pi : ℂ) * (modifiedI (-ν) w - modifiedI ν w) /
        (2 * Complex.sin ((Real.pi : ℂ) * ν))

noncomputable def productCoeff (μ s a b : ℂ) (k : ℕ) : ℂ := by
  classical
  exact
    if Complex.Gamma (μ + 1) = 0 ∨ Complex.Gamma (s + (k : ℂ) + 1) = 0 ∨ b = 0 then
      ∑ j ∈ Finset.range (k + 1),
        iCoeff μ j * iCoeff s (k - j) *
          (a ^ (2 : ℕ) / 4) ^ j * (b ^ (2 : ℕ) / 4) ^ (k - j)
    else
      (b ^ (2 : ℕ) / 4) ^ k *
        ordinaryHypergeometric (-(k : ℂ)) (-s - (k : ℂ)) (μ + 1)
          (a ^ (2 : ℕ) / b ^ (2 : ℕ)) /
        ((k.factorial : ℂ) * Complex.Gamma (μ + 1) * Complex.Gamma (s + (k : ℂ) + 1))

noncomputable def productTerm (μ a b z : ℂ) (k : ℕ) (s : ℂ) : ℂ :=
  Complex.cpow (a * z / 2) μ * Complex.cpow (b * z / 2) s *
    productCoeff μ s a b k * z ^ (2 * k)

theorem main :
    ∀ μ a b z : ℂ, a * z ∈ Complex.slitPlane → b * z ∈ Complex.slitPlane →
      (∀ ν : ℂ, (∀ n : ℤ, ν ≠ (n : ℂ)) →
        HasSum
          (fun k : ℕ =>
            (Real.pi : ℂ) * (productTerm μ a b z k (-ν) - productTerm μ a b z k ν) /
              (2 * Complex.sin ((Real.pi : ℂ) * ν)))
          (modifiedI μ (a * z) * modifiedK ν (b * z))) ∧
      (∀ n : ℤ,
        HasSum
          (fun k : ℕ =>
            ((-1 : ℂ) ^ (n + 1 : ℤ) / 2) *
              (deriv (productTerm μ a b z k) (-(n : ℂ)) +
                deriv (productTerm μ a b z k) (n : ℂ)))
          (modifiedI μ (a * z) * modifiedK (n : ℂ) (b * z))) := by
  sorry

end OMA.S_mo_275952
