import Mathlib

/-!
# Contour integral $\int_{\gamma}e^{-t\mu}(-\mu)^{-m}\log\sqrt{-\mu}d\mu$

Source: https://mathoverflow.net/questions/232186
Credit: @bufoproover

Let $m\in\mathbb{N}$ and $t>0$. Compute
$\int_{\gamma}e^{-t\mu}(-\mu)^{-m}\log\sqrt{-\mu}\,d\mu$, where
$\gamma=\{\mu:|\arg(\mu+1)|=\pi/4\}$ is traversed upward.

The natural numbers include zero, $t$ is real, and the logarithm and
square root use their principal branches. The rays are parametrized by
$\mu=-1+r(1\pm i)$ for $r>0$; the common endpoint does not affect the
integral. Upward traversal takes the lower ray inward and the upper ray
outward, so the contour integral is the outward upper-ray integral minus
the outward lower-ray integral, with the respective Jacobian factors
$1+i$ and $1-i$.

Both ray integrals are absolutely convergent. The value is $-\pi i/t$
when $m=0$ and $\pi i\,t^{m-1}(\psi(m)-\log t)/(m-1)!$ when $m>0$,
where $\psi$ is the logarithmic derivative of the Gamma function.
-/

namespace OMA.S_mo_232186

open MeasureTheory

noncomputable def rayIntegrand (v : ℂ) (m : ℕ) (t r : ℝ) : ℂ :=
  let μ : ℂ := -1 + (r : ℂ) * v
  Complex.exp (-(t : ℂ) * μ) * ((-μ) ^ m)⁻¹ *
    Complex.log (Complex.sqrt (-μ)) * v

theorem main : ∀ (m : ℕ) (t : ℝ), 0 < t →
    let upper := rayIntegrand (1 + Complex.I) m t
    let lower := rayIntegrand (1 - Complex.I) m t
    let domain := Set.Ioi (0 : ℝ)
    IntegrableOn upper domain ∧ IntegrableOn lower domain ∧
      (∫ r in domain, upper r) - (∫ r in domain, lower r) =
        (if m = 0 then
          -(Real.pi : ℂ) * Complex.I / (t : ℂ)
        else
          (Real.pi : ℂ) * Complex.I * (t : ℂ) ^ (m - 1 : ℕ) *
            (logDeriv Complex.Gamma (m : ℂ) - (Real.log t : ℂ)) /
            (Nat.factorial (m - 1) : ℂ)) := by
  sorry

end OMA.S_mo_232186
