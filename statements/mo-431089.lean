import Mathlib

/-!
# Bounded operator on $L^2(\mathbb R^2)$

Source: https://mathoverflow.net/questions/431089
Credit: @bufoproover

Let λ be complex with Re(λ) > 0 and Im(λ) > 0. Take μ to be an arbitrary
fixed complex parameter, since the source gives no restriction on μ. For
f ∈ L²(ℂ), consider the formula
\[
(T_\lambda f)(z)=
\int_{\mathbb C} f(z-w)\,
U\left(\frac{\lambda-\mu}{2\lambda},1,\frac{\lambda}{2}|w|^2\right)
\exp\left(-\frac{\lambda}{4}|w|^2
          -i\frac{\lambda}{2}\operatorname{Im}(z\overline w)\right)\,dw.
\]
Here dw = dx dy is the usual Lebesgue measure on ℂ.

The function U is the principal-branch Tricomi confluent hypergeometric
function, denoted by ψ in the source. It is characterized on the plane slit
along the nonpositive real axis by Kummer's differential equation and the
normalization U(a,b,x) ∼ x⁻ᵃ as positive real x tends to infinity.
Its value is set to zero on the cut for the Lean definition; only the
null point w = 0 encounters the cut in the integral above.

The requested claim is that Tλ(f) belongs to L²(ℂ) for every f ∈ L²(ℂ).
The integral is an ordinary Lebesgue integral: for almost every z the
integrand is integrable in w, and the integral agrees there with a
representative of an L² element.
-/

namespace OMA.S_mo_431089

open MeasureTheory

noncomputable def tricomiU (a b : ℂ) : ℂ → ℂ :=
  Classical.epsilon fun u : ℂ → ℂ =>
    AnalyticOnNhd ℂ u Complex.slitPlane ∧
    (∀ z ∈ Complex.slitPlane,
      z * deriv (deriv u) z + (b - z) * deriv u z - a * u z = 0) ∧
    Filter.Tendsto (fun x : ℝ => u (x : ℂ) / Complex.cpow (x : ℂ) (-a))
      Filter.atTop (nhds (1 : ℂ)) ∧
    (∀ z ∉ Complex.slitPlane, u z = 0)

noncomputable def twistedIntegrand (lam μ : ℂ) (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  let r := Complex.ofReal (Complex.normSq w)
  f (z - w) * tricomiU ((lam - μ) / (2 * lam)) 1 ((lam / 2) * r) *
    Complex.exp (-(lam / 4) * r -
      (Complex.I * lam / 2) * Complex.ofReal (z * star w).im)

theorem main :
    ∀ (lam μ : ℂ), 0 < lam.re → 0 < lam.im →
      ∀ f : Lp ℂ 2 (volume : Measure ℂ),
        ∃ g : Lp ℂ 2 (volume : Measure ℂ),
          ∀ᵐ z ∂(volume : Measure ℂ),
            Integrable (twistedIntegrand lam μ (fun x => f x) z) volume ∧
            g z = (∫ w : ℂ, twistedIntegrand lam μ (fun x => f x) z w ∂volume) := by
  sorry

end OMA.S_mo_431089
