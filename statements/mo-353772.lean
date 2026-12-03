import Mathlib

/-!
# Properties of solution to Burger's equation using Cole-Hopf transformation

Source: https://mathoverflow.net/questions/353772
Credit: @bufoproover

Let m be a Borel probability measure on ℝ, let T > 0 be the time horizon, and
take σ > 0 as the parameter in the viscosity coefficient σ²/2. The initial
condition for the one-dimensional Burgers equation is Vₘ(0,x) = Fₘ(x), where
Fₘ(x) = m((−∞,x]) includes any atom at x.

For 0 < t ≤ T the Cole-Hopf formula gives Vₘ(t,x) = V₁(t,x,m) / V₂(t,x,m).
The denominator is the integral over ℝ of
exp(−(1/σ²) ((x−y)²/(2t) + ∫ₓʸ Fₘ(z) dz)).
The numerator is the integral of the same kernel multiplied by (x−y)/t.
Both outer integrals are with respect to Lebesgue measure in y, and the
inner integral is an oriented Lebesgue integral from x to y.

Show directly from this quotient, using the initial condition at t = 0,
that for every t ∈ [0,T] the function x ↦ Vₘ(t,x) is a cumulative
distribution function: it is nondecreasing and right-continuous, tends to
0 as x → −∞, and tends to 1 as x → +∞.
-/

namespace OMA.S_mo_353772

open MeasureTheory ProbabilityTheory Filter Set

noncomputable def coleHopfKernel (m : Measure ℝ) (σ t x y : ℝ) : ℝ :=
  Real.exp (-(1 / σ ^ 2) *
    ((x - y) ^ 2 / (2 * t) + (∫ z in x..y, cdf m z)))

noncomputable def burgersValue (m : Measure ℝ) (σ t x : ℝ) : ℝ :=
  if t = 0 then
    cdf m x
  else
    (∫ y, ((x - y) / t) * coleHopfKernel m σ t x y) /
      (∫ y, coleHopfKernel m σ t x y)

theorem main :
    ∀ (m : Measure ℝ) [IsProbabilityMeasure m] (σ T : ℝ),
      0 < σ → 0 < T →
      ∀ t ∈ Icc (0 : ℝ) T,
        let V := burgersValue m σ t
        Monotone V ∧
          (∀ x : ℝ, ContinuousWithinAt V (Ici x) x) ∧
          Tendsto V atBot (nhds 0) ∧
          Tendsto V atTop (nhds 1) := by
  sorry

end OMA.S_mo_353772
