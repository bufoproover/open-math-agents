import Mathlib

/-!
# Contraction of collision gain operator in W₁ implies quantitative convergence of solution to Boltzmann-type PDE?

Source: https://mathoverflow.net/questions/486745/contraction-of-collision-gain-operator-in-w-1-implies-quantitative-convergence
Credit: @bufoproover

Let ρₜ be a classical solution of ∂ₜρₜ(x) = Q₊[ρₜ](x) − ρₜ(x), with
smooth initial condition ρ₀. Time t ranges over the nonnegative reals
and x ranges over ℝ. The gain operator Q₊ acts on all Borel probability
measures on ℝ, with no first-moment restriction. Along the solution,
ρₜ and Q₊[ρₜ] are represented by nonnegative measurable Lebesgue
densities u(t, x) and g(t, x). The initial density u(0, ·) is C^∞.
For each x, u(·, x) is C¹ in time and the equation holds pointwise,
using the right time derivative at zero. The unique equilibrium ρ∞
is the unique probability law fixed by Q₊.

Suppose there is a fixed γ ∈ (0, 1) such that for every pair of probability
laws μ and ν, W₁(Q₊[μ], Q₊[ν]) ≤ γ W₁(μ, ν). Here W₁ is the extended
order-one Wasserstein distance: the infimum over couplings of the
integral of |x − y|, allowing the value +∞.

Can one deduce a quantitative rate at which W₁(ρₜ, ρ∞) tends to zero
as t tends to infinity? The source contrasts this with the squared
W₂ case, where a rate is obtained using joint convexity. The affirmative
statement uses the estimate W₁(ρₜ, ρ∞) ≤ exp(−(1 − γ)t) W₁(ρ₀, ρ∞)
for every t ≥ 0 and asserts convergence to zero in the extended
nonnegative reals even when the initial distance is infinite.
-/

namespace OMA.S_mo_486745

open MeasureTheory
open scoped ContDiff

noncomputable def W₁ (μ ν : ProbabilityMeasure ℝ) : ENNReal :=
  ⨅ π : {p : Measure (ℝ × ℝ) //
    Measure.map Prod.fst p = (μ : Measure ℝ) ∧
    Measure.map Prod.snd p = (ν : Measure ℝ)},
    lintegral π.1 (fun z => edist z.1 z.2)

def IsDensity (μ : ProbabilityMeasure ℝ) (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧
    (μ : Measure ℝ) = (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x))

def IsClassicalSolution (Q : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ)
    (ρ : ℝ → ProbabilityMeasure ℝ) : Prop :=
  ∃ u g : ℝ → ℝ → ℝ,
    ContDiff ℝ ∞ (u 0) ∧
    (∀ x : ℝ, ContDiffOn ℝ 1 (fun t => u t x) (Set.Ici (0 : ℝ))) ∧
    (∀ t : ℝ, 0 ≤ t →
      IsDensity (ρ t) (u t) ∧ IsDensity (Q (ρ t)) (g t) ∧
        ∀ x : ℝ, HasDerivWithinAt (fun s => u s x) (g t x - u t x) (Set.Ici 0) t)

theorem main :
    ∀ (Q : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ)
      (ρ : ℝ → ProbabilityMeasure ℝ) (ρinf : ProbabilityMeasure ℝ) (γ : ℝ),
      IsClassicalSolution Q ρ →
      Q ρinf = ρinf →
      (∀ μ : ProbabilityMeasure ℝ, Q μ = μ → μ = ρinf) →
      0 < γ → γ < 1 →
      (∀ μ ν : ProbabilityMeasure ℝ, W₁ (Q μ) (Q ν) ≤ ENNReal.ofReal γ * W₁ μ ν) →
      (∀ t : ℝ, 0 ≤ t →
        W₁ (ρ t) ρinf ≤ ENNReal.ofReal (Real.exp (-(1 - γ) * t)) * W₁ (ρ 0) ρinf) ∧
      Filter.Tendsto (fun t : ℝ => W₁ (ρ t) ρinf) Filter.atTop (nhds (0 : ENNReal)) := by
  sorry

end OMA.S_mo_486745
