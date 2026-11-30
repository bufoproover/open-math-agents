import Mathlib

/-!
# Tauberian theorem wanted

Source: https://mathoverflow.net/questions/157888
Credit: @bufoproover

Suppose f and g are nonnegative, nonincreasing, continuous real-valued kernels
on [0, ∞), integrable on (0, ∞), with f(0) = g(0) = 1. Continuity at zero
means continuity from the right. Suppose a is real-valued and continuous on
(0, ∞) and integrable on every compact subset of (0, ∞).

For each real x > 0, define F(x) = ∫₀^∞ f(xt) a(t) dt and
G(x) = ∫₀^∞ g(xt) a(t) dt. These are finite Lebesgue integrals: both
integrands are required to be integrable on (0, ∞) for every x > 0.
Suppose the suprema of |F(x)| and |G(x)| over x > 0 are finite.
The conjecture is that liminf F(x) = liminf G(x) as x approaches zero
through positive values, without requiring either ordinary limit to exist.
-/

namespace OMA.S_mo_157888

open MeasureTheory
open scoped Topology

def Claim : Prop :=
    ∀ (f g a : ℝ → ℝ),
      (∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ f u) →
      (∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ g u) →
      AntitoneOn f (Set.Ici 0) →
      AntitoneOn g (Set.Ici 0) →
      ContinuousOn f (Set.Ici 0) →
      ContinuousOn g (Set.Ici 0) →
      IntegrableOn f (Set.Ioi 0) volume →
      IntegrableOn g (Set.Ioi 0) volume →
      f 0 = 1 →
      g 0 = 1 →
      LocallyIntegrableOn a (Set.Ioi 0) volume →
      ContinuousOn a (Set.Ioi 0) →
      (∀ x : ℝ, 0 < x →
        IntegrableOn (fun t => f (x * t) * a t) (Set.Ioi 0) volume) →
      (∀ x : ℝ, 0 < x →
        IntegrableOn (fun t => g (x * t) * a t) (Set.Ioi 0) volume) →
      let F : ℝ → ℝ := fun x => ∫ t in Set.Ioi (0 : ℝ), f (x * t) * a t ∂volume
      let G : ℝ → ℝ := fun x => ∫ t in Set.Ioi (0 : ℝ), g (x * t) * a t ∂volume
      BddAbove (Set.image (fun x => |F x|) (Set.Ioi 0)) →
      BddAbove (Set.image (fun x => |G x|) (Set.Ioi 0)) →
      Filter.liminf F (𝓝[>] (0 : ℝ)) = Filter.liminf G (𝓝[>] (0 : ℝ))


theorem main : Claim := by
  sorry

end OMA.S_mo_157888
