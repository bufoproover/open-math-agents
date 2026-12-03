import Mathlib

/-!
# Integrating a product of integrals involving Bessel functions

Source: https://mathoverflow.net/questions/260045
Credit: @bufoproover

Let `α` and `k` range over the Euclidean plane, with `‖α‖ ≥ 1` in the inner
integral and `‖k‖ ≥ 1` in the outer integral, so in particular `k ≠ 0`.
The real parameter `ρ` is large and positive and is held fixed in both
integrations. Let `J₁` be the Bessel function of the first kind of order one,
defined by its power series with index `n` ranging over the natural numbers
starting at zero.

For each `k` in the outer domain, integrate
`J₁(ρ ‖α‖) J₁(ρ ‖k - α‖) / (‖α‖ ‖k - α‖)` over the inner domain.
At `α = k`, use the removable value `ρ / 2` for the factor
`J₁(ρ ‖k - α‖) / ‖k - α‖`. Square the resulting inner integral and
integrate it over the outer domain. Both integrals use planar Lebesgue measure.

Show that for all sufficiently large `ρ` the inner integrand is integrable for
every `k` in the outer domain, the squared inner integral is integrable on the
outer domain, and the resulting outer integral is `O(ρ⁻²)` as `ρ → +∞`.
-/

namespace OMA.S_mo_260045

open MeasureTheory Filter

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def exterior : Set Plane := {x | 1 ≤ ‖x‖}

noncomputable def besselJOne (z : ℝ) : ℝ :=
  tsum (fun n : ℕ =>
    (-1 : ℝ) ^ n * (z / 2) ^ (2 * n + 1) /
      ((Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ)))

noncomputable def besselQuotient (ρ r : ℝ) : ℝ := by
  classical
  exact if r = 0 then ρ / 2 else besselJOne (ρ * r) / r

noncomputable def innerIntegrand (ρ : ℝ) (k α : Plane) : ℝ :=
  besselQuotient ρ ‖α‖ * besselQuotient ρ ‖k - α‖

noncomputable def innerIntegral (ρ : ℝ) (k : Plane) : ℝ :=
  ∫ α in exterior, innerIntegrand ρ k α ∂volume

theorem main :
    (∀ᶠ (ρ : ℝ) in atTop,
      (∀ k ∈ exterior, IntegrableOn (innerIntegrand ρ k) exterior volume) ∧
      IntegrableOn (fun k => (innerIntegral ρ k) ^ 2) exterior volume) ∧
    Asymptotics.IsBigO atTop
      (fun ρ : ℝ => ∫ k in exterior, (innerIntegral ρ k) ^ 2 ∂volume)
      (fun ρ : ℝ => (ρ ^ 2)⁻¹) := by
  sorry

end OMA.S_mo_260045
