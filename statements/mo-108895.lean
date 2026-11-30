import Mathlib

/-!
# Total variation distance between a Poisson and a distribution with known mean/variance

Source: https://mathoverflow.net/questions/108895
Credit: @bufoproover

Let μ be the Poisson law of mean 1, and let ν range over laws on the
nonnegative integers whose mean and variance are both λ. What can be said
about the infimum of the total variation distance from μ to ν? The question
proposes that this infimum equals the distance from μ to the Poisson law of
mean λ.

The parameter λ ranges over all nonnegative reals, including 0, for which
the Poisson law is concentrated at 0. The masses of ν are nonnegative reals
indexed by 0, 1, 2, … and sum to 1. The mean and variance are the sums of
the masses weighted by n and by (n − λ)², respectively; both series must
converge to λ. Total variation is half the sum of the absolute differences
of the masses. The optimization is expressed as an infimum, without assuming
attainment in its definition.
-/

namespace OMA.S_mo_108895

open ProbabilityTheory

def Admissible (r : ℝ) (p : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ p n) ∧
    HasSum p 1 ∧
    HasSum (fun n : ℕ => (n : ℝ) * p n) r ∧
    HasSum (fun n : ℕ => ((n : ℝ) - r) ^ 2 * p n) r

noncomputable def discreteTV (p q : ℕ → ℝ) : ℝ :=
  tsum (fun n : ℕ => |p n - q n|) / 2

def Claim : Prop :=
    ∀ r : NNReal,
      sInf {d : ℝ | ∃ p : ℕ → ℝ, Admissible (r : ℝ) p ∧
        d = discreteTV (poissonPMFReal 1) p} =
      discreteTV (poissonPMFReal 1) (poissonPMFReal r)


theorem main : Claim := by
  sorry

end OMA.S_mo_108895
