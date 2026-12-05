import Mathlib

/-!
# Is the central limit theorem valid in finitely additive probability spaces?

Source: https://mathoverflow.net/questions/499646
Credit: @bufoproover

The intended question is the classical i.i.d. central limit theorem for
finitely additive probabilities. Let P be a finitely additive probability on
a Boolean algebra A of subsets of Ω, not necessarily a σ-algebra. Let
X₁, X₂, … be independent, identically distributed real random variables, each
with mean zero and variance one. For every real r, does the probability that
(X₁ + ⋯ + Xₙ) / √n is at most r tend to the standard normal cumulative
distribution function at r as n tends to infinity? The source display has
√n as a multiplier and the Gaussian density as the limit; the normalization
and limit here are those of the classical central limit theorem asked about
in the text.

A random variable pulls every real interval back to an event in A. Identical
distribution means agreement on the preimages of sets in the algebra generated
by real intervals. Independence means that for every finite set of distinct
indices and a choice of one set from the real interval algebra for each index,
the probability of the intersection of their preimages is the product of
their probabilities.

The nonnegative integral is the supremum of the integrals of finite-valued
nonnegative simple functions lying pointwise below the integrand, with all
their level sets in A. This implements bounded simple approximation followed
by lower approximation for unbounded functions. A finite signed integral is
the difference of the finite integrals of the positive and negative parts.
Variance is the integral of the squared deviation from the mean.

The indices and n are positive integers, and the sum runs from 1 through n
inclusive. The threshold events for the normalized sums, for every n and r,
must belong to A for their probabilities to be defined. The assertion is
pointwise convergence of these real probabilities at every real r.
-/

namespace OMA.S_mo_499646

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

def realIntervalAlgebra : Set (Set ℝ) :=
  generateSetAlgebra
    (Set.range (Set.Iic : ℝ → Set ℝ) ∪ Set.range (Set.Iio : ℝ → Set ℝ))

noncomputable def chargeLowerIntegral {Ω : Type*} {A : Set (Set Ω)}
    (P : AddContent ℝ≥0∞ A) (f : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  sSup {v : ℝ≥0∞ | ∃ (s : Ω → ℝ≥0∞) (t : Finset ℝ≥0∞),
    (∀ ω, s ω ∈ t) ∧
    (∀ a ∈ t, a ≠ ⊤ ∧ s ⁻¹' {a} ∈ A) ∧
    (∀ ω, s ω ≤ f ω) ∧
    v = ∑ a ∈ t, a * P (s ⁻¹' {a})}

def HasChargeIntegral {Ω : Type*} {A : Set (Set Ω)}
    (P : AddContent ℝ≥0∞ A) (f : Ω → ℝ) (m : ℝ) : Prop :=
  let p := chargeLowerIntegral P (fun ω => ENNReal.ofReal (f ω))
  let q := chargeLowerIntegral P (fun ω => ENNReal.ofReal (-f ω))
  p ≠ ⊤ ∧ q ≠ ⊤ ∧ p.toReal - q.toReal = m

theorem main :
    ∀ {Ω : Type*} {A : Set (Set Ω)}, IsSetAlgebra A →
    ∀ (P : AddContent ℝ≥0∞ A), P Set.univ = 1 →
    ∀ (X : ℕ+ → Ω → ℝ),
    (∀ i : ℕ+, ∀ B ∈ realIntervalAlgebra, X i ⁻¹' B ∈ A) →
    (∀ i j : ℕ+, ∀ B ∈ realIntervalAlgebra,
      P (X i ⁻¹' B) = P (X j ⁻¹' B)) →
    (∀ (s : Finset ℕ+) (B : ℕ+ → Set ℝ),
      (∀ i ∈ s, B i ∈ realIntervalAlgebra) →
      P (⋂ i ∈ s, X i ⁻¹' (B i)) = ∏ i ∈ s, P (X i ⁻¹' (B i))) →
    (∀ i : ℕ+, HasChargeIntegral P (X i) 0 ∧
      HasChargeIntegral P (fun ω => (X i ω - 0) ^ (2 : ℕ)) 1) →
    let E : ℕ+ → ℝ → Set Ω := fun n r =>
      {ω | (∑ i ∈ Finset.Icc 1 n, X i ω) / Real.sqrt ((n : ℕ) : ℝ) ≤ r}
    (∀ n r, E n r ∈ A) →
    ∀ r : ℝ, Tendsto (fun n => (P (E n r)).toReal) atTop
      (nhds (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) r)) := by
  sorry

end OMA.S_mo_499646
