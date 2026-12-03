import Mathlib

/-!
# Is linear combination of dependent exponential family random variables(multinomial, normal) in exponential family?

Source: https://mathoverflow.net/questions/364549
Credit: @bufoproover

Let `X_i` be multinomial counts and `Y_j` normal random variables, and let
`a_i`, `b_i`, and `c_j` be real constants. The variables taken together are
dependent. Does the law of
`Z = ∑_{i=1}^n a_i (X_i - b_i) + ∑_{j=1}^m c_j Y_j`
belong to an exponential family? More generally, do exponential families
remain closed under finite linear combinations of random variables? The
source asks for a proof or reference if yes, and a counterexample otherwise.
Both claims are false in general.

Membership is interpreted for a parameterized collection of laws, not a
single law. The collection must be contained in one finite-dimensional
exponential family: its probability laws have densities of the form
`exp (∑_k η(t,k) T_k(x) - A(t))` relative to one fixed base measure,
with measurable real statistics `T_k` and finite real parameters and
normalizers. The marginal collection for each variable may belong to a
different exponential family.

The real-valued formula uses a multinomial count in the sense of one
category count, whose law is binomial, viewed on the reals. Trial counts
are natural numbers, and category probabilities are in the closed unit
interval, subject to each marginal collection belonging to an exponential
family. Normal laws have real means and strictly positive variances.
The lengths are natural numbers, `Fin n` and `Fin m` index the displayed
sums starting at zero instead of one, and empty sums are zero. The
variables are measurable on a common sample space, with a probability
measure at each parameter value. The coefficients and offsets do not
vary with the parameter. Dependence in the first question means failure
of joint independence at each parameter value; the general question
places no independence restriction.
-/

namespace OMA.S_mo_364549

open MeasureTheory ProbabilityTheory
open scoped BigOperators

def InExponentialFamily {Θ : Type*} (law : Θ → Measure ℝ) : Prop :=
  (∀ t, IsProbabilityMeasure (law t)) ∧
    ∃ (d : ℕ) (ν : Measure ℝ) (T : Fin d → ℝ → ℝ)
      (η : Θ → Fin d → ℝ) (A : Θ → ℝ),
      (∀ k, Measurable (T k)) ∧
        ∀ t, law t = ν.withDensity (fun x =>
          ENNReal.ofReal (Real.exp ((∑ k, η t k * T k x) - A t)))

theorem main :
    (¬ ∀ (Θ Ω : Type) [MeasurableSpace Ω] (P : Θ → ProbabilityMeasure Ω)
        (n m : ℕ) (X : Θ → Fin n → Ω → ℝ) (Y : Θ → Fin m → Ω → ℝ)
        (a b : Fin n → ℝ) (c : Fin m → ℝ),
      (∀ t i, Measurable (X t i)) →
      (∀ t j, Measurable (Y t j)) →
      (∀ t i, ∃ (N : ℕ) (p : Set.Icc (0 : ℝ) 1),
        (P t : Measure Ω).map (X t i) =
          (ProbabilityTheory.binomial N p).map (fun k : ℕ => (k : ℝ))) →
      (∀ i, InExponentialFamily (fun t => (P t : Measure Ω).map (X t i))) →
      (∀ t j, ∃ (μ : ℝ) (v : NNReal),
        0 < v ∧ (P t : Measure Ω).map (Y t j) = gaussianReal μ v) →
      (∀ t, ¬ iIndepFun
        (fun (k : Fin n ⊕ Fin m) (ω : Ω) => Sum.elim (X t) (Y t) k ω)
        (P t : Measure Ω)) →
      InExponentialFamily (fun t => (P t : Measure Ω).map (fun ω =>
        (∑ i, a i * (X t i ω - b i)) + (∑ j, c j * Y t j ω)))) ∧
    (¬ ∀ (Θ Ω : Type) [MeasurableSpace Ω] (P : Θ → ProbabilityMeasure Ω)
        (n : ℕ) (X : Θ → Fin n → Ω → ℝ) (a : Fin n → ℝ),
      (∀ t i, Measurable (X t i)) →
      (∀ i, InExponentialFamily (fun t => (P t : Measure Ω).map (X t i))) →
      InExponentialFamily (fun t => (P t : Measure Ω).map (fun ω =>
        ∑ i, a i * X t i ω))) := by
  sorry

end OMA.S_mo_364549
