import Mathlib

/-!
# Bounding an expectation involving i.i.d. standard Gaussians and Rademacher

Source: https://mathoverflow.net/questions/353354
Credit: @bufoproover

Let `d` and `n` be positive integers and let `0 < γ ≤ 1`. Let
`X = (X⁽ʲ⁾)₁≤ⱼ≤ₙ` consist of independent standard `d`-dimensional Gaussian
vectors, and let `Z` be uniform on `{-1, 1}^d`, independent of `X`. Define
\[
\phi(\gamma,d,n)=-1+\exp(n\gamma^2d/2)\,
\mathbb E_X\left[
  \frac{\bigl(\mathbb E_Z[\prod_{j=1}^n(1+\gamma\langle X^{(j)},Z\rangle)]\bigr)^2}
       {\prod_{i=1}^d\cosh(\gamma\sum_{j=1}^n X_i^{(j)})}
\right].
\]
The inner product is the ordinary real dot product. The sample and coordinate
indices are represented by `Fin n` and `Fin d`, respectively, with Lean index
`r` corresponding to source index `r + 1`. The outer expectation is a real
integral over the product of standard real Gaussian laws, and the inner
expectation holds `X` fixed and averages over all sign vectors, with `true`
representing `1` and `false` representing `-1`.

The conjecture is that, assuming `γ^2 d ≤ 1`, whenever `d ≫ 1` and
`n γ^4 d ≪ 1`, one has `φ(γ,d,n) ≪ 1`. Here this means that along every
sequence indexed by the natural numbers with `d → ∞` and `n γ^4 d → 0`,
and with the parameter ranges and `γ^2 d ≤ 1` holding at every index,
`φ(γ,d,n)` tends to zero. No separate growth condition is imposed on `n`.
-/

namespace OMA.S_mo_353354

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def phi (γ : ℝ) (d n : ℕ) : ℝ :=
  let ν : Measure (Fin d → ℝ) :=
    Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  let μ : Measure (Fin n → Fin d → ℝ) :=
    Measure.pi (fun _ : Fin n => ν)
  let f : (Fin n → Fin d → ℝ) → ℝ := fun x =>
    let a : ℝ :=
      Finset.expect Finset.univ (fun z : Fin d → Bool =>
        ∏ j : Fin n, (1 + γ * dotProduct (x j) (fun i => if z i then 1 else -1)))
    let b : ℝ :=
      ∏ i : Fin d, Real.cosh (γ * (∑ j : Fin n, x j i))
    a ^ 2 / b
  Real.exp ((n : ℝ) * γ ^ 2 * (d : ℝ) / 2) * integral μ f - 1

theorem main :
    ∀ (d n : ℕ → ℕ) (γ : ℕ → ℝ),
      (∀ k, 0 < d k) →
      (∀ k, 0 < n k) →
      (∀ k, γ k ∈ Set.Ioc (0 : ℝ) 1) →
      (∀ k, (γ k) ^ 2 * (d k : ℝ) ≤ 1) →
      Tendsto d atTop atTop →
      Tendsto (fun k => (n k : ℝ) * (γ k) ^ 4 * (d k : ℝ)) atTop (nhds 0) →
      Tendsto (fun k => phi (γ k) (d k) (n k)) atTop (nhds 0) := by
  sorry

end OMA.S_mo_353354
