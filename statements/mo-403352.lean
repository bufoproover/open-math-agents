import Mathlib

/-!
# An approximation problem w.r.t marginal distribution of coordinates of uniform random vector on high-dimensional unit-sphere

Source: https://mathoverflow.net/questions/403352
Credit: @bufoproover

For each integer dimension d ≥ 2, let X = (X₁, …, X_d) be uniform on the sphere
of radius √d centered at the origin in ℝ^d. Use normalized surface measure,
obtained by scaling the uniform law on the unit sphere. The sequence is indexed
by n ≥ 0 with d = n + 2, and X₁ and X₂ have Lean indices 0 and 1.

Fix a smooth function h : ℝ → ℝ. For q ∈ [-1, 1], set
f_d(q) = E[h(X₁) h(q X₁ + √(1 - q²) X₂)].
Assume each f_d is smooth on an open interval about 0 contained in [-1, 1].
The formula is extended to a real argument in Lean, but only its values on
[-1, 1] are used. Set α_d = f_d(0), β_d = f_d'(0), and γ_d = f_d(1).

For G with law N(0, 1), the source's unspecified integrability condition is
taken to mean E[h(G)²] < ∞, so the Gaussian targets are finite. Set
a = (E[h(G)])², b = (E[G h(G)])², and c = E[h(G)²]. For b we use the
source's first Hermite coefficient formula, which also equals (E[h'(G)])²
when h' is Gaussian-integrable.

The affirmative answer asserts all three limits as d → ∞:
α_d → a, β_d → b, and γ_d → c.
-/

namespace OMA.S_mo_403352

open MeasureTheory ProbabilityTheory Filter
open scoped ContDiff

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n + 2))

noncomputable def sphereLaw (n : ℕ) : Measure (Ambient n) :=
  let σ := (volume : Measure (Ambient n)).toSphere
  Measure.map
    (fun x : Metric.sphere (0 : Ambient n) 1 =>
      Real.sqrt ((n + 2 : ℕ) : ℝ) • (x : Ambient n))
    ((σ Set.univ)⁻¹ • σ)

noncomputable def correlation (h : ℝ → ℝ) (n : ℕ) (q : ℝ) : ℝ :=
  ∫ x : Ambient n,
    h (x 0) * h (q * x 0 + Real.sqrt (1 - q ^ 2) * x 1) ∂(sphereLaw n)

theorem main :
    ∀ h : ℝ → ℝ,
      ContDiff ℝ ∞ h →
      Integrable (fun x => (h x) ^ 2) (gaussianReal 0 1) →
      (∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
        ContDiffOn ℝ ∞ (correlation h n) (Set.Ioo (-ε) ε)) →
      let μ := gaussianReal 0 1
      let a := (∫ x, h x ∂μ) ^ 2
      let b := (∫ x, x * h x ∂μ) ^ 2
      let c := ∫ x, (h x) ^ 2 ∂μ
      Tendsto (fun n => correlation h n 0) atTop (nhds a) ∧
      Tendsto (fun n => deriv (correlation h n) 0) atTop (nhds b) ∧
      Tendsto (fun n => correlation h n 1) atTop (nhds c) := by
  sorry

end OMA.S_mo_403352
