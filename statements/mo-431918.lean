import Mathlib

/-!
# Bounds on the expectation of a product of zonal spherical harmonics

Source: https://mathoverflow.net/questions/431918
Credit: @bufoproover

Let X be uniformly distributed on the Euclidean unit sphere S^{d−1} in ℝ^d,
with normalized surface measure. For a pole a on the sphere and a nonnegative
integer k, let Z_{a,k} be the real zonal spherical harmonic of degree k with
positive value at a and with E[Z_{a,k}(X)^2] = 1. It is obtained by dividing
C_k^{(d−2)/2}(⟨a,x⟩) by its L² norm for that probability measure.

Take s ≥ 1 poles a₁, …, aₛ, indexed by `Fin s` in Lean. Suppose s ≪ d and
|⟨aᵢ,aⱼ⟩| ≤ δ for all distinct indices, where δ is real and δ ≥ 1/√d.
For arbitrary nonnegative integer degrees k₁, …, kₛ, put K = ∑ᵢ kᵢ. Is the
signed expectation E[∏ᵢ Z_{aᵢ,kᵢ}(X)] at most (sδ)^{Ω(K)}?

The proposed bound is stated with absolute constants c > 0 and 0 < ε < 1/2:
s ≪ d means s ≤ εd, and the right-hand side is (sδ)^(cK), with a real
exponent. This threshold ensures d ≥ 3 for the Gegenbauer formula. The same
constants must work for all permitted dimensions, poles, degrees, and δ,
with no upper bound on the degrees or on sδ.
-/

namespace OMA.S_mo_431918

open MeasureTheory
open scoped BigOperators

abbrev Sphere (d : ℕ) :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)

noncomputable def sphereProbability (d : ℕ) : Measure (Sphere d) :=
  ProbabilityTheory.cond
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ

noncomputable def gegenbauer (lam : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k / 2 + 1),
    ((-1 : ℝ) ^ j * (ascPochhammer ℝ (k - j)).eval lam *
      (2 * t) ^ (k - 2 * j)) /
      ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ))

noncomputable def zonal {d : ℕ} (a : Sphere d) (k : ℕ) (x : Sphere d) : ℝ :=
  let g : Sphere d → ℝ := fun y =>
    gegenbauer (((d : ℝ) - 2) / 2) k (inner ℝ a.1 y.1)
  g x / Real.sqrt (∫ y : Sphere d, (g y) ^ 2 ∂(sphereProbability d))

theorem main :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 / 2 ∧
      ∀ (d s : ℕ) (δ : ℝ) (a : Fin s → Sphere d) (k : Fin s → ℕ),
        0 < s →
        (s : ℝ) ≤ ε * (d : ℝ) →
        1 / Real.sqrt (d : ℝ) ≤ δ →
        (∀ i j : Fin s, i ≠ j → |inner ℝ (a i).1 (a j).1| ≤ δ) →
        let K : ℕ := ∑ i : Fin s, k i
        (∫ x : Sphere d, (∏ i : Fin s, zonal (a i) (k i) x) ∂(sphereProbability d)) ≤
          Real.rpow ((s : ℝ) * δ) (c * (K : ℝ)) := by
  sorry

end OMA.S_mo_431918
