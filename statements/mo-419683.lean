import Mathlib

/-!
# An oscillatory integral

Source: https://mathoverflow.net/questions/419683
Credit: @bufoproover

Let d be a positive integer and s > 0. Use ℝ^d with coordinates indexed by
Fin d, its Euclidean norm and dot product, and Lebesgue measure. Fix a smooth
real-valued cutoff η equal to one on the open unit ball about zero and with
topological support contained in the open ball of radius two about zero.

In the bounded-|v| setting of the question, fix an arbitrary upper bound R > 0
for |v|. Is there a real exponent m such that
  |∫ exp(2π i v·ξ) exp(−i w |ξ|²) η(ξ/N) / (1 + |ξ|²)^s dξ|
    ≤ C / |v|^m
for all nonzero v with |v| ≤ R, all real w with |w| ≤ 1, and all sufficiently
large real N? The integral is the complex-valued Bochner integral over all
of ℝ^d, and ξ/N means scalar multiplication by 1/N. The estimate requires
one constant C > 0 and one threshold N₀ > 0 working for all such v and w
and every N ≥ N₀. The exponent, constant, and threshold may depend on
d, s, η, and R, but not on v, w, or N.
-/

namespace OMA.S_mo_419683

open scoped ContDiff

noncomputable def oscillatoryIntegral {d : ℕ} (s : ℝ)
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d))
    (w N : ℝ) : ℂ :=
  MeasureTheory.integral MeasureTheory.volume (fun ξ : EuclideanSpace ℝ (Fin d) =>
    Complex.exp
        (Complex.ofReal (2 * Real.pi * (@Inner.inner ℝ (EuclideanSpace ℝ (Fin d)) _ v ξ)) *
          Complex.I) *
      Complex.exp (Complex.ofReal (-(w * ‖ξ‖ ^ (2 : ℕ))) * Complex.I) *
      Complex.ofReal (η (N⁻¹ • ξ)) /
      Complex.ofReal (Real.rpow (1 + ‖ξ‖ ^ (2 : ℕ)) s))

theorem main :
    ∀ (d : ℕ) (hd : 0 < d) (s : ℝ) (hs : 0 < s)
      (η : EuclideanSpace ℝ (Fin d) → ℝ) (hη_smooth : ContDiff ℝ ∞ η)
      (hη_one : ∀ x : EuclideanSpace ℝ (Fin d), x ∈ Metric.ball 0 1 → η x = 1)
      (hη_support : tsupport η ⊆ Metric.ball 0 2)
      (R : ℝ) (hR : 0 < R),
      ∃ m C N₀ : ℝ, 0 < C ∧ 0 < N₀ ∧
        ∀ (v : EuclideanSpace ℝ (Fin d)) (w N : ℝ),
          v ≠ 0 → ‖v‖ ≤ R → |w| ≤ 1 → N₀ ≤ N →
            ‖oscillatoryIntegral s η v w N‖ ≤ C / Real.rpow ‖v‖ m := by
  sorry

end OMA.S_mo_419683
