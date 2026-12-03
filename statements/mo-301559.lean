import Mathlib

/-!
# Is a Sobolev map with smooth minors smooth on the whole domain?

Source: https://mathoverflow.net/questions/301559
Credit: @bufoproover

Let d ≥ 3 and 2 ≤ k ≤ d − 1 be integers, with at least one of k and d odd.
Let Ω be an open subset of ℝᵈ and let f belong to W¹ᵖ(Ω, ℝᵈ) for some
1 ≤ p ≤ ∞. Suppose the determinant of the weak Jacobian df is positive
almost everywhere and its kth exterior power is smooth. Must f be smooth
on all of Ω, not just on the open full-measure set where the smooth
representative of the exterior power is invertible? The statement below
records the affirmative assertion asked about in the source.

Coordinates are indexed by Fin d, starting at zero. Sobolev membership
means that f and the entries of a measurable weak Jacobian J belong to Lᵖ
on Ω. The entry in row i and column j is the weak derivative of component i
in coordinate direction j, tested against every smooth scalar test function
with compact support contained in Ω.

The entries of the kth exterior power are the determinants of the k × k
submatrices obtained by selecting rows and columns in increasing order.
Smoothness of the exterior power means that each such minor agrees almost
everywhere with a C∞ function on Ω. The conclusion asks for a C∞ map on all
of Ω that agrees almost everywhere with f. All integrals and almost-everywhere
conditions use Lebesgue measure restricted to Ω. Functions are represented
on the ambient space, with no condition on their values outside Ω.
-/

namespace OMA.S_mo_301559

open MeasureTheory
open scoped ContDiff

abbrev RSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

def IsSobolevWithJacobian {d : ℕ} (Ω : TopologicalSpace.Opens (RSpace d))
    (p : ENNReal) (f : RSpace d → RSpace d)
    (J : RSpace d → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  let μ : Measure (RSpace d) := volume.restrict (Ω : Set (RSpace d))
  MemLp f p μ ∧
    ∀ i j : Fin d,
      Measurable (fun x => J x i j) ∧
      MemLp (fun x => J x i j) p μ ∧
      ∀ φ : TestFunction Ω ℝ ⊤,
        (∫ x, f x i *
          (fderiv ℝ (φ : RSpace d → ℝ) x) (EuclideanSpace.basisFun (Fin d) ℝ j) ∂μ) =
          -(∫ x, J x i j * φ x ∂μ)

theorem main :
    ∀ (d k : ℕ), 3 ≤ d → 2 ≤ k → k ≤ d - 1 → (Odd k ∨ Odd d) →
      ∀ (Ω : TopologicalSpace.Opens (RSpace d)) (p : ENNReal), 1 ≤ p →
        ∀ (f : RSpace d → RSpace d) (J : RSpace d → Matrix (Fin d) (Fin d) ℝ),
          let μ : Measure (RSpace d) := volume.restrict (Ω : Set (RSpace d))
          IsSobolevWithJacobian Ω p f J →
          (∀ᵐ x ∂μ, 0 < (J x).det) →
          (∀ (r c : Fin k ↪o Fin d), ∃ m : RSpace d → ℝ,
            ContDiffOn ℝ ∞ m (Ω : Set (RSpace d)) ∧
              (fun x => ((J x).submatrix r c).det) =ᵐ[μ] m) →
          ∃ g : RSpace d → RSpace d,
            ContDiffOn ℝ ∞ g (Ω : Set (RSpace d)) ∧ g =ᵐ[μ] f := by
  sorry

end OMA.S_mo_301559
