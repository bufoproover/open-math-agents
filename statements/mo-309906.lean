import Mathlib

/-!
# Eigenvectors of sum of SO(3) matrices

Source: https://mathoverflow.net/questions/309906
Credit: @bufoproover

When does the sum of two rotations about fixed axes have a real eigenvector
independent of both rotation angles? In dimension three, is a shared axis
the only case? What is the corresponding criterion for general SO(n) elements?

For the general question, let E be a finite-dimensional real inner-product
space. Fix for each of the two rotations a finite family of two-dimensional
planes, pairwise orthogonal within that family, and an ordered orthonormal
basis of each plane. A family of k planes is indexed by Fin k, from 0 to k − 1,
and each basis is indexed by 0 and 1. Each rotation acts on its planes by the
usual two-dimensional rotation blocks in those bases and is the identity on
their common orthogonal complement. The empty family gives the identity.

One nonzero real vector must be chosen before either angle tuple is varied.
Each angle ranges independently over all real numbers in radians, including
zero. The real eigenvalue of the sum may depend on both tuples. Such a vector
exists if and only if the intersection of the orthogonal complements of all
planes from both families is nonzero. For one plane in each family in
dimension three, this means the two axis lines coincide, rather than merely
that the rotations commute at a particular pair of angles.
-/

namespace OMA.S_mo_309906

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def planeRotationCorrection (P : Submodule ℝ E)
    (b : OrthonormalBasis (Fin 2) ℝ P) (θ : ℝ) : Module.End ℝ E :=
  letI : Fact (Module.finrank ℝ P = 2) :=
    ⟨by simpa using Module.finrank_eq_card_basis b.toBasis⟩
  let R : P ≃ₗᵢ[ℝ] P := b.toBasis.orientation.rotation (θ : Real.Angle)
  P.subtype.comp
    ((R.toLinearEquiv.toLinearMap - LinearMap.id).comp
      P.orthogonalProjectionOnto.toLinearMap)

noncomputable def blockRotation {k : ℕ} (P : Fin k → Submodule ℝ E)
    (b : ∀ i, OrthonormalBasis (Fin 2) ℝ (P i))
    (θ : Fin k → ℝ) : Module.End ℝ E :=
  LinearMap.id + ∑ i, planeRotationCorrection (P i) (b i) (θ i)

theorem main :
    ∀ {k l : ℕ} (P : Fin k → Submodule ℝ E) (Q : Fin l → Submodule ℝ E)
      (bP : ∀ i, OrthonormalBasis (Fin 2) ℝ (P i))
      (bQ : ∀ j, OrthonormalBasis (Fin 2) ℝ (Q j)),
      Pairwise (fun i j => P i ≤ (P j).orthogonal) →
      Pairwise (fun i j => Q i ≤ (Q j).orthogonal) →
      ((∃ v : E, v ≠ 0 ∧
        ∀ (α : Fin k → ℝ) (β : Fin l → ℝ), ∃ μ : ℝ,
          v ∈ Module.End.eigenspace (blockRotation P bP α + blockRotation Q bQ β) μ) ↔
        ((⨅ i, (P i).orthogonal) ⊓ (⨅ j, (Q j).orthogonal)) ≠ ⊥) := by
  sorry

end OMA.S_mo_309906
