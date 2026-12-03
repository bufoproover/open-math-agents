import Mathlib

/-!
# What are the John ellipsoids for a pair of (9- and 15-dimensional) convex sets of 4 × 4 positive-definite matrices?

Source: https://mathoverflow.net/questions/369287
Credit: @bufoproover

Let A be the 9-dimensional set of real symmetric positive-definite trace-one
4 × 4 matrices, and let B be the 15-dimensional set of complex Hermitian
positive-definite trace-one 4 × 4 matrices. Determine their John ellipsoids,
whether either set is centrally symmetric, how the ellipsoids intersect the
respective positive-partial-transpose (PPT) subsets, and whether they coincide
with the largest inscribed balls. Determine also the John ellipsoids of the
PPT subsets. The source gives the PPT volume fractions 29/64 for A and 8/33
for B as background.

Rows and columns are indexed lexicographically by `Fin 2 × Fin 2`, with
each coordinate ranging from 0 to 1. Partial transpose takes the entry at
`((i,a),(j,b))` from `((i,b),(j,a))`, transposing each 2 × 2 block in place.
The strict PPT condition requires both the matrix and its partial transpose
to be positive definite.

All geometry is real, in the trace-one affine space translated by subtracting
I/4. Distances use the Frobenius norm. Lebesgue volume is computed in fixed
real linear coordinates on the trace-zero space; the resulting common
positive scale factor does not affect volume comparisons. For the closed
bodies, replace positive definiteness by positive semidefiniteness and use
closed balls. For the literal strict sets, use open balls.

An ellipsoid is the image of the corresponding unit ball under an invertible
real affine map of the whole translated space. It is a John ellipsoid if it
is contained in the body and has greatest volume among such images, with
equality only for the same set. An inscribed ball is largest by radius,
among balls of positive radius with arbitrary centers. Central symmetry
means invariance under reflection about some point of the affine space.

In both cases the proposed common John ellipsoid of the density body and
its PPT subset is the Frobenius ball about I/4 of radius 1/√12. Its
intersection with the corresponding PPT subset is the whole ball, and
it is the unique largest ball inscribed in the density body. Neither A
nor B is centrally symmetric.
-/

namespace OMA.S_mo_369287

open MeasureTheory
open scoped ComplexOrder ENNReal Matrix.Norms.Frobenius

abbrev Index := Fin 2 × Fin 2

abbrev Mat (𝕜 : Type) := Matrix Index Index 𝕜

def partialTranspose {𝕜 : Type} (M : Mat 𝕜) : Mat 𝕜 :=
  Matrix.of fun i j => M (i.1, j.2) (j.1, i.2)

variable (𝕜 : Type) [RCLike 𝕜] [StarModule ℝ 𝕜]

noncomputable def traceZero : Submodule ℝ (Mat 𝕜) :=
  selfAdjoint.submodule ℝ (Mat 𝕜) ⊓
    (Matrix.traceLinearMap Index ℝ 𝕜).ker

abbrev Directions := ↥(traceZero 𝕜)

noncomputable def toDensityMatrix (x : Directions 𝕜) : Mat 𝕜 :=
  (1 / 4 : 𝕜) • (1 : Mat 𝕜) + x.1

noncomputable def densitySet (positive : Mat 𝕜 → Prop) : Set (Directions 𝕜) :=
  {x | positive (toDensityMatrix 𝕜 x)}

noncomputable def pptSet (positive : Mat 𝕜 → Prop) : Set (Directions 𝕜) :=
  {x | x ∈ densitySet 𝕜 positive ∧ positive (partialTranspose (toDensityMatrix 𝕜 x))}

noncomputable def relativeVolume (S : Set (Directions 𝕜)) : ℝ≥0∞ := by
  letI : FiniteDimensional ℝ 𝕜 := FiniteDimensional.rclike_to_real
  letI : FiniteDimensional ℝ (Index → Index → 𝕜) := inferInstance
  let entries : Directions 𝕜 →ₗ[ℝ] (Index → Index → 𝕜) :=
    { toFun := fun x i j => x.1 i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  letI : FiniteDimensional ℝ (Directions 𝕜) :=
    FiniteDimensional.of_injective entries (by
      intro x y h
      apply Subtype.ext
      exact funext fun i => funext fun j => congrFun (congrFun h i) j)
  exact volume ((Module.finBasis ℝ (Directions 𝕜)).equivFun '' S)

def IsJohnEllipsoid (K U E : Set (Directions 𝕜)) : Prop :=
  (∃ f : Directions 𝕜 ≃ᵃ[ℝ] Directions 𝕜, E = f '' U) ∧
  E ⊆ K ∧
  ∀ f : Directions 𝕜 ≃ᵃ[ℝ] Directions 𝕜, f '' U ⊆ K →
    relativeVolume 𝕜 (f '' U) ≤ relativeVolume 𝕜 E ∧
    (relativeVolume 𝕜 (f '' U) = relativeVolume 𝕜 E → f '' U = E)

def EllipsoidAnswer (positive : Mat 𝕜 → Prop)
    (ball : Directions 𝕜 → ℝ → Set (Directions 𝕜)) : Prop :=
  let K := densitySet 𝕜 positive
  let P := pptSet 𝕜 positive
  let r : ℝ := 1 / Real.sqrt 12
  let E := ball 0 r
  IsJohnEllipsoid 𝕜 K (ball 0 1) E ∧
  IsJohnEllipsoid 𝕜 P (ball 0 1) E ∧
  E ∩ P = E ∧
  (∀ (c : Directions 𝕜) (s : ℝ), 0 < s → ball c s ⊆ K →
    s ≤ r ∧ (s = r → ball c s = E))

def AnswerFor [PartialOrder 𝕜] : Prop :=
  let K := densitySet 𝕜 Matrix.PosDef
  (¬ ∃ c : Directions 𝕜, ∀ x ∈ K, c + (c - x) ∈ K) ∧
  EllipsoidAnswer 𝕜 Matrix.PosDef Metric.ball ∧
  EllipsoidAnswer 𝕜 Matrix.PosSemidef Metric.closedBall

theorem main : AnswerFor ℝ ∧ AnswerFor ℂ := by
  sorry

end OMA.S_mo_369287
