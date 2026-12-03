import Mathlib

/-!
# Curvature universal abelian variety

Source: https://mathoverflow.net/questions/375801
Credit: @bufoproover

Let g be a positive integer and let ℋ_g be the Siegel upper half space of
symmetric complex g × g matrices with positive definite imaginary part.
For a nonzero real parameter t, equip ℋ_g × ℂ^g with the Kähler form
ν_t = i ∂∂̄ Φ_t, where, writing Y = Im z and y = Im w,
Φ_t(z,w) = 2t² yᵀ Y⁻¹ y + log((det Y)⁻¹).

The projection onto ℋ_g gives the vertical tangent bundle as the kernel
of its differential. Let h be the Hermitian metric on that bundle
obtained by dividing the vertical restriction of the metric of ν_t by t².
The question is to prove that at every point and for every vertical
tangent vector v, the curvature satisfies
T^t(v, v̄, v, v̄) = t⁴ |h(v,v)|². The four slots here use the same
vector and its conjugate.

Matrix and fiber indices run from 0 to g − 1. The independent coordinates
of z are its upper triangular entries, including the diagonal, and a
vertical vector has zero components in all those coordinates. The
Hermitian metric G is the mixed complex Hessian of Φ_t, linear in its
first direction. The holomorphic and antiholomorphic directional
derivatives along u are (D_u − i D_{iu})/2 and (D_u + i D_{iu})/2,
respectively, using real derivatives D. The curvature sign convention is
the negative mixed derivative of the metric plus the contraction of its
first derivatives with the inverse metric matrix.
-/

namespace OMA.S_mo_375801

abbrev CoordIndex (g : ℕ) :=
  Sum {ij : Fin g × Fin g // ij.1 ≤ ij.2} (Fin g)

abbrev Coordinates (g : ℕ) := CoordIndex g → ℂ

variable {g : ℕ}

def imagZ (p : Coordinates g) : Matrix (Fin g) (Fin g) ℝ :=
  Matrix.of fun i j =>
    (p (Sum.inl ⟨(min i j, max i j),
      le_trans (min_le_left i j) (le_max_left i j)⟩)).im

noncomputable def kahlerPotential (t : ℝ) (p : Coordinates g) : ℂ :=
  let Y := imagZ p
  let y : Fin g → ℝ := fun i => (p (Sum.inr i)).im
  Complex.ofReal
    (2 * t ^ 2 * dotProduct y (Matrix.mulVec (Y⁻¹) y) +
      Real.log ((Matrix.det Y)⁻¹))

noncomputable def dHol (f : Coordinates g → ℂ) (p u : Coordinates g) : ℂ :=
  let D := fderiv ℝ f p
  (D u - Complex.I * D (Complex.I • u)) / 2

noncomputable def dAnti (f : Coordinates g → ℂ) (p u : Coordinates g) : ℂ :=
  let D := fderiv ℝ f p
  (D u + Complex.I * D (Complex.I • u)) / 2

noncomputable def kahlerMetric (t : ℝ) (p u v : Coordinates g) : ℂ :=
  dHol (fun q => dAnti (kahlerPotential t) q v) p u

noncomputable def coordVector (i : CoordIndex g) : Coordinates g :=
  Pi.single i 1

noncomputable def metricMatrix (t : ℝ) (p : Coordinates g) :
    Matrix (CoordIndex g) (CoordIndex g) ℂ :=
  Matrix.of fun i j => kahlerMetric t p (coordVector i) (coordVector j)

noncomputable def vertical (v : Fin g → ℂ) : Coordinates g
  | Sum.inl _ => 0
  | Sum.inr i => v i

noncomputable def normalizedVerticalMetric (t : ℝ) (p : Coordinates g)
    (u v : Fin g → ℂ) : ℂ :=
  kahlerMetric t p (vertical u) (vertical v) / (t : ℂ) ^ 2

noncomputable def verticalCurvature (t : ℝ) (p : Coordinates g)
    (v : Fin g → ℂ) : ℂ :=
  let V := vertical v
  let a : CoordIndex g → ℂ := fun j =>
    dHol (fun q => kahlerMetric t q V (coordVector j)) p V
  let b : CoordIndex g → ℂ := fun i =>
    dAnti (fun q => kahlerMetric t q (coordVector i) V) p V
  let mixed := dHol (fun q => dAnti (fun r => kahlerMetric t r V V) q V) p V
  dotProduct a (Matrix.mulVec ((metricMatrix t p)⁻¹) b) - mixed

theorem main :
    ∀ (g : ℕ), 0 < g →
    ∀ (t : ℝ), t ≠ 0 →
    ∀ (p : Coordinates g), (imagZ p).PosDef →
    ∀ (v : Fin g → ℂ),
      verticalCurvature t p v =
        Complex.ofReal (t ^ 4 * ‖normalizedVerticalMetric t p v v‖ ^ 2) := by
  sorry

end OMA.S_mo_375801
