import Mathlib

/-!
# Limits of Equi-Affine Equi-Distant Loci of Planar Convex Domains with Two Non-Parallel Asymptotes

Source: https://arxiv.org/abs/2512.21154
Credit: @bufoproover

Conjecture 2.3 is the compact-domain claim. For every compact convex planar
domain Ω with nonempty interior and every real h > 0, the h-equi-affine distance
A has a unique maximizer p in Ω. As the real level t tends to A(p) from below,
the level set {q ∈ Ω | A(q) = t}, dilated about p by the factor 1 / (A(p) - t),
converges in Hausdorff distance to an ellipse. An ellipse here is the image of
the Euclidean unit circle under an invertible affine map, not a filled region. ([sigma-journal.com](https://sigma-journal.com/2026/071/sigma26-071.pdf))

For a covolume-one lattice, the tropical distance at q is the infimum, over
its nonzero integral covectors λ, of λ(q) minus the infimum of λ on Ω.
The function A is the h-th root of the average of the h-th power of this
distance against the invariant probability measure on covolume-one lattices. ([sigma-journal.com](https://sigma-journal.com/2026/071/sigma26-071.pdf))

The integral is written in fundamental-domain coordinates (θ, x, y):
0 ≤ θ < π, |x| ≤ 1/2, y > 0, and x² + y² ≥ 1. The covector lattice
has basis (1 / √y, 0), (x / √y, √y) rotated by θ; the integer coefficients
range over all pairs except (0, 0). In these coordinates the invariant
probability has density 3 / (π² y²) against product Lebesgue measure.
Repeated representatives on the boundary do not affect the integral.
-/

namespace OMA.S_arxiv_2512_21154

open Filter MeasureTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def latticeRegion : Set (ℝ × ℝ × ℝ) :=
  {u | 0 ≤ u.1 ∧ u.1 < Real.pi ∧ |u.2.1| ≤ 1 / 2 ∧
    0 < u.2.2 ∧ 1 ≤ u.2.1 ^ 2 + u.2.2 ^ 2}

noncomputable def latticeCovector (u : ℝ × ℝ × ℝ) (z : ℤ × ℤ) : Plane :=
  let r := Real.sqrt u.2.2
  let a := ((z.1 : ℝ) + u.2.1 * (z.2 : ℝ)) / r
  let b := r * (z.2 : ℝ)
  WithLp.toLp 2 ![Real.cos u.1 * a - Real.sin u.1 * b,
    Real.sin u.1 * a + Real.cos u.1 * b]

noncomputable def tropicalDistance (Ω : Set Plane) (u : ℝ × ℝ × ℝ) (p : Plane) : ℝ :=
  ⨅ z : {z : ℤ × ℤ // z ≠ 0},
    let v := latticeCovector u z.val
    inner ℝ v p - sInf ((fun q : Plane => inner ℝ v q) '' Ω)

noncomputable def equiAffineDistance (Ω : Set Plane) (h : ℝ) (p : Plane) : ℝ :=
  Real.rpow
    (∫ u in latticeRegion,
      (3 / (Real.pi ^ 2 * u.2.2 ^ 2)) * Real.rpow (tropicalDistance Ω u p) h)
    (h⁻¹)

def Claim : Prop :=
    ∀ (Ω : Set Plane) (h : ℝ),
      IsCompact Ω → Convex ℝ Ω → (interior Ω).Nonempty → 0 < h →
      let A := equiAffineDistance Ω h
      ∃ p ∈ Ω, IsMaxOn A Ω p ∧
        (∀ q ∈ Ω, A q = A p → q = p) ∧
        ∃ (c : Plane) (L : Plane ≃ₗ[ℝ] Plane),
          Tendsto
            (fun t : ℝ => Metric.hausdorffEDist
              ((fun q : Plane => p + (A p - t)⁻¹ • (q - p)) '' {q ∈ Ω | A q = t})
              ((fun v : Plane => c + L v) '' Metric.sphere (0 : Plane) 1))
            (nhdsWithin (A p) (Set.Iio (A p))) (nhds 0)


theorem main : Claim := by
  sorry

end OMA.S_arxiv_2512_21154
