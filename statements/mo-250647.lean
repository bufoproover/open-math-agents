import Mathlib

/-!
# Average Volume of Convex Hull of N points in Unit Hypercube

Source: https://mathoverflow.net/questions/250647
Credit: @bufoproover

Pick N points independently and uniformly from the unit hypercube [0,1]^N
in ℝ^N. What is the expected (N−1)-dimensional volume of their convex hull,
measured in any affine copy of ℝ^(N−1) that contains it? For N = 2 this is
the mean length of the segment between two random points in the unit square,
namely (2 + √2 + 5 ln(1 + √2)) / 15, approximately 0.521. Is there a method
to compute the expectation for general N?

Write N = d + 1 with d ≥ 0. Points and coordinates are indexed from zero.
The sample law is Lebesgue measure restricted to the cube of all N²
coordinates, which has measure one. The hull volume is Lebesgue measure of
its preimage under an affine isometry from ℝ^d onto a containing affine
subspace. In the nondegenerate case this subspace is the affine span of the
points; a hull of dimension less than d has d-dimensional volume zero.
For d = 0 a singleton has volume one.

The integrand is √det(AᵀA) / d!, where the columns of A are the differences
from point zero to each of the other points. A method means one total
computable procedure that, given N and a natural precision k, returns a
dyadic rational with denominator 2^k and absolute error at most 2^(-k).
No closed form is required.
-/

namespace OMA.S_mo_250647

open MeasureTheory

abbrev Sample (n : ℕ) := Fin n → Fin n → ℝ

def sampleCube (n : ℕ) : Set (Sample n) :=
  Set.Icc 0 1

noncomputable def gramVolume (d : ℕ) (x : Sample (d + 1)) : ℝ :=
  let A : Matrix (Fin (d + 1)) (Fin d) ℝ :=
    Matrix.of fun i j => x j.succ i - x 0 i
  let G : Matrix (Fin d) (Fin d) ℝ := Matrix.transpose A * A
  Real.sqrt (Matrix.det G) / (Nat.factorial d : ℝ)

noncomputable def expectedVolume (d : ℕ) : ℝ :=
  ∫ x in sampleCube (d + 1), gramVolume d x ∂volume

theorem main :
    (∀ (d : ℕ) (x : Sample (d + 1)), x ∈ sampleCube (d + 1) →
      let hull := convexHull ℝ (Set.range fun i : Fin (d + 1) =>
        (WithLp.toLp 2 (x i) : EuclideanSpace ℝ (Fin (d + 1))))
      ∀ e : AffineIsometry ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin (d + 1))),
        hull ⊆ Set.range (fun y => e y) →
          gramVolume d x = (volume (Set.preimage (fun y => e y) hull)).toReal) ∧
    (∃ approx : ℕ → ℕ → ℕ, Computable₂ approx ∧
      ∀ d k : ℕ,
        |(approx (d + 1) k : ℝ) / (2 : ℝ) ^ k - expectedVolume d| ≤
          1 / (2 : ℝ) ^ k) := by
  sorry

end OMA.S_mo_250647
