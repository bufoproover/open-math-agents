import Mathlib

/-!
# Number of lattice points on spheres with center not at the origin

Source: https://mathoverflow.net/questions/318747
Credit: @bufoproover

For an integer k ≥ 1, the number of lattice points on a radius-R k-sphere
centered at the origin in ℝ^{k+1} is O_{k,ε}(R^{k−1+ε}) for every real ε > 0.
Does the same bound hold for a k-sphere of arbitrary center a in ℝ^d,
uniformly in both a and the ambient dimension d ≥ k+1?

Here the coordinates are indexed by Fin d, and ℤ^d is embedded by casting
each coordinate to ℝ. The k-sphere is the intersection of a real affine
subspace of dimension k+1 containing a with the set of points at Euclidean
distance exactly R from a. Each point of this intersection with integer
coordinates is counted once. The affirmative bound asks for a positive
constant depending only on k and ε, valid for every such d, affine subspace,
and center, and every real radius R ≥ 1.
-/

namespace OMA.S_mo_318747

def integerLattice (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range (fun z : Fin d → ℤ => WithLp.toLp 2 (fun i : Fin d => (z i : ℝ)))

theorem main :
    ∀ (k : ℕ), 1 ≤ k → ∀ (ε : ℝ), 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (d : ℕ), k + 1 ≤ d →
          ∀ (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
            Module.finrank ℝ A.direction = k + 1 →
            ∀ (a : EuclideanSpace ℝ (Fin d)), a ∈ A →
              ∀ (R : ℝ), 1 ≤ R →
                (Set.ncard
                  ((A : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.sphere a R ∩
                    integerLattice d) : ℝ) ≤
                  C * Real.rpow R ((k : ℝ) - 1 + ε) := by
  sorry

end OMA.S_mo_318747
