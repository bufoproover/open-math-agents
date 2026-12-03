import Mathlib

/-!
# A geometric rank of Riemannian manifolds

Source: https://mathoverflow.net/questions/314531
Credit: @bufoproover

For a Riemannian manifold `(M, g)`, its geometric rank is the largest size of
a family of global smooth tangent vector fields that are linearly independent
at every point and such that every pair of distinct fields spans a plane of
zero sectional curvature at every point. What are the geometric ranks of
`S³` and `S⁷` with their standard smooth structures and round metrics?

Here `Sⁿ` is the unit sphere in Euclidean `(n + 1)`-space with its standard
stereographic smooth structure. The round metric is the pullback of the
Euclidean inner product along the sphere inclusion. Sectional curvature is
expressed by the Gauss equation using the second fundamental form
`Bₚ(u, v) = -gₚ(u, v) p`, with the outward unit normal `p`. The formula
is used only on pairs spanning a two-plane.

A family of size `k` is indexed by `Fin k`, from zero through `k - 1`,
with the empty family allowed. The condition on distinct pairs is vacuous
for a singleton. The asserted answer is that on each sphere there is an
admissible family of size one and every admissible family has size at most one.
-/

namespace OMA.S_mo_314531

open scoped Manifold ContDiff

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

abbrev UnitSphere (n : ℕ) := ↥(Metric.sphere (0 : Ambient n) 1)

noncomputable def roundSectionalCurvature {n : ℕ}
    [Fact (Module.finrank ℝ (Ambient n) = n + 1)]
    (p : UnitSphere n) (u v : TangentSpace (𝓡 n) p) : ℝ :=
  let ambientInner (x y : Ambient n) : ℝ := inner ℝ x y
  let D := mfderiv (𝓡 n) (𝓘(ℝ, Ambient n))
    (fun x : UnitSphere n => (x : Ambient n)) p
  let g (a b : TangentSpace (𝓡 n) p) : ℝ :=
    ambientInner (D a) (D b)
  let B (a b : TangentSpace (𝓡 n) p) : Ambient n :=
    (-(g a b)) • (p : Ambient n)
  (ambientInner (B u u) (B v v) - ambientInner (B u v) (B u v)) /
    (g u u * g v v - (g u v) ^ 2)

def admissibleSizes (n : ℕ) : Set ℕ := by
  letI : Fact (Module.finrank ℝ (Ambient n) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact {k | ∃ X : Fin k → (p : UnitSphere n) → TangentSpace (𝓡 n) p,
    (∀ i, ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      (fun p : UnitSphere n => (⟨p, X i p⟩ : TangentBundle (𝓡 n) (UnitSphere n)))) ∧
    (∀ p, LinearIndependent ℝ (fun i => X i p)) ∧
    (∀ p i j, i ≠ j → roundSectionalCurvature (n := n) p (X i p) (X j p) = 0)}

theorem main : IsGreatest (admissibleSizes 3) 1 ∧ IsGreatest (admissibleSizes 7) 1 := by
  sorry

end OMA.S_mo_314531
