import Mathlib

/-!
# Linear forms with best approximation vectors lying in a subspace

Source: https://mathoverflow.net/questions/195475
Credit: @bufoproover

For a positive dimension n, write the coordinates as 1 through n. In Lean the
dimension is written d + 1, so these coordinates are indexed by `Fin (d + 1)`
and the last coordinate is `Fin.last d`. Let ρ be the Euclidean length. For a
real number x, let ‖x‖ be its distance to the nearest integer, represented by
the norm of its class in ℝ/ℤ. For a real tuple, ‖x‖ is the maximum of these
distances over its coordinates.

For real coefficients m, let F(u) = ∑ᵢ mᵢuᵢ. A nonzero integer tuple u is a
best approximation vector if ‖F(u)‖ ≤ ‖F(v)‖ for every nonzero integer tuple v
with ρ(v) ≤ ρ(u). Both comparisons are non-strict, so ties count. Let H be the
hyperplane where the last coordinate is zero. Confinement means that every best
approximation vector lies in H, with no exceptions for small vectors.

Can such confinement occur when the family (1, m₁, …, mₙ) is linearly
independent over ℚ? Can it also occur when m satisfies the stronger condition
of being non-singular? Non-singularity means that there exists a real δ > 0
such that, for arbitrarily large positive real T, there is no positive natural
number q < T with ‖qm‖ < δ / T^(1/n). The two affirmative existence questions
are stated separately, with the dimension allowed to vary.
-/

namespace OMA.S_mo_195475

noncomputable def nearestIntDist (x : ℝ) : ℝ :=
  ‖(x : UnitAddCircle)‖

noncomputable def euclideanLength {n : ℕ} (u : Fin n → ℤ) : ℝ :=
  ‖(WithLp.toLp 2 (fun i => (u i : ℝ)) : EuclideanSpace ℝ (Fin n))‖

def BestApproximation {n : ℕ} (m : Fin n → ℝ) (u : Fin n → ℤ) : Prop :=
  u ≠ 0 ∧
    ∀ v : Fin n → ℤ, v ≠ 0 → euclideanLength v ≤ euclideanLength u →
      nearestIntDist (dotProduct m (fun i => (u i : ℝ))) ≤
        nearestIntDist (dotProduct m (fun i => (v i : ℝ)))

def Confined {d : ℕ} (m : Fin (d + 1) → ℝ) : Prop :=
  ∀ u : Fin (d + 1) → ℤ, BestApproximation m u → u (Fin.last d) = 0

def NonSingular {n : ℕ} (m : Fin n → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ T₀ : ℝ, ∃ T : ℝ, T₀ < T ∧ 0 < T ∧
      ¬ ∃ q : ℕ, 0 < q ∧ (q : ℝ) < T ∧
        ‖(fun i : Fin n => (((q : ℝ) * m i : ℝ) : UnitAddCircle))‖ <
          δ / Real.rpow T (1 / (n : ℝ))

theorem main :
    (∃ (d : ℕ) (m : Fin (d + 1) → ℝ),
      LinearIndependent ℚ (Fin.cons (1 : ℝ) m) ∧ Confined m) ∧
    (∃ (d : ℕ) (m : Fin (d + 1) → ℝ),
      NonSingular m ∧ Confined m) := by
  sorry

end OMA.S_mo_195475
