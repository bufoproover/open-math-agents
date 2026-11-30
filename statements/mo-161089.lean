import Mathlib

/-!
# Stationary Distribution for Markov-like system?

Source: https://mathoverflow.net/questions/161089
Credit: @bufoproover

Let A be a real 3 × 3 matrix with zero diagonal and nonnegative off-diagonal
entries, with no stochasticity assumption. Let B be the 3 × 3 matrix with
zero diagonal and all off-diagonal entries equal to one. The row and column
indices 1, 2, 3 correspond to 0, 1, 2 in `Fin 3`. Vectors multiply matrices
from the left.

The question asks for existence and uniqueness, except for the trivial zero
solution, of a solution π to ⟨π, πB⟩ = πA, where the brackets denote
coordinatewise multiplication. Here ℝ₊ means the nonnegative reals, so a
nontrivial solution is a nonnegative vector other than the zero vector, with
no normalization imposed.

The proposed convergence is from an arbitrary π₀ in ℝ₊³, with no exclusions.
For every natural number n starting at zero, πₙ₊₁ is the coordinatewise
quotient of πₙA by πₙB. Every denominator must be nonzero for the recurrence
to be defined. The claim is that this iteration is defined at every step and
converges in the usual topology on ℝ³ to the unique nontrivial solution.
-/

namespace OMA.S_mo_161089

noncomputable def B : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun i j => if i = j then 0 else 1)

def IsNontrivialSolution (A : Matrix (Fin 3) (Fin 3) ℝ) (π : Fin 3 → ℝ) : Prop :=
  (∀ j, 0 ≤ π j) ∧ π ≠ 0 ∧
    ∀ j, π j * Matrix.vecMul π B j = Matrix.vecMul π A j

def Claim : Prop :=
    ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i, A i i = 0) →
      (∀ i j, i ≠ j → 0 ≤ A i j) →
      ∃ π : Fin 3 → ℝ,
        IsNontrivialSolution A π ∧
        (∀ q, IsNontrivialSolution A q → q = π) ∧
        ∀ π₀ : Fin 3 → ℝ, (∀ j, 0 ≤ π₀ j) →
          ∃ u : ℕ → Fin 3 → ℝ,
            u 0 = π₀ ∧
            (∀ n j, Matrix.vecMul (u n) B j ≠ 0 ∧
              u (n + 1) j = Matrix.vecMul (u n) A j / Matrix.vecMul (u n) B j) ∧
            Filter.Tendsto u Filter.atTop (nhds π)


theorem main : Claim := by
  sorry

end OMA.S_mo_161089
