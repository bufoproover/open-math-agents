import Mathlib

/-!
# Distance between two algebraic sets

Source: https://mathoverflow.net/questions/347389
Credit: @bufoproover

For each positive integer n, work with real n × n matrices whose rows and columns
are indexed by Fin n, that is, by 0 through n − 1. Equip these matrices with the
Frobenius norm, whose square is tr(AAᵀ), equivalently the sum of the squared entries.

Let Z consist of the pairs (A, B) satisfying A² − AB − B² = 0, and let
T = O(n) × O(n), where a matrix X is orthogonal when XᵀX = I.
Is the minimum of ‖A − X‖² + ‖B − Y‖² over (A, B) ∈ Z and (X, Y) ∈ T
equal to n(1 − 2/√5)? This means that every feasible tuple has squared distance
at least this value and some feasible tuple attains it.
-/

namespace OMA.S_mo_347389

open scoped BigOperators

def Feasible {n : ℕ} (A B X Y : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A ^ 2 - A * B - B ^ 2 = 0 ∧ X.transpose * X = 1 ∧ Y.transpose * Y = 1

noncomputable def squaredDistance {n : ℕ}
    (A B X Y : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, (A i j - X i j) ^ 2) +
    (∑ i : Fin n, ∑ j : Fin n, (B i j - Y i j) ^ 2)

def Claim : Prop :=
    ∀ n : ℕ, 0 < n →
      let m : ℝ := (n : ℝ) * (1 - 2 / Real.sqrt 5)
      (∀ A B X Y : Matrix (Fin n) (Fin n) ℝ,
        Feasible A B X Y → m ≤ squaredDistance A B X Y) ∧
      (∃ A B X Y : Matrix (Fin n) (Fin n) ℝ,
        Feasible A B X Y ∧ squaredDistance A B X Y = m)


theorem main : Claim := by
  sorry

end OMA.S_mo_347389
