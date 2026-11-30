import Mathlib

/-!
# Convex optimization problem to QPP

Source: https://mathoverflow.net/questions/115751
Credit: @bufoproover

Let `x` be a finite real vector, `F` a real linear map, and `aᵢ > 0`
for every `i = 0, …, n`. Minimize `∑ᵢ aᵢ (max (Fᵢ(x)) 0)²` subject
to `Ax ≤ b`, with vector inequalities interpreted componentwise.
The source describes `n` as large relative to the dimension of `x`,
but specifies no numerical cutoff. There are `n + 1` summands.

The usual quadratic program minimizes `∑ᵢ aᵢ Gᵢ²` subject to `Ax ≤ b`,
`Gᵢ ≥ 0`, and `Gᵢ ≥ Fᵢ(x)` for each index. The source reports that
the numerical method used did not converge with these extra constraints
and asks for an equivalent quadratic program with fewer added constraints.

The alternative keeps `Ax ≤ b` and minimizes `∑ᵢ aᵢ (Fᵢ(x) + sᵢ)²`
with only the `n + 1` new inequalities `sᵢ ≥ 0`, instead of `2(n + 1)`.
Equivalence means that for every feasible `x`, the slack
`sᵢ = max (−Fᵢ(x)) 0` is feasible and attains the original objective
value, and no feasible slack gives a lower value. This does not assert
convergence of any numerical method.
-/

namespace OMA.S_mo_115751

open scoped BigOperators Matrix

def Claim : Prop :=
    ∀ (n d m : ℕ) (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
      (F : (Fin d → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ))
      (a : Fin (n + 1) → ℝ), (∀ i, 0 < a i) →
      let original (x : Fin d → ℝ) : ℝ :=
        ∑ i : Fin (n + 1), a i * (max (F x i) 0) ^ 2
      let quadratic (x : Fin d → ℝ) (s : Fin (n + 1) → ℝ) : ℝ :=
        ∑ i : Fin (n + 1), a i * (F x i + s i) ^ 2
      (n + 1 < 2 * (n + 1)) ∧
        ∀ x : Fin d → ℝ, A *ᵥ x ≤ b →
          let s₀ : Fin (n + 1) → ℝ := fun i => max (-F x i) 0
          0 ≤ s₀ ∧ quadratic x s₀ = original x ∧
            (∀ s : Fin (n + 1) → ℝ, 0 ≤ s → original x ≤ quadratic x s)


theorem main : Claim := by
  sorry

end OMA.S_mo_115751
