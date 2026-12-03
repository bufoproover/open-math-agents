import Mathlib

/-!
# Fractional Brownian motion covariance with a twist

Source: https://mathoverflow.net/questions/454826
Credit: @bufoproover

Let H ∈ (0, 1) and D ∈ ℝ. Assume that the kernel
r(t, s) = (1/2) · (t^(2H) + s^(2H) - |t - s|^(2H)) + D · t^H · s^H,
defined for nonnegative real times t and s, is positive definite. Can D
belong to the open interval (-1, 0)? The statement below gives the negative
answer.

All powers are real powers, with zero to a positive power equal to zero.
Positive definiteness here means that for every finite family of times
indexed by Fin n, with n any natural number, the matrix with entries
r(t i, t j) is positive semidefinite: its quadratic form is nonnegative
for all real coefficient vectors. Times may repeat and may include zero.
-/

namespace OMA.S_mo_454826

noncomputable def r (H D : ℝ) (t s : Set.Ici (0 : ℝ)) : ℝ :=
  (1 / 2 : ℝ) *
    (Real.rpow t.val (2 * H) + Real.rpow s.val (2 * H) -
      Real.rpow |t.val - s.val| (2 * H)) +
    D * Real.rpow t.val H * Real.rpow s.val H

theorem main :
    ∀ (H D : ℝ), H ∈ Set.Ioo (0 : ℝ) 1 →
      (∀ (n : ℕ) (t : Fin n → Set.Ici (0 : ℝ)),
        Matrix.PosSemidef (Matrix.of fun i j => r H D (t i) (t j))) →
      D ∉ Set.Ioo (-1 : ℝ) 0 := by
  sorry

end OMA.S_mo_454826
