import OMAStatements.S_mo_273641
import Mathlib.Tactic

namespace OMA

abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ

lemma square_of_traceless (c : M₂) (h : c 1 1 = -c 0 0) :
    c ^ 2 = (c 0 0 ^ 2 + c 0 1 * c 1 0) • (1 : M₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, h] <;> ring

lemma commutator_diagonal (x y : M₂) :
    (x * y - y * x) 1 1 = -(x * y - y * x) 0 0 := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma commute_sum_squares (x y : M₂)
    (h : x ^ 2 + y ^ 2 = 1 + (x * y - y * x) ^ 2) (a : M₂) :
    a * (x ^ 2 + y ^ 2) = (x ^ 2 + y ^ 2) * a := by
  rw [h, square_of_traceless _ (commutator_diagonal x y)]
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_273641.main := by
  intro x y _ _ h
  let c := x * y - y * x
  have hx : x * c + c * x = 0 := by
    calc
      x * c + c * x = (x ^ 2 + y ^ 2) * y - y * (x ^ 2 + y ^ 2) := by
        dsimp [c]
        noncomm_ring
      _ = 0 := sub_eq_zero.mpr (OMA.commute_sum_squares x y h y).symm
  have hy : y * c + c * y = 0 := by
    calc
      y * c + c * y = x * (x ^ 2 + y ^ 2) - (x ^ 2 + y ^ 2) * x := by
        dsimp [c]
        noncomm_ring
      _ = 0 := sub_eq_zero.mpr (OMA.commute_sum_squares x y h x)
  change x * (-Complex.I • c) + (-Complex.I • c) * x = 0 ∧
    y * (-Complex.I • c) + (-Complex.I • c) * y = 0
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hx, hy, smul_zero, and_self]
