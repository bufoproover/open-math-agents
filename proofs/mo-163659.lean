import OMAStatements.S_mo_163659

open OMA.S_mo_163659

namespace Src.S_mo_163659

theorem inv_eq_adjugate {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (h : A.det = 1) : A⁻¹ = A.adjugate := by
  rw [Matrix.inv_def, h, Ring.inverse_one, one_smul]

theorem entrySquares_inv {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (h : A.det = 1) :
    entrySquares A⁻¹ = minorSquares A := by
  rw [inv_eq_adjugate A h]
  unfold entrySquares minorSquares
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow,
    one_mul]

end Src.S_mo_163659

theorem OMA.solution : type_of% @OMA.S_mo_163659.main := by
  intro n A hA x C
  have e0 : 0 ≤ entrySquares A := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hinv : frobeniusNorm A⁻¹ = Real.sqrt (minorSquares A) := by
    unfold frobeniusNorm
    rw [Src.S_mo_163659.entrySquares_inv A hA]
  have hA' : frobeniusNorm A = Real.sqrt (entrySquares A) := rfl
  rw [hinv, hA']
  constructor
  · constructor
    · rintro ⟨h1, h2⟩
      have hx : 0 < x := lt_of_le_of_lt (Real.sqrt_nonneg _) h1
      exact ⟨hx, max_lt ((Real.sqrt_lt' hx).1 h1) ((Real.sqrt_lt' hx).1 h2)⟩
    · rintro ⟨hx, h⟩
      exact ⟨(Real.sqrt_lt' hx).2 (lt_of_le_of_lt (le_max_left _ _) h),
        (Real.sqrt_lt' hx).2 (lt_of_le_of_lt (le_max_right _ _) h)⟩
  · rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt e0]
