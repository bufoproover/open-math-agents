import OMAStatements.S_mo_293064

namespace CubeArithmetic

lemma log_bound (k : ℕ) (hk : 2 ≤ k) :
    (k : ℝ) - 1 ≤ Real.logb 2 ((2 : ℝ) ^ (k - 1) + 1) := by
  have h := Real.logb_le_logb_of_le (b := (2 : ℝ))
    (x := (2 : ℝ) ^ (k - 1)) (y := (2 : ℝ) ^ (k - 1) + 1)
    (by norm_num) (by positivity) (by linarith)
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
    Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h

lemma floor_half_odd (a q : ℤ) (h : a = 2 * q + 1) :
    ⌊(a : ℝ) / 2⌋ = q := by
  apply Int.floor_eq_iff.mpr
  rw [h]
  push_cast
  constructor <;> linarith

end CubeArithmetic

theorem OMA.solution : type_of% @OMA.S_mo_293064.main := by
  intro k hk he
  refine ⟨Int.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (CubeArithmetic.log_bound k hk) (by positivity)) (by norm_num)), ?_, ?_⟩
  all_goals
    let a : ℤ := ((2 : ℤ) ^ (k - 1) + 1) * ((k : ℤ) - 1)
    let q : ℤ := ((k : ℤ) - 1) * 2 ^ (k - 2) + ((k : ℤ) - 2) / 2
    have hr : 2 * (((k : ℤ) - 2) / 2) = (k : ℤ) - 2 := by
      obtain ⟨m, hm⟩ := he
      have hm' : (k : ℤ) = (m : ℤ) + (m : ℤ) := by exact_mod_cast hm
      omega
    have ha : a = 2 * q + 1 := by
      dsimp [a, q]
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
      linear_combination -hr
    have hq : (a - 1) / 2 = q := by omega
  · change ⌊((2 : ℝ) ^ (k - 1) + 1) * ((k : ℝ) - 1) / 2⌋ = (a - 1) / 2
    rw [hq]
    simpa only [a, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_sub, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one] using CubeArithmetic.floor_half_odd a q ha
  · exact hq
