import OMAStatements.S_mse_4263930

lemma OMA.sortedIntermediateGap {a m b : ℤ} (ha : 0 < a) (ham : a < m) (hmb : m < b) :
    m ^ 2 - a * b ≤ m * (b - a) - (m + a) := by
  have hgap : 0 ≤ b - m - 1 := by omega
  have hsum : 0 ≤ m + a := by omega
  nlinarith only [mul_nonneg hgap hsum]

theorem OMA.solution : type_of% @OMA.S_mse_4263930.main := by
  intro m t r ht hm
  have hp : 0 < (2 : ℤ) ^ r := by positivity
  rcases le_total ((2 : ℤ) ^ r) t with h | h
  · rw [min_eq_left h, max_eq_right h] at hm
    rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact OMA.sortedIntermediateGap hp hm.1 hm.2
  · rw [min_eq_right h, max_eq_left h] at hm
    rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h), mul_comm ((2 : ℤ) ^ r) t]
    exact OMA.sortedIntermediateGap ht hm.1 hm.2