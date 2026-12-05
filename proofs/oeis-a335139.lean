import OMAStatements.S_oeis_a335139

open OMA.S_oeis_a335139

lemma OMA.a335139_partialSum_two : partialSum 2 = 2 := by
  rw [partialSum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [a, p, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a335139.main) := by
  intro h
  have hb := h.2.2 2 (by decide)
  rw [OMA.a335139_partialSum_two] at hb
  have hlt : (2 : ℝ) < Real.sqrt 2 := by simpa using hb
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < Real.sqrt 2 + 2 by linarith)]
