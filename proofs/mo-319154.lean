import OMAStatements.S_mo_319154

theorem OMA.solution : type_of% @OMA.S_mo_319154.main := by
  intro C A B hC hA hB
  have hCA : 0 ≤ C * A := mul_nonneg hC hA.le
  have hD : 0 < C * A + B + 1 := by positivity
  let e : ℝ := B / (C * A + B + 1)
  have he : 0 < e := div_pos hB hD
  have he1 : e ≤ 1 := (div_le_one hD).2 (by linarith)
  have hsmall : C * A * e < B := by
    dsimp only [e]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hD).2
    rw [mul_comm B]
    exact mul_lt_mul_of_pos_right (by linarith) hB
  have hsquare : e ^ 2 ≤ e := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left he1 he.le
  have h : C * A * e ^ 2 < B :=
    (mul_le_mul_of_nonneg_left hsquare hCA).trans_lt hsmall
  refine ⟨e, he, ?_⟩
  calc
    C * A * e ^ 4 = (C * A * e ^ 2) * e ^ 2 := by ring
    _ < B * e ^ 2 := mul_lt_mul_of_pos_right h (by positivity)
