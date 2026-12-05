import OMAStatements.S_mo_23946

theorem OMA.solution : type_of% @OMA.S_mo_23946.main := by
  intro x
  rw [Real.sin_eq_zero_iff, mul_comm Real.pi x]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, mul_right_cancel₀ Real.pi_ne_zero hn⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, rfl⟩