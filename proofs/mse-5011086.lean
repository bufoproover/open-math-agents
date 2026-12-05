import OMAStatements.S_mse_5011086

lemma OMA.four_pow_mod_three (j : ℕ) : 4 ^ j % 3 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod (4 ^ j) 4 3, ih]

 theorem OMA.solution : type_of% @OMA.S_mse_5011086.main := by
  intro n hn
  constructor
  · rintro ⟨k, hk⟩
    let j := k / 2
    have hjk : k = 2 * j + k % 2 := by dsimp [j]; omega
    have hp : (2 : ℕ) ^ k = 4 ^ j * 2 ^ (k % 2) := by
      conv_lhs => rw [hjk]
      rw [pow_add, pow_mul]
      rfl
    have hm : (2 : ℕ) ^ k % 3 = 1 := by rw [← hk]; omega
    have he : k % 2 = 0 := by
      by_contra h
      have h1 : k % 2 = 1 := by omega
      rw [hp, h1, pow_one, Nat.mul_mod (4 ^ j) 2 3, OMA.four_pow_mod_three] at hm
      norm_num at hm
    have hpow : (4 : ℕ) ^ j = 3 * n + 1 := by simpa [he] using hp.symm.trans hk.symm
    refine ⟨j, ?_, by omega⟩
    by_contra h
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with hj | hj <;> rw [hj] at hpow <;> norm_num at hpow <;> omega
  · rintro ⟨j, _, rfl⟩
    refine ⟨2 * j, ?_⟩
    rw [pow_mul]
    change 3 * ((4 ^ j - 1) / 3) + 1 = 4 ^ j
    have hm := OMA.four_pow_mod_three j
    omega
