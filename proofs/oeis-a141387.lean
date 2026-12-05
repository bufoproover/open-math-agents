import OMAStatements.S_oeis_a141387

open OMA.S_oeis_a141387

lemma oma_a141387_sqrt_mul (x : ℕ) :
    (↑(Real.sqrt (x : ℝ)) : ℂ) * (↑(Real.sqrt (x : ℝ)) : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  simp

lemma oma_a141387_raise_diag (n : ℕ) (k : Fin (n + 1)) :
    (raising n * raising n) k k = 0 ∧
      ((raising n).transpose * (raising n).transpose) k k = 0 := by
  constructor <;> rw [Matrix.mul_apply] <;> apply Finset.sum_eq_zero <;> intro i _ <;>
    simp only [Matrix.transpose_apply, raising]
  all_goals
    by_cases h : k.val = i.val + 1
    · have h' : i.val ≠ k.val + 1 := by omega
      simp only [if_neg h', zero_mul, mul_zero]
    · simp only [if_neg h, zero_mul, mul_zero]

lemma oma_a141387_upper (n : ℕ) (k : Fin (n + 1)) :
    ((raising n).transpose * raising n) k k = ↑((n - k.val) * (k.val + 1)) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, raising]
  by_cases h : k.val + 1 < n + 1
  · let t : Fin (n + 1) := ⟨k.val + 1, h⟩
    rw [Finset.sum_eq_single t]
    · simp only [show t.val = k.val + 1 from rfl, if_true, oma_a141387_sqrt_mul]
    · intro i _ hi
      have he : i.val ≠ k.val + 1 := fun hh => hi (Fin.ext hh)
      simp [he]
    · simp
  · have hk := k.isLt
    simp only [show n - k.val = 0 by omega, Nat.zero_mul, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro i _
    have hi := i.isLt
    have he : i.val ≠ k.val + 1 := by omega
    simp [he]

lemma oma_a141387_lower (n : ℕ) (k : Fin (n + 1)) :
    (raising n * (raising n).transpose) k k = ↑((n + 1 - k.val) * k.val) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, raising]
  have hk := k.isLt
  by_cases h : 0 < k.val
  · let t : Fin (n + 1) := ⟨k.val - 1, by omega⟩
    have ht : t.val + 1 = k.val := by dsimp [t]; omega
    have hs : n - t.val = n + 1 - k.val := by dsimp [t]; omega
    rw [Finset.sum_eq_single t]
    · simp only [oma_a141387_sqrt_mul, hs, ht, if_true]
    · intro i _ hi
      have he : k.val ≠ i.val + 1 := by
        intro e
        apply hi
        apply Fin.ext
        change i.val = k.val - 1
        omega
      simp [he]
    · simp
  · simp only [show k.val = 0 by omega, Nat.mul_zero, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro i _
    simp

lemma oma_a141387_arith (n k : ℕ) (h : k ≤ n) :
    (n + 1 - k) * k + (n - k) * (k + 1) = triangle n k := by
  rw [show n + 1 - k = (n - k) + 1 by omega, triangle]
  calc
    _ = (n - k + k) + 2 * k * (n - k) := by ring
    _ = _ := by rw [Nat.sub_add_cancel h]

lemma oma_a141387_scale {m : ℕ} (c : ℂ) (M : Matrix (Fin m) (Fin m) ℂ) (k : Fin m) :
    ((c • M) * (c • M)) k k = (c * c) * (M * M) k k := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_oeis_a141387.main := by
  intro n k
  obtain ⟨hr, ht⟩ := oma_a141387_raise_diag n k
  have hs : (↑((n + 1 - k.val) * k.val) : ℂ) + ↑((n - k.val) * (k.val + 1)) =
      ↑(triangle n k.val) := by
    rw [← Nat.cast_add, oma_a141387_arith n k.val (Nat.le_of_lt_succ k.isLt)]
  have hI : (-Complex.I / 2) * (-Complex.I / 2) = -(1 / 4) := by
    calc
      _ = Complex.I ^ 2 / 4 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  constructor
  · rw [J₁, oma_a141387_scale]
    simp only [add_mul, mul_add, Matrix.add_apply, hr, ht, zero_add, add_zero,
      oma_a141387_upper, oma_a141387_lower, ← hs]
    ring
  · rw [J₂, oma_a141387_scale, hI]
    simp only [sub_mul, mul_sub, Matrix.sub_apply, hr, ht, sub_zero,
      oma_a141387_upper, oma_a141387_lower, ← hs]
    ring
