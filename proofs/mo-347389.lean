import OMAStatements.S_mo_347389

namespace OMA.S_mo_347389

open Matrix
open scoped BigOperators

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

noncomputable def fd (A B : Mat n) : ℝ := trace (A.transpose * B)

lemma fd_sum (A B : Mat n) : fd A B = ∑ i, ∑ j, A i j * B i j := by
  unfold fd trace
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

lemma fd_comm (A B : Mat n) : fd A B = fd B A := by
  simp only [fd_sum, mul_comm]

@[simp] lemma fd_add_right (A B C : Mat n) : fd A (B + C) = fd A B + fd A C := by
  simp [fd, mul_add, trace_add]

@[simp] lemma fd_sub_right (A B C : Mat n) : fd A (B - C) = fd A B - fd A C := by
  simp [fd, mul_sub, trace_sub]

@[simp] lemma fd_smul_right (A B : Mat n) (r : ℝ) : fd A (r • B) = r * fd A B := by
  simp [fd, Matrix.trace_smul]

@[simp] lemma fd_add_left (A B C : Mat n) : fd (A + B) C = fd A C + fd B C := by
  rw [fd_comm (A + B), fd_add_right, fd_comm C A, fd_comm C B]

@[simp] lemma fd_sub_left (A B C : Mat n) : fd (A - B) C = fd A C - fd B C := by
  rw [fd_comm (A - B), fd_sub_right, fd_comm C A, fd_comm C B]

@[simp] lemma fd_smul_left (A B : Mat n) (r : ℝ) : fd (r • A) B = r * fd A B := by
  rw [fd_comm (r • A), fd_smul_right, fd_comm B A]

lemma fd_nonneg (A : Mat n) : 0 ≤ fd A A := by
  rw [fd_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

lemma fd_transpose (A B : Mat n) : fd A.transpose B.transpose = fd A B := by
  rw [fd_sum, fd_sum]
  exact Finset.sum_comm

lemma fd_mul_left (M A B : Mat n) (h : M.transpose * M = 1) : fd (M * A) (M * B) = fd A B := by
  simp [fd, Matrix.transpose_mul, ← mul_assoc, mul_assoc A.transpose M.transpose M, h]

noncomputable def kf (M A : Mat n) : Mat n := (M * A).transpose
noncomputable def jf (M A : Mat n) : Mat n := M.transpose * A.transpose

@[simp] lemma kf_add (M A B : Mat n) : kf M (A + B) = kf M A + kf M B := by
  simp [kf, mul_add]

@[simp] lemma kf_sub (M A B : Mat n) : kf M (A - B) = kf M A - kf M B := by
  simp [kf, mul_sub]

@[simp] lemma kf_smul (M A : Mat n) (r : ℝ) : kf M (r • A) = r • kf M A := by
  simp [kf]

lemma kf_adj (M A B : Mat n) : fd (kf M A) B = fd A (jf M B) := by
  rw [← fd_transpose A (jf M B)]
  simp [fd, kf, jf, Matrix.transpose_mul, mul_assoc, Matrix.trace_mul_comm M]

lemma kf_iso (M A B : Mat n) (h : M.transpose * M = 1) : fd (kf M A) (kf M B) = fd A B := by
  rw [kf, kf, fd_transpose, fd_mul_left M A B h]

lemma jf_iso (M A B : Mat n) (h : M.transpose * M = 1) : fd (jf M A) (jf M B) = fd A B := by
  have h' : M * M.transpose = 1 := (mul_eq_one_comm).mp h
  rw [jf, jf, fd_mul_left _ _ _ (by simpa using h'), fd_transpose]

noncomputable def qf (M A B : Mat n) : ℝ := fd (kf M A) A - fd (kf M A) B - fd (kf M B) B

lemma qf_trace (M A B : Mat n) : qf M A B = trace (M * (A ^ 2 - A * B - B ^ 2)) := by
  simp [qf, fd, kf, pow_two, mul_sub, trace_sub, mul_assoc]

lemma qf_bound (M A B : Mat n) (h : M.transpose * M = 1) (s : ℝ)
    (hs : 0 < s) (hsq : s * s = 5) :
    0 ≤ s * (fd A A + fd B B) + 2 * qf M A B ∧
    0 ≤ s * (fd A A + fd B B) - 2 * qf M A B := by
  let U := kf M A + jf M (A - B)
  let V := kf M (A + B) + jf M B
  have hc (C D : Mat n) : fd (kf M C) (jf M D) = fd (kf M (kf M C)) D :=
    (kf_adj M (kf M C) D).symm
  have hn (C : Mat n) : fd (kf M (kf M C)) C ≤ fd C C := by
    have hh := fd_nonneg (kf M (kf M C) - C)
    simp only [fd_sub_left, fd_sub_right, kf_iso M _ _ h, fd_comm C (kf M (kf M C))] at hh
    linarith
  have hu : fd U U + fd V V = 3 * (fd A A + fd B B) +
      2 * (fd (kf M (kf M A)) A + fd (kf M (kf M B)) B) := by
    simp only [U, V, fd_add_left, fd_add_right, fd_comm (jf M (A - B)) (kf M A),
      fd_comm (jf M B) (kf M A), fd_comm (jf M B) (kf M B),
      kf_iso M _ _ h, jf_iso M _ _ h, hc, kf_add, fd_sub_left, fd_sub_right, fd_comm B A]
    ring
  have huv : fd U U + fd V V ≤ 5 * (fd A A + fd B B) := by
    linarith [hn A, hn B]
  have hx : fd U A - fd V B = 2 * qf M A B := by
    simp only [U, V, qf, fd_add_left, kf_add,
      fd_comm (jf M (A - B)) A, fd_comm (jf M B) B, ← kf_adj, fd_sub_right]
    ring
  have hp := add_nonneg (fd_nonneg (s • A + U)) (fd_nonneg (s • B - V))
  have hm := add_nonneg (fd_nonneg (s • A - U)) (fd_nonneg (s • B + V))
  simp only [fd_add_left, fd_add_right, fd_sub_left, fd_sub_right,
    fd_smul_left, fd_smul_right, fd_comm A U, fd_comm B V] at hp hm
  constructor
  · apply nonneg_of_mul_nonneg_left _ (show 0 < 2 * s by positivity)
    linear_combination hp + huv + 2*s*hx - (fd A A + fd B B)*hsq
  · apply nonneg_of_mul_nonneg_left _ (show 0 < 2 * s by positivity)
    linear_combination hm + huv - 2*s*hx - (fd A A + fd B B)*hsq

lemma distance_fd (A B X Y : Mat n) : squaredDistance A B X Y =
    fd (A - X) (A - X) + fd (B - Y) (B - Y) := by
  simp only [squaredDistance, fd_sum, Matrix.sub_apply, pow_two]

lemma fd_of_orth (X : Mat n) (hX : X.transpose * X = 1) : fd X X = (n : ℝ) := by
  simp [fd, hX]

lemma qf_at_orth (X Y : Mat n) (hX : X.transpose * X = 1) (hY : Y.transpose * Y = 1) :
    qf (Y.transpose * X.transpose) X Y = -(n : ℝ) := by
  have hy : Y * Y.transpose = 1 := (mul_eq_one_comm).mp hY
  have h1 : (Y.transpose * X.transpose) * (X * X) = Y.transpose * X := by
    simp [mul_assoc, ← mul_assoc X.transpose X X, hX]
  have h2 : (Y.transpose * X.transpose) * (X * Y) = 1 := by
    simp [mul_assoc, ← mul_assoc X.transpose X Y, hX, hY]
  have h3 : trace ((Y.transpose * X.transpose) * (Y * Y)) = trace (X.transpose * Y) := by
    rw [mul_assoc Y.transpose X.transpose (Y * Y), Matrix.trace_mul_comm Y.transpose,
      mul_assoc X.transpose (Y * Y) Y.transpose, mul_assoc Y Y Y.transpose, hy, mul_one]
  rw [qf_trace, pow_two, pow_two, mul_sub, mul_sub, trace_sub, trace_sub, h1, h2, h3]
  have hh : trace (Y.transpose * X) = trace (X.transpose * Y) := fd_comm Y X
  rw [hh]
  simp

lemma distance_lower (A B X Y : Mat n) (h : Feasible A B X Y) :
    (n : ℝ) * (1 - 2 / Real.sqrt 5) ≤ squaredDistance A B X Y := by
  obtain ⟨hz, hX, hY⟩ := h
  let M := Y.transpose * X.transpose
  have hM : M.transpose * M = 1 := by
    have hx : X * X.transpose = 1 := mul_eq_one_comm.mp hX
    have hy : Y * Y.transpose = 1 := mul_eq_one_comm.mp hY
    simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [mul_assoc X Y (Y.transpose * X.transpose), ← mul_assoc Y Y.transpose X.transpose,
      hy, one_mul, hx]
  have hzero : qf M A B = 0 := by rw [qf_trace, hz, mul_zero, trace_zero]
  have hneg : qf M X Y = -(n : ℝ) := qf_at_orth X Y hX hY
  have hfdX := fd_of_orth X hX
  have hfdY := fd_of_orth Y hY
  let d := fd A A + fd B B
  let c := fd A X + fd X A + fd B Y + fd Y B
  let L := fd (kf M X) A + fd (kf M A) X - fd (kf M X) B - fd (kf M A) Y -
    fd (kf M Y) B - fd (kf M B) Y
  have hd (t : ℝ) : fd (X - t • A) (X - t • A) + fd (Y - t • B) (Y - t • B) =
      2 * (n : ℝ) - t * c + t ^ 2 * d := by
    simp only [fd_sub_left, fd_sub_right, fd_smul_left, fd_smul_right, hfdX, hfdY, c, d]
    ring
  have hq (t : ℝ) : qf M (X - t • A) (Y - t • B) = -(n : ℝ) - t * L := by
    calc
      _ = qf M X Y + t ^ 2 * qf M A B - t * L := by
        simp only [qf, L, kf_sub, kf_smul, fd_sub_left, fd_sub_right, fd_smul_left, fd_smul_right]
        ring
      _ = _ := by rw [hneg, hzero, mul_zero, add_zero]
  have hD : squaredDistance A B X Y = d + 2 * (n : ℝ) - c := by
    simp only [distance_fd, fd_sub_left, fd_sub_right, hfdX, hfdY, d, c]
    ring
  let s := Real.sqrt 5
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hsq : s * s = 5 := Real.mul_self_sqrt (by norm_num)
  let α := 3 - s
  let β := s - 1
  have ha : 0 < α := by
    dsimp only [α]
    nlinarith only [hsq, sq_nonneg (s - 3)]
  have hb : 0 < β := by
    dsimp only [β]
    by_contra! hh
    have hh' : s ≤ 1 := by linarith only [hh]
    nlinarith only [hsq, hh', mul_nonneg hs.le (sub_nonneg.mpr hh')]
  have hp := (qf_bound M (X - α • A) (Y - α • B) hM s hs hsq).1
  have hm := (qf_bound M (X - β • A) (Y - β • B) hM s hs hsq).2
  rw [hd, hq] at hp hm
  have hadd := add_nonneg (mul_nonneg hb.le hp) (mul_nonneg ha.le hm)
  have he : β * (s * (2 * (n : ℝ) - α * c + α ^ 2 * d) + 2 * (-(n : ℝ) - α * L)) +
      α * (s * (2 * (n : ℝ) - β * c + β ^ 2 * d) - 2 * (-(n : ℝ) - β * L)) =
      (2 * α * β) * (s * squaredDistance A B X Y - (n : ℝ) * (s - 2)) := by
    rw [hD]
    dsimp only [α, β]
    linear_combination 2 * (n : ℝ) * (s - 2) * hsq
  rw [he] at hadd
  have hfin := nonneg_of_mul_nonneg_right hadd (show 0 < 2 * α * β by positivity)
  change (n : ℝ) * (1 - 2 / s) ≤ squaredDistance A B X Y
  calc
    _ = (n : ℝ) * (s - 2) / s := by field_simp
    _ ≤ _ := (div_le_iff₀ hs).2 (by rw [← sub_nonneg, mul_comm _ s]; exact hfin)

lemma attained (n : ℕ) : ∃ A B X Y : Mat n,
    Feasible A B X Y ∧ squaredDistance A B X Y = (n : ℝ) * (1 - 2 / Real.sqrt 5) := by
  let t : ℝ := (Real.sqrt 5)⁻¹
  have ht : t ^ 2 = 1 / 5 := by
    simp [t, inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ)), one_div]
  let a : ℝ := (1 + 3 * t) / 2
  let b : ℝ := (1 + t) / 2
  have hq : a * a - a * b - b * b = 0 := by
    dsimp [a, b]
    nlinarith [ht]
  refine ⟨a • 1, b • 1, 1, 1, ⟨?_, by simp, by simp⟩, ?_⟩
  · simp only [pow_two, Matrix.mul_smul, mul_one, smul_smul, ← sub_smul]
    rw [mul_comm b a, hq, zero_smul]
  · rw [distance_fd]
    have h : fd (1 : Mat n) 1 = (n : ℝ) := fd_of_orth 1 (by simp)
    simp only [fd_sub_left, fd_sub_right, fd_smul_left, fd_smul_right, h]
    have he : (a - 1) ^ 2 + (b - 1) ^ 2 = 1 - 2 * t := by
      dsimp [a, b]
      nlinarith [ht]
    rw [div_eq_mul_inv]
    change _ = (n : ℝ) * (1 - 2 * t)
    linear_combination (n : ℝ) * he

end OMA.S_mo_347389

open OMA.S_mo_347389 in
theorem OMA.solution : type_of% @OMA.S_mo_347389.main := by
  intro n hn
  exact ⟨distance_lower, attained n⟩
