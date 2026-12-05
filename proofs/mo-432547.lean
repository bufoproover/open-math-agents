import OMAStatements.S_mo_432547

namespace OMA.S_mo_432547

open Filter
open scoped Topology Matrix Matrix.Norms.Operator

abbrev CounterMat := Matrix (Fin 2) (Fin 2) ℝ

abbrev CounterStable (B : CounterMat) : Prop :=
  ∀ v : Fin 2 → ℝ, Tendsto (fun k : ℕ => (B ^ k).mulVec v) atTop (𝓝 0)

lemma stable_of_pow_limit {B : CounterMat}
    (h : Tendsto (fun k : ℕ => B ^ k) atTop (𝓝 0)) : CounterStable B := by
  intro v
  apply squeeze_zero_norm (fun k => Matrix.linfty_opNorm_mulVec (B ^ k) v)
  simpa using (tendsto_zero_iff_norm_tendsto_zero.mp h).mul_const ‖v‖

lemma one_add_sqzero_pow (C : CounterMat) (hc : C * C = 0) (k : ℕ) :
    (1 + C) ^ k = 1 + (k : ℝ) • C := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ, ih, add_mul, mul_add, one_mul, Matrix.mul_one,
      smul_mul_assoc, hc, smul_zero, add_zero, Nat.cast_succ, add_smul, one_smul]
    abel

lemma shifted_stable (B : CounterMat) (hB : B * B = 0) {r : ℝ} (hr : 0 < r)
    (hr' : r < 1) : CounterStable (r • (1 : CounterMat) + B) := by
  let C : CounterMat := r⁻¹ • B
  have hc : C * C = 0 := by simp [C, hB]
  have heq : r • (1 : CounterMat) + B = r • (1 + C) := by
    simp [C, smul_add, smul_smul, hr.ne']
  have hpow (k : ℕ) : (r • (1 + C)) ^ k = r ^ k • (1 + C) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ r, pow_succ (1 + C)]
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').smul
    (tendsto_const_nhds (x := (1 : CounterMat)))
  have h2 := (tendsto_self_mul_const_pow_of_lt_one hr.le hr').smul
    (tendsto_const_nhds (x := C))
  have h12 : Tendsto (fun k : ℕ => r ^ k • (1 : CounterMat) + ((k : ℝ) * r ^ k) • C)
      atTop (𝓝 0) := by simpa using h1.add h2
  apply stable_of_pow_limit
  refine h12.congr fun k => ?_
  change r ^ k • (1 : CounterMat) + ((k : ℝ) * r ^ k) • C = (r • (1 : CounterMat) + B) ^ k
  rw [heq, hpow, one_add_sqzero_pow C hc, smul_add,
    smul_smul (r ^ k) (k : ℝ) C, mul_comm (r ^ k) (k : ℝ)]

def counterSet : Set CounterMat :=
  {X | ∃ (r : ℝ) (B : CounterMat), X = r • (1 : CounterMat) + B ∧
    ‖B‖ ≤ 1 / 2 ∧ (r = 0 ∨ (0 < r ∧ r < 1 ∧ B * B = 0))}

lemma counter_stable (X : CounterMat) (hx : X ∈ counterSet) : CounterStable X := by
  obtain ⟨r, B, rfl, hB, hr⟩ := hx
  rcases hr with rfl | ⟨hr, hr', hs⟩
  · rw [zero_smul, zero_add]
    exact stable_of_pow_limit (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by linarith))
  · exact shifted_stable B hs hr hr'

lemma counter_bracket (X : CounterMat) (hx : X ∈ counterSet)
    (Y : CounterMat) (hy : Y ∈ counterSet) : X * Y - Y * X ∈ counterSet := by
  obtain ⟨r, B, rfl, hB, _⟩ := hx
  obtain ⟨s, D, rfl, hD, _⟩ := hy
  refine ⟨0, B * D - D * B, ?_, ?_, Or.inl rfl⟩
  · simp only [zero_smul, zero_add, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, smul_add, smul_smul, mul_comm s r]
    abel
  · calc
      ‖B * D - D * B‖ ≤ ‖B * D‖ + ‖D * B‖ := norm_sub_le _ _
      _ ≤ (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * (1 / 2) :=
        add_le_add ((norm_mul_le B D).trans (by gcongr))
          ((norm_mul_le D B).trans (by gcongr))
      _ = 1 / 2 := by norm_num

lemma counter_no_conjugation (P : CounterMatˣ)
    (hP : ∀ X ∈ counterSet, abs (((↑P : CounterMat) * X * (↑(P⁻¹) : CounterMat)) 0 0) < 1) :
    False := by
  let U : CounterMat := ↑P
  let V : CounterMat := ↑(P⁻¹)
  have huv : U * V = 1 := P.val_inv
  let C : CounterMat := !![1, 1; -1, -1]
  have hc : C * C = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [C, Matrix.mul_apply, Fin.sum_univ_two]
  let D := V * C * U
  have hd : D * D = 0 := by
    calc
      D * D = V * (C * (U * V) * C) * U := by simp only [D, mul_assoc]
      _ = 0 := by simp [huv, hc]
  let m := max 1 ‖D‖
  have hm : 1 ≤ m := le_max_left _ _
  have hm' : 0 < m := by linarith
  let t : ℝ := (1 / 2) / m
  have ht : 0 < t := div_pos (by norm_num) hm'
  have ht' : t ≤ 1 / 2 := (div_le_iff₀ hm').2 (by linarith)
  have hb : ‖t • D‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    calc
      t * ‖D‖ ≤ t * m := mul_le_mul_of_nonneg_left (le_max_right _ _) ht.le
      _ = 1 / 2 := div_mul_cancel₀ _ hm'.ne'
  let r : ℝ := 1 - t / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hr' : r < 1 := by dsimp [r]; linarith
  let X := r • (1 : CounterMat) + t • D
  have hx : X ∈ counterSet := by
    refine ⟨r, t • D, rfl, hb, Or.inr ⟨hr, hr', ?_⟩⟩
    simp [hd]
  have hconj : U * X * V = r • (1 : CounterMat) + t • C := by
    have hD : U * D * V = C := by
      calc
        U * D * V = (U * V) * C * (U * V) := by simp only [D, mul_assoc]
        _ = C := by simp [huv]
    simp only [X, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, huv, hD]
  have hlt := hP X hx
  change abs ((U * X * V) (0 : Fin 2) (0 : Fin 2)) < 1 at hlt
  rw [hconj] at hlt
  have he : (r • (1 : CounterMat) + t • C) 0 0 = r + t := by simp [C]
  rw [he, abs_of_pos (by linarith : 0 < r + t)] at hlt
  dsimp [r] at hlt
  linarith

end OMA.S_mo_432547

open OMA.S_mo_432547

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432547.main) := by
  intro h
  obtain ⟨P, hP⟩ := h 2 counterSet counter_stable counter_bracket
  exact counter_no_conjugation P (fun X hx => hP X hx 0 0 le_rfl)
