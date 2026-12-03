import OMAStatements.S_mo_445289

open scoped BigOperators
open Filter
open OMA.S_mo_445289

lemma OMA.alt_sum_step {A : Type*} [AddCommMonoid A] (a : ℕ → A) (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 (n + 1), a j) = (∑ j ∈ Finset.Icc 1 n, a j) + a (n + 1) := by
  have hs : insert (n + 1) (Finset.Icc 1 n) = Finset.Icc 1 (n + 1) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [← hs, Finset.sum_insert (by simp), add_comm]

lemma OMA.alt_char (y : ZMod 1) : (1 : DirichletCharacter ℂ 1) y = 1 := by
  rw [Subsingleton.elim y (1 : ZMod 1), map_one]

lemma OMA.alt_M_step (n : ℕ) :
    ‖M (q := 1) (n + 1) 1 - M (q := 1) n 1‖ ≤ 1 := by
  unfold M
  rw [OMA.alt_sum_step, add_sub_cancel_left]
  simp only [OMA.alt_char, mul_one]
  rcases ArithmeticFunction.moebius_eq_or (n + 1) with h | h | h <;> simp [h]

lemma OMA.alt_M_bound (n : ℕ) : ‖M (q := 1) n 1‖ ≤ n := by
  induction n with
  | zero => simp [M]
  | succ n ih =>
    have hh := norm_add_le (M (q := 1) n 1) (M (q := 1) (n + 1) 1 - M (q := 1) n 1)
    rw [add_sub_cancel] at hh
    simpa [Nat.cast_succ] using hh.trans (add_le_add ih (OMA.alt_M_step n))

lemma OMA.alt_weight_bound (n : ℕ) : ‖M (q := 1) n 1 / (n : ℂ)‖ ≤ 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [norm_div, Complex.norm_natCast]
    exact (div_le_one (by positivity)).2 (OMA.alt_M_bound (n + 1))

lemma OMA.alt_weight_step (n : ℕ) :
    ‖M (q := 1) (n + 1) 1 / ((n + 1 : ℕ) : ℂ) - M (q := 1) n 1 / (n : ℂ)‖ ≤
      2 / ((n + 1 : ℕ) : ℝ) := by
  cases n with
  | zero =>
    have h := OMA.alt_M_bound 1
    norm_num at h ⊢
    linarith
  | succ n =>
    let m : ℕ := n + 1
    change ‖M (q := 1) (m + 1) 1 / ((m + 1 : ℕ) : ℂ) - M (q := 1) m 1 / (m : ℂ)‖ ≤
      2 / ((m + 1 : ℕ) : ℝ)
    have hm : (m : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hm' : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have he : M (q := 1) (m + 1) 1 / ((m + 1 : ℕ) : ℂ) - M (q := 1) m 1 / (m : ℂ) =
        ((M (q := 1) (m + 1) 1 - M (q := 1) m 1) - M (q := 1) m 1 / (m : ℂ)) / ((m + 1 : ℕ) : ℂ) := by
      simp only [Nat.cast_add, Nat.cast_one] at hm' ⊢
      field_simp
      ring
    rw [he, norm_div, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (by positivity)
    exact (add_le_add (OMA.alt_M_step m) (OMA.alt_weight_bound m)).trans (by norm_num)

lemma OMA.alternating_upper (x : ℝ) (hx : 1 ≤ x) :
    ‖f x (1 : DirichletCharacter ℂ 1)‖ ≤ 2 + Real.log x := by
  let a (n : ℕ) : ℂ := M (q := 1) n 1 / (n : ℂ)
  let F (n : ℕ) : ℂ := ∑ j ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (j - 1) * a j
  let G (n : ℕ) : ℂ := F n + (-1 : ℂ) ^ n * a n / 2
  let H (n : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹
  have hF (n : ℕ) : F (n + 1) = F n + (-1 : ℂ) ^ n * a (n + 1) := by
    dsimp only [F]
    rw [OMA.alt_sum_step]
    simp
  have hG (n : ℕ) : G (n + 1) = G n + (-1 : ℂ) ^ n * (a (n + 1) - a n) / 2 := by
    dsimp only [G]
    rw [hF, pow_succ]
    ring
  have hnorm (n : ℕ) (z : ℂ) : ‖(-1 : ℂ) ^ n * z / 2‖ = ‖z‖ / 2 := by
    simp
  have hGH (n : ℕ) : ‖G n‖ ≤ H n := by
    induction n with
    | zero => simp [G, F, a, H]
    | succ n ih =>
      rw [hG]
      unfold H at ih ⊢
      rw [OMA.alt_sum_step]
      refine (norm_add_le _ _).trans (add_le_add ih ?_)
      rw [hnorm]
      have hb := OMA.alt_weight_step n
      dsimp only [a]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      simpa only [div_eq_mul_inv, mul_comm] using hb
  let N := Nat.floor x
  have hf : f x (1 : DirichletCharacter ℂ 1) = F N := by
    unfold f F a N
    simp only [OMA.alt_char, star_one, mul_one, mul_div_assoc]
  have hH : H N = (harmonic N : ℝ) := by
    unfold H
    rw [harmonic_eq_sum_Icc]
    simp
  rw [hf, show F N = G N - (-1 : ℂ) ^ N * a N / 2 by simp [G]]
  refine (norm_sub_le _ _).trans ?_
  rw [hnorm]
  have h := hGH N
  rw [hH] at h
  have hh := h.trans (harmonic_floor_le_one_add_log x hx)
  have ha : ‖a N‖ ≤ 1 := OMA.alt_weight_bound N
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445289.main) := by
  intro h
  obtain ⟨c, hc, hf⟩ := h 1 1 DirichletCharacter.isPrimitive_one_level_one (1 / 4) (by norm_num)
  norm_num at hf
  have hp : (0 : ℝ) < 1 / 4 := by norm_num
  have hl := (isLittleO_log_rpow_atTop hp).bound (show 0 < c / 4 by positivity)
  have ht := (tendsto_atTop.1 (tendsto_rpow_atTop hp)) (8 / c)
  apply hf
  filter_upwards [eventually_ge_atTop (1 : ℝ), hl, ht] with x hx hlog hpow
  have hxp : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.norm_of_nonneg (Real.log_nonneg hx), Real.norm_of_nonneg hxp.le] at hlog
  have hconst : 2 ≤ c * x ^ (1 / 4 : ℝ) / 4 := by
    have := (div_le_iff₀ hc).mp hpow
    nlinarith
  exact not_le.mpr (lt_of_le_of_lt (OMA.alternating_upper x hx) (by nlinarith))
