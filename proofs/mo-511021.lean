import OMAStatements.S_mo_511021

open Filter
open scoped Topology

namespace OMA.S_mo_511021

noncomputable def mass (r n : ℕ) : ℝ := partialSum r (n + 1)

lemma first_mass_term (r : ℕ) : M r 0 = 1 := by
  induction r with
  | zero => simp [M]
  | succ r ih => simp [M, ih]

lemma positive_M (r : ℕ) : ∀ n, 0 < M r n := by
  induction r with
  | zero => intro n; simp only [M]; positivity
  | succ r ih =>
    intro n
    rw [M]
    apply mul_pos (ih n)
    apply Finset.sum_pos
    · intro p hp
      exact inv_pos.mpr (ih p)
    · exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩

lemma mass_zero (r : ℕ) : mass r 0 = 1 := by
  simp [mass, partialSum, first_mass_term]

lemma mass_inc (r n : ℕ) : mass r (n+1) = mass r n + (M r (n+1))⁻¹ := by
  unfold mass partialSum
  rw [Finset.sum_range_succ]

lemma mass_mono (r : ℕ) : Monotone (mass r) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [mass_inc]
  have := inv_pos.mpr (positive_M r (n+1))
  linarith

lemma M_mono (r : ℕ) : Monotone (M r) := by
  induction r with
  | zero =>
    intro a b hab
    simp only [M]
    exact add_le_add (Nat.cast_le.mpr hab) le_rfl
  | succ r ih =>
    intro a b hab
    change M r a * mass r a ≤ M r b * mass r b
    have h := mass_mono r (Nat.zero_le a)
    rw [mass_zero] at h
    exact mul_le_mul (ih hab) (mass_mono r hab) (by linarith) (positive_M r b).le

lemma second_mass_term (r : ℕ) : M r 1 = (r : ℝ) + 2 := by
  induction r with
  | zero => norm_num [M]
  | succ r ih =>
    change M r 1 * mass r (0+1) = _
    rw [mass_inc, mass_zero, mul_add, mul_one, mul_inv_cancel₀ (positive_M r 1).ne', ih, Nat.cast_succ]
    ring

noncomputable def curve : ℕ → ℕ → ℝ
  | 0, n => (n : ℝ) + 1
  | r+1, n => mass r n

lemma curve_zero (r : ℕ) : curve r 0 = 1 := by
  cases r with
  | zero => simp [curve]
  | succ r => exact mass_zero r

lemma curve_mono (r : ℕ) : Monotone (curve r) := by
  cases r with
  | zero =>
    intro a b hab
    change (a : ℝ) + 1 ≤ (b : ℝ) + 1
    exact add_le_add (Nat.cast_le.mpr hab) le_rfl
  | succ r => exact mass_mono r

lemma curve_pos (r n : ℕ) : 0 < curve r n := by
  have h := curve_mono r (Nat.zero_le n)
  rw [curve_zero] at h
  linarith

lemma curve_step (r n : ℕ) :
    curve (r+1) (n+1) = curve (r+1) n + (curve r (n+1) - curve r n) / curve r (n+1) := by
  cases r with
  | zero =>
    change mass 0 (n+1) = mass 0 n + _
    rw [mass_inc]
    simp [M, curve, Nat.cast_succ, one_div]
  | succ r =>
    change mass (r+1) (n+1) = mass (r+1) n + (mass r (n+1) - mass r n) / mass r (n+1)
    rw [mass_inc (r+1), M]
    change mass (r+1) n + (M r (n+1) * mass r (n+1))⁻¹ = _
    rw [mass_inc r n, add_sub_cancel_left, mul_inv_rev, div_eq_mul_inv, mul_comm]

lemma curve_step_bound (r n : ℕ) :
    curve r (n+1) - curve r n ≤ 1 / ((r : ℝ) + 1) := by
  cases r with
  | zero => simp [curve, Nat.cast_succ]
  | succ r =>
    change mass r (n+1) - mass r n ≤ _
    rw [mass_inc, add_sub_cancel_left, Nat.cast_succ]
    have h := M_mono r (Nat.succ_le_succ (Nat.zero_le n))
    rw [second_mass_term] at h
    rw [show (r : ℝ) + 1 + 1 = (r : ℝ) + 2 by ring, ← one_div (M r (n+1))]
    exact one_div_le_one_div_of_le (by positivity) h

lemma log_bracket {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x)/y ≤ Real.log y - Real.log x ∧ Real.log y - Real.log x ≤ (y-x)/x := by
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at h₁
  rw [Real.log_div hy.ne' hx.ne'] at h₂
  constructor
  · rw [sub_div, div_self hy.ne']
    linarith
  · rw [sub_div, div_self hx.ne']
    exact h₂

noncomputable def defect (r n : ℕ) : ℝ := curve (r+1) n - Real.log (curve r n)

lemma defect_step (r n : ℕ) :
    0 ≤ defect r n - defect r (n+1) ∧
    defect r n - defect r (n+1) ≤
      (1 / ((r : ℝ) + 1)) * (1 / curve r n - 1 / curve r (n+1)) := by
  have hx := curve_pos r n
  have hy := curve_pos r (n+1)
  have hxy := curve_mono r (Nat.le_succ n)
  obtain ⟨hl, hu⟩ := log_bracket hx hy
  simp only [defect, curve_step r n]
  constructor
  · linarith
  · have he : (curve r (n+1) - curve r n) / curve r n -
        (curve r (n+1) - curve r n) / curve r (n+1) =
        (curve r (n+1) - curve r n) * (1 / curve r n - 1 / curve r (n+1)) := by ring
    have hm := mul_le_mul_of_nonneg_right (curve_step_bound r n)
      (sub_nonneg.mpr (one_div_le_one_div_of_le hx hxy))
    linarith

lemma defect_anti (r : ℕ) : Antitone (defect r) := by
  apply antitone_nat_of_succ_le
  intro n
  exact sub_nonneg.mp (defect_step r n).1

lemma defect_lower (r n : ℕ) :
    1 - (1 / ((r : ℝ) + 1)) * (1 - 1 / curve r n) ≤ defect r n := by
  induction n with
  | zero => simp [defect, curve_zero]
  | succ n ih =>
    have h := (defect_step r n).2
    linarith only [ih, h, mul_sub (1 / ((r : ℝ) + 1)) 1 (1 / curve r n),
      mul_sub (1 / ((r : ℝ) + 1)) 1 (1 / curve r (n+1)),
      mul_sub (1 / ((r : ℝ) + 1)) (1 / curve r n) (1 / curve r (n+1))]

lemma defect_bounds (r n : ℕ) :
    1 - 1 / ((r : ℝ) + 1) ≤ defect r n ∧ defect r n ≤ 1 := by
  constructor
  · have h := defect_lower r n
    rw [mul_sub, mul_one] at h
    have hp : 0 ≤ (1 / ((r : ℝ) + 1)) * (1 / curve r n) := by
      have := curve_pos r n
      positivity
    linarith
  · have h := defect_anti r (Nat.zero_le n)
    simpa [defect, curve_zero] using h

noncomputable def constantAt (r : ℕ) : ℝ := ⨅ n, defect r n

lemma defect_bdd (r : ℕ) : BddBelow (Set.range (defect r)) := by
  refine ⟨1 - 1 / ((r : ℝ) + 1), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (defect_bounds r n).1

lemma defect_limit (r : ℕ) : Tendsto (defect r) atTop (𝓝 (constantAt r)) :=
  tendsto_atTop_ciInf (defect_anti r) (defect_bdd r)

lemma constant_bounds (r : ℕ) :
    1 - 1 / ((r : ℝ) + 1) ≤ constantAt r ∧ constantAt r ≤ 1 := by
  exact ⟨le_ciInf (fun n => (defect_bounds r n).1),
    (ciInf_le (defect_bdd r) 0).trans (defect_bounds r 0).2⟩

noncomputable def tower (r n : ℕ) : ℝ := iterLog r ((n : ℝ) + 1)

lemma tower_step (r n : ℕ) : tower (r+1) n = Real.log (tower r n) := by
  rfl

lemma tower_top (r : ℕ) : Tendsto (tower r) atTop atTop := by
  induction r with
  | zero =>
    have h : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop
    simpa only [Nat.cast_succ] using h
  | succ r ih =>
    rw [show tower (r+1) = Real.log ∘ tower r from funext (tower_step r)]
    exact Real.tendsto_log_atTop.comp ih

lemma vanish_log_diff {f g : ℕ → ℝ} {c : ℝ} (hf : ∀ n, 0 < f n)
    (hg : Tendsto g atTop atTop)
    (hc : Tendsto (fun n => f n - g n) atTop (𝓝 c)) :
    Tendsto (fun n => Real.log (f n) - Real.log (g n)) atTop (𝓝 0) := by
  have he : ∀ᶠ n in atTop, 1 ≤ g n := (tendsto_atTop.1 hg) 1
  have hr : Tendsto (fun n => 1 + (f n - g n) * (g n)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hc.mul (tendsto_inv_atTop_zero.comp hg))
  have ht := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hr
  rw [Real.log_one] at ht
  apply ht.congr'
  filter_upwards [he] with n hn
  have hn' : g n ≠ 0 := by linarith
  change Real.log (1 + (f n - g n) * (g n)⁻¹) = _
  rw [show 1 + (f n - g n) * (g n)⁻¹ = f n / g n by field_simp; ring]
  exact Real.log_div (hf n).ne' hn'

lemma curve_tower_limit (r : ℕ) :
    Tendsto (fun n => curve (r+1) n - tower (r+1) n) atTop (𝓝 (constantAt r)) := by
  induction r with
  | zero => exact defect_limit 0
  | succ r ih =>
    have h := (defect_limit (r+1)).add
      (vanish_log_diff (curve_pos (r+1)) (tower_top (r+1)) ih)
    rw [add_zero] at h
    convert h using 1
    funext n
    rw [tower_step (r+1)]
    dsimp only [defect]
    ring

lemma constants_top : Tendsto constantAt atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => (tower 0 n)⁻¹) atTop (𝓝 0)
    exact tendsto_inv_atTop_zero.comp (tower_top 0)
  have hl : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [sub_zero, one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun r => (constant_bounds r).1) (fun r => (constant_bounds r).2)

end OMA.S_mo_511021

theorem OMA.solution : type_of% @OMA.S_mo_511021.main := by
  open OMA.S_mo_511021 in
  refine ⟨constantAt, ?_, constants_top⟩
  intro r hr
  apply ((curve_tower_limit r).comp (tendsto_sub_atTop_nat 1)).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have h : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hR : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast h
  change partialSum r (N - 1 + 1) - iterLog (r+1) (((N - 1 : ℕ) : ℝ) + 1) = _
  rw [h, hR]
