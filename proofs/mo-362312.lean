import OMAStatements.S_mo_362312

open Set Filter MeasureTheory
open scoped Interval

lemma OMA.mo362312_real_path (c c' : ℝ → ℝ)
    (hc : ContinuousOn c (Icc 0 1)) (hc' : ContinuousOn c' (Icc 0 1))
    (hd : ∀ t ∈ Ioo 0 1, HasDerivAt c (c' t) t) :
    |c 1 - c 0| ≤ ∫ t in (0 : ℝ)..1, (1 + ‖c t‖) * ‖c' t‖ := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hnorm := hc'.norm
  have hv : Continuous (fun x : ℝ => 1 + ‖x‖) := continuous_const.add continuous_norm
  have hp := (hv.comp_continuousOn hc).mul hnorm
  calc
    |c 1 - c 0| = ‖∫ t in (0 : ℝ)..1, c' t‖ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h01 hc hd
        (hc'.intervalIntegrable_of_Icc h01), Real.norm_eq_abs]
    _ ≤ ∫ t in (0 : ℝ)..1, ‖c' t‖ := intervalIntegral.norm_integral_le_integral_norm h01
    _ ≤ _ := intervalIntegral.integral_mono_on h01
      (hnorm.intervalIntegrable_of_Icc h01) (hp.intervalIntegrable_of_Icc h01)
      (fun t _ => le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg (c t))))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362312.main) := by
  intro h
  let v : ℝ → ℝ := fun x => 1 + ‖x‖
  let w : ℝ → ℝ := fun a => 1 + a
  let F : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hv : Continuous v := continuous_const.add continuous_norm
  have hw : Continuous w := continuous_const.add continuous_id
  have hm : Monotone w := fun _ _ hab => add_le_add_right hab 1
  have hw1 : ∀ a ≥ 0, 1 ≤ w a ∧ 1 ≤ w a := fun _ ha =>
    ⟨le_add_of_nonneg_right ha, le_add_of_nonneg_right ha⟩
  have ht : Tendsto w atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with a ha
    change b ≤ 1 + a
    linarith
  have hg : ∀ a > 0, a * w a ≤ 1 * w a ^ (2 : ℝ) := by
    intro a ha
    rw [one_mul, Real.rpow_two]
    change a * (1 + a) ≤ (1 + a) ^ 2
    nlinarith
  have hn := h ℝ v w w 1 2 2 0 F hv hw.continuousOn hw.continuousOn
    (hm.monotoneOn _) (hm.monotoneOn _) hw1 (fun _ => ⟨le_rfl, le_rfl⟩) ht
    zero_le_one (by norm_num) hg (by norm_num) le_rfl F.differentiable
    (map_zero F) OMA.mo362312_real_path 0
  rw [F.fderiv] at hn
  have hlow := F.le_opNorm (1 : ℝ)
  change ‖(1 : ℝ)‖ ≤ ‖F‖ * ‖(1 : ℝ)‖ at hlow
  norm_num [v] at hn hlow
  linarith
