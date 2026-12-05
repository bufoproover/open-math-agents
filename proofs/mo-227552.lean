import OMAStatements.S_mo_227552

open OMA.S_mo_227552 Complex

namespace OmaRiesz

lemma zeta_nat_norm (k : ℕ) (hk : 1 < k) : 1 ≤ ‖riemannZeta (k : ℂ)‖ := by
  rw [zeta_nat_eq_tsum_of_gt_one hk]
  have eq : (∑' n : ℕ, 1 / (n : ℂ) ^ k) = Complex.ofReal (∑' n : ℕ, 1 / (n : ℝ) ^ k) := by
    simp only [ofReal_tsum, ofReal_div, ofReal_one, ofReal_pow, ofReal_natCast]
  rw [eq, norm_real, Real.norm_eq_abs]
  have sm : Summable (fun n : ℕ => 1 / (n : ℝ) ^ k) := by
    simpa [one_div] using (Real.summable_nat_pow_inv.mpr hk)
  exact (by simpa using (sm.le_tsum 1 (fun n _ => by positivity)) :
    1 ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ k).trans (le_abs_self _)

noncomputable def coeff (n : ℕ) : ℂ :=
  ((n.factorial : ℂ) * riemannZeta ((2 * (n + 1) : ℕ) : ℂ))⁻¹

noncomputable def series : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ coeff

lemma series_radius : series.radius = ⊤ := by
  apply series.radius_eq_top_of_summable_norm
  intro r
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (NormedSpace.norm_expSeries_div_summable (Complex.ofReal (r : ℝ)))
  have hr : ‖Complex.ofReal (r : ℝ)‖ = (r : ℝ) := Complex.norm_of_nonneg r.2
  simp only [series, FormalMultilinearSeries.ofScalars_norm, div_eq_mul_inv, norm_mul,
    norm_pow, hr]
  rw [mul_comm ((r : ℝ)^n)]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg r.2 n)
  rw [coeff, mul_inv_rev, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (zeta_nat_norm _ (by omega)))

lemma term_factor (x : ℂ) (n : ℕ) : term x n = (-x) * (coeff n • (-x)^n) := by
  rw [term, coeff, smul_eq_mul, pow_succ, div_eq_mul_inv]
  ring

end OmaRiesz

open OmaRiesz

theorem OMA.solution : type_of% @OMA.S_mo_227552.main := by
  constructor
  · intro x
    have H := series.summable (x := -x) (by simp [series_radius])
    change Summable (fun n => (FormalMultilinearSeries.ofScalars ℂ coeff n) (fun _ => -x)) at H
    simp_rw [FormalMultilinearSeries.ofScalars_apply_eq] at H
    change Summable (fun n => term x n)
    simp_rw [term_factor]
    exact H.mul_left (-x)
  · have hd : Differentiable ℂ series.sum := fun z =>
      (series.analyticOnNhd z (by simp [series_radius])).differentiableAt
    have he : Riesz = fun x : ℂ => x * series.sum (-x) := by
      funext x
      change Riesz x = x * FormalMultilinearSeries.ofScalarsSum coeff (-x)
      rw [Riesz, FormalMultilinearSeries.ofScalars_sum_eq]
      simp_rw [term_factor]
      rw [tsum_mul_left, ← neg_mul, neg_neg]
    rw [he]
    exact differentiable_id.mul (hd.comp differentiable_id.neg)
