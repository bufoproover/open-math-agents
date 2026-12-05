import OMAStatements.S_mo_484099

open MeasureTheory ProbabilityTheory OMA.S_mo_484099

lemma omaGaussianEvalPreserving {n : ℕ} (i : Fin n) :
    MeasurePreserving (fun z : Fin n → ℝ => z i) (gauss n) (gaussianReal 0 1) := by
  exact measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i

lemma omaGaussianEvalIntegrable {n : ℕ} (i : Fin n) :
    Integrable (fun z : Fin n → ℝ => z i) (gauss n) := by
  have h : Integrable id (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)
  exact (omaGaussianEvalPreserving i).integrable_comp_of_integrable h

lemma omaGaussianNormIntegrable {n : ℕ} (x : Fin n → ℝ) :
    Integrable (fun z : Fin n → ℝ => ‖x + z‖) (gauss n) := by
  let _ : IsProbabilityMeasure (gauss n) := by unfold gauss; infer_instance
  have hi (i : Fin n) : Integrable (fun z : Fin n → ℝ => ‖x i + z i‖) (gauss n) :=
    ((integrable_const (x i)).add (omaGaussianEvalIntegrable i)).norm
  apply (integrable_finsetSum Finset.univ (fun i _ => hi i)).mono'
      (by fun_prop : Continuous (fun z : Fin n → ℝ => ‖x + z‖)).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (norm_nonneg _), pi_norm_le_iff_of_nonneg
    (Finset.sum_nonneg (fun i _ => norm_nonneg (x i + z i)))]
  intro i
  exact Finset.single_le_sum (fun j _ => norm_nonneg (x j + z j)) (Finset.mem_univ i)

lemma omaGaussianShiftLower {n : ℕ} (x : Fin n → ℝ) :
    ‖x‖ ≤ ∫ z, ‖x + z‖ ∂(gauss n) := by
  let _ : IsProbabilityMeasure (gauss n) := by unfold gauss; infer_instance
  apply (pi_norm_le_iff_of_nonneg (integral_nonneg (fun z => norm_nonneg (x + z)))).2
  intro i
  have hp := omaGaussianEvalPreserving i
  have hz : (∫ z, z i ∂(gauss n)) = 0 := by
    calc
      _ = ∫ r : ℝ, r ∂(Measure.map (fun z : Fin n → ℝ => z i) (gauss n)) :=
        (integral_map hp.measurable.aemeasurable (by fun_prop)).symm
      _ = 0 := by rw [hp.map_eq, integral_id_gaussianReal]
  have hi := (integrable_const (μ := gauss n) (x i)).add (omaGaussianEvalIntegrable i)
  calc
    ‖x i‖ = ‖∫ z, (x i + z i) ∂(gauss n)‖ := by
      rw [integral_add (integrable_const _) (omaGaussianEvalIntegrable i), hz]
      simp
    _ ≤ ∫ z, ‖x i + z i‖ ∂(gauss n) := norm_integral_le_integral_norm _
    _ ≤ ∫ z, ‖x + z‖ ∂(gauss n) :=
      integral_mono hi.norm (omaGaussianNormIntegrable x) (fun z => norm_le_pi_norm (x + z) i)

theorem OMA.solution : type_of% @OMA.S_mo_484099.main := by
  intro n x h
  let _ : IsProbabilityMeasure (gauss n) := by unfold gauss; infer_instance
  have hx := omaGaussianNormIntegrable x
  have h0 : Integrable (fun z : Fin n → ℝ => ‖z‖) (gauss n) := by
    simpa only [zero_add] using omaGaussianNormIntegrable (0 : Fin n → ℝ)
  constructor
  · unfold F
    rw [integral_sub hx h0]
    linarith [omaGaussianShiftLower x]
  · unfold F
    calc
      _ ≤ ∫ _ : Fin n → ℝ, ‖x‖ ∂(gauss n) :=
        integral_mono (hx.sub h0) (integrable_const _) (fun z => sub_le_iff_le_add.mpr (norm_add_le x z))
      _ = _ := by simp