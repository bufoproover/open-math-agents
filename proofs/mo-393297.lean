import OMAStatements.S_mo_393297

open MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator
open OMA.S_mo_393297

noncomputable def cmVec (r : ℝ) : Vec 1 := WithLp.toLp 2 (fun _ => r)

@[simp] theorem cmVec_apply (r : ℝ) (i : Fin 1) : (cmVec r).ofLp i = r := rfl

@[simp] theorem cmVec_norm (r : ℝ) : ‖cmVec r‖ = |r| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem cmVec_cont : Continuous cmVec :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun _ => continuous_id)

noncomputable def cmY (t x : ℝ) : Vec 1 := cmVec (Real.smoothTransition (t - x))
noncomputable def cmV (t _x : ℝ) : Vec 1 := cmVec (Real.smoothTransition t / 4)

theorem cmRealInt {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f) (u : ℝ) :
    Integrable f (intervalMeasure u) :=
  (ContinuousOn.integrableOn_compact isCompact_Icc hf.continuousOn).mono_set Ioo_subset_Icc_self

theorem cmProdInt {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E}
    (hf : Continuous f) (u v : ℝ) : Integrable f (rectangleMeasure u v) := by
  rw [rectangleMeasure, intervalMeasure, intervalMeasure, Measure.prod_restrict]
  exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    hf.continuousOn).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

instance cmSigma (u : ℝ) : SigmaFinite (intervalMeasure u) := by
  unfold intervalMeasure
  infer_instance

theorem cmFTC {f f' : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') :
    (∫ x, f' x ∂(intervalMeasure u)) = f u - f 0 := by
  rw [intervalMeasure]
  have hsets : (volume : Measure ℝ).restrict (Ioo 0 u) = volume.restrict (Ioc 0 u) := by
    apply Measure.restrict_congr_set
    exact Ioo_ae_eq_Ioc
  rw [hsets, ← intervalIntegral.integral_of_le hu]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)

theorem cmWeak (a b : ℝ → ℝ) (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hT : a 3 = 0) :
    (∫ p : ℝ × ℝ, Real.smoothTransition (p.1 - p.2) *
      (deriv a p.1 * b p.2 + a p.1 * deriv b p.2) ∂(rectangleMeasure 3 1)) =
    ∫ t : ℝ, a t * (Real.smoothTransition (t - 1) * b 1 - Real.smoothTransition t * b 0)
      ∂(intervalMeasure 3) := by
  let q := Real.smoothTransition
  have hq : ContDiff ℝ 1 q := Real.smoothTransition.contDiff (n := 1)
  let F : ℝ × ℝ → ℝ := fun p => (deriv q (p.1 - p.2) * a p.1 + q (p.1 - p.2) * deriv a p.1) * b p.2
  let H : ℝ × ℝ → ℝ := fun p => (-(deriv q (p.1 - p.2)) * b p.2 + q (p.1 - p.2) * deriv b p.2) * a p.1
  have hcf : Continuous F := ((hq.continuous_deriv_one.comp (continuous_fst.sub continuous_snd)).mul
    (ha.continuous.comp continuous_fst) |>.add ((hq.continuous.comp (continuous_fst.sub continuous_snd)).mul
    (ha.continuous_deriv_one.comp continuous_fst))).mul (hb.continuous.comp continuous_snd)
  have hch : Continuous H := (((hq.continuous_deriv_one.comp (continuous_fst.sub continuous_snd)).neg.mul
    (hb.continuous.comp continuous_snd)).add ((hq.continuous.comp (continuous_fst.sub continuous_snd)).mul
    (hb.continuous_deriv_one.comp continuous_snd))).mul (ha.continuous.comp continuous_fst)
  have ht : ∀ᵐ x ∂(intervalMeasure 1), (∫ t, F (t, x) ∂(intervalMeasure 3)) = 0 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo] with x hx
    have hd (t : ℝ) : HasDerivAt (fun s => (q (s - x) * a s) * b x) (F (t, x)) t := by
      have hlin : HasDerivAt (fun s : ℝ => s - x) 1 t := (hasDerivAt_id t).sub_const x
      have hs : HasDerivAt (fun s : ℝ => q (s - x)) (deriv q (t - x)) t := by
        simpa [Function.comp_def] using ((hq.differentiable (by norm_num) (t - x)).hasDerivAt.comp t hlin)
      exact (hs.mul (ha.differentiable (by norm_num) t).hasDerivAt).mul_const _
    have hz : q (0 - x) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [hx.1])
    rw [cmFTC (by norm_num) hd (hcf.comp (continuous_id.prodMk continuous_const)), hT, hz]
    ring
  have hx (t : ℝ) : (∫ x, H (t, x) ∂(intervalMeasure 1)) =
      a t * (q (t - 1) * b 1 - q t * b 0) := by
    have hd (x : ℝ) : HasDerivAt (fun s => (q (t - s) * b s) * a t) (H (t, x)) x := by
      have hlin : HasDerivAt (fun s : ℝ => t - s) (-1) x := by
        simpa [Pi.sub_def, id_def] using (hasDerivAt_const x t).sub (hasDerivAt_id x)
      have hs : HasDerivAt (fun s : ℝ => q (t - s)) (-deriv q (t - x)) x := by
        simpa [Function.comp_def] using ((hq.differentiable (by norm_num) (t - x)).hasDerivAt.comp x hlin)
      exact (hs.mul (hb.differentiable (by norm_num) x).hasDerivAt).mul_const _
    rw [cmFTC (by norm_num) hd (hch.comp (continuous_const.prodMk continuous_id)), sub_zero]
    ring
  have heq : (fun p : ℝ × ℝ => q (p.1 - p.2) * (deriv a p.1 * b p.2 + a p.1 * deriv b p.2)) =
      fun p => F p + H p := by
    funext p
    dsimp [F, H]
    ring
  change (∫ p, q (p.1 - p.2) * (deriv a p.1 * b p.2 + a p.1 * deriv b p.2) ∂(rectangleMeasure 3 1)) = _
  rw [heq, integral_add (cmProdInt hcf _ _) (cmProdInt hch _ _), rectangleMeasure,
    integral_prod_symm F (cmProdInt hcf 3 1), integral_prod H (cmProdInt hch 3 1)]
  rw [integral_congr_ae ht, integral_zero, zero_add]
  simp only [hx, q]

theorem cmSol : IsSolution 3 1 (fun _ => 1) (fun _ => 0) (fun _ => 4) (fun _ => 0) cmY cmV := by
  refine ⟨cmProdInt (cmVec_cont.comp (Real.smoothTransition.continuous.comp
    (continuous_fst.sub continuous_snd))) _ _, ?_, ?_, ?_, ?_, ?_⟩
  · exact cmRealInt (cmVec_cont.comp (Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const))) _
  · exact cmRealInt (cmVec_cont.comp (Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const))) _
  · intro t _ i
    simp only [cmY, cmV, sub_zero, cmVec_apply]
    ring
  · intro x hx
    have hz : Real.smoothTransition (0 - x) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [hx.1])
    rw [cmY, hz]
    rfl
  · intro i a b ha hb hT
    simpa [cmY] using cmWeak a b ha hb hT

noncomputable def cmLate : Measure ℝ := volume.restrict (Ioo 2 3)

theorem cmLate_mass : cmLate univ = 1 := by
  norm_num [cmLate, Measure.restrict_apply, Real.volume_Ioo]

theorem cmMass (u : ℝ) : intervalMeasure u univ = ENNReal.ofReal u := by
  simp [intervalMeasure, Measure.restrict_apply, Real.volume_Ioo]

theorem cmLate_le : cmLate ≤ intervalMeasure 3 := by
  apply Measure.restrict_mono (Ioo_subset_Ioo_left (by norm_num)) le_rfl

theorem cmConstOne {μ : Measure ℝ} (hμ : μ univ = 1) :
    eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 μ = 1 := by
  rw [eLpNorm_const' _ (by norm_num) (by norm_num), hμ]
  simp

theorem cmV_bound (t x : ℝ) : ‖cmV t x‖ ≤ ‖(1 / 4 : ℝ)‖ := by
  simp only [cmV, cmVec_norm, Real.norm_eq_abs]
  rw [abs_of_nonneg (div_nonneg (Real.smoothTransition.nonneg _) (by norm_num)), abs_of_nonneg (by norm_num)]
  linarith [Real.smoothTransition.le_one t]

theorem cmV_space (t : ℝ) : eLpNorm (cmV t) 2 (intervalMeasure 1) ≤ 1 := by
  refine (eLpNorm_mono (fun x => ?_) : eLpNorm (cmV t) 2 (intervalMeasure 1) ≤
      eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 (intervalMeasure 1)).trans ?_
  · exact (cmV_bound t x).trans (by norm_num [Real.norm_eq_abs])
  · rw [cmConstOne (by simp [cmMass])]

theorem cmV_mixed : mixedNorm 3 1 cmV ≤ 1 := by
  rw [mixedNorm, essSup_eq_sInf]
  apply sInf_le
  have hx : {x | (1 : ℝ≥0∞) < eLpNorm (cmV x) 2 (intervalMeasure 1)} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun x => not_lt_of_ge (cmV_space x))
  change intervalMeasure 3 _ = 0
  rw [hx, measure_empty]

theorem cmV_trace : eLpNorm (fun t => cmV t 1) 2 (intervalMeasure 3) ≤ 1 := by
  refine (eLpNorm_mono (fun t => cmV_bound t 1)).trans ?_
  rw [eLpNorm_const' _ (by norm_num) (by norm_num), cmMass]
  have hh : (ENNReal.ofReal 3) ^ (1 / (2 : ℝ≥0∞).toReal) ≤ ENNReal.ofReal 3 := by
    nth_rw 2 [← ENNReal.rpow_one (ENNReal.ofReal 3)]
    apply ENNReal.rpow_le_rpow_of_exponent_le
    · norm_num
    · norm_num
  refine (mul_le_mul_right hh _).trans ?_
  rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_of_nonneg (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem cmY_space {t : ℝ} (ht : 2 < t) : 1 ≤ eLpNorm (cmY t) 2 (intervalMeasure 1) := by
  rw [← cmConstOne (μ := intervalMeasure 1) (by simp [cmMass])]
  apply eLpNorm_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo] with x hx
  have hh : Real.smoothTransition (t - x) = 1 := Real.smoothTransition.one_of_one_le (by linarith [hx.2])
  simp [cmY, hh]

theorem cmY_mixed : 1 ≤ mixedNorm 3 1 cmY := by
  have hm : cmLate ≠ 0 := by
    intro h
    simpa [h] using cmLate_mass
  have : NeZero cmLate := ⟨hm⟩
  have hs : ∀ᵐ t ∂(intervalMeasure 3), eLpNorm (cmY t) 2 (intervalMeasure 1) ≤ mixedNorm 3 1 cmY :=
    ENNReal.ae_le_essSup _
  have hs' := hs.filter_mono (ae_mono cmLate_le)
  have hlate : ∀ᵐ t ∂cmLate, t ∈ Ioo (2 : ℝ) 3 := ae_restrict_mem measurableSet_Ioo
  obtain ⟨t, ht, hh⟩ := (hlate.and hs').exists
  exact (cmY_space ht.1).trans hh

theorem cmY_trace : 1 ≤ eLpNorm (fun t => cmY t 1) 2 (intervalMeasure 3) := by
  refine le_trans ?_ (eLpNorm_mono_measure (fun t => cmY t 1) cmLate_le)
  rw [← cmConstOne cmLate_mass]
  apply eLpNorm_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo (2 : ℝ) 3) measurableSet_Ioo] with t ht
  have hh : Real.smoothTransition (t - 1) = 1 := Real.smoothTransition.one_of_one_le (by linarith [ht.1])
  simp [cmY, hh]

instance cmFinite : IsFiniteMeasure (intervalMeasure 1) := ⟨by simp [cmMass]⟩

theorem cmH1 : BoundedSpatialH1 3 1 cmV := by
  refine ⟨?_, 1, by simp, Filter.Eventually.of_forall (fun t => ?_)⟩
  · exact (cmVec_cont.comp ((Real.smoothTransition.continuous.comp continuous_fst).div_const 4)).aestronglyMeasurable
  · have hc : ContDiff ℝ 1 (fun _ : ℝ => cmVec (Real.smoothTransition t / 4)) := contDiff_const
    have hz : deriv (cmV t) = 0 := by
      funext x
      exact deriv_const x _
    refine ⟨hc.contDiffOn.absolutelyContinuousOnInterval, memLp_const _, ?_, ?_⟩
    · rw [hz]
      exact MemLp.zero
    · simpa only [hz, eLpNorm_zero, add_zero] using cmV_space t

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393297.main) := by
  intro h
  obtain ⟨R, hR, h⟩ := h 1 (by norm_num) 3 1 (by norm_num) (by norm_num)
    (fun _ => 1) (fun _ => 0) (fun _ => 4) (fun _ => by norm_num)
  obtain ⟨M, hM, h⟩ := h R hR le_rfl (fun _ => 0)
    (MemLp.zero : MemLp (0 : ℝ × ℝ → Matrix (Fin 1) (Fin 1) ℝ) ⊤ (rectangleMeasure 3 1)) (by
      change eLpNorm (0 : ℝ × ℝ → Matrix (Fin 1) (Fin 1) ℝ) ⊤ (rectangleMeasure 3 1) ≤ _
      rw [eLpNorm_zero]
      exact zero_le)
  have hw : ¬ (1 + ENNReal.ofReal M ≤ (1 / 2 : ℝ≥0∞) * (1 + ENNReal.ofReal M)) := by
    apply not_le_of_gt
    have hk : (1 / 2 : ℝ≥0∞) < 1 := by norm_num
    calc
      (1 / 2 : ℝ≥0∞) * (1 + ENNReal.ofReal M) < 1 * (1 + ENNReal.ofReal M) :=
        ENNReal.mul_lt_mul_left (ne_of_gt (by positivity)) (by finiteness) hk
      _ = _ := one_mul _
  apply hw
  calc
    1 + ENNReal.ofReal M ≤ mixedNorm 3 1 cmY +
        ENNReal.ofReal M * eLpNorm (fun t => cmY t 1) 2 (intervalMeasure 3) := by
      simpa only [mul_one] using add_le_add cmY_mixed (mul_le_mul_right cmY_trace (ENNReal.ofReal M))
    _ ≤ (1 / 2 : ℝ≥0∞) * (mixedNorm 3 1 cmV +
        ENNReal.ofReal M * eLpNorm (fun t => cmV t 1) 2 (intervalMeasure 3)) := h cmY cmV cmH1 cmSol
    _ ≤ (1 / 2 : ℝ≥0∞) * (1 + ENNReal.ofReal M) := by
      simpa only [mul_one] using mul_le_mul_right
        (add_le_add cmV_mixed (mul_le_mul_right cmV_trace (ENNReal.ofReal M))) (1 / 2 : ℝ≥0∞)
