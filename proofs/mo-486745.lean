import OMAStatements.S_mo_486745

open MeasureTheory ProbabilityTheory Filter
open scoped ContDiff ENNReal

namespace OMA.Mo486745Aux

noncomputable def heavy : ℝ → ℝ := cauchyPDFReal 0 1

noncomputable def light : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ => 1)

lemma heavy_nn (x : ℝ) : 0 ≤ heavy x := by
  unfold heavy cauchyPDFReal
  positivity

lemma heavy_smooth : ContDiff ℝ ∞ heavy := by
  unfold heavy cauchyPDFReal
  exact contDiff_const.mul (((contDiff_id.sub contDiff_const).pow 2 |>.add contDiff_const).inv
    (fun x => by positivity))

lemma heavy_meas : Measurable heavy := heavy_smooth.continuous.measurable

lemma light_nn (x : ℝ) : 0 ≤ light x := by
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma light_meas : Measurable light := measurable_const.indicator measurableSet_Icc

lemma heavy_mass : (∫⁻ x, ENNReal.ofReal (heavy x)) = 1 :=
  lintegral_cauchyPDF_eq_one 0 (γ := 1) one_ne_zero

lemma light_ofReal : (fun x => ENNReal.ofReal (light x)) =
    (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ENNReal)) := by
  funext x
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [light, hx]

lemma light_mass : (∫⁻ x, ENNReal.ofReal (light x)) = 1 := by
  rw [light_ofReal, lintegral_indicator measurableSet_Icc]
  simp

noncomputable def pdf (f : ℝ → ℝ) (h : (∫⁻ x, ENNReal.ofReal (f x)) = 1) :
    ProbabilityMeasure ℝ :=
  ⟨volume.withDensity (fun x => ENNReal.ofReal (f x)), ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h]⟩⟩

noncomputable def equilibrium : ProbabilityMeasure ℝ := pdf light light_mass

noncomputable def blend (a : ℝ) (x : ℝ) : ℝ := a * heavy x + (1 - a) * light x

lemma blend_nn {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (x : ℝ) : 0 ≤ blend a x :=
  add_nonneg (mul_nonneg ha (heavy_nn x)) (mul_nonneg (sub_nonneg.mpr hb) (light_nn x))

lemma blend_meas (a : ℝ) : Measurable (blend a) :=
  (measurable_const.mul heavy_meas).add (measurable_const.mul light_meas)

lemma blend_pdf {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (x : ℝ) :
    ENNReal.ofReal (blend a x) = ENNReal.ofReal a * ENNReal.ofReal (heavy x) +
      ENNReal.ofReal (1 - a) * ENNReal.ofReal (light x) := by
  rw [blend, ENNReal.ofReal_add (mul_nonneg ha (heavy_nn x))
    (mul_nonneg (sub_nonneg.mpr hb) (light_nn x)), ENNReal.ofReal_mul ha,
    ENNReal.ofReal_mul (sub_nonneg.mpr hb)]

lemma blend_mass {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    (∫⁻ x, ENNReal.ofReal (blend a x)) = 1 := by
  simp_rw [blend_pdf ha hb]
  rw [lintegral_add_left, lintegral_const_mul, lintegral_const_mul, heavy_mass, light_mass,
    mul_one, mul_one, ← ENNReal.ofReal_add ha (sub_nonneg.mpr hb)]
  · simp
  · exact light_meas.ennreal_ofReal
  · exact heavy_meas.ennreal_ofReal
  · exact measurable_const.mul heavy_meas.ennreal_ofReal

noncomputable def trajectory (t : ℝ) : ProbabilityMeasure ℝ :=
  pdf (blend (Real.exp (-(max t 0))))
    (blend_mass (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by simp)))

lemma classical_solution : OMA.S_mo_486745.IsClassicalSolution (fun _ => equilibrium) trajectory := by
  refine ⟨fun t => blend (Real.exp (-t)), fun _ => light, ?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (blend (Real.exp (-(0 : ℝ))))
    rw [show blend (Real.exp (-(0 : ℝ))) = heavy from funext (fun x => by simp [blend])]
    exact heavy_smooth
  · intro x
    apply ContDiff.contDiffOn
    exact (contDiff_id.neg.exp.mul contDiff_const).add
      ((contDiff_const.sub contDiff_id.neg.exp).mul contDiff_const)
  · intro t ht
    refine ⟨⟨blend_meas _, blend_nn (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)), ?_⟩,
      ⟨light_meas, light_nn, rfl⟩, ?_⟩
    · change volume.withDensity (fun x => ENNReal.ofReal (blend (Real.exp (-(max t 0))) x)) = _
      rw [max_eq_left ht]
    · intro x
      have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using ((hasDerivAt_id t).neg.exp)
      have h := (he.mul_const (heavy x)).add (((hasDerivAt_const t (1 : ℝ)).sub he).mul_const (light x))
      apply HasDerivAt.hasDerivWithinAt
      change HasDerivAt (fun s => Real.exp (-s) * heavy x + (1 - Real.exp (-s)) * light x) _ t
      convert h using 1 <;> (try rfl) <;> simp [blend] <;> ring

lemma moment_meas : Measurable (fun x : ℝ => edist x 0) := measurable_id.edist measurable_const

lemma heavy_infinite : (∫⁻ x : ℝ, ENNReal.ofReal (heavy x) * edist x 0) = ⊤ := by
  by_contra h
  let f : ℝ → ℝ := fun x => heavy x * |x|
  have hi : Integrable f := by
    refine ⟨(heavy_meas.mul continuous_abs.measurable).aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun x => mul_nonneg (heavy_nn x) (abs_nonneg x)))).mpr
    simpa only [edist_dist, Real.dist_eq, sub_zero, ENNReal.ofReal_mul (heavy_nn _)] using lt_top_iff_ne_top.mpr h
  have hbound : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Set.Ioi 1) := by
    apply (hi.integrableOn (s := Set.Ioi 1) |>.const_mul (2 * Real.pi)).mono'
      ((show Measurable (fun x : ℝ => x ^ (-1 : ℝ)) from measurable_id.pow_const _).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hp : 0 < x := by linarith
    rw [Real.rpow_neg_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
    simp only [f, abs_of_pos hp, heavy, cauchyPDFReal, sub_zero, NNReal.coe_one, one_pow, mul_one]
    calc
      x⁻¹ ≤ 2 * x * (x ^ 2 + 1)⁻¹ := by
        field_simp
        nlinarith
      _ = _ := by field_simp [Real.pi_ne_zero]
  exact (lt_irrefl (-1 : ℝ)) ((integrableOn_Ioi_rpow_iff zero_lt_one).mp hbound)

lemma light_finite : (∫⁻ x : ℝ, edist x 0 ∂(equilibrium : Measure ℝ)) ≤ 1 := by
  change (∫⁻ x : ℝ, edist x 0 ∂volume.withDensity (fun x => ENNReal.ofReal (light x))) ≤ 1
  rw [lintegral_withDensity_eq_lintegral_mul _ light_meas.ennreal_ofReal moment_meas, ← light_mass]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · have h : edist x 0 ≤ 1 := by
      rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg hx.1, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hx.2
    calc
      ENNReal.ofReal (light x) * edist x 0 ≤ ENNReal.ofReal (light x) * 1 := by gcongr
      _ = _ := mul_one _
  · simp [light, hx, Pi.mul_apply]

lemma trajectory_infinite (t : ℝ) : (∫⁻ x : ℝ, edist x 0 ∂(trajectory t : Measure ℝ)) = ⊤ := by
  let a := Real.exp (-(max t 0))
  have ha : 0 < a := Real.exp_pos _
  have hb : a ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
  change (∫⁻ x : ℝ, edist x 0 ∂volume.withDensity (fun x => ENNReal.ofReal (blend a x))) = ⊤
  rw [lintegral_withDensity_eq_lintegral_mul _ (blend_meas a).ennreal_ofReal moment_meas]
  apply top_unique
  calc
    ⊤ = ENNReal.ofReal a * (∫⁻ x : ℝ, ENNReal.ofReal (heavy x) * edist x 0) := by
      rw [heavy_infinite, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr ha))]
    _ = ∫⁻ x : ℝ, ENNReal.ofReal a * (ENNReal.ofReal (heavy x) * edist x 0) :=
      (lintegral_const_mul _ (heavy_meas.ennreal_ofReal.mul moment_meas)).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal a * (ENNReal.ofReal (heavy x) * edist x 0) ≤
        ENNReal.ofReal (blend a x) * edist x 0
      rw [blend_pdf ha.le hb, ← mul_assoc]
      gcongr <;> exact le_add_of_nonneg_right bot_le

lemma w_self (μ : ProbabilityMeasure ℝ) : OMA.S_mo_486745.W₁ μ μ = 0 := by
  let d : ℝ → ℝ × ℝ := fun x => (x, x)
  have hd : Measurable d := measurable_id.prodMk measurable_id
  have hf : Measure.map Prod.fst (Measure.map d (μ : Measure ℝ)) = (μ : Measure ℝ) := by
    rw [Measure.map_map measurable_fst hd]
    exact Measure.map_id
  have hs : Measure.map Prod.snd (Measure.map d (μ : Measure ℝ)) = (μ : Measure ℝ) := by
    rw [Measure.map_map measurable_snd hd]
    exact Measure.map_id
  apply le_antisymm _ bot_le
  unfold OMA.S_mo_486745.W₁
  refine iInf_le_of_le ⟨Measure.map d (μ : Measure ℝ), hf, hs⟩ ?_
  change (∫⁻ z, edist z.1 z.2 ∂Measure.map d (μ : Measure ℝ)) ≤ 0
  rw [lintegral_map (measurable_fst.edist measurable_snd) hd]
  simp [d]

lemma w_infinite (μ ν : ProbabilityMeasure ℝ)
    (hμ : (∫⁻ x : ℝ, edist x 0 ∂(μ : Measure ℝ)) = ⊤)
    (hν : (∫⁻ x : ℝ, edist x 0 ∂(ν : Measure ℝ)) ≤ 1) :
    OMA.S_mo_486745.W₁ μ ν = ⊤ := by
  apply top_unique
  unfold OMA.S_mo_486745.W₁
  apply le_iInf
  rintro ⟨p, hfst, hsnd⟩
  have hfst' : (∫⁻ z : ℝ × ℝ, edist z.1 0 ∂p) = ⊤ := by
    rw [← lintegral_map moment_meas measurable_fst, hfst, hμ]
  have hsnd' : (∫⁻ z : ℝ × ℝ, edist z.2 0 ∂p) ≤ 1 := by
    rw [← lintegral_map moment_meas measurable_snd, hsnd]
    exact hν
  have h : (∫⁻ z : ℝ × ℝ, edist z.1 0 ∂p) ≤
      (∫⁻ z : ℝ × ℝ, edist z.1 z.2 ∂p) + (∫⁻ z : ℝ × ℝ, edist z.2 0 ∂p) := by
    rw [← lintegral_add_left (measurable_fst.edist measurable_snd)]
    exact lintegral_mono fun z => edist_triangle z.1 z.2 0
  rw [hfst'] at h
  exact le_of_eq ((ENNReal.add_eq_top.mp (top_unique h)).resolve_right (ne_of_lt (hsnd'.trans_lt ENNReal.one_lt_top))).symm

end OMA.Mo486745Aux

open OMA.Mo486745Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486745.main) := by
  intro H
  have h := H (fun _ => equilibrium) trajectory equilibrium (1/2) classical_solution rfl
    (fun _ h => h.symm) (by norm_num) (by norm_num) (fun _ _ => by rw [w_self]; exact bot_le)
  have hh : (fun t : ℝ => OMA.S_mo_486745.W₁ (trajectory t) equilibrium) = fun _ => ⊤ :=
    funext fun t => w_infinite _ _ (trajectory_infinite t) light_finite
  rw [hh] at h
  exact (by simp : (⊤ : ENNReal) ≠ 0) (tendsto_nhds_unique tendsto_const_nhds h.2)
