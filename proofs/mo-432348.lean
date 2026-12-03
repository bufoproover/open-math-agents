import OMAStatements.S_mo_432348

open MeasureTheory Set Real
open scoped Topology

namespace OMA.S_mo_432348

noncomputable def base (t : ℝ) : ℝ := exp (-(log t)^2 / 2) / t
noncomputable def osc (t : ℝ) : ℝ := sin (π * log t)
noncomputable def pert (t : ℝ) : ℝ := base t * osc t

lemma expSub (g : ℝ → ℝ) :
    (IntegrableOn g (Ioi 0) ↔ Integrable (fun y => exp y * g (exp y))) ∧
    (∫ x in Ioi 0, g x) = ∫ y, exp y * g (exp y) := by
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt exp (exp x) univ x :=
    fun x _ => (hasDerivAt_exp x).hasDerivWithinAt
  have h₁ := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd exp_injective.injOn g
  have h₂ := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd exp_injective.injOn g
  exact ⟨by simpa [range_exp, abs_of_pos (exp_pos _), smul_eq_mul] using h₁,
    by simpa [range_exp, abs_of_pos (exp_pos _), smul_eq_mul] using h₂⟩

lemma gaussInt (n : ℕ) : Integrable (fun y : ℝ => exp (-y^2/2 + n*y)) := by
  have h : Integrable (fun y : ℝ => exp (-(1/2 : ℝ) * y^2)) := integrable_exp_neg_mul_sq (by norm_num)
  convert (h.comp_sub_right (n : ℝ)).const_mul (exp ((n : ℝ)^2/2)) using 1
  ext y
  rw [← exp_add]
  congr 1
  ring

lemma gaussOdd (n : ℕ) : (∫ y : ℝ, exp (-y^2/2 + n*y) * sin (π*y)) = 0 := by
  have hh : ∀ y : ℝ, exp (-(y+(n:ℝ))^2/2 + n*(y+n))*sin (π*(y+n)) =
      exp ((n:ℝ)^2/2) * (sin (π*y) * cos (n*π) * exp (-y^2/2)) := by
    intro y
    rw [show π*(y+n) = π*y + n*π by ring, sin_add, sin_nat_mul_pi, mul_zero, add_zero]
    rw [show -(y+(n:ℝ))^2/2 + n*(y+n) = (n:ℝ)^2/2 + (-y^2/2) by ring, exp_add]
    ring
  calc
    _ = ∫ y : ℝ, exp (-(y+(n:ℝ))^2/2 + n*(y+n))*sin (π*(y+n)) := by
      symm
      exact integral_add_right_eq_self (fun y : ℝ => exp (-y^2/2 + n*y) * sin (π*y)) (n:ℝ)
    _ = _ := by
      simp_rw [hh, integral_const_mul]
      suffices he : (∫ y : ℝ, sin (π*y) * cos (n*π) * exp (-y^2/2)) = 0 by simp [he]
      let f := fun y : ℝ => sin (π*y) * cos (n*π) * exp (-y^2/2)
      have he' : (∫ y, f (-y)) = ∫ y, f y := integral_neg_eq_self (f := f) (μ := volume)
      have hneg : ∀ y, f (-y) = - f y := by
        intro y
        simp [f, mul_neg, sin_neg]
      simp_rw [hneg, integral_neg] at he'
      change (∫ y, f y) = 0
      linarith

lemma base_at_exp (n : ℕ) (y : ℝ) :
    exp y * (exp y ^ n * base (exp y)) = exp (-y^2/2 + n*y) := by
  rw [base, log_exp, ← exp_nat_mul, exp_add]
  field_simp

lemma pert_at_exp (n : ℕ) (y : ℝ) :
    exp y * (exp y ^ n * pert (exp y)) = exp (-y^2/2 + n*y) * sin (π*y) := by
  calc
    _ = (exp y * (exp y^n * base (exp y))) * sin (π*y) := by
      rw [pert, osc, log_exp]
      ring
    _ = _ := by rw [base_at_exp]

lemma baseInt (n : ℕ) : IntegrableOn (fun t => t^n * base t) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi, (expSub _).1]
  simpa only [base_at_exp] using gaussInt n

lemma pertInt (n : ℕ) : IntegrableOn (fun t => t^n * pert t) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi, (expSub _).1]
  simp only [pert_at_exp]
  refine (gaussInt n).mono' (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)

lemma pertZero (n : ℕ) : (∫ t in Ici 0, t^n * pert t) = 0 := by
  rw [integral_Ici_eq_integral_Ioi, (expSub _).2]
  simpa only [pert_at_exp] using gaussOdd n

noncomputable def mass : ℝ := ∫ t in Ici 0, base t

lemma mass_pos : 0 < mass := by
  unfold mass
  rw [integral_Ici_eq_integral_Ioi, (expSub _).2]
  have he := fun y : ℝ => base_at_exp 0 y
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero] at he
  simp_rw [he, show ∀ y : ℝ, -y^2/2 = -(1/2 : ℝ)*y^2 by intro; ring, integral_gaussian]
  exact sqrt_pos.2 (div_pos pi_pos (by norm_num))

noncomputable def dens (c t : ℝ) : ℝ := (base t + c * pert t) / mass

lemma dens_meas (c : ℝ) : Measurable (dens c) := by
  change Measurable (fun t => (base t + c * pert t) / mass)
  simp only [pert, base, osc]
  fun_prop

lemma dens_nonneg {c : ℝ} (hc : |c| ≤ 1) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ dens c t := by
  have ho : |osc t| ≤ 1 := abs_sin_le_one _
  have h : |c * osc t| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ hc (abs_nonneg _) ho
  rw [dens, pert, show base t + c * (base t * osc t) = base t * (1 + c * osc t) by ring]
  exact div_nonneg (mul_nonneg (div_nonneg (exp_pos _).le ht) (by linarith [neg_abs_le (c * osc t)])) mass_pos.le

lemma dens_calc (c : ℝ) (n : ℕ) : IntegrableOn (fun t => t^n * dens c t) (Ici 0) ∧
    (∫ t in Ici 0, t^n * dens c t) = (∫ t in Ici 0, t^n * base t) / mass := by
  have he (t : ℝ) : t^n * dens c t = (t^n * base t + c * (t^n * pert t)) / mass := by
    unfold dens
    ring
  have hi := (baseInt n).add ((pertInt n).const_mul c)
  constructor
  · rw [show (fun t => t^n * dens c t) = (fun t => (t^n * base t + c * (t^n * pert t)) / mass) from funext he]
    exact hi.div_const mass
  · simp_rw [he, integral_div, integral_add (baseInt n) ((pertInt n).const_mul c), integral_const_mul,
      pertZero n, mul_zero, add_zero]

lemma dens_density {c : ℝ} (hc : |c| ≤ 1) : IsTimeDensity (dens c) := by
  refine ⟨dens_nonneg hc, by simpa using (dens_calc c 0).1, ?_⟩
  have h : (∫ t in Ici 0, dens c t) = mass / mass := by
    simpa [mass] using (dens_calc c 0).2
  rw [h, div_self mass_pos.ne']

lemma momentBridge {f : ℝ → ℝ} (hm : Measurable f) (hn : ∀ t ≥ 0, 0 ≤ f t)
    (n : ℕ) (hi : IntegrableOn (fun t => t^n * f t) (Ici 0)) :
    Integrable (fun t : ℝ => t^n) (timeMeasure f) ∧
    ProbabilityTheory.moment id n (timeMeasure f) = ∫ t in Ici 0, t^n * f t := by
  have hmeas : Measurable (fun t => ENNReal.ofReal (f t)) := hm.ennreal_ofReal
  have hfin : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ENNReal.ofReal (f t) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (fun t : ℝ => (ENNReal.ofReal (f t)).toReal • t^n) =ᵐ[volume.restrict (Ici (0:ℝ))]
      (fun t => t^n * f t) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0:ℝ)))] with t ht
    rw [ENNReal.toReal_ofReal (hn t ht), smul_eq_mul, mul_comm]
  constructor
  · change Integrable (fun t : ℝ => t^n) ((volume.restrict (Ici 0)).withDensity
      (fun t : ℝ => ((Real.toNNReal (f t) : NNReal) : ENNReal)))
    exact (integrable_withDensity_iff_integrable_smul₀ hm.real_toNNReal.aemeasurable).2
      (hi.congr he.symm)
  · unfold ProbabilityTheory.moment timeMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hmeas hfin]
    exact integral_congr_ae he

lemma dens_moments {c d : ℝ} (hc : |c| ≤ 1) (hd : |d| ≤ 1) : SameFiniteMoments (dens c) (dens d) := by
  intro n
  obtain ⟨hi, he⟩ := momentBridge (dens_meas c) (dens_nonneg hc) n (dens_calc c n).1
  obtain ⟨hj, hf⟩ := momentBridge (dens_meas d) (dens_nonneg hd) n (dens_calc d n).1
  exact ⟨hi, hj, by rw [he, hf, (dens_calc c n).2, (dens_calc d n).2]⟩

lemma pert_pos_interval : 0 < ∫ t in (1 : ℝ)..exp (1/2), pert t := by
  have hb : 1 < exp (1/2 : ℝ) := one_lt_exp_iff.mpr (by norm_num)
  have hp (t : ℝ) (h₁ : 1 < t) (h₂ : t ≤ exp (1/2)) : 0 < pert t := by
    have ht : 0 < t := by linarith
    have hl : log t ≤ 1/2 := by
      simpa [log_exp] using log_le_log ht h₂
    have hs : 0 < sin (π * log t) := sin_pos_of_pos_of_lt_pi
      (mul_pos pi_pos (log_pos h₁)) (by nlinarith [pi_pos])
    exact mul_pos (div_pos (exp_pos _) ht) hs
  have hc : ContinuousOn pert (Icc 1 (exp (1/2))) := by
    have ht (t : ℝ) (h : t ∈ Icc (1:ℝ) (exp (1/2))) : t ≠ 0 := by have := h.1; linarith
    have hl : ContinuousOn log (Icc (1:ℝ) (exp (1/2))) := continuousOn_log.mono ht
    unfold pert base osc
    exact ((continuous_exp.comp_continuousOn ((hl.pow 2).neg.div_const 2)).div continuousOn_id ht).mul
      (continuous_sin.comp_continuousOn (continuousOn_const.mul hl))
  apply intervalIntegral.integral_pos hb hc (fun t ht => (hp t ht.1 ht.2).le)
  exact ⟨exp (1/2), ⟨hb.le, le_rfl⟩, hp _ hb le_rfl⟩

lemma survival_eq_Ioi {f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) :
    survival f a = ∫ t in Ioi a, f t := by
  unfold survival
  rw [inter_eq_left.mpr (show Ioi a ⊆ Ici 0 from fun t ht => mem_Ici.mpr (ha.trans (mem_Ioi.mp ht).le))]

lemma tail_eq {f : ℝ → ℝ} (hf : IntegrableOn f (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    survival f a - survival f b = ∫ t in a..b, f t := by
  rw [survival_eq_Ioi ha, survival_eq_Ioi (ha.trans hab)]
  exact intervalIntegral.integral_Ioi_sub_Ioi (hf.mono_set (fun t ht => mem_Ici.mpr (ha.trans (mem_Ioi.mp ht).le))) hab

lemma tails_differ : ∃ a : ℝ, 0 < a ∧ survival (dens 0) a ≠ survival (dens 1) a := by
  by_contra! h
  let b := exp (1/2 : ℝ)
  have hb : 1 < b := one_lt_exp_iff.mpr (by norm_num)
  have h₀ := (dens_density (c := 0) (by norm_num)).2.1
  have h₁ := (dens_density (c := 1) (by norm_num)).2.1
  have hEq : (∫ t in (1:ℝ)..b, dens 0 t) = ∫ t in (1:ℝ)..b, dens 1 t := by
    rw [← tail_eq h₀ (by norm_num) hb.le, ← tail_eq h₁ (by norm_num) hb.le,
      h 1 (by norm_num), h b (by linarith)]
  have hsub : Ioc (1:ℝ) b ⊆ Ici 0 := fun t ht => mem_Ici.mpr (by linarith [ht.1])
  have hi₀ : IntervalIntegrable base volume 1 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
    exact (show IntegrableOn base (Ici 0) from by simpa using baseInt 0).mono_set hsub
  have hi₁ : IntervalIntegrable pert volume 1 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
    exact (show IntegrableOn pert (Ici 0) from by simpa using pertInt 0).mono_set hsub
  simp only [dens, zero_mul, add_zero, one_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_add hi₀ hi₁] at hEq
  have hp := pert_pos_interval
  change 0 < ∫ t in (1:ℝ)..b, pert t at hp
  exact (ne_of_lt (div_lt_div_of_pos_right (lt_add_of_pos_right _ hp) mass_pos)) hEq

noncomputable def uniformBlock (a b : ℝ) : ℝ → ℝ := (Icc a b).indicator (fun _ => (b-a)⁻¹)

lemma uniform_props {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    IsTimeDensity (uniformBlock a b) ∧ SameFiniteMoments (uniformBlock a b) (uniformBlock a b) := by
  have hn : ∀ t : ℝ, 0 ≤ uniformBlock a b t :=
    indicator_nonneg (fun _ _ => inv_nonneg.mpr (sub_nonneg.mpr hab.le))
  have hi (n : ℕ) : IntegrableOn (fun t => t^n * uniformBlock a b t) (Ici 0) := by
    have h : IntegrableOn (fun t : ℝ => t^n * (b-a)⁻¹) (Icc a b) :=
      Continuous.integrableOn_Icc (by fun_prop)
    apply (h.integrable_indicator measurableSet_Icc).integrableOn.congr_fun _ measurableSet_Ici
    intro t _
    by_cases ht : t ∈ Icc a b <;> simp [uniformBlock, ht]
  refine ⟨⟨fun t _ => hn t, by simpa using hi 0, ?_⟩, ?_⟩
  · rw [uniformBlock, setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr (show Icc a b ⊆ Ici 0 from fun _ ht => ha.trans ht.1),
      setIntegral_const, Real.volume_real_Icc_of_le hab.le, smul_eq_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hab.ne')]
  · intro n
    have h := (momentBridge (measurable_const.indicator measurableSet_Icc) (fun t _ => hn t) n (hi n)).1
    exact ⟨h, h, rfl⟩

lemma uniform_integral {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (g : ℝ → ℝ) (n : ℕ) :
    (∫ t in Ici 0, t^n * uniformBlock a b t * g t) =
      (b-a)⁻¹ * ∫ t in a..b, t^n * g t := by
  have he : (fun t => t^n * uniformBlock a b t * g t) =
      (Icc a b).indicator (fun t => (b-a)⁻¹ * (t^n * g t)) := by
    ext t
    by_cases ht : t ∈ Icc a b <;> simp [uniformBlock, ht, mul_left_comm, mul_comm, mul_assoc]
  rw [he, setIntegral_indicator measurableSet_Icc,
    inter_eq_right.mpr (show Icc a b ⊆ Ici 0 from fun _ ht => ha.trans ht.1),
    integral_const_mul, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab.le]

lemma survival_cont {f : ℝ → ℝ} (hf : IntegrableOn f (Ici 0)) :
    ContinuousOn (survival f) (Ici 0) := by
  have hfo : IntegrableOn f (Ioi 0) := hf.mono_set Ioi_subset_Ici_self
  exact hfo.continuousOn_Ici_primitive_Ioi.congr (fun t ht => survival_eq_Ioi ht)

lemma orderedBlock {f g : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    {a : ℝ} (ha : 0 < a) (hlt : f a < g a) :
    ∃ b, a < b ∧ ∀ n : ℕ, (∫ t in Ici 0, t^n * uniformBlock a b t * f t) <
      (∫ t in Ici 0, t^n * uniformBlock a b t * g t) := by
  have hh : Ici 0 ∈ 𝓝 a := Ici_mem_nhds ha
  have hn : {t | f t < g t} ∈ 𝓝 a :=
    (hf a ha.le |>.continuousAt hh).eventually_lt (hg a ha.le |>.continuousAt hh) hlt
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  let b := a + δ/2
  have hab : a < b := by dsimp [b]; linarith
  have hsub : Icc a b ⊆ Ici 0 := fun _ hx => ha.le.trans hx.1
  refine ⟨b, hab, fun n => ?_⟩
  rw [uniform_integral ha.le hab, uniform_integral ha.le hab]
  apply mul_lt_mul_of_pos_left _ (inv_pos.mpr (sub_pos.mpr hab))
  have hc : ContinuousOn (fun t : ℝ => t^n) (Icc a b) := (continuous_id.pow n).continuousOn
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    (hc.mul (hf.mono hsub)) (hc.mul (hg.mono hsub))
  · intro t ht
    have hm : t ∈ Metric.ball a δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
      have hle := ht.2
      dsimp [b] at hle
      linarith
    exact mul_le_mul_of_nonneg_left (le_of_lt (hball hm : f t < g t)) (pow_nonneg (ha.le.trans ht.1.le) _)
  · exact ⟨a, ⟨le_rfl, hab.le⟩, mul_lt_mul_of_pos_left hlt (pow_pos ha _)⟩

end OMA.S_mo_432348

open OMA.S_mo_432348

theorem OMA.solution : type_of% @OMA.S_mo_432348.main := by
  have hzero : |(0 : ℝ)| ≤ 1 := by norm_num
  have hone : |(1 : ℝ)| ≤ 1 := by norm_num
  have h₀ := dens_density hzero
  have h₁ := dens_density hone
  have hc₀ := survival_cont h₀.2.1
  have hc₁ := survival_cont h₁.2.1
  obtain ⟨a, ha, hne⟩ := tails_differ
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨b, hb, hI⟩ := orderedBlock hc₀ hc₁ ha hlt
    obtain ⟨hu, hm⟩ := uniform_props ha.le hb
    exact ⟨uniformBlock a b, dens 0, uniformBlock a b, dens 1, hu, h₀, hu, h₁, hm,
      dens_moments hzero hone, by simpa using (hI 1).ne, by simpa using (hI 0).ne⟩
  · obtain ⟨b, hb, hI⟩ := orderedBlock hc₁ hc₀ ha hlt
    obtain ⟨hu, hm⟩ := uniform_props ha.le hb
    exact ⟨uniformBlock a b, dens 0, uniformBlock a b, dens 1, hu, h₀, hu, h₁, hm,
      dens_moments hzero hone, by simpa using (hI 1).ne.symm, by simpa using (hI 0).ne.symm⟩
