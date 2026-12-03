import OMAStatements.S_mo_292280

open MeasureTheory Filter Metric Complex Set Topology Bornology InnerProductSpace
open scoped NNReal ENNReal InnerProductSpace

namespace OMA.M292280

abbrev UC := sphere (0 : ℂ) 1

noncomputable def angle (t : ℝ) : UC :=
  ⟨circleMap 0 1 t, circleMap_mem_sphere _ (by norm_num) _⟩

lemma angle_cont : Continuous angle := by
  apply Continuous.subtype_mk
  exact continuous_circleMap 0 1

noncomputable def circle : Measure UC :=
  (ENNReal.ofReal (2 * Real.pi)⁻¹) • (volume.restrict (Ioc 0 (2 * Real.pi))).map angle

instance : IsFiniteMeasure circle := by
  constructor
  simp [circle, Measure.map_apply angle_cont.measurable MeasurableSet.univ,
    Measure.restrict_apply, Real.volume_Ioc, ENNReal.mul_lt_top]

lemma circle_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : UC → E) (hk : Continuous k) :
    ∫ u, k u ∂circle = (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), k (angle t) := by
  rw [circle, integral_smul_measure, integral_map angle_cont.measurable.aemeasurable
    hk.aestronglyMeasurable, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ENNReal.toReal_ofReal (by positivity)]

lemma finDen (m : UC → ℝ) (hm : Continuous m) :
    IsFiniteMeasure (circle.withDensity fun q => ENNReal.ofReal (m q)) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hm.continuousOn
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal B) fun x => ?_) ?_
  · exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB x (mem_univ x)))
  · rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

lemma densInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℂ → ℝ) (hm : ContinuousOn m (sphere 0 1)) (hn : ∀ x ∈ sphere 0 1, 0 ≤ m x)
    (f : ℂ → E) (hf : ContinuousOn f (sphere 0 1)) :
    ∫ q : UC, f q ∂(circle.withDensity fun q : UC => ENNReal.ofReal (m q)) =
      Real.circleAverage (fun q => m q • f q) 0 1 := by
  have hc : Continuous (fun q : UC => m q) := continuousOn_iff_continuous_domRestrict.mp hm
  have hk : Continuous (fun q : UC => m q • f q) := hc.smul (continuousOn_iff_continuous_domRestrict.mp hf)
  rw [integral_withDensity_eq_integral_toReal_smul (hc.measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _ (Subtype.property _))]
  rw [circle_int _ hk, Real.circleAverage_def]
  rfl

lemma hmean (p : ℂ → ℂ) (hp : AnalyticOnNhd ℂ p (closedBall 0 1)) :
    Real.circleAverage (Complex.re ∘ p) 0 1 = (p 0).re := by
  have hH : HarmonicOnNhd (Complex.re ∘ p) (closedBall 0 1) := fun x hx => (hp x hx).harmonicAt_re
  refine (Real.circleAverage_congr_sphere (R := 1) ?_).trans (hH.circleAverage_re_herglotzRieszKernel_smul (w := 0) (by simp))
  intro z hz
  have hz' : z ≠ 0 := by rintro rfl; simp at hz
  simp [herglotzRieszKernel_def, hz', Function.comp_apply]

lemma diskSchwarz (p : ℂ → ℂ) (hp : AnalyticOnNhd ℂ p (closedBall 0 1))
    (w : ℂ) (hw : w ∈ ball 0 1) :
    p w = (p 0 - (p 0).re) + Real.circleAverage
      (fun ζ => herglotzRieszKernel 0 w ζ • ((p ζ).re : ℂ)) 0 1 := by
  let V : ℂ → ℂ := fun w => Real.circleAverage
      (fun ζ => herglotzRieszKernel 0 w ζ • ((p ζ).re : ℂ)) 0 1
  have hgr : CircleIntegrable (Complex.re ∘ p) 0 1 := by
    exact ContinuousOn.circleIntegrable (by norm_num)
      (Complex.continuous_re.comp_continuousOn (hp.continuousOn.mono sphere_subset_closedBall))
  have hg : CircleIntegrable (fun ζ => ((p ζ).re : ℂ)) 0 1 := by
    apply ContinuousOn.circleIntegrable (by norm_num)
    exact Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_re.comp_continuousOn
      (hp.continuousOn.mono sphere_subset_closedBall))
  have hv : AnalyticOnNhd ℂ V (ball 0 1) := analyticOnNhd_circleAverage_herglotzRieszKernel_smul hg
  have hH : HarmonicOnNhd (Complex.re ∘ p) (closedBall 0 1) := fun x hx => (hp x hx).harmonicAt_re
  have hre : ∀ z ∈ ball (0 : ℂ) 1, (p z - V z).re = 0 := by
    intro z hz
    have he : (V z).re = (p z).re := (re_circleAverage_herglotzRieszKernel_smul hgr hz).trans
      (hH.circleAverage_re_herglotzRieszKernel_smul hz)
    simp [Complex.sub_re, he]
  obtain ⟨c, hc⟩ := ((hp.mono ball_subset_closedBall).sub hv).eq_const_of_re_eq_const
    hre isOpen_ball (convex_ball (0 : ℂ) 1 |>.isConnected ⟨0, by simp⟩)
  have h0 : V 0 = (p 0).re := by
    have hes : Set.EqOn (fun ζ : ℂ => herglotzRieszKernel 0 0 ζ • ((p ζ).re : ℂ))
        (fun ζ => ((p ζ).re : ℂ)) (sphere 0 |(1 : ℝ)|) := by
      intro z hz
      have hz' : z ≠ 0 := by rintro rfl; simp at hz
      simp [herglotzRieszKernel_def, hz']
    calc
      V 0 = Real.circleAverage (Complex.ofRealCLM ∘ (Complex.re ∘ p)) 0 1 := Real.circleAverage_congr_sphere hes
      _ = Complex.ofRealCLM (Real.circleAverage (Complex.re ∘ p) 0 1) :=
        Complex.ofRealCLM.circleAverage_comp_comm hgr
      _ = _ := congrArg Complex.ofRealCLM (hmean p hp)
  have he := (hc w hw).trans (hc 0 (by simp)).symm
  change p w - V w = p 0 - V 0 at he
  rw [h0] at he
  exact sub_eq_iff_eq_add.mp he

lemma weakLimit (m : ℕ → FiniteMeasure UC) (B : ℝ≥0) (hB : ∀ n, (m n).mass ≤ B) :
    ∃ (l : Filter ℕ) (μ : FiniteMeasure UC), l.NeBot ∧ l ≤ atTop ∧ Tendsto m l (𝓝 μ) := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (↑u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have h := isCompact_setOfPred_finiteMeasure_le_of_compactSpace UC B
  have hh : (↑(u.map m) : Filter (FiniteMeasure UC)) ≤ 𝓟 {μ | μ.mass ≤ B} := by
    apply le_principal_iff.mpr
    change m ⁻¹' _ ∈ (u : Filter ℕ)
    exact Filter.Eventually.of_forall hB
  obtain ⟨μ, _, hμ⟩ := h.ultrafilter_le_nhds (u.map m) hh
  exact ⟨u, μ, inferInstance, hu, hμ⟩

lemma cutoffScale : ∃ r : ℕ → ℝ, (∀ n, 0 < r n ∧ r n < 1) ∧ Tendsto r atTop (𝓝 1) := by
  let r : ℕ → ℝ := fun n => 1 - ((n : ℝ) + 2)⁻¹
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨r, fun n => ⟨?_, ?_⟩, ?_⟩
  · dsimp [r]; rw [sub_pos, inv_lt_one₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  · dsimp [r]; exact sub_lt_self _ (by positivity)
  · simpa [r] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp ht)

lemma finite_mass_real (μ : FiniteMeasure UC) : (μ.mass : ℝ) = ∫ _ : UC, (1 : ℝ) ∂(μ : Measure UC) := by
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def]
  rfl

lemma diskRep (p : ℂ → ℂ) (hp : AnalyticOnNhd ℂ p (ball 0 1))
    (hn : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (p w).re) :
    ∃ μ : FiniteMeasure UC, ∀ w ∈ ball (0 : ℂ) 1,
      p w = (p 0 - (p 0).re) + ∫ q : UC, herglotzRieszKernel 0 w q ∂(μ : Measure UC) := by
  obtain ⟨r, hr, ht⟩ := cutoffScale
  let P : ℕ → ℂ → ℂ := fun n w => p ((r n : ℂ) * w)
  have hmaps (n : ℕ) : MapsTo (fun w : ℂ => (r n : ℂ) * w) (closedBall 0 1) (ball 0 1) := by
    intro w hw
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr n).1.le]
    exact (mul_le_of_le_one_right (hr n).1.le (mem_closedBall_zero_iff.mp hw)).trans_lt (hr n).2
  have hP (n : ℕ) : AnalyticOnNhd ℂ (P n) (closedBall 0 1) := by
    apply hp.comp _ (hmaps n)
    intro w hw
    fun_prop
  have hcont (n : ℕ) : ContinuousOn (Complex.re ∘ P n) (sphere 0 1) :=
    Complex.continuous_re.comp_continuousOn ((hP n).continuousOn.mono sphere_subset_closedBall)
  have hpos (n : ℕ) (w : ℂ) (hw : w ∈ sphere 0 1) : 0 ≤ (P n w).re := hn _ (hmaps n (sphere_subset_closedBall hw))
  let m (n : ℕ) : FiniteMeasure UC :=
    ⟨circle.withDensity fun q : UC => ENNReal.ofReal ((P n q).re),
      finDen _ (continuousOn_iff_continuous_domRestrict.mp (hcont n))⟩
  have hmass (n : ℕ) : ((m n).mass : ℝ) = (p 0).re := by
    rw [finite_mass_real]
    change (∫ q : UC, (1 : ℝ) ∂(circle.withDensity fun q : UC => ENNReal.ofReal ((P n q).re))) = _
    have he := densInt (Complex.re ∘ P n) (hcont n) (hpos n) (fun _ => (1 : ℝ)) continuousOn_const
    calc
      _ = Real.circleAverage (fun q => (P n q).re) 0 1 := by
        simpa only [Function.comp_apply, smul_eq_mul, mul_one] using he
      _ = _ := (hmean (P n) (hP n)).trans (by simp [P])
  obtain ⟨l, μ, hl, hla, hμ⟩ := weakLimit m ⟨(p 0).re, hn 0 (by simp)⟩ (fun n => by exact_mod_cast (hmass n).le)
  let : l.NeBot := hl
  refine ⟨μ, fun w hw => ?_⟩
  have hk : ContinuousOn (herglotzRieszKernel 0 w) (sphere 0 1) := by
    simpa using continuousOn_herglotzRieszKernel_sphere hw
  let K : BoundedContinuousFunction UC ℂ := BoundedContinuousFunction.mkOfCompact
    ⟨fun q : UC => herglotzRieszKernel 0 w q, continuousOn_iff_continuous_domRestrict.mp hk⟩
  have hi := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ K
  have hpw : Tendsto (fun n => P n w) l (𝓝 (p w)) := by
    apply (hp w hw).continuousAt.tendsto.comp
    simpa using (ht.ofReal.mul_const w).mono_left hla
  refine tendsto_nhds_unique hpw ((tendsto_const_nhds.add hi).congr fun n => ?_)
  have h := diskSchwarz (P n) (hP n) w hw
  have he := densInt (Complex.re ∘ P n) (hcont n) (hpos n) _ hk
  have h0 : P n 0 = p 0 := by simp [P]
  rw [h0] at h
  change (p 0 - (p 0).re) + (∫ q : UC, herglotzRieszKernel 0 w q ∂(m n : Measure UC)) = P n w
  rw [h]
  congr 1
  change (∫ q : UC, herglotzRieszKernel 0 w q ∂(circle.withDensity fun q : UC => ENNReal.ofReal ((P n q).re))) = _
  simpa only [Function.comp_apply, Complex.real_smul, smul_eq_mul, mul_comm] using he

noncomputable def qmap (z : ℂ) : ℂ := (z - I) / (z + I)
noncomputable def invq (q : ℂ) : ℂ := I * (1 + q) / (1 - q)
noncomputable def loc (q : UC) : ℝ := (invq q).re

lemma zaddI (z : ℂ) (hz : 0 < z.im) : z + I ≠ 0 := by
  intro h
  have he := congrArg Complex.im h
  simp [add_im] at he
  linarith

lemma normsq_addI (z : ℂ) : normSq (z + I) = normSq z + 2 * z.im + 1 := by
  simp [normSq_apply, add_re, add_im]; ring
lemma normsq_subI (z : ℂ) : normSq (z - I) = normSq z - 2 * z.im + 1 := by
  simp [normSq_apply, sub_re, sub_im]; ring
lemma qmap_mem (z : ℂ) (hz : 0 < z.im) : qmap z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq]
  rw [qmap, normSq_div, normsq_addI, normsq_subI]
  have h₀ := normSq_nonneg z
  apply (div_lt_iff₀ (by linarith : 0 < normSq z + 2 * z.im + 1)).mpr
  linarith

lemma invq_im (q : ℂ) : (invq q).im = (1 - normSq q) / normSq (1 - q) := by
  simp only [invq, div_im, mul_re, mul_im, add_re, sub_re, add_im, sub_im, I_re, I_im, one_re, one_im,
    zero_mul, one_mul, zero_add, zero_sub]
  rw [← sub_div]
  congr 1
  simp [normSq_apply]
  ring

lemma invq_qmap (z : ℂ) (hz : 0 < z.im) : invq (qmap z) = z := by
  have hn := zaddI z hz
  have hi : I ≠ 0 := I_ne_zero
  unfold invq qmap
  field_simp
  ring

lemma loc_eq (q : UC) : (loc q : ℂ) = invq q := by
  apply Complex.ext
  · simp [loc]
  · rw [ofReal_im, invq_im, normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp q.property]
    norm_num

lemma loc_meas : Measurable loc := by
  unfold loc invq
  fun_prop

noncomputable def Uker (z : ℂ) (q : UC) : ℂ := I * herglotzRieszKernel 0 (qmap z) q

lemma Uker_cont (z : ℂ) (hz : 0 < z.im) : Continuous (Uker z) := by
  have hk : ContinuousOn (herglotzRieszKernel 0 (qmap z)) (sphere 0 1) := by
    simpa using continuousOn_herglotzRieszKernel_sphere (qmap_mem z hz)
  exact continuous_const.mul (continuousOn_iff_continuous_domRestrict.mp hk)

lemma Uker_transfer (z : ℂ) (q : UC) (hz : 0 < z.im) (hq : (q : ℂ) ≠ 1) :
    Uker z q = ((1 + (loc q : ℂ)^2) / ((loc q : ℂ) - z)) - (loc q : ℂ) := by
  have hn := zaddI z hz
  have h1 : 1 - (q : ℂ) ≠ 0 := sub_ne_zero.mpr hq.symm
  have hw : (q : ℂ) ≠ qmap z := by
    intro h
    have hh := qmap_mem z hz
    rw [← h, mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp q.property] at hh
    exact (lt_irrefl _ hh)
  have hen : (q : ℂ)*(z+I) - (z-I) ≠ 0 := by
    intro h
    exact hw ((eq_div_iff hn).2 (sub_eq_zero.mp h))
  rw [loc_eq]
  simp only [Uker, herglotzRieszKernel_def, sub_zero, qmap, invq]
  rw [show (q : ℂ) - (z-I)/(z+I) = ((q : ℂ)*(z+I)-(z-I))/(z+I) by field_simp]
  rw [show I*(1+(q : ℂ))/(1-(q : ℂ))-z = ((q : ℂ)*(z+I)-(z-I))/(1-(q : ℂ)) by field_simp; ring]
  field_simp [I_sq]
  ring_nf
  simp [I_sq]
  ring

lemma Uker_one (z : ℂ) (q : UC) (hz : 0 < z.im) (hq : (q : ℂ) = 1) : Uker z q = z := by
  have hn := zaddI z hz
  have hI := I_ne_zero
  simp only [Uker, herglotzRieszKernel_def, sub_zero, hq, qmap]
  rw [show (1 : ℂ) - (z-I)/(z+I) = (2*I)/(z+I) by field_simp; ring]
  field_simp
  ring

lemma Uker_im_iy (q : UC) (y : ℝ) (hy : 0 < y) (hq : (q : ℂ) ≠ 1) :
    (Uker ((y : ℂ)*I) q).im = (1 + loc q ^ 2) * (y / (loc q ^ 2 + y ^ 2)) := by
  have hy' : 0 < ((y : ℂ)*I).im := by simpa [mul_im] using hy
  rw [Uker_transfer _ _ hy' hq, Complex.sub_im, ofReal_im, sub_zero, div_eq_mul_inv,
    Complex.mul_im, Complex.inv_im]
  simp [Complex.add_im, Complex.add_re, pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_im,
    Complex.sub_re, normSq_apply]

lemma cayleyRep (F : ℂ → ℂ) (hf : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hn : ∀ z : ℂ, 0 < z.im → 0 < (F z).im) :
    ∃ μ : FiniteMeasure UC, ∀ z : ℂ, 0 < z.im →
      F z = ((F I).re : ℂ) + ∫ q, Uker z q ∂(μ : Measure UC) := by
  let p : ℂ → ℂ := fun w => -I * F (invq w)
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hq1 (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : 1 - w ≠ 0 := by
    apply sub_ne_zero.mpr
    rintro rfl
    simpa using hw
  have hmap (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : 0 < (invq w).im := by
    rw [invq_im, normSq_eq_norm_sq w]
    have hh := mem_ball_zero_iff.mp hw
    exact div_pos (by nlinarith [norm_nonneg w]) (normSq_pos.mpr (hq1 w hw))
  have hp : AnalyticOnNhd ℂ p (ball 0 1) := by
    intro w hw
    have h0 := hf.analyticOnNhd hopen _ (hmap w hw)
    have h1 : AnalyticAt ℂ invq w := by
      unfold invq
      fun_prop (disch := exact hq1 w hw)
    exact analyticAt_const.mul (h0.comp h1)
  have hpR (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : 0 ≤ (p w).re := by
    simpa [p, mul_re] using (hn _ (hmap w hw)).le
  obtain ⟨μ, hμ⟩ := diskRep p hp hpR
  refine ⟨μ, fun z hz => ?_⟩
  have h := hμ (qmap z) (qmap_mem z hz)
  have h0 : p 0 = -I * F I := by simp [p, invq]
  have h1 : p (qmap z) = -I * F z := by simp [p, invq_qmap z hz]
  calc
    F z = I * p (qmap z) := by rw [h1]; simp [← mul_assoc]
    _ = ((F I).re : ℂ) + ∫ q, Uker z q ∂(μ : Measure UC) := by
      rw [h, h0, mul_add, ← integral_const_mul]
      congr 1
      apply Complex.ext <;> simp [mul_re, mul_im, sub_re, sub_im]

lemma halfFatou (ν : Measure UC) (f : ℕ → UC → ℝ≥0∞) (W : UC → ℝ≥0∞)
    (hf : ∀ n, Measurable (f n)) (ht : ∀ q, Tendsto (fun n => f n q) atTop (𝓝 (W q)))
    (B : ℝ≥0∞) (hB : ∀ᶠ n in atTop, (∫⁻ x, f n x ∂ν) ≤ B) :
    ∫⁻ x, W x ∂ν ≤ B := by
  calc
    _ = ∫⁻ x, liminf (fun n => f n x) atTop ∂ν := by congr 1; funext q; exact (ht q).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, f n x ∂ν) atTop := lintegral_liminf_le hf
    _ ≤ B := liminf_le_of_le (by isBoundedDefault) (fun _ hb => by
      obtain ⟨n, hn, hn'⟩ := (hb.and hB).exists
      exact hn.trans hn')

lemma realFrac (t : ℝ) : Tendsto (fun y : ℝ => y * ((1+t^2)*(y/(t^2+y^2)))) atTop (𝓝 (1+t^2)) := by
  have h1 : Tendsto (fun y : ℝ => t^2 * (y⁻¹)^2 + 1) atTop (𝓝 1) := by
    simpa using ((tendsto_inv_atTop_zero.pow 2).const_mul (t^2)).add_const 1
  have h2 := (h1.inv₀ one_ne_zero).const_mul (1+t^2)
  refine (show Tendsto (fun y : ℝ => (1+t^2) / (t^2 * (y⁻¹)^2 + 1)) atTop (𝓝 (1+t^2)) by
    simpa only [div_eq_mul_inv, inv_one, mul_one] using h2).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have h : 0 < t^2 + y^2 := by positivity
  field_simp [hy.ne', h.ne']

lemma massBound (ν : Measure UC) [IsFiniteMeasure ν]
    (F : ℂ → ℂ) (a : ℝ)
    (hF : ∀ z : ℂ, 0 < z.im → F z = (a : ℂ) + ∫ q, Uker z q ∂ν)
    (hpos : ∀ (y : ℝ), 0 < y → ∀ q, 0 ≤ (Uker ((y : ℂ)*I) q).im)
    (C : ℝ) (hC : ∀ᶠ y : ℝ in atTop, ‖F ((y : ℂ)*I)‖ ≤ C / y) :
    ∀ᶠ n : ℕ in atTop, (∫⁻ q, ENNReal.ofReal (((n : ℝ)+1) * (Uker (((n : ℝ)+1 : ℝ) * I) q).im) ∂ν) ≤ ENNReal.ofReal C := by
  have htop : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [htop.eventually hC] with n hn
  let y : ℝ := n+1
  have hy : 0 < y := by dsimp [y]; positivity
  have hz : 0 < ((y : ℂ)*I).im := by simpa [mul_im] using hy
  have hi : Integrable (Uker ((y : ℂ)*I)) ν := (Uker_cont _ hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (F ((y : ℂ)*I)).im = ∫ q, (Uker ((y : ℂ)*I) q).im ∂ν := by
    rw [hF _ hz, add_im, ofReal_im, zero_add]
    exact (Complex.imCLM.integral_comp_comm hi).symm
  have hh : Integrable (fun q => y * (Uker ((y : ℂ)*I) q).im) ν :=
    (Complex.imCLM.integrable_comp hi).const_mul _
  change (∫⁻ q, ENNReal.ofReal (y * (Uker ((y : ℂ)*I) q).im) ∂ν) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hh (Filter.Eventually.of_forall fun q => mul_nonneg hy.le (hpos y hy q)),
    integral_const_mul, ← he]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ y * ‖F ((y : ℂ)*I)‖ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_im_le_norm _)) hy.le
    _ ≤ C := by rw [mul_comm]; exact (le_div_iff₀ hy).mp hn

lemma weightedSphere (ν : Measure UC) [IsFiniteMeasure ν]
    (F : ℂ → ℂ) (a : ℝ)
    (hF : ∀ z : ℂ, 0 < z.im → F z = (a : ℂ) + ∫ q, Uker z q ∂ν)
    (C : ℝ) (hC : ∀ᶠ y : ℝ in atTop, ‖F ((y : ℂ)*I)‖ ≤ C / y) :
    (∀ᵐ q : UC ∂ν, (q : ℂ) ≠ 1) ∧ (∫⁻ q, ENNReal.ofReal (1 + loc q ^ 2) ∂ν) < ∞ := by
  classical
  let W : UC → ℝ≥0∞ := fun q => if (q : ℂ) = 1 then ∞ else ENNReal.ofReal (1 + loc q ^ 2)
  have hwm : Measurable W := by
    refine Measurable.ite ?_ measurable_const ((measurable_const.add (loc_meas.pow_const 2)).ennreal_ofReal)
    exact measurableSet_singleton 1 |>.preimage measurable_subtype_coe
  let y : ℕ → ℝ := fun n => (n : ℝ) + 1
  have htop : Tendsto y atTop atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hy (n : ℕ) : 0 < y n := by dsimp [y]; positivity
  have hpI (r : ℝ) (hr : 0 < r) : 0 < ((r : ℂ)*I).im := by simpa [mul_im] using hr
  let u (n : ℕ) (q : UC) : ℝ≥0∞ :=
    ENNReal.ofReal (y n * (Uker ((y n : ℂ) * I) q).im)
  have hu (n : ℕ) : Measurable (u n) :=
    ((Complex.continuous_im.comp (Uker_cont _ (hpI _ (hy n)))).measurable.const_mul _).ennreal_ofReal
  have hul (q : UC) : Tendsto (fun n => u n q) atTop (𝓝 (W q)) := by
    by_cases hq : (q : ℂ) = 1
    · simp only [W, if_pos hq]
      have hsq : Tendsto (fun n => y n ^ 2) atTop atTop := by
        refine tendsto_atTop_mono' _ (htop.eventually_ge_atTop 1 |>.mono fun n hn => ?_) htop
        nlinarith
      refine (ENNReal.tendsto_ofReal_atTop.comp hsq).congr fun n => ?_
      change ENNReal.ofReal (y n ^ 2) = ENNReal.ofReal (y n * (Uker ((y n : ℂ)*I) q).im)
      rw [Uker_one _ q (hpI _ (hy n)) hq]
      simp [mul_im, pow_two]
    · simp only [W, if_neg hq]
      have he := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (realFrac (loc q))).comp htop
      refine he.congr fun n => ?_
      change _ = ENNReal.ofReal (y n * (Uker ((y n : ℂ)*I) q).im)
      rw [Uker_im_iy q (y n) (hy n) hq]
      rfl
  have hnon (r : ℝ) (hr : 0 < r) (q : UC) : 0 ≤ (Uker ((r : ℂ)*I) q).im := by
    by_cases hq : (q : ℂ) = 1
    · rw [Uker_one _ q (hpI _ hr) hq]; exact (hpI _ hr).le
    · rw [Uker_im_iy q r hr hq]; positivity
  have hf : (∫⁻ q, W q ∂ν) < ∞ :=
    (halfFatou ν u W hu hul _ (massBound ν F a hF hnon C hC)).trans_lt ENNReal.ofReal_lt_top
  have hq : ∀ᵐ q : UC ∂ν, (q : ℂ) ≠ 1 := by
    filter_upwards [ae_lt_top hwm hf.ne] with q hq
    intro h
    simp [W, h] at hq
  refine ⟨hq, ?_⟩
  convert hf using 1
  apply lintegral_congr_ae
  filter_upwards [hq] with q hq
  simp [W, hq]

noncomputable def cauchy (z : ℂ) (t : ℝ) : ℂ := ((t : ℂ) - z)⁻¹

lemma cauchyBound (z : ℂ) (hz : 0 < z.im) (t : ℝ) : ‖cauchy z t‖ ≤ z.im⁻¹ := by
  rw [cauchy, norm_inv]
  exact inv_anti₀ hz (by simpa [abs_of_pos hz] using Complex.abs_im_le_norm ((t : ℂ) - z))

lemma cauchyMeas (z : ℂ) : Measurable (cauchy z) := by
  unfold cauchy
  fun_prop

lemma cauchyInt (ν : Measure ℝ) [IsFiniteMeasure ν] (z : ℂ) (hz : 0 < z.im) :
    Integrable (cauchy z) ν :=
  (integrable_const z.im⁻¹).mono' (cauchyMeas z).aestronglyMeasurable
    (Filter.Eventually.of_forall (cauchyBound z hz))

lemma vanish (F : ℝ → ℂ) (C : ℝ) (h : ∀ᶠ y in atTop, ‖F y‖ ≤ C/y) :
    Tendsto F atTop (𝓝 0) := by
  have hu : Tendsto (fun y : ℝ => C/y) atTop (𝓝 0) := by
    simp only [div_eq_mul_inv]
    simpa using tendsto_inv_atTop_zero.const_mul C
  exact squeeze_zero_norm' h hu

lemma transfer (ν : Measure UC) [IsFiniteMeasure ν] (F : ℂ → ℂ) (a : ℝ)
    (hF : ∀ z : ℂ, 0 < z.im → F z = (a : ℂ) + ∫ q, Uker z q ∂ν)
    (hq : ∀ᵐ q : UC ∂ν, (q : ℂ) ≠ 1)
    (hW : (∫⁻ q, ENNReal.ofReal (1 + loc q ^ 2) ∂ν) < ∞)
    (C : ℝ) (hC : ∀ᶠ y : ℝ in atTop, ‖F ((y : ℂ)*I)‖ ≤ C / y) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ z : ℂ, 0 < z.im → F z = ∫ x, cauchy z x ∂μ := by
  let w : UC → ℝ := fun q => 1+loc q ^ 2
  let W : UC → ℝ≥0∞ := ENNReal.ofReal ∘ w
  have hw : Measurable w := measurable_const.add (loc_meas.pow_const 2)
  have hWm : Measurable W := hw.ennreal_ofReal
  have hwp (q : UC) : 0 ≤ w q := by dsimp [w]; positivity
  have hiw : Integrable w ν := (lintegral_ofReal_ne_top_iff_integrable hw.aestronglyMeasurable
    (.of_forall hwp)).mp hW.ne
  have hit : Integrable (fun q => (loc q : ℂ)) ν := by
    refine Complex.ofRealCLM.integrable_comp (hiw.mono' loc_meas.aestronglyMeasurable (.of_forall fun q => ?_))
    rw [Real.norm_eq_abs]
    change |loc q| ≤ 1 + loc q ^ 2
    rcases le_total 0 (loc q) with h | h
    · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (loc q - 1)]
    · rw [abs_of_nonpos h]; nlinarith [sq_nonneg (loc q + 1)]
  let ν' := ν.withDensity W
  have : IsFiniteMeasure ν' := ⟨by simpa [ν', withDensity_apply _ MeasurableSet.univ, W, w, Function.comp_def] using hW⟩
  let μ := ν'.map loc
  have : IsFiniteMeasure μ := by
    constructor
    rw [show μ = ν'.map loc from rfl, Measure.map_apply loc_meas MeasurableSet.univ, preimage_univ]
    exact measure_lt_top _ _
  let b : ℂ := (a : ℂ) - ∫ q, (loc q : ℂ) ∂ν
  have he (z : ℂ) (hz : 0 < z.im) : F z = b + ∫ x, cauchy z x ∂μ := by
    have hi : Integrable (Uker z) ν := (Uker_cont z hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have ha : (fun q => Uker z q + (loc q : ℂ)) =ᵐ[ν] fun q => w q • cauchy z (loc q) := by
      filter_upwards [hq] with q hq'
      rw [Uker_transfer z q hz hq', sub_add_cancel]
      simp [w, cauchy, Complex.real_smul, div_eq_mul_inv]
    have hm : (∫ x, cauchy z x ∂μ) = ∫ q, w q • cauchy z (loc q) ∂ν := by
      rw [show μ = ν'.map loc from rfl, integral_map loc_meas.aemeasurable (cauchyMeas z).aestronglyMeasurable]
      rw [show ν' = ν.withDensity W from rfl, integral_withDensity_eq_integral_toReal_smul hWm
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards with q
      rw [show (W q).toReal = w q from ENNReal.toReal_ofReal (hwp q)]
    rw [hF z hz, hm, ← integral_congr_ae ha, integral_add hi hit]
    dsimp [b]
    abel
  have htF := vanish (fun y => F ((y : ℂ)*I)) C hC
  have htμ : Tendsto (fun y : ℝ => ∫ x, cauchy ((y : ℂ)*I) x ∂μ) atTop (𝓝 0) := by
    apply vanish _ (μ.real univ)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hz : 0 < ((y : ℂ)*I).im := by simpa [mul_im] using hy
    have hh := norm_integral_le_of_norm_le_const (μ := μ) (.of_forall (cauchyBound _ hz))
    simpa [mul_im, div_eq_mul_inv, mul_comm] using hh
  have hconst : b = 0 := by
    have ht := (tendsto_const_nhds (x := b)).add htμ
    rw [add_zero] at ht
    refine tendsto_nhds_unique (ht.congr' ?_) htF
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact (he _ (by simpa [mul_im] using hy)).symm
  refine ⟨μ, inferInstance, fun z hz => ?_⟩
  simpa [hconst] using he z hz

lemma cauchyDir (F : UpperHalfPlane → ℂ) (h : OMA.S_mo_292280.HasPositiveCauchyMeasure F) :
    ∀ z, 0 < (F z).im := by
  obtain ⟨ν, hfin, hn, he⟩ := h
  intro z
  let k := cauchy (z : ℂ)
  have hki : Integrable k ν := cauchyInt ν z z.im_pos
  have hp (t : ℝ) : 0 < (k t).im := by
    change 0 < (((t : ℂ) - (z : ℂ))⁻¹).im
    rw [Complex.inv_im]
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
    exact div_pos z.im_pos (Complex.normSq_pos.mpr (by
      intro heq
      have := congrArg Complex.im heq
      simpa [z.im_pos.ne'] using this))
  rw [he z]
  change 0 < (∫ t, k t ∂ν).im
  have hc : (∫ t, k t ∂ν).im = ∫ t, (k t).im ∂ν :=
    (Complex.imCLM.integral_comp_comm hki).symm
  rw [hc, integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun t => (hp t).le)
    (Complex.imCLM.integrable_comp hki)]
  have hs : Function.support (fun t => (k t).im) = Set.univ := Set.eq_univ_of_forall fun t => (hp t).ne'
  rw [hs]
  exact pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr hn)

lemma cauchyRep (F : ℂ → ℂ) (hf : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hn : ∀ z : ℂ, 0 < z.im → 0 < (F z).im)
    (C : ℝ) (hC : ∀ᶠ y : ℝ in atTop, ‖F ((y : ℂ)*I)‖ ≤ C / y) :
    OMA.S_mo_292280.HasPositiveCauchyMeasure (fun z => F (z : ℂ)) := by
  obtain ⟨ν, hν⟩ := cayleyRep F hf hn
  obtain ⟨hq, hW⟩ := weightedSphere (ν : Measure UC) F (F I).re hν C hC
  obtain ⟨μ, hμ, hm⟩ := transfer (ν : Measure UC) F (F I).re hν hq hW C hC
  refine ⟨μ, hμ, ?_, fun z => hm z z.im_pos⟩
  intro h
  have hi := hm I (by simp)
  rw [h, integral_zero_measure] at hi
  have := hn I (by simp)
  simpa [hi] using this

lemma resolventFn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M : E →L[ℂ] E) (hm : IsSelfAdjoint M) (f g : E) :
    DifferentiableOn ℂ (fun z : ℂ => ⟪g, (-resolvent M z) f⟫_ℂ) {z : ℂ | 0 < z.im} := by
  intro z hz
  have hz' : z ∈ resolventSet ℂ M := by
    apply spectrum.mem_resolventSet_iff.mpr
    by_contra hu
    exact (show 0 < z.im from hz).ne' (hm.im_eq_zero_of_mem_spectrum (spectrum.mem_iff.mpr hu))
  have h := (spectrum.hasDerivAt_resolvent_const_left hz').differentiableAt
  apply DifferentiableAt.differentiableWithinAt
  change DifferentiableAt ℂ (fun z => innerSL ℂ g ((-resolvent M z) f)) z
  fun_prop

lemma resolventEst {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M : E →L[ℂ] E) (f g : E) : ∃ C : ℝ,
    ∀ᶠ y : ℝ in atTop, ‖⟪g, (-resolvent M ((y : ℂ) * I)) f⟫_ℂ‖ ≤ C / y := by
  obtain ⟨C, hC, h⟩ := (spectrum.resolvent_isBigO_inv (𝕜 := ℂ) M).exists_nonneg
  have htop : Tendsto (fun y : ℝ => (y : ℂ) * I) atTop (cobounded ℂ) := by
    rw [← comap_norm_atTop, tendsto_comap_iff]
    simpa [Function.comp_def, Complex.norm_mul, Complex.norm_real] using tendsto_abs_atTop_atTop
  refine ⟨‖g‖ * C * ‖f‖, ?_⟩
  filter_upwards [htop.eventually h.bound, eventually_gt_atTop (0 : ℝ)] with y hy hyp
  calc
    _ ≤ ‖g‖ * ‖(-resolvent M ((y : ℂ) * I)) f‖ := norm_inner_le_norm _ _
    _ ≤ ‖g‖ * (‖-resolvent M ((y : ℂ) * I)‖ * ‖f‖) := by
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ ‖g‖ * ((C * y⁻¹) * ‖f‖) := by
      simp only [norm_neg]
      gcongr
      simpa [norm_inv, Complex.norm_mul, Complex.norm_real, abs_of_pos hyp] using hy
    _ = _ := by ring

end OMA.M292280

open OMA.S_mo_292280 OMA.M292280

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_292280.main := by
  intro a ha hp μ M hm
  have h (f g : Lp ℝ 2 μ) :
      (∀ z, 0 < (resolventPair M f g z).im) ↔ HasPositiveCauchyMeasure (resolventPair M f g) := by
    refine ⟨?_, cauchyDir _⟩
    intro hfg
    let j := Complex.ofRealCLM.compLpL 2 μ
    let F : ℂ → ℂ := fun z => ⟪j g, (-resolvent M z) (j f)⟫_ℂ
    obtain ⟨C, hC⟩ := resolventEst M (j f) (j g)
    exact cauchyRep F (resolventFn M hm (j f) (j g)) (fun z hz => hfg ⟨z, hz⟩) C hC
  exact ⟨fun f cube _ => h f cube, h⟩