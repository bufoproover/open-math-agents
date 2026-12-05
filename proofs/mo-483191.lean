import OMAStatements.S_mo_483191

open MeasureTheory Set
open scoped FourierTransform

namespace OMA.Mo483191

lemma exp_integrable (g : ℝ → ℂ) (hg : Integrable g) (t : ℝ) :
    Integrable (fun y : ℝ => Complex.exp ((↑(-2 * Real.pi * y * t) : ℂ) * Complex.I) • g y) := by
  simpa [Real.inner_apply, Real.fourierChar_apply, Circle.smul_def, mul_comm, mul_left_comm, mul_assoc] using
    (Real.fourierIntegral_convergent_iff (f := g) t).2 hg

lemma neg_mp : MeasurePreserving (fun y : ℝ => -y) volume volume :=
  ⟨measurable_neg, Measure.map_neg_eq_self (volume : Measure ℝ)⟩

lemma neg_fourier (g : ℝ → ℂ) (t : ℝ) :
    𝓕 (fun y => g (-y)) t = 𝓕 g (-t) := by
  simp only [Real.fourier_real_eq_integral_exp_smul]
  rw [← neg_mp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun y : ℝ => Complex.exp ((↑(-2 * Real.pi * y * -t) : ℂ) * Complex.I) • g y)]
  congr 1
  funext y
  simp [mul_neg, neg_mul]

lemma hermitian (f : ℝ → ℝ) (t : ℝ) :
    𝓕 (fun y => (f y : ℂ)) (-t) = (starRingEnd ℂ) (𝓕 (fun y => (f y : ℂ)) t) := by
  simp only [Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
  congr 1
  funext y
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, map_neg, Complex.conj_I,
    mul_neg, neg_mul, neg_neg, Complex.ofReal_neg]

lemma kernel_int (y x : ℝ) :
    (∫ t in 0..x, Real.cos (2 * Real.pi * y * t)) = OMA.S_mo_483191.sineKernel x y := by
  by_cases hy : y = 0
  · simp [OMA.S_mo_483191.sineKernel, hy]
  have ha : 2 * Real.pi * y ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hy
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => Real.sin (2 * Real.pi * y * s) / (2 * Real.pi * y))
      (Real.cos (2 * Real.pi * y * t)) t := by
    have h := ((Real.hasDerivAt_sin (2 * Real.pi * y * t)).comp t
      ((hasDerivAt_id t).const_mul (2 * Real.pi * y))).div_const (2 * Real.pi * y)
    have h' : Real.cos (2 * Real.pi * y * t) * (2 * Real.pi * y * 1) / (2 * Real.pi * y) =
        Real.cos (2 * Real.pi * y * t) := by field_simp
    simpa only [Function.comp_def, id_eq, h'] using h
  have hc : Continuous (fun t : ℝ => Real.cos (2 * Real.pi * y * t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable 0 x)]
  simp [OMA.S_mo_483191.sineKernel, hy]

lemma fourier_re (f : ℝ → ℝ) (hf : Integrable f) (t : ℝ) :
    (𝓕 (fun y : ℝ => (f y : ℂ)) t).re = ∫ y, f y * Real.cos (2 * Real.pi * y * t) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine (integral_re (𝕜 := ℂ) (exp_integrable _ hf.ofReal t)).symm.trans ?_
  congr 1
  funext y
  simp [smul_eq_mul, Complex.mul_re, Complex.exp_re, mul_comm, mul_left_comm]

lemma kernel_integral (f : ℝ → ℝ) (hf : Integrable f) (x : ℝ) :
    (∫ t in 0..x, (𝓕 (fun y : ℝ => (f y : ℂ)) t).re) =
      ∫ y, f y * OMA.S_mo_483191.sineKernel x y := by
  let μ : Measure ℝ := volume.restrict (uIoc 0 x)
  have : IsFiniteMeasure μ := by
    constructor
    dsimp [μ]
    rw [Measure.restrict_apply_univ, uIoc, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hone : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const 1
  have hb : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * ‖f p.2‖) (μ.prod volume) :=
    hone.mul_prod hf.norm
  have hc : Continuous (fun p : ℝ × ℝ => Real.cos (2 * Real.pi * p.2 * p.1)) := by fun_prop
  have hi : Integrable (Function.uncurry (fun t y : ℝ => f y * Real.cos (2 * Real.pi * y * t))) (μ.prod volume) := by
    apply hb.mono'
    · exact hf.aestronglyMeasurable.comp_snd.mul hc.aestronglyMeasurable
    · apply ae_of_all
      intro p
      simp only [Function.uncurry, one_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  simp_rw [fourier_re f hf]
  rw [intervalIntegral_integral_swap hi]
  congr 1
  funext y
  rw [intervalIntegral.integral_const_mul, kernel_int]

lemma fourierInv_zero (g : ℝ → ℂ) : (𝓕⁻ g) 0 = ∫ t, g t := by
  rw [Real.fourierInv_eq_fourier_neg, neg_zero, Real.fourier_real_eq_integral_exp_smul]
  simp

lemma half_integral {g : ℝ → ℝ} (hg : Integrable g) (he : Function.Even g) :
    (∫ t in Iic (0 : ℝ), g t) = (∫ t, g t) / 2 := by
  have hr := integral_comp_neg_Iic (0 : ℝ) g
  have he' (t : ℝ) : g (-t) = g t := he t
  simp only [he', neg_zero] at hr
  have hs := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hg
  rw [compl_Iic, ← hr] at hs
  linarith

lemma kernel_odd (f : ℝ → ℝ) (x : ℝ) :
    (∫ y, f y * OMA.S_mo_483191.sineKernel (-x) y) =
      -(∫ y, f y * OMA.S_mo_483191.sineKernel x y) := by
  rw [← integral_neg]
  congr 1
  funext y
  by_cases hy : y = 0 <;> simp [OMA.S_mo_483191.sineKernel, hy, mul_neg, neg_div]

end OMA.Mo483191

open OMA.Mo483191

theorem OMA.solution : type_of% @OMA.S_mo_483191.main := by
  intro f he hc hf hg
  let g : ℝ → ℂ := 𝓕 (fun y : ℝ => (f y : ℂ))
  let r : ℝ → ℝ := fun t => (g t).re
  let C (x : ℝ) := ∫ t in Iic x, r t
  let S (x : ℝ) := ∫ y, f y * OMA.S_mo_483191.sineKernel x y
  change (∀ t, (g t).im = 0) ∧ ((∀ x, 0 ≤ C x) ↔ (∀ x, 0 ≤ x → |S x| ≤ f 0 / 2))
  have hge (t : ℝ) : g (-t) = g t := by
    have h : (fun y : ℝ => (f (-y) : ℂ)) = (fun y : ℝ => (f y : ℂ)) := by
      funext y
      rw [he y]
    exact (neg_fourier (fun y : ℝ => (f y : ℂ)) t).symm.trans
      (congrArg (fun u : ℝ → ℂ => 𝓕 u t) h)
  have hri : Integrable r := Integrable.re (𝕜 := ℂ) hg
  have htot : (∫ t, r t) = f 0 := by
    have hc' : Continuous (fun y : ℝ => (f y : ℂ)) := Complex.continuous_ofReal.comp hc
    have hi : (𝓕⁻ g) 0 = (f 0 : ℂ) := hf.ofReal.fourierInv_fourier_eq hg hc'.continuousAt
    rw [fourierInv_zero] at hi
    change (∫ t, RCLike.re (g t)) = f 0
    rw [integral_re (𝕜 := ℂ) hg, hi]
    rfl
  have hzero : C 0 = f 0 / 2 := by
    change (∫ t in Iic (0 : ℝ), r t) = f 0 / 2
    rw [half_integral hri (fun t => congrArg Complex.re (hge t)), htot]
  have form (x : ℝ) : C x = f 0 / 2 + S x := by
    have h : C x - C 0 = S x :=
      (intervalIntegral.integral_Iic_sub_Iic hri.integrableOn hri.integrableOn).trans
        (kernel_integral f hf x)
    linarith
  constructor
  · intro t
    have h : (starRingEnd ℂ) (g t) = g t := (hermitian f t).symm.trans (hge t)
    have hi := congrArg Complex.im h
    simp only [Complex.conj_im] at hi
    linarith
  · constructor
    · intro h x hx
      have hp := h x
      have hn := h (-x)
      rw [form x] at hp
      rw [form (-x), show S (-x) = -S x from kernel_odd f x] at hn
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro h x
      rw [form x]
      by_cases hx : 0 ≤ x
      · have hb := (abs_le.mp (h x hx)).1
        linarith
      · have hb := (abs_le.mp (h (-x) (by linarith))).2
        rw [show S (-x) = -S x from kernel_odd f x] at hb
        linarith