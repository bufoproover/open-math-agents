import OMAStatements.S_mo_323465

open MeasureTheory Set Filter FourierTransform
open scoped FourierTransform Topology RealInnerProductSpace

namespace OMA.S_mo_323465

lemma e3dim : Module.finrank ℝ E3 = 3 := by simp [E3]

lemma pow_dim (a : ℝ) : IntegrableOn (fun x : E3 => ‖x‖ ^ a) (Metric.ball 0 1) ↔ -3 < a := by
  have h := integrableOn_fun_norm_addHaar (volume : Measure E3) (f := fun r => r ^ a) (r := 1)
  rw [e3dim] at h
  rw [h, integrableOn_congr_fun (g := fun r : ℝ => r ^ (a + 2)) _ measurableSet_Ioo]
  · rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]; constructor <;> intro h <;> linarith
  · intro r hr
    change r ^ 2 * r ^ a = r ^ (a + 2)
    rw [add_comm a, Real.rpow_add hr.1, Real.rpow_two]

lemma local_pair (a : ℝ) (ha : -3 < a) (ha' : a ≤ 0) (f : SchwartzMap E3 ℂ) :
    Integrable (fun x : E3 => ((‖x‖ ^ a : ℝ) : ℂ) * f x) := by
  obtain ⟨C, _, hC⟩ := f.decay 0 0
  have hm : Measurable (fun x : E3 => ((‖x‖ ^ a : ℝ) : ℂ) * f x) := by fun_prop
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0 : E3) 1), integrableOn_union]
  constructor
  · refine (((pow_dim a).2 ha).const_mul C).mono' hm.aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_comm C]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (norm_nonneg _) _)
    simpa using hC x
  · refine (f.integrable.norm.integrableOn : IntegrableOn (fun x => ‖f x‖) _).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hx
    have hx' : 1 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1) hx' ha')

lemma ae_ne0 : ∀ᵐ x : E3 ∂volume, x ≠ 0 := by rw [ae_iff]; simp

lemma mix (K : ℝ → E3 → ℝ) (hK : Measurable (fun p : E3 × ℝ => K p.2 p.1))
    (hK0 : ∀ t > 0, ∀ x, 0 ≤ K t x) (a A : ℝ) (hA : 0 < A) (f : SchwartzMap E3 ℂ)
    (hf : Integrable (fun x : E3 => ((‖x‖ ^ a : ℝ) : ℂ) * f x))
    (hI : ∀ x ≠ (0 : E3), (∫ t : ℝ in Ioi 0, K t x) = A * ‖x‖ ^ a) :
    (∫ t : ℝ in Ioi 0, ∫ x : E3, (K t x : ℂ) * f x) =
      (A : ℂ) * ∫ x : E3, ((‖x‖ ^ a : ℝ) : ℂ) * f x := by
  have hm : AEStronglyMeasurable (fun p : E3 × ℝ => (K p.2 p.1 : ℂ) * f p.1)
      ((volume : Measure E3).prod (volume.restrict (Ioi 0))) :=
    ((Complex.continuous_ofReal.measurable.comp hK).mul (f.continuous.measurable.comp measurable_fst)).aestronglyMeasurable
  have hn (x : E3) (t : ℝ) (ht : 0 < t) : ‖(K t x : ℂ) * f x‖ = K t x * ‖f x‖ := by
    simp [abs_of_nonneg (hK0 t ht x)]
  have hi : Integrable (fun p : E3 × ℝ => (K p.2 p.1 : ℂ) * f p.1)
      ((volume : Measure E3).prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
    · filter_upwards [ae_ne0] with x hx
      have ht : IntegrableOn (fun t : ℝ => K t x) (Ioi 0) := by
        apply Integrable.of_integral_ne_zero
        rw [hI x hx]
        exact (mul_pos hA (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _)).ne'
      exact (Complex.ofRealLI.toContinuousLinearMap.integrable_comp ht).mul_const (f x)
    · refine (hf.norm.const_mul A).congr ?_
      filter_upwards [ae_ne0] with x hx
      change A * ‖((‖x‖ ^ a : ℝ) : ℂ) * f x‖ = ∫ t : ℝ in Ioi 0, ‖(K t x : ℂ) * f x‖
      rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => hn x t ht), integral_mul_const, hI x hx]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) a), mul_assoc]
  rw [← integral_integral_swap hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_ne0] with x hx
  rw [integral_mul_const, integral_complex_ofReal, hI x hx, Complex.ofReal_mul, mul_assoc]

lemma gauss_pair (G : E3 → ℂ) (hG : Integrable G) (f : SchwartzMap E3 ℂ) :
    (∫ x : E3, (𝓕 G) x * f x) = ∫ x : E3, G x * (𝓕 (f : E3 → ℂ)) x := by
  have hh : (innerₗ E3).flip = innerₗ E3 := by
    ext x y
    exact real_inner_comm (x : E3) y
  have he : Continuous (fun p : E3 × E3 => (innerₗ E3) p.1 p.2) := by
    change Continuous (fun p : E3 × E3 => ⟪p.1, p.2⟫)
    fun_prop
  have H := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (μ := (volume : Measure E3)) (ν := (volume : Measure E3)) (L := innerₗ E3)
    (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar he hG f.integrable
  rw [hh] at H
  exact H

lemma laplace (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    (∫ t : ℝ in Ioi 0, t ^ (a - 1) * Real.exp (-(t * r ^ 2))) =
      Real.Gamma a * r ^ (-2 * a) := by
  rw [show (fun t : ℝ => t ^ (a - 1) * Real.exp (-(t * r ^ 2))) =
      (fun t : ℝ => t ^ (a - 1) * Real.exp (-(r ^ 2 * t))) from funext fun t => by rw [mul_comm t],
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha (sq_pos_of_pos hr), one_div,
    ← Real.rpow_two r, ← Real.rpow_neg hr.le, ← Real.rpow_mul hr.le, mul_comm (Real.Gamma a)]

lemma inv_laplace (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    (∫ t : ℝ in Ioi 0, t ^ (-a - 1) * Real.exp (-(r ^ 2 / t))) =
      Real.Gamma a * r ^ (-2 * a) := by
  have him : (fun t : ℝ => t⁻¹) '' Ioi 0 = Ioi 0 := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact mem_Ioi.mpr (inv_pos.mpr (mem_Ioi.mp hy))
    · intro hx; exact ⟨x⁻¹, mem_Ioi.mpr (inv_pos.mpr (mem_Ioi.mp hx)), inv_inv x⟩
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt (fun t : ℝ => t⁻¹) (-(t ^ 2)⁻¹) (Ioi 0) t := by
    intro t ht
    exact (hasDerivAt_inv (ne_of_gt ht)).hasDerivWithinAt
  rw [← laplace a r ha hr, ← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd (fun x _ y _ h => inv_injective h), him]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  simp only [smul_eq_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos ht'), div_eq_mul_inv, inv_inv]
  have h1 : (t ^ 2)⁻¹ = t ^ (-2 : ℝ) := by rw [Real.rpow_neg ht'.le, Real.rpow_two]
  have h2 : t⁻¹ ^ (-a - 1) = t ^ (a + 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_mul ht'.le]; congr 1; ring
  rw [h1, h2, mul_comm (r ^ 2) t, ← mul_assoc, ← Real.rpow_add ht', show -2 + (a+1) = a-1 by ring]

noncomputable def gauss (a t : ℝ) (x : E3) : ℝ := t ^ (a - 1) * Real.exp (-(t * ‖x‖ ^ 2))
noncomputable def gaussF (a t : ℝ) (x : E3) : ℝ :=
  Real.pi ^ (3 / 2 : ℝ) * (t ^ (-(3 / 2 - a) - 1) * Real.exp (-((Real.pi * ‖x‖) ^ 2 / t)))

lemma gaussFourier (a t : ℝ) (ht : 0 < t) (x : E3) :
    𝓕 (fun y : E3 => (gauss a t y : ℂ)) x = (gaussF a t x : ℂ) := by
  have hg := fourier_gaussian_innerProductSpace (b := (t : ℂ)) (by simpa using ht) x
  have hf : (fun y : E3 => (gauss a t y : ℂ)) =
      (t ^ (a - 1) : ℝ) • (fun y : E3 => Complex.exp (-(t : ℂ) * (↑‖y‖ : ℂ) ^ 2)) := by
    ext1 y
    simp [gauss, Complex.real_smul, neg_mul]
  rw [hf]
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E3)
    (((t ^ (a - 1) : ℝ) : ℂ) • (fun y : E3 => Complex.exp (-(t : ℂ) * (↑‖y‖ : ℂ) ^ 2))) x = _
  rw [VectorFourier.fourierIntegral_const_smul]
  change ((t ^ (a - 1) : ℝ) : ℂ) * 𝓕 (fun y : E3 => Complex.exp (-(t : ℂ) * (↑‖y‖ : ℂ) ^ 2)) x = _
  rw [hg, e3dim]
  have hp : ((Real.pi : ℂ) / (t : ℂ)) ^ (3 / 2 : ℂ) =
      (((Real.pi / t) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    norm_num
  rw [show ((3 : ℕ) : ℂ) = 3 by norm_num, hp]
  have he : Complex.exp (-(Real.pi : ℂ) ^ 2 * (↑‖x‖ : ℂ) ^ 2 / (t : ℂ)) =
      (Real.exp (-((Real.pi * ‖x‖) ^ 2 / t)) : ℂ) := by push_cast; congr 1; ring
  rw [he, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  apply Complex.ofReal_injective.eq_iff.mpr
  unfold gaussF
  rw [Real.div_rpow Real.pi_pos.le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le]
  rw [← mul_assoc, mul_left_comm (t ^ (a - 1)), ← Real.rpow_add ht,
    show a - 1 + -(3/2 : ℝ) = -(3 / 2 - a) - 1 by ring, mul_assoc]

noncomputable def rk (a : ℝ) : ℝ := Real.pi ^ (3/2 : ℝ) * Real.Gamma (3/2-a) * Real.pi ^ (2*a-3)
noncomputable def rconst (ν : ℝ) := rk (ν/2) / Real.Gamma (ν/2)
lemma rconst_pos (ν : ℝ) (hν : 0 < ν) (hν' : ν < 3) : 0 < rconst ν := by
  unfold rconst rk
  exact div_pos (mul_pos (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith))) (by positivity)) (Real.Gamma_pos_of_pos (by linarith))

lemma ff (f : SchwartzMap E3 ℂ) (x : E3) : (𝓕 ((𝓕 f : SchwartzMap E3 ℂ) : E3 → ℂ)) x = f (-x) := by
  have H := Real.fourierInv_eq_fourier_neg ((𝓕 f : SchwartzMap E3 ℂ) : E3 → ℂ) (-x)
  rw [neg_neg, ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq] at H
  exact H.symm

lemma at_zero (ν : ℝ) (hν : 0 < ν) (hν' : ν < 3) (f : SchwartzMap E3 ℂ) :
    rieszIntegral ν f 0 = (rconst ν : ℂ) *
      (∫ x : E3, ((‖x‖ ^ (ν-3) : ℝ) : ℂ) * (𝓕 (f : E3 → ℂ)) x) := by
  have hb : 0 < (3/2 : ℝ) - ν/2 := by linarith
  have ha : 0 < ν/2 := by linarith
  have h1 := mix (gauss (ν/2)) (by unfold gauss; fun_prop)
    (fun t ht x => mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
    (-ν) (Real.Gamma (ν/2)) (Real.Gamma_pos_of_pos ha) f (local_pair _ (by linarith) (by linarith) f) (by
      intro x hx
      unfold gauss
      simpa [show -2 * (ν / 2) = -ν by ring] using laplace (ν/2) ‖x‖ ha (norm_pos_iff.mpr hx))
  have h2 := mix (gaussF (ν/2)) (by unfold gaussF; fun_prop)
    (fun t ht x => mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le))
    (ν-3) (rk (ν/2)) (by unfold rk; exact mul_pos (mul_pos (by positivity) (Real.Gamma_pos_of_pos hb)) (by positivity))
    (𝓕 f) (local_pair _ (by linarith) (by linarith) (𝓕 f)) (by
      intro x hx
      unfold gaussF rk
      rw [integral_const_mul, inv_laplace _ _ hb (mul_pos Real.pi_pos (norm_pos_iff.mpr hx)),
        Real.mul_rpow Real.pi_pos.le (norm_nonneg x)]
      rw [show -2 * (3/2-ν/2) = ν-3 by ring, show 2*(ν/2)-3 = ν-3 by ring]
      ring)
  rw [SchwartzMap.fourier_coe] at h2
  have H : (∫ t : ℝ in Ioi 0, ∫ x : E3, (gauss (ν/2) t x : ℂ) * f x) =
      ∫ t : ℝ in Ioi 0, ∫ x : E3, (gaussF (ν/2) t x : ℂ) * (𝓕 (f : E3 → ℂ)) x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    have hg : Integrable (fun x : E3 => (gauss (ν/2) t x : ℂ)) := by
      have H := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (t : ℂ))
        (show 0 < (t : ℂ).re from ht') 0 (0 : E3)
      simpa [gauss, neg_mul] using H.const_mul (↑(t ^ (ν/2-1) : ℝ) : ℂ)
    have HH := gauss_pair (fun x : E3 => (gauss (ν/2) t x : ℂ)) hg (𝓕 f)
    simp_rw [gaussFourier _ _ ht', ff, SchwartzMap.fourier_coe] at HH
    change (∫ x : E3, (gauss (ν/2) t x : ℂ) * f x) = ∫ x : E3, (gaussF (ν/2) t x : ℂ) * (𝓕 (f : E3 → ℂ)) x
    rw [HH]
    simpa only [gauss, norm_neg] using (integral_neg_eq_self (μ := (volume : Measure E3))
      (fun x : E3 => (gauss (ν/2) t x : ℂ) * f x)).symm
  rw [h1, h2] at H
  unfold rieszIntegral rconst
  simp only [zero_sub, norm_neg, Complex.ofReal_div]
  have hg : (Real.Gamma (ν/2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos ha).ne'
  apply (mul_left_cancel₀ hg)
  rw [← mul_assoc, show (Real.Gamma (ν/2) : ℂ) * ((rk (ν/2) : ℂ) / ↑(Real.Gamma (ν/2))) = (rk (ν/2) : ℂ) by field_simp]
  exact H

noncomputable def transF (v : E3) (f : SchwartzMap E3 ℂ) := SchwartzMap.compSubConstCLM ℂ (-v) f
lemma transApply (v x : E3) (f : SchwartzMap E3 ℂ) : transF v f x = f (x+v) := by simp [transF]
lemma transInt (ν : ℝ) (f : SchwartzMap E3 ℂ) (v : E3) : rieszIntegral ν f v = rieszIntegral ν (transF v f) 0 := by
  unfold rieszIntegral
  simp_rw [zero_sub, norm_neg, transApply]
  calc
    _ = ∫ w : E3, (fun y : E3 => ((‖v - y‖ ^ (-ν) : ℝ) : ℂ) * f y) (w+v) := (integral_add_right_eq_self _ v).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with w
      change ((‖v - (w+v)‖ ^ (-ν) : ℝ) : ℂ) * f (w+v) = _
      rw [show v - (w + v) = -w by abel, norm_neg]
      rfl

lemma trans_fourier (v x : E3) (f : SchwartzMap E3 ℂ) :
    (𝓕 (transF v f : E3 → ℂ)) x = Real.fourierChar (⟪v,x⟫) • (𝓕 (f : E3 → ℂ)) x := by
  have hf : (transF v f : E3 → ℂ) = (f : E3 → ℂ) ∘ fun w => w + v := funext fun w => transApply v w f
  rw [hf]
  exact congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume (innerₗ E3) (f : E3 → ℂ) v) x

lemma fourier_riesz_cont (ν : ℝ) (hν : 0 < ν) (hν' : ν < 3) (f : SchwartzMap E3 ℂ) :
    Continuous (rieszIntegral ν f) := by
  let g := fun x : E3 => ((‖x‖ ^ (ν-3) : ℝ) : ℂ) * (𝓕 (f : E3 → ℂ)) x
  have hi : Integrable g := by simpa only [g, ← SchwartzMap.fourier_coe] using local_pair (ν-3) (by linarith) (by linarith) (𝓕 f)
  have H : rieszIntegral ν f = fun v => (rconst ν : ℂ) * ∫ x : E3, Real.fourierChar (⟪v,x⟫) • g x := by
    ext1 v
    rw [transInt, at_zero ν hν hν']
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    rw [trans_fourier, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
    dsimp [g]
    ring
  rw [H]
  apply continuous_const.mul
  refine continuous_of_dominated (bound := fun x => ‖g x‖) (fun v => ?_) (fun v => ?_) hi.norm ?_
  · exact (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)).aestronglyMeasurable.smul hi.aestronglyMeasurable
  · exact ae_of_all _ fun x => (Circle.norm_smul _ _).le
  · filter_upwards with x
    exact (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul continuous_const

lemma to_pointwise (F : E3 → ℂ) (hF : Continuous F) (C : ℝ) (hC : 0 ≤ C)
    (H : eLpNormEssSup F volume ≤ ENNReal.ofReal C) (x : E3) : ‖F x‖ ≤ C := by
  have ha : ∀ᵐ y ∂(volume : Measure E3), ‖F y‖ ≤ C := by
    filter_upwards [enorm_ae_le_eLpNormEssSup F volume] with y hy
    exact (ENNReal.ofReal_le_ofReal_iff hC).1 (by simpa only [ofReal_norm] using hy.trans H)
  have hd := (volume : Measure E3).dense_of_ae ha
  have hc : IsClosed {y : E3 | ‖F y‖ ≤ C} := isClosed_Iic.preimage hF.norm
  have hmem : x ∈ closure {y : E3 | ‖F y‖ ≤ C} := by rw [hd.closure_eq]; trivial
  exact closure_minimal (subset_refl _) hc hmem

noncomputable def wt (s r : ℝ) : ℝ := (1 + r ^ 2) ^ s
lemma wt_pos (s r : ℝ) : 0 < wt s r := by unfold wt; positivity
lemma wt_add (a b r : ℝ) : wt (a + b) r = wt a r * wt b r := Real.rpow_add (by positivity) _ _
@[simp] lemma wt_zero (r : ℝ) : wt 0 r = 1 := Real.rpow_zero _
lemma wt_neg_mul (s r : ℝ) : wt s r * wt (-s) r = 1 := by rw [← wt_add, add_neg_cancel, wt_zero]
lemma wt_meas (s : ℝ) : Measurable (fun x : E3 => wt s ‖x‖) := by unfold wt; fun_prop
lemma rpow_sq (a r : ℝ) (hr : 0 ≤ r) : (r ^ a) ^ 2 = r ^ (2*a) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hr, mul_comm a]

lemma compare_wt (s r u : ℝ) (hu : 0 < u)
    (h1 : u ≤ 1 + r ^ 2) (h2 : 1 + r ^ 2 ≤ 2 * u) :
    wt s r ≤ 2 ^ |s| * u ^ s ∧ u ^ s ≤ 2 ^ |s| * wt s r := by
  have hC : (1 : ℝ) ≤ 2 ^ |s| := Real.one_le_rpow (by norm_num) (abs_nonneg _)
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs]
    refine ⟨?_, ?_⟩
    · unfold wt
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hu.le]
      exact Real.rpow_le_rpow (by positivity) h2 hs
    · exact (Real.rpow_le_rpow hu.le h1 hs).trans (le_mul_of_one_le_left (wt_pos _ _).le (by simpa [abs_of_nonneg hs] using hC))
  · have hs' : s ≤ 0 := le_of_not_ge hs
    refine ⟨?_, ?_⟩
    · exact (Real.rpow_le_rpow_of_nonpos hu h1 hs').trans (le_mul_of_one_le_left (by positivity) hC)
    · have H := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + r ^ 2) h2 hs'
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hu.le] at H
      rw [abs_of_neg (lt_of_not_ge hs), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
        inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ s)]
      simpa [wt, mul_comm] using H

lemma compare_pow (s b : ℝ) (S : Set ℝ) (hS : MeasurableSet S) (u : ℝ → ℝ) (c : ℝ)
    (h : ∀ r ∈ S, 0 < r ∧ 0 < u r ∧ u r ≤ 1 + r ^ 2 ∧ 1 + r ^ 2 ≤ 2 * u r ∧
      r ^ b * u r ^ s = r ^ c) :
    IntegrableOn (fun r : ℝ => r ^ b * wt s r) S ↔ IntegrableOn (fun r : ℝ => r ^ c) S := by
  have hmf : Measurable (fun r : ℝ => r ^ b * wt s r) := by unfold wt; fun_prop
  have hmg : Measurable (fun r : ℝ => r ^ c) := by fun_prop
  constructor
  · intro H
    refine (H.const_mul (2 ^ |s|)).mono' hmg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS] with r hr
    obtain ⟨hp, hu, h1, h2, heq⟩ := h r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp.le _), ← heq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (compare_wt s r (u r) hu h1 h2).2 (Real.rpow_nonneg hp.le _)
  · intro H
    refine (H.const_mul (2 ^ |s|)).mono' hmf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS] with r hr
    obtain ⟨hp, hu, h1, h2, heq⟩ := h r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (wt_pos _ _).le), ← heq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (compare_wt s r (u r) hu h1 h2).1 (Real.rpow_nonneg hp.le _)

lemma criterion1 (b s : ℝ) : IntegrableOn (fun r : ℝ => r ^ b * wt s r) (Ioi 0) ↔
    -1 < b ∧ b + 2 * s < -1 := by
  have hsplit : (volume : Measure ℝ).restrict (Ioi 0) = volume.restrict (Ioo 0 1 ∪ Ioi 1) := by
    apply Measure.restrict_congr_set
    have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hae] with x hx
    apply propext
    change (0 < x ↔ (0 < x ∧ x < 1) ∨ 1 < x)
    constructor <;> intro h
    · rcases lt_or_gt_of_ne hx with hl|hg
      · exact Or.inl ⟨h, hl⟩
      · exact Or.inr hg
    · rcases h with h|h
      · exact h.1
      · linarith
  have hsml := compare_pow s b (Ioo 0 1) measurableSet_Ioo (fun _ => 1) b (by
    intro r hr
    refine ⟨hr.1, zero_lt_one, by linarith [sq_nonneg r], ?_, by simp⟩
    nlinarith [hr.1, hr.2])
  have hbig := compare_pow s b (Ioi 1) measurableSet_Ioi (fun r => r ^ 2) (b + 2 * s) (by
    intro r hr
    have hp : 0 < r := zero_lt_one.trans hr
    refine ⟨hp, by positivity, by linarith, ?_, ?_⟩
    · nlinarith [show 1 < r from hr]
    · rw [← Real.rpow_two r, ← Real.rpow_mul hp.le, ← Real.rpow_add hp])
  change Integrable _ ((volume : Measure ℝ).restrict (Ioi 0)) ↔ _
  rw [hsplit]
  change IntegrableOn _ (Ioo (0:ℝ) 1 ∪ Ioi 1) volume ↔ _
  rw [integrableOn_union, hsml, hbig, intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one,
      integrableOn_Ioi_rpow_iff zero_lt_one]

lemma criterion (a s : ℝ) : Integrable (fun x : E3 => ‖x‖ ^ (2*a) * wt (-s) ‖x‖) ↔
    -3 / 2 < a ∧ a + 3 / 2 < s := by
  have h := integrable_fun_norm_addHaar (volume : Measure E3) (f := fun r => r ^ (2*a) * wt (-s) r)
  rw [e3dim] at h
  rw [h, integrableOn_congr_fun (g := fun r : ℝ => r ^ (2 + 2*a) * wt (-s) r) _ measurableSet_Ioi, criterion1]
  · constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · intro r hr
    change r ^ 2 * (r ^ (2*a) * wt (-s) r) = _
    rw [← mul_assoc, ← Real.rpow_two r, ← Real.rpow_add hr]

lemma energy_integrable (s : ℝ) (f : SchwartzMap E3 ℂ) :
    Integrable (fun x : E3 => wt s ‖x‖ * ‖f x‖ ^ 2) := by
  obtain ⟨m, hm⟩ := exists_nat_gt s
  obtain ⟨C, hc, hC⟩ := f.decay 0 0
  have hb (x : E3) : ‖f x‖ ≤ C := by simpa using hC x
  refine ((f.integrable.norm.add (f.integrable_pow_mul volume (2*m))).const_mul (2 ^ m * C)).mono'
    ((wt_meas s).mul ((f.continuous.norm.pow 2).measurable)).aestronglyMeasurable ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wt_pos _ _).le (sq_nonneg _))]
  have H : wt s ‖x‖ ≤ (1 + ‖x‖ ^ 2) ^ m := by
    have H1 : (1:ℝ) ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
    unfold wt
    rw [← Real.rpow_natCast (1 + ‖x‖ ^ (2:ℕ)) m]
    exact Real.rpow_le_rpow_of_exponent_le H1 hm.le
  have M : (1 + ‖x‖ ^ 2) ^ m ≤ 2 ^ m * (1 + ‖x‖ ^ (2*m)) := by
    by_cases h : ‖x‖ ≤ 1
    · have k : 1 + ‖x‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg x]
      exact (pow_le_pow_left₀ (by positivity) k _).trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
    · have k : 1 + ‖x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      apply (pow_le_pow_left₀ (by positivity) k _).trans
      rw [mul_pow, ← pow_mul]
      gcongr
      linarith
  calc
    _ ≤ (2 ^ m * (1 + ‖x‖ ^ (2*m))) * (C * ‖f x‖) :=
      mul_le_mul (H.trans M) (by rw [sq]; exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)) (by positivity) (by positivity)
    _ = _ := by simp only [Pi.add_apply]; ring

lemma aux_cs (S T : E3 → ℝ) (hmS : Measurable S) (hmT : Measurable T) (hpS : ∀ x, 0 ≤ S x)
    (hpT : ∀ x, 0 ≤ T x) (hS : Integrable (fun x => S x ^ 2)) (hT : Integrable (fun x => T x ^ 2)) :
    (∫ x, S x * T x) ≤ Real.sqrt (∫ x, S x ^ 2) * Real.sqrt (∫ x, T x ^ 2) := by
  have hs := (memLp_two_iff_integrable_sq hmS.aestronglyMeasurable).2 hS
  have ht := (memLp_two_iff_integrable_sq hmT.aestronglyMeasurable).2 hT
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) (by constructor <;> norm_num)
    (ae_of_all _ hpS) (ae_of_all _ hpT) (by simpa using hs) (by simpa using ht)
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using h

lemma suff_bound (a s : ℝ) (g : SchwartzMap E3 ℂ)
    (h : Integrable (fun x : E3 => ‖x‖ ^ (2*a) * wt (-s) ‖x‖)) :
    ‖∫ x : E3, ((‖x‖ ^ a : ℝ) : ℂ) * g x‖ ≤
      Real.sqrt (∫ x : E3, ‖x‖ ^ (2*a) * wt (-s) ‖x‖) * Real.sqrt (∫ x : E3, wt s ‖x‖ * ‖g x‖ ^ 2) := by
  let S (x : E3) := ‖x‖ ^ a * wt (-s/2) ‖x‖
  let T (x : E3) := wt (s/2) ‖x‖ * ‖g x‖
  have hs (x : E3) : S x ^ 2 = ‖x‖ ^ (2*a) * wt (-s) ‖x‖ := by
    dsimp [S]
    rw [mul_pow, rpow_sq a _ (norm_nonneg _), sq (wt _ _), ← wt_add, show -s/2 + -s/2 = -s by ring]
  have ht (x : E3) : T x ^ 2 = wt s ‖x‖ * ‖g x‖ ^ 2 := by
    dsimp [T]
    rw [mul_pow, sq (wt _ _), ← wt_add, show s/2 + s/2 = s by ring]
  have hm : Measurable (fun x : E3 => ‖x‖ ^ a) := by fun_prop
  have H := aux_cs S T (hm.mul (wt_meas _)) ((wt_meas _).mul g.continuous.norm.measurable)
    (fun x => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (wt_pos _ _).le)
    (fun x => mul_nonneg (wt_pos _ _).le (norm_nonneg _)) (by simpa only [hs] using h)
    (by simpa only [ht] using energy_integrable s g)
  simp only [hs, ht] at H
  refine (norm_integral_le_integral_norm _).trans ?_
  have hx (x : E3) : ‖((‖x‖ ^ a : ℝ) : ℂ) * g x‖ = S x * T x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    dsimp [S,T]
    rw [← mul_assoc, mul_assoc (‖x‖ ^ a), ← wt_add, show -s/2+s/2=0 by ring, wt_zero, mul_one]
  simpa only [hx] using H

noncomputable def cutoff (n : ℕ) : ContDiffBump (0 : E3) :=
  ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩

noncomputable def testFun (a s : ℝ) (n : ℕ) (x : E3) : ℝ :=
  cutoff n x * ((‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (a / 2) * wt (-s) ‖x‖)

noncomputable def testSchwartz (a s : ℝ) (n : ℕ) : SchwartzMap E3 ℂ := by
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun x : E3 => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E3 => (‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (a / 2)) :=
    (hsq.add contDiff_const).rpow contDiff_const (fun x => by positivity)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E3 => wt (-s) ‖x‖) :=
    (contDiff_const.add hsq).rpow contDiff_const (fun x => by positivity)
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (testFun a s n) := (cutoff n).contDiff.mul (h1.mul h2)
  have hc : HasCompactSupport (fun x : E3 => (testFun a s n x : ℂ)) := by
    refine (cutoff n).hasCompactSupport.mono ?_
    intro x hx hx'
    exact hx (by simp [testFun, hx'])
  exact hc.toSchwartzMap (Complex.ofRealLI.toContinuousLinearMap.contDiff.comp h3)

@[simp] lemma testCoe (a s : ℝ) (n : ℕ) (x : E3) : testSchwartz a s n x = (testFun a s n x : ℂ) := rfl

lemma test_nonneg (a s : ℝ) (n : ℕ) (x : E3) : 0 ≤ testFun a s n x := by
  unfold testFun
  exact mul_nonneg ((cutoff n).nonneg) (mul_nonneg (by positivity) (wt_pos _ _).le)

lemma test_le (a s : ℝ) (ha : a ≤ 0) (n : ℕ) (x : E3) (hx : x ≠ 0) :
    testFun a s n x ≤ ‖x‖ ^ a * wt (-s) ‖x‖ := by
  have hp := norm_pos_iff.mpr hx
  have H := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hp)
    (le_add_of_nonneg_right (show 0 ≤ ((n : ℝ) + 1)⁻¹ by positivity)) (show a/2 ≤ 0 by linarith)
  rw [← Real.rpow_two ‖x‖, ← Real.rpow_mul hp.le, show 2 * (a / 2) = a by ring] at H
  simp only [Real.rpow_two] at H
  unfold testFun
  exact (mul_le_of_le_one_left (mul_nonneg (by positivity) (wt_pos _ _).le) ((cutoff n).le_one)).trans
    (mul_le_mul_of_nonneg_right H (wt_pos _ _).le)

lemma test_tendsto (a s : ℝ) (x : E3) (hx : x ≠ 0) :
    Tendsto (fun n => testFun a s n x) atTop (𝓝 (‖x‖ ^ a * wt (-s) ‖x‖)) := by
  have hp := norm_pos_iff.mpr hx
  have hb : (fun n => cutoff n x) =ᶠ[atTop] fun _ => (1:ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    apply (cutoff n).one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖x‖ ≤ (n:ℝ) + 1
    have : (N:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  have hs : Tendsto (fun n : ℕ => ‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (‖x‖ ^ 2)) := by
    simpa using tendsto_const_nhds.add hinv
  have hr := (Real.continuousAt_rpow_const (‖x‖ ^ 2) (a/2) (Or.inl (sq_pos_of_pos hp).ne')).tendsto.comp hs
  have hE : (‖x‖ ^ 2) ^ (a / 2) = ‖x‖ ^ a := by
    rw [← Real.rpow_two ‖x‖, ← Real.rpow_mul hp.le, show 2 * (a / 2) = a by ring]
  rw [hE] at hr
  simpa only [testFun, one_mul, Function.comp_apply] using (tendsto_const_nhds.congr' hb.symm).mul (hr.mul_const (wt (-s) ‖x‖))

lemma necessary (a s D : ℝ) (ha : -3 < a) (ha' : a ≤ 0) (hD : 0 < D)
    (H : ∀ g : SchwartzMap E3 ℂ, ‖∫ x : E3, ((‖x‖ ^ a : ℝ) : ℂ) * g x‖ ≤
      D * Real.sqrt (∫ x : E3, wt s ‖x‖ * ‖g x‖ ^ 2)) :
    Integrable (fun x : E3 => ‖x‖ ^ (2*a) * wt (-s) ‖x‖) := by
  let F (n : ℕ) (x : E3) := ‖x‖ ^ a * testFun a s n x
  have hfn (n : ℕ) (x : E3) : 0 ≤ F n x := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (test_nonneg a s n x)
  have hfi (n : ℕ) : Integrable (F n) := by
    refine (local_pair a ha ha' (testSchwartz a s n)).norm.congr ?_
    filter_upwards with x
    change ‖((‖x‖ ^ a : ℝ) : ℂ) * testSchwartz a s n x‖ = F n x
    rw [testCoe, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (hfn n x)
  have hbound (n : ℕ) : (∫ x : E3, F n x) ≤ D ^ 2 := by
    let g := testSchwartz a s n
    have hgg (x : E3) : ‖g x‖ = testFun a s n x := by simp [g, abs_of_nonneg (test_nonneg a s n x)]
    have hC (x : E3) : ((‖x‖ ^ a : ℝ) : ℂ) * g x = (F n x : ℂ) := by simp [g, F]
    have hn : 0 ≤ ∫ x : E3, F n x := integral_nonneg (hfn n)
    have hh := H g
    simp only [hC, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn] at hh
    have hle : (∫ x : E3, wt s ‖x‖ * ‖g x‖ ^ 2) ≤ ∫ x : E3, F n x := by
      refine integral_mono_ae (energy_integrable s g) (hfi n) ?_
      filter_upwards [ae_ne0] with x hx
      rw [hgg, sq]
      change wt s ‖x‖ * (testFun a s n x * testFun a s n x) ≤ ‖x‖ ^ a * testFun a s n x
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (test_nonneg _ _ _ _)
      calc
        _ ≤ wt s ‖x‖ * (‖x‖ ^ a * wt (-s) ‖x‖) := mul_le_mul_of_nonneg_left (test_le a s ha' n x hx) (wt_pos _ _).le
        _ = _ := by rw [mul_left_comm, wt_neg_mul, mul_one]
    have ht := hh.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hD.le)
    have hs := Real.sq_sqrt hn
    have hs' := Real.sqrt_nonneg (∫ x : E3, F n x)
    have Hsq : Real.sqrt (∫ x : E3, F n x) ≤ D := by
      by_contra! hc
      nlinarith [mul_pos (sub_pos.mpr hc) (lt_trans hD hc)]
    nlinarith [pow_le_pow_left₀ hs' Hsq 2]
  let G (x : E3) := ‖x‖ ^ (2*a) * wt (-s) ‖x‖
  have hg (x : E3) : 0 ≤ G x := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (wt_pos _ _).le
  have hgm : Measurable G := by dsimp [G, wt]; fun_prop
  refine ⟨hgm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hg)).2 ?_⟩
  have HA : (fun x : E3 => ENNReal.ofReal (G x)) =ᵐ[volume]
      fun x => liminf (fun n => ENNReal.ofReal (F n x)) atTop := by
    filter_upwards [ae_ne0] with x hx
    have h := (test_tendsto a s x hx).const_mul (‖x‖ ^ a)
    rw [← mul_assoc, ← sq, rpow_sq a _ (norm_nonneg _)] at h
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h).liminf_eq.symm
  rw [lintegral_congr_ae HA]
  have hFm (n : ℕ) : Measurable (fun x : E3 => ENNReal.ofReal (F n x)) := by
    have hc : Measurable (cutoff n : E3 → ℝ) := (cutoff n).continuous.measurable
    dsimp [F, testFun, wt]
    fun_prop
  have hf := lintegral_liminf_le (μ := (volume : Measure E3)) (u := atTop) hFm
  refine hf.trans_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := D ^ 2)))
  apply liminf_le_of_frequently_le
  · exact (Eventually.of_forall (fun n => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hfi n) (ae_of_all _ (hfn n))]
      exact ENNReal.ofReal_le_ofReal (hbound n))).frequently
  · exact ⟨⊥, Eventually.of_forall fun _ => bot_le⟩

lemma freq_necessary (ν s C : ℝ) (hν : 0 < ν) (hν' : ν < 3)
    (h : ∀ f : SchwartzMap E3 ℂ, ‖rieszIntegral ν f 0‖ ≤ C * sobolevNorm s f)
    (g : SchwartzMap E3 ℂ) : ‖∫ x : E3, ((‖x‖ ^ (ν-3) : ℝ) : ℂ) * g x‖ ≤
      (C / rconst ν) * Real.sqrt (∫ x : E3, wt s ‖x‖ * ‖g x‖ ^ 2) := by
  have hr := rconst_pos ν hν hν'
  have hh := h (𝓕⁻ g)
  rw [at_zero ν hν hν', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at hh
  have hfg : 𝓕 ((𝓕⁻ g : SchwartzMap E3 ℂ) : E3 → ℂ) = (g : E3 → ℂ) := by
    rw [← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
  unfold sobolevNorm at hh
  rw [hfg] at hh
  rw [div_mul_eq_mul_div, le_div_iff₀ hr, mul_comm]
  exact hh

lemma freq_sufficient (ν s : ℝ) (hν : 0 < ν) (hν' : ν < 3)
    (hk : Integrable (fun x : E3 => ‖x‖ ^ (2*(ν-3)) * wt (-s) ‖x‖))
    (f : SchwartzMap E3 ℂ) (v : E3) :
    ‖rieszIntegral ν f v‖ ≤ (rconst ν * Real.sqrt (∫ x : E3, ‖x‖ ^ (2*(ν-3)) * wt (-s) ‖x‖)) * sobolevNorm s f := by
  have hr := rconst_pos ν hν hν'
  rw [transInt, at_zero ν hν hν', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr.le
  have hh := suff_bound (ν-3) s (𝓕 (transF v f)) hk
  simp only [SchwartzMap.fourier_coe, trans_fourier, Circle.norm_smul] at hh ⊢
  exact hh

end OMA.S_mo_323465

open OMA.S_mo_323465

theorem OMA.solution : type_of% @OMA.S_mo_323465.main := by
  intro ν s hν hν'
  have hr := rconst_pos ν hν hν'
  constructor
  · rintro ⟨C, hC, H⟩
    have hPt (f : SchwartzMap E3 ℂ) : ‖rieszIntegral ν f 0‖ ≤ C * sobolevNorm s f :=
      to_pointwise _ (fourier_riesz_cont ν hν hν' f) _ (mul_nonneg hC.le (Real.sqrt_nonneg _)) (H f) 0
    have hk := necessary (ν-3) s (C / rconst ν) (by linarith) (by linarith) (div_pos hC hr)
      (freq_necessary ν s C hν hν' hPt)
    obtain ⟨h₁,h₂⟩ := (criterion (ν-3) s).1 hk
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    have hk := (criterion (ν-3) s).2 ⟨by linarith, by linarith⟩
    let K := rconst ν * Real.sqrt (∫ x : E3, ‖x‖ ^ (2*(ν-3)) * wt (-s) ‖x‖)
    have hK : 0 ≤ K := mul_nonneg hr.le (Real.sqrt_nonneg _)
    refine ⟨K + 1, by linarith, fun f => eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun v => ?_)⟩
    exact (freq_sufficient ν s hν hν' hk f v).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
