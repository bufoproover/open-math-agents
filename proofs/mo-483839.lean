import OMAStatements.S_mo_483839

open Set MeasureTheory Complex
open scoped FourierTransform

namespace OMA.Mo483839

noncomputable def ft (f : ℝ → ℂ) (x : ℝ) : ℂ := 𝓕 f (x / (2 * Real.pi))
noncomputable def pulse (t : ℝ) : ℝ := Real.exp (-4 * |t|)
noncomputable def c : ℝ := Real.exp 4 + Real.exp (-4)
noncomputable def h (t : ℝ) : ℝ := c * pulse t - (pulse (t - 1) + pulse (t + 1))
noncomputable def k (t : ℝ) : ℝ := h t - (h (t - 16) + h (t + 16)) / 128

lemma ft_eq (f : ℝ → ℂ) (x : ℝ) :
    ft f x = ∫ t : ℝ, Complex.exp (-(x : ℂ) * I * (t : ℂ)) * f t := by
  rw [ft, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext t
  rw [smul_eq_mul]
  congr 2
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

lemma ft_pos (f : ℝ → ℂ) (x : ℝ) :
    (∫ t : ℝ, Complex.exp ((x*t : ℝ) * I) * f t) = ft f (-x) := by
  rw [ft_eq]
  congr 1
  funext t
  push_cast
  ring_nf

lemma ft_zero (f : ℝ → ℝ) : ft (fun t => (f t : ℂ)) 0 = ((∫ t, f t) : ℝ) := by
  simp only [ft_eq, ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul]
  exact integral_complex_ofReal

lemma fshift (f : ℝ → ℂ) (b x : ℝ) :
    ft (fun t => f (t - b)) x = Complex.exp (-(x : ℂ) * I * (b : ℂ)) * ft f x := by
  rw [ft_eq, ft_eq, ← integral_const_mul]
  let g : ℝ → ℂ := fun t => Complex.exp (-(x : ℂ) * I * (b : ℂ)) * (Complex.exp (-(x : ℂ) * I * (t : ℂ)) * f t)
  calc
    _ = ∫ t : ℝ, g (t - b) := by
      congr 1
      funext t
      dsimp [g]
      rw [← mul_assoc, ← Complex.exp_add]
      push_cast
      congr 2
      ring
    _ = ∫ t : ℝ, g t := integral_sub_right_eq_self g b

lemma pulse_kernel (x : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (-(x : ℂ) * I * (t : ℂ)) * (pulse t : ℂ)) ∧
      ft (fun t => (pulse t : ℂ)) x = (8 / (16 + x ^ 2) : ℝ) := by
  let a : ℂ := -4 - (x : ℂ) * I
  let b : ℂ := 4 - (x : ℂ) * I
  let f : ℝ → ℂ := fun t => Complex.exp (-(x : ℂ) * I * (t : ℂ)) * (pulse t : ℂ)
  have ha : a.re < 0 := by simp [a, Complex.sub_re, Complex.mul_re]
  have hb : 0 < b.re := by simp [b, Complex.sub_re, Complex.mul_re]
  have hpos : EqOn f (fun t => Complex.exp (a * (t : ℂ))) (Ioi 0) := by
    intro t ht
    have ht' : 0 ≤ t := (mem_Ioi.mp ht).le
    simp only [f, pulse, abs_of_nonneg ht', Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    dsimp [a]
    ring
  have hneg : EqOn f (fun t => Complex.exp (b * (t : ℂ))) (Iic 0) := by
    intro t ht
    simp only [f, pulse, abs_of_nonpos (mem_Iic.mp ht), Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    dsimp [b]
    ring
  have hposi : IntegrableOn f (Ioi 0) := (integrableOn_exp_mul_complex_Ioi ha 0).congr_fun hpos.symm measurableSet_Ioi
  have hnegi : IntegrableOn f (Iic 0) := (integrableOn_exp_mul_complex_Iic hb 0).congr_fun hneg.symm measurableSet_Iic
  have hi : Integrable f := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hnegi.union hposi
  refine ⟨hi, ?_⟩
  rw [ft_eq]
  change (∫ t, f t) = _
  rw [← integral_add_compl measurableSet_Iic hi, compl_Iic,
    setIntegral_congr_fun measurableSet_Iic hneg, setIntegral_congr_fun measurableSet_Ioi hpos,
    integral_exp_mul_complex_Iic hb, integral_exp_mul_complex_Ioi ha]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  have haz : a ≠ 0 := by intro e; simp [e] at ha
  have hbz : b ≠ 0 := by intro e; simp [e] at hb
  have hz : (16 : ℂ) + (x : ℂ)^2 ≠ 0 := by
    exact_mod_cast (show (16 : ℝ) + x^2 ≠ 0 by positivity)
  push_cast
  field_simp
  dsimp [a, b]
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

lemma intker {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (-(x : ℂ) * I * (t : ℂ)) * f t) := by
  refine hf.norm.mono' ((by fun_prop : Continuous (fun t : ℝ => Complex.exp (-(x : ℂ) * I * (t : ℂ)))).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with t
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma iShift {f : ℝ → ℂ} (hf : Integrable f) (d : ℝ) : Integrable (fun t => f (t - d)) := by
  simpa only [sub_eq_add_neg, Function.comp_def] using (measurePreserving_add_right (volume : Measure ℝ) (-d)).integrable_comp_of_integrable hf

lemma fcombo {f : ℝ → ℂ} (hf : Integrable f) (a b : ℂ) (d x : ℝ) :
    ft (fun t => a * f t - b * (f (t-d) + f (t+d))) x =
      (a - 2 * b * (Real.cos (d*x) : ℂ)) * ft f x := by
  let E : ℝ → ℂ := fun t => Complex.exp (-(x : ℂ) * I * (t : ℂ))
  have hp : Integrable (fun t => E t * f (t-d)) := intker (iShift hf d) x
  have hm : Integrable (fun t => E t * f (t+d)) := by
    simpa only [sub_neg_eq_add] using intker (iShift hf (-d)) x
  have hpm : Integrable (fun t => E t * f (t-d) + E t * f (t+d)) := hp.add hm
  have heq (t : ℝ) : E t * (a * f t - b * (f (t-d) + f (t+d))) =
      a * (E t * f t) - b * (E t * f (t-d) + E t * f (t+d)) := by ring
  rw [ft_eq]
  change (∫ t, E t * (a * f t - b * (f (t-d) + f (t+d)))) = _
  simp_rw [heq]
  have hi : Integrable (fun t => a * (E t * f t)) := (intker hf x).const_mul a
  rw [integral_sub hi (hpm.const_mul b), integral_const_mul, integral_const_mul, integral_add hp hm]
  simp only [E, ← ft_eq]
  rw [fshift, show (fun t => f (t+d)) = (fun t => f (t - (-d))) by simp, fshift]
  have h₁ : -(x : ℂ) * I * (d : ℂ) = -(↑(d*x) * I) := by push_cast; ring
  have h₂ : -(x : ℂ) * I * ((-d : ℝ) : ℂ) = ↑(d*x) * I := by push_cast; ring
  rw [h₁, h₂, ← add_mul, Complex.ofReal_cos, Complex.cos, neg_mul]
  ring

lemma hc : 9 ≤ c := by
  have he : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have he4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  rw [c, he4]
  nlinarith [Real.exp_pos (-4), mul_le_mul he he (by norm_num) (by positivity : 0 ≤ Real.exp 2)]

lemma h_even (t : ℝ) : h (-t) = h t := by
  unfold h pulse
  rw [show -t - 1 = -(t + 1) by ring, show -t + 1 = -(t - 1) by ring]
  simp only [abs_neg]
  ring

lemma h_out (t : ℝ) (ht : t ∉ Icc (-1 : ℝ) 1) : h t = 0 := by
  have hp (s : ℝ) (hs : 1 ≤ s) : h s = 0 := by
    unfold h c pulse
    rw [abs_of_nonneg (by linarith : 0 ≤ s), abs_of_nonneg (by linarith : 0 ≤ s-1), abs_of_nonneg (by linarith : 0 ≤ s+1)]
    rw [add_mul, ← Real.exp_add, ← Real.exp_add]
    rw [show (4 : ℝ) + -4*s = -4 * (s-1) by ring, show (-4 : ℝ) + -4*s = -4 * (s+1) by ring, sub_self]
  by_cases hp' : 1 ≤ t
  · exact hp t hp'
  · rw [← h_even]
    apply hp
    by_contra! hn
    exact ht ⟨by linarith, le_of_not_ge hp'⟩

lemma hn (t : ℝ) : 0 ≤ h t := by
  have hp (s : ℝ) (hs : 0 ≤ s) : 0 ≤ h s := by
    by_cases hi : s ≤ 1
    · unfold h c pulse
      rw [abs_of_nonneg hs, abs_of_nonpos (by linarith : s-1 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ s+1), add_mul, ← Real.exp_add, ← Real.exp_add]
      have e : Real.exp (-4 + -4*s) = Real.exp (-4 * (s+1)) := by congr 1; ring
      rw [e, add_sub_add_right_eq_sub]
      exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
    · rw [h_out s (fun hs' => hi hs'.2)]
  by_cases ht : 0 ≤ t
  · exact hp t ht
  · rw [← h_even]
    exact hp (-t) (by linarith)

lemma kout (t : ℝ) (ht : t ∉ Icc (-17 : ℝ) 17) : k t = 0 := by
  unfold k
  rw [h_out t, h_out (t-16), h_out (t+16)]
  · norm_num
  all_goals
    intro ht'
    obtain ⟨hl, hr⟩ := mem_Icc.mp ht'
    exact ht ⟨by linarith, by linarith⟩

lemma h_cont : Continuous h := by unfold h pulse; fun_prop
lemma k_cont : Continuous k := by unfold k h pulse; fun_prop
lemma h_cs : HasCompactSupport h := HasCompactSupport.intro' isCompact_Icc isClosed_Icc h_out
lemma h_int : Integrable h := h_cont.integrable_of_hasCompactSupport h_cs

lemma neg_mass : (∫ t : ℝ, (1+t^2) * k t) < 0 := by
  have hM : 0 < ∫ t, h t := by
    apply h_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero h_cs hn (x := (0 : ℝ))
    have e : h 0 = c - 2 * Real.exp (-4) := by simp [h, pulse]; ring
    have he := Real.exp_le_exp.mpr (show (-4 : ℝ) ≤ 0 by norm_num)
    rw [Real.exp_zero] at he
    rw [e]
    linarith [hc]
  let w : ℝ → ℝ := fun t => 1+t^2
  have iw (b : ℝ) : Integrable (fun t => w t * h (t-b)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · unfold w h pulse; fun_prop
    · refine HasCompactSupport.intro' (K := Icc (b-1) (b+1)) isCompact_Icc isClosed_Icc ?_
      intro t ht
      rw [h_out, mul_zero]
      intro hh
      obtain ⟨hl, hr⟩ := mem_Icc.mp hh
      exact ht ⟨by linarith, by linarith⟩
  have j (b : ℝ) : Integrable (fun t => w (t+b) * h t) := by
    simpa only [Function.comp_def, add_sub_cancel_right] using
      (measurePreserving_add_right (volume : Measure ℝ) b).integrable_comp_of_integrable (iw b)
  have i0 : Integrable (fun t => w t * h t) := by simpa using iw 0
  have i1 := iw 16
  have i2 := iw (-16)
  simp only [sub_neg_eq_add] at i2
  have it (b : ℝ) : (∫ t, w t * h (t-b)) = ∫ t, w (t+b) * h t := by
    simpa only [add_sub_cancel_right] using (integral_add_right_eq_self (fun t => w t * h (t-b)) b).symm
  have isum : (∫ t, w t * h (t-16)) + (∫ t, w t * h (t+16)) =
      (∫ t, w t * h t) * 2 + 512 * (∫ t, h t) := by
    rw [it 16, show (fun t => w t * h (t+16)) = (fun t => w t * h (t - (-16))) by simp, it (-16)]
    rw [← integral_add (j 16) (j (-16))]
    have e (t : ℝ) : w (t+16) * h t + w (t + -16) * h t = 2 * (w t * h t) + 512 * h t := by unfold w; ring
    simp_rw [e]
    rw [integral_add (i0.const_mul _) (h_int.const_mul _), integral_const_mul, integral_const_mul]
    ring
  have hle : (∫ t, w t * h t) ≤ 2 * (∫ t, h t) := by
    rw [← integral_const_mul]
    apply integral_mono i0 (h_int.const_mul 2)
    intro t
    change w t * h t ≤ 2 * h t
    by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · apply mul_le_mul_of_nonneg_right _ (hn t)
      obtain ⟨hl, hr⟩ := mem_Icc.mp ht
      dsimp [w]
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ t+1 by linarith)]
    · rw [h_out t ht]; simp
  change (∫ t, w t * k t) < 0
  have e (t : ℝ) : w t * k t = w t * h t - (128 : ℝ)⁻¹ * (w t * h (t-16) + w t * h (t+16)) := by unfold k; ring
  simp_rw [e]
  have ip : Integrable (fun t => w t * h (t-16) + w t * h (t+16)) := i1.add i2
  rw [integral_sub i0 (ip.const_mul _), integral_const_mul, integral_add i1 i2, isum]
  linarith

noncomputable def u (x : ℝ) : ℝ := 1 - Real.cos (16*x) / 64
noncomputable def v (x : ℝ) : ℝ := c - 2 * Real.cos x
noncomputable def w (x : ℝ) : ℝ := 8 / (16+x^2)
noncomputable def U (x : ℝ) : ℝ := Real.sin (16*x) / 4
noncomputable def V (x : ℝ) : ℝ := 2 * Real.sin x
noncomputable def W (x : ℝ) : ℝ := -(8 * (2*x)) / (16+x^2)^2
noncomputable def spec (x : ℝ) : ℝ := u x * v x * w x
noncomputable def spe' (x : ℝ) : ℝ := (U x * v x + u x * V x) * w x + u x * v x * W x

lemma h_spectrum (x : ℝ) : ft (fun t => (h t : ℂ)) x = ((v x * w x : ℝ) : ℂ) := by
  have hi : Integrable (fun t => (pulse t : ℂ)) := by simpa using (pulse_kernel 0).1
  have e : (fun t => (h t : ℂ)) = (fun t => (c : ℂ) * (pulse t : ℂ) - 1 * ((pulse (t-1) : ℂ) + (pulse (t+1) : ℂ))) := by
    funext t
    simp [h]
  rw [e, fcombo hi, (pulse_kernel x).2]
  simp [v, w]

lemma k_spectrum (x : ℝ) : ft (fun t => (k t : ℂ)) x = (spec x : ℂ) := by
  have hi : Integrable (fun t => (h t : ℂ)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact Complex.continuous_ofReal.comp h_cont
    · refine HasCompactSupport.intro' (K := Icc (-1 : ℝ) 1) isCompact_Icc isClosed_Icc ?_
      intro t ht
      simp [h_out t ht]
  have e : (fun t => (k t : ℂ)) = (fun t => 1 * (h t : ℂ) - (128 : ℂ)⁻¹ * ((h (t-16) : ℂ) + (h (t+16) : ℂ))) := by
    funext t
    push_cast [k]
    ring
  rw [e, fcombo hi, h_spectrum]
  simp only [spec, u, ofReal_mul, ofReal_sub, ofReal_one, ofReal_div, ofReal_ofNat]
  ring

lemma spec_der (x : ℝ) : HasDerivAt spec (spe' x) x := by
  have hu : HasDerivAt u (U x) x := by
    have hlin : HasDerivAt (fun y : ℝ => 16*y) 16 x := by simpa using (hasDerivAt_id x).const_mul 16
    have h1 := (hasDerivAt_const x (1 : ℝ)).sub (hlin.cos.div_const 64)
    convert h1 using 2 <;> try rfl
    unfold U
    ring
  have hv : HasDerivAt v (V x) x := by
    have h1 := (hasDerivAt_const x c).sub ((Real.hasDerivAt_cos x).const_mul 2)
    convert h1 using 2 <;> try rfl
    unfold V
    ring
  have hw : HasDerivAt w (W x) x := by
    have hq : HasDerivAt (fun y : ℝ => 16 + y^2) (2*x) x := by
      have h1 := ((hasDerivAt_id x).pow 2).const_add (16 : ℝ)
      have e : ((2 : ℕ) : ℝ) * id x ^ (2 - 1 : ℕ) * 1 = 2*x := by norm_num
      rw [e] at h1
      exact h1
    have h1 := (hasDerivAt_const x (8 : ℝ)).div hq (by positivity)
    convert h1 using 2 <;> try rfl
    unfold W
    ring
  exact (hu.mul hv).mul hw

lemma spec_ge (x : ℝ) : 0 ≤ spec x + spe' x := by
  have hu : 0 ≤ u x := by unfold u; linarith [Real.cos_le_one (16*x)]
  have hv : 0 ≤ v x := by unfold v; linarith [Real.cos_le_one x, hc]
  have hw : 0 ≤ w x := by unfold w; positivity
  have hU : -(u x / 3) ≤ U x := by unfold u U; linarith [Real.cos_le_one (16*x), Real.neg_one_le_sin (16*x)]
  have hV : -(v x / 3) ≤ V x := by unfold v V; linarith [Real.cos_le_one x, Real.neg_one_le_sin x, hc]
  have hW : -(w x / 3) ≤ W x := by
    unfold w W
    have hq : 0 < (16 : ℝ) + x^2 := by positivity
    apply (le_div_iff₀ (pow_pos hq 2)).mpr
    rw [show -(8 / (16+x^2) / 3) * (16+x^2)^2 = -(8*(16+x^2)/3) by field_simp]
    nlinarith [sq_nonneg (x-3)]
  have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU hv) hw
  have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV hu) hw
  have d := mul_le_mul_of_nonneg_left hW (mul_nonneg hu hv)
  unfold spec spe'
  linarith only [a, b, d]

lemma ft_der {f : ℝ → ℂ} (hf : Integrable f) (hxf : Integrable (fun x : ℝ => x • f x)) (x : ℝ) :
    HasDerivAt (ft f) (ft (fun t => -I * (t : ℂ) * f t) x) x := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hlin : HasDerivAt (fun y : ℝ => y / (2 * Real.pi)) (1 / (2 * Real.pi)) x := by simpa using (hasDerivAt_id x).div_const (2 * Real.pi)
  have h1 := (Real.hasDerivAt_fourier hf hxf (x / (2 * Real.pi))).scomp x hlin
  change HasDerivAt (ft f) ((1 / (2 * Real.pi) : ℝ) • ft (fun t : ℝ => (-2 * (Real.pi : ℂ) * I * (t : ℂ)) • f t) x) x at h1
  rw [ft_eq, real_smul, ← integral_const_mul] at h1
  have e (t : ℝ) : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (cexp (-(x : ℂ) * I * (t : ℂ)) * ((-2 * (Real.pi : ℂ) * I * (t : ℂ)) • f t)) =
      cexp (-(x : ℂ) * I * (t : ℂ)) * (-I * (t : ℂ) * f t) := by
    rw [smul_eq_mul]
    push_cast
    field_simp
  simpa only [e, ft_eq] using h1

lemma construction : ∃ F : ℝ → ℂ,
    Continuous F ∧ HasCompactSupport F ∧ OMA.S_mo_483839.Nice F ∧
      (∀ t : ℝ, ∃ r : ℝ, F t * (1 + I * (t : ℂ)) = (r : ℂ)) ∧
      ¬ OMA.S_mo_483839.Nice (fun t : ℝ => F t * (1 + I * (t : ℂ))) := by
  let K : ℝ → ℂ := fun t => (k t : ℂ)
  let J : ℝ → ℂ := fun t => -I * (t : ℂ) * K t
  let F : ℝ → ℂ := fun t => (1 - I * (t : ℂ)) * K t
  have hs {f : ℝ → ℂ} (hf : ∀ t, t ∉ Icc (-17 : ℝ) 17 → f t = 0) : HasCompactSupport f :=
    HasCompactSupport.intro' isCompact_Icc isClosed_Icc hf
  have hKc : Continuous K := Complex.continuous_ofReal.comp k_cont
  have hKi : Integrable K := hKc.integrable_of_hasCompactSupport (hs (by intro t ht; simp [K, kout t ht]))
  have hJc : Continuous J := by unfold J; fun_prop (disch := exact hKc)
  have hJi : Integrable J := hJc.integrable_of_hasCompactSupport (hs (by intro t ht; simp [J, K, kout t ht]))
  have hti : Integrable (fun t : ℝ => t • K t) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_id.smul hKc
    · exact hs (by intro t ht; simp [K, kout t ht])
  have hd (x : ℝ) : ft J x = (spe' x : ℂ) := by
    have a := ft_der hKi hti x
    have b := (spec_der x).ofReal_comp
    have e : ft K = fun y => (spec y : ℂ) := funext k_spectrum
    rw [← e] at b
    exact a.deriv.symm.trans b.deriv
  have hF (x : ℝ) : ft F x = ((spec x + spe' x : ℝ) : ℂ) := by
    have e (t : ℝ) : F t = K t + J t := by unfold F J; ring
    rw [ft_eq]
    simp_rw [e, mul_add]
    rw [integral_add (intker hKi x) (intker hJi x), ← ft_eq, ← ft_eq, k_spectrum, hd, ofReal_add]
  have hG (t : ℝ) : F t * (1 + I * (t : ℂ)) = (((1+t^2) * k t : ℝ) : ℂ) := by
    push_cast [F, K]
    rw [show (1 - I * (t : ℂ)) * (k t : ℂ) * (1 + I * (t : ℂ)) = (1 - I^2 * (t : ℂ)^2) * (k t : ℂ) by ring, Complex.I_sq]
    ring
  refine ⟨F, ?_, hs (by intro t ht; simp [F, K, kout t ht]), ?_, ?_, ?_⟩
  · unfold F
    fun_prop (disch := exact hKc)
  · intro ξ
    exact ⟨spec (-ξ) + spe' (-ξ), spec_ge (-ξ), (ft_pos F ξ).trans (hF (-ξ))⟩
  · intro t
    exact ⟨_, hG t⟩
  · intro hnice
    obtain ⟨r, hr, he⟩ := hnice 0
    rw [ft_pos, neg_zero] at he
    simp_rw [hG] at he
    rw [ft_zero] at he
    have he' : (∫ t : ℝ, (1+t^2) * k t) = r := by exact_mod_cast he
    linarith [neg_mass]

end OMA.Mo483839

theorem OMA.solution : type_of% @OMA.S_mo_483839.main := by
  exact OMA.Mo483839.construction