import OMAStatements.S_mo_218158

open OMA.S_mo_218158 MeasureTheory Set Filter
open scoped Topology
namespace OMA

lemma mo_om : omega = ⟨-1/2, Real.sqrt 3 / 2⟩ := by
  have h : (2 * (Real.pi : ℂ) * Complex.I / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [omega, h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have ht : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  apply Complex.ext <;> simp [ht, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three] <;> ring

lemma mo_on : ‖omega‖ = 1 := by
  unfold omega
  rw [Complex.norm_exp]
  have h : (2 * (Real.pi : ℂ) * Complex.I / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h]; simp [Complex.mul_re]

lemma mo_om3 : omega ^ 3 = 1 := by
  rw [omega, ← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 3) = 2 * (Real.pi : ℂ) * Complex.I := by norm_num; ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma mo_coeff (t : ℝ) (n : ℕ) : Real.rpow ((n+1 : ℕ) : ℝ) t = ((n : ℝ)+1)^t := by simp

lemma mo_ps (t : ℝ) (ht : 1 < t) : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ t)⁻¹) := by
  simpa [Nat.cast_add] using (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 ht)

lemma mo_int (t : ℝ) (ht : 0 < t) (a : ℝ) (ha : 0 < a) :
    ∫ x : ℝ in Ioi 0, x ^ (t-1) * Real.exp (-(a*x)) = (a ^ t)⁻¹ * Real.Gamma t := by
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (t : ℂ)) (by simpa using ht) ha
  have he : (fun x : ℝ => (x : ℂ) ^ ((t : ℂ)-1) * Complex.exp (-(↑a * ↑x))) =ᵐ[volume.restrict (Ioi 0)]
      fun x : ℝ => ((x ^ (t-1) * Real.exp (-(a*x)) : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow (le_of_lt hx)]
  rw [integral_congr_ae he, integral_complex_ofReal, ← Complex.ofReal_one, ← Complex.ofReal_div,
    ← Complex.ofReal_cpow (by positivity), Complex.Gamma_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_inj, one_div, Real.inv_rpow ha.le] at h
  exact h

lemma mo_weight (t : ℝ) (ht : 0 < t) (a : ℝ) (ha : 1 ≤ a) : IntegrableOn
    (fun x : ℝ => x ^ (t-1) * Real.exp (-(a*x))) (Ioi 0) := by
  have h := (Real.GammaIntegral_convergent ht : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (t-1)) (Ioi 0))
  apply h.mono'
  · exact (by fun_prop : Measurable (fun x : ℝ => x ^ (t-1) * Real.exp (-(a*x)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm (Real.exp (-x))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (Real.rpow_nonneg hx'.le _)

noncomputable def mo_K (u : ℝ) : ℂ := omega / (1 - (u : ℂ)*omega)
noncomputable def mo_w (t x : ℝ) : ℝ := x ^ (t-1) * Real.exp (-x)
noncomputable def mo_J (t r x : ℝ) : ℂ := (mo_w t x : ℂ) * mo_K (r * Real.exp (-x))
noncomputable def mo_U (t r : ℝ) : ℂ := polylog t ((r : ℂ)*omega) / (r : ℂ)

lemma mo_Knorm {u : ℝ} (hu : 0 ≤ u) : ‖mo_K u‖ ≤ 1 := by
  rw [mo_K, norm_div, mo_on]
  have h : (1 - (u : ℂ)*omega).re = 1 + u/2 := by simp [mo_om, Complex.sub_re]; ring
  have hh := Complex.re_le_norm (1 - (u : ℂ)*omega)
  rw [h] at hh
  exact div_le_one (by linarith) |>.2 (by linarith)

lemma mo_wpos (t : ℝ) {x : ℝ} (hx : 0 < x) : 0 ≤ mo_w t x := by unfold mo_w; positivity

lemma mo_wint (t : ℝ) (ht : 0 < t) : IntegrableOn (mo_w t) (Ioi 0) := by
  change IntegrableOn (fun x : ℝ => x ^ (t-1) * Real.exp (-x)) (Ioi 0)
  simpa only [one_mul] using mo_weight t ht 1 le_rfl

lemma mo_wi (t : ℝ) (ht : 0 < t) : (∫ x in Ioi (0:ℝ), mo_w t x) = Real.Gamma t := by
  simp only [mo_w]
  simpa using mo_int t ht 1 zero_lt_one

lemma mo_Jint (t r : ℝ) (ht : 1 < t) (hr : 0 ≤ r) : IntegrableOn (mo_J t r) (Ioi 0) := by
  apply (mo_wint t (by linarith)).mono'
  · unfold mo_J mo_K mo_w
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hp := mo_wpos t hx
    rw [mo_J, norm_mul, Complex.norm_of_nonneg hp]
    exact mul_le_of_le_one_right hp (mo_Knorm (by positivity))

lemma mo_repr (t r : ℝ) (ht : 1 < t) (hr : 0 < r) (hR : r ≤ 1) :
    (∫ x in Ioi (0:ℝ), mo_J t r x) = (Real.Gamma t : ℂ) * mo_U t r := by
  let z : ℂ := (r : ℂ)*omega
  let W : ℕ → ℝ → ℝ := fun n x => x ^ (t-1) * Real.exp (-(((n:ℝ)+1)*x))
  let F : ℕ → ℝ → ℂ := fun n x => (omega * z^n) * (W n x : ℂ)
  have hz : ‖z‖ = r := by simp [z, mo_on, abs_of_pos hr]
  have ht' : 0 < t := by linarith
  have hW (n : ℕ) : IntegrableOn (W n) (Ioi 0) := mo_weight t ht' _ (by simp)
  have hF (n : ℕ) : IntegrableOn (F n) (Ioi 0) := ((hW n).ofReal (𝕜 := ℂ)).const_mul _
  have hWi (n : ℕ) : (∫ x in Ioi (0:ℝ), W n x) = (((n : ℝ)+1)^t)⁻¹ * Real.Gamma t :=
    mo_int t ht' _ (by positivity)
  have hFs : Summable (fun n => ∫ x in Ioi (0:ℝ), ‖F n x‖) := by
    apply (mo_ps t ht |>.mul_right (Real.Gamma t)).of_nonneg_of_le
    · intro n; exact integral_nonneg (fun x => norm_nonneg _)
    · intro n
      simp only [F, norm_mul, mo_on, one_mul, norm_pow, hz, Complex.norm_real, Real.norm_eq_abs]
      have he : (∫ x in Ioi (0:ℝ), |W n x|) = ∫ x in Ioi (0:ℝ), W n x := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        exact abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (Real.exp_pos _).le)
      rw [integral_const_mul, he, hWi]
      have hg := Real.Gamma_pos_of_pos ht'
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hr.le hR)
  rw [← integral_congr_ae (show (fun x => ∑' n, F n x) =ᵐ[volume.restrict (Ioi 0)] mo_J t r by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    have hlt : Real.exp (-x) < 1 := by simpa using Real.exp_lt_exp.2 (neg_neg_of_pos hx')
    have hgeo : ‖(Real.exp (-x) : ℂ) * z‖ < 1 := by
      rw [norm_mul, hz, Complex.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le hR).trans_lt hlt
    have he (n : ℕ) : F n x = ((mo_w t x : ℂ)*omega) * ((Real.exp (-x) : ℂ) * z)^n := by
      have hpow : Real.exp (-(((n : ℝ)+1)*x)) = Real.exp (-x) * (Real.exp (-x))^n := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      simp only [F, W, mo_w, hpow, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]
      ring
    simp_rw [he, tsum_mul_left, (hasSum_geometric_of_norm_lt_one hgeo).tsum_eq]
    unfold mo_J mo_K z
    push_cast
    ring), ← integral_tsum_of_summable_integral_norm hF hFs]
  have he (n : ℕ) : (∫ x in Ioi (0:ℝ), F n x) = (Real.Gamma t : ℂ) *
      (z ^ (n+1) / (↑(((n:ℝ)+1)^t) : ℂ)) / (r : ℂ) := by
    rw [show (fun x => F n x) = (fun x => (omega * z^n)*(W n x : ℂ)) by rfl,
      integral_const_mul, integral_complex_ofReal, hWi, Complex.ofReal_mul, Complex.ofReal_inv, pow_succ]
    have hz' : z = (r : ℂ)*omega := rfl
    nth_rw 2 [hz']
    field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne'] <;> ring
  simp_rw [he, tsum_div_const, tsum_mul_left, mo_U, polylog, mo_coeff, mul_div_assoc] <;> rfl

noncomputable def mo_D (u : ℝ) : ℝ := 1+u+u^2
lemma mo_Dpos (u : ℝ) : 0 < mo_D u := by unfold mo_D; nlinarith [sq_nonneg (u+1/2)]

lemma mo_Kform (u : ℝ) : mo_K u = (⟨-1/2-u, Real.sqrt 3/2⟩ : ℂ) / ↑(mo_D u) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hn : (1 - (u : ℂ)*omega) ≠ 0 := by
    intro he
    have h := congrArg (fun z : ℂ => z.re) he
    have hi := congrArg (fun z : ℂ => z.im) he
    simp [mo_om, Complex.sub_re, Complex.sub_im] at h hi
    have hs' := Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3)
    nlinarith
  rw [mo_K, div_eq_div_iff hn (Complex.ofReal_ne_zero.mpr (mo_Dpos u).ne')]
  apply Complex.ext <;> simp only [mo_om, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, mul_zero, zero_mul, sub_zero, zero_add, add_zero, mo_D]
  · linear_combination -(u/4)*hs
  · ring

lemma mo_Kbounds (u : ℝ) (hu : 0 ≤ u) (hU : u ≤ 1) :
    Real.sqrt 3/6 ≤ (mo_K u).im ∧ 0 ≤ (mo_K u).re + Real.sqrt 3*(mo_K u).im ∧
    0 ≤ -Real.sqrt 3*(mo_K u).re-(mo_K u).im := by
  rw [mo_Kform u, Complex.div_ofReal_re, Complex.div_ofReal_im]
  change _ ≤ Real.sqrt 3/2 / mo_D u ∧ 0 ≤ (-1/2-u)/mo_D u + Real.sqrt 3 * (Real.sqrt 3/2 / mo_D u) ∧
    0 ≤ -Real.sqrt 3 * ((-1/2-u)/mo_D u) - Real.sqrt 3/2 / mo_D u
  have hd := mo_Dpos u
  have hs := Real.sqrt_nonneg 3
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hb : mo_D u ≤ 3 := by unfold mo_D; nlinarith [mul_nonneg hu (sub_nonneg.mpr hU)]
  constructor
  · apply (le_div_iff₀ hd).2
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hb)]
  constructor
  · have h : (-1/2-u)/mo_D u + Real.sqrt 3 * (Real.sqrt 3/2 / mo_D u) = (1-u)/mo_D u := by
      field_simp [hd.ne']; nlinarith only [hsq]
    rw [h]; positivity
  · have h : -Real.sqrt 3 * ((-1/2-u)/mo_D u) - Real.sqrt 3/2 / mo_D u = (Real.sqrt 3*u)/mo_D u := by
      field_simp [hd.ne']; ring
    rw [h]; positivity

lemma mo_Kinc {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
  -(mo_K u - mo_K v).im ≤ Real.sqrt 3 * (mo_K u - mo_K v).re ∧
    Real.sqrt 3 * (mo_K u - mo_K v).re ≤ (mo_K u - mo_K v).im := by
  rw [mo_Kform u, mo_Kform v]
  simp only [Complex.sub_im, Complex.sub_re, Complex.div_ofReal_re, Complex.div_ofReal_im]
  let q := (v-u)/(2*mo_D u*mo_D v)
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr huv) (by have := mo_Dpos u; have := mo_Dpos v; positivity)
  have h₁ : Real.sqrt 3 / 2 / mo_D u - Real.sqrt 3 / 2 / mo_D v = Real.sqrt 3 * q * (1+u+v) := by
    dsimp [q]; field_simp [(mo_Dpos u).ne', (mo_Dpos v).ne']; unfold mo_D; ring
  have h₂ : (-1/2-u)/mo_D u - (-1/2-v)/mo_D v = q*(1-u-v-2*u*v) := by
    dsimp [q]; field_simp [(mo_Dpos u).ne', (mo_Dpos v).ne']; unfold mo_D; ring
  rw [h₁, h₂]
  have ha : 0 ≤ Real.sqrt 3 * q := by positivity
  have hp : u*v ≤ 1 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hv)]
  have hp' : 0 ≤ u*v := mul_nonneg hu (hu.trans huv)
  constructor
  · have h := mul_le_mul_of_nonneg_left (show -(1+u+v) ≤ 1-u-v-2*u*v by linarith) ha
    linarith only [h]
  · have h := mul_le_mul_of_nonneg_left (show 1-u-v-2*u*v ≤ 1+u+v by linarith [hu.trans huv]) ha
    linarith only [h]

lemma mo_compint {A : ℝ → ℂ} (hA : IntegrableOn A (Ioi 0)) (a b : ℝ) :
    (∫ x in Ioi (0:ℝ), a*(A x).re + b*(A x).im) =
      a*(∫ x in Ioi (0:ℝ), A x).re + b*(∫ x in Ioi (0:ℝ), A x).im := by
  have hr : IntegrableOn (fun x => a*(A x).re) (Ioi 0) := hA.re.const_mul a
  have hi : IntegrableOn (fun x => b*(A x).im) (Ioi 0) := hA.im.const_mul b
  rw [integral_add hr hi, integral_const_mul, integral_const_mul]
  rw [show (∫ x in Ioi (0:ℝ), (A x).re) = _ from Complex.reCLM.integral_comp_comm hA,
      show (∫ x in Ioi (0:ℝ), (A x).im) = _ from Complex.imCLM.integral_comp_comm hA]
  rfl

lemma mo_transfer {A : ℝ → ℂ} {w : ℝ → ℝ} (hA : IntegrableOn A (Ioi 0))
    (hw : IntegrableOn w (Ioi 0)) {g : ℝ} (hg : 0 < g) {z : ℂ}
    (hwi : (∫ x in Ioi (0:ℝ), w x) = g) (hAi : (∫ x in Ioi (0:ℝ), A x) = (g:ℂ)*z)
    (a b c : ℝ) (h : ∀ x : ℝ, 0 < x → c*w x ≤ a*(A x).re + b*(A x).im) :
    c ≤ a*z.re + b*z.im := by
  have hh : IntegrableOn (fun x => a*(A x).re + b*(A x).im) (Ioi 0) :=
    (hA.re.const_mul a).add (hA.im.const_mul b)
  have hm := integral_mono_ae (hw.const_mul c) hh (by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact h x hx)
  rw [integral_const_mul, hwi, mo_compint hA, hAi, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hm
  apply le_of_mul_le_mul_left _ hg
  nlinarith only [hm]

lemma mo_Ubounds (t : ℝ) (ht : 1 < t) :
    0 < (mo_U t 1).im ∧ -Real.sqrt 3*(mo_U t 1).im ≤ (mo_U t 1).re ∧
    Real.sqrt 3*(mo_U t 1).re ≤ -(mo_U t 1).im := by
  have ht' : 0 < t := by linarith
  have hop := mo_transfer (mo_Jint t 1 ht zero_le_one) (mo_wint t ht')
    (Real.Gamma_pos_of_pos ht') (mo_wi t ht') (mo_repr t 1 ht zero_lt_one le_rfl)
  have hk (x : ℝ) (hx : 0 < x) := mo_Kbounds (Real.exp (-x)) (Real.exp_pos _).le
    (by simpa using Real.exp_le_exp.2 (neg_nonpos.mpr hx.le))
  have h₁ := hop 0 1 (Real.sqrt 3/6) (fun x hx => by
    simp only [mo_J, one_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, zero_mul, zero_add]
    nlinarith only [mul_le_mul_of_nonneg_left (hk x hx).1 (mo_wpos t hx)])
  have h₂ := hop 1 (Real.sqrt 3) 0 (fun x hx => by
    simp only [mo_J, one_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, zero_mul]
    nlinarith only [mul_nonneg (mo_wpos t hx) (hk x hx).2.1])
  have h₃ := hop (-Real.sqrt 3) (-1) 0 (fun x hx => by
    simp only [mo_J, one_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, zero_mul]
    nlinarith only [mul_nonneg (mo_wpos t hx) (hk x hx).2.2])
  exact ⟨by linarith only [h₁, show (0:ℝ) < Real.sqrt 3/6 by positivity],
    by linarith only [h₂], by linarith only [h₃]⟩

lemma mo_Uinc (t r : ℝ) (ht : 1 < t) (hr : 0 < r) (hR : r ≤ 1) :
    -(mo_U t r - mo_U t 1).im ≤ Real.sqrt 3*(mo_U t r - mo_U t 1).re ∧
    Real.sqrt 3*(mo_U t r - mo_U t 1).re ≤ (mo_U t r - mo_U t 1).im := by
  have ht' : 0 < t := by linarith
  have h₁ := mo_Jint t r ht hr.le
  have h₂ := mo_Jint t 1 ht zero_le_one
  have hrep : (∫ x in Ioi (0:ℝ), mo_J t r x - mo_J t 1 x) = (Real.Gamma t:ℂ)*(mo_U t r - mo_U t 1) := by
    rw [integral_sub h₁ h₂, mo_repr t r ht hr hR, mo_repr t 1 ht zero_lt_one le_rfl, mul_sub]
  have hop := mo_transfer (h₁.sub h₂) (mo_wint t ht') (Real.Gamma_pos_of_pos ht') (mo_wi t ht') hrep
  have hk (x : ℝ) (hx : 0 < x) := mo_Kinc (u := r * Real.exp (-x)) (v := Real.exp (-x))
    (by positivity) (mul_le_of_le_one_left (Real.exp_pos _).le hR)
    (by simpa using Real.exp_le_exp.2 (neg_nonpos.mpr hx.le))
  have hcoord (x a b : ℝ) :
      a * ((mo_J t r - mo_J t 1) x).re + b * ((mo_J t r - mo_J t 1) x).im =
      mo_w t x * (a * (mo_K (r * Real.exp (-x)) - mo_K (Real.exp (-x))).re +
      b * (mo_K (r * Real.exp (-x)) - mo_K (Real.exp (-x))).im) := by
    change a * (mo_J t r x - mo_J t 1 x).re + b * (mo_J t r x - mo_J t 1 x).im = _
    simp only [mo_J, one_mul, ← mul_sub, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  have ha := hop (Real.sqrt 3) 1 0 (fun x hx => by
    rw [zero_mul, hcoord]
    exact mul_nonneg (mo_wpos t hx) (by linarith only [(hk x hx).1]))
  have hb := hop (-Real.sqrt 3) 1 0 (fun x hx => by
    rw [zero_mul, hcoord]
    exact mul_nonneg (mo_wpos t hx) (by linarith only [(hk x hx).2]))
  exact ⟨by linarith only [ha], by linarith only [hb]⟩

lemma mo_root (z : ℂ) (a : ℝ) (hz : z ≠ 0) :
    (z ^ (a : ℂ)).re = ‖z‖ ^ a * Real.cos (z.arg * a) := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.exp_re, Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
  simp [Complex.mul_re, Complex.mul_im, Complex.log_re, Complex.log_im, mul_comm]

lemma mo_geo {z d : ℂ} (hi : 0 < z.im) (hx : -Real.sqrt 3 * z.im ≤ z.re)
    (hy : Real.sqrt 3 * z.re ≤ -z.im) (hd : -d.im ≤ Real.sqrt 3 * d.re)
    (he : Real.sqrt 3 * d.re ≤ d.im) (a : ℝ) (ha : 0 < a) (hA : a ≤ 1)
    (hp : 0 < (z ^ (a : ℂ)).re) : (z ^ (a : ℂ)).re ≤ ((z+d) ^ (a : ℂ)).re := by
  have hs := Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3)
  have hdi : 0 ≤ d.im := by linarith only [hd, he]
  have hy' : z.re ≤ (-z.im) / Real.sqrt 3 := (le_div_iff₀ hs).2 (by linarith only [hy])
  have hd' : (-d.im) / Real.sqrt 3 ≤ d.re := (div_le_iff₀ hs).2 (by linarith only [hd])
  have he' : d.re ≤ d.im / Real.sqrt 3 := (le_div_iff₀ hs).2 (by linarith only [he])
  have hzr : z.re ≤ 0 := hy'.trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hi.le) hs.le)
  have hi' : 0 < (z+d).im := by simp only [Complex.add_im]; linarith only [hi, hdi]
  have hz : z ≠ 0 := by intro h; simp [h] at hi
  have hz' : z+d ≠ 0 := by intro h; simp [h] at hi'
  have hn : ‖z‖ ≤ ‖z+d‖ := by
    have hprod : 0 ≤ z.re*d.re + z.im*d.im := by
      have h₁ := mul_le_mul_of_nonpos_left he' hzr
      have h₂ := mul_le_mul_of_nonneg_right hx (div_nonneg hdi hs.le)
      have h₃ : Real.sqrt 3 * (d.im / Real.sqrt 3) = d.im := by field_simp
      nlinarith only [h₁, h₂, congrArg (fun x : ℝ => x * z.im) h₃]
    have hN : ‖z‖ ^ 2 ≤ ‖z+d‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im]
      nlinarith only [hprod, sq_nonneg d.re, sq_nonneg d.im]
    nlinarith only [hN, norm_nonneg z, norm_nonneg (z+d)]
  have harg : (z+d).arg ≤ z.arg := by
    by_contra! hc
    have hn₁ := norm_pos_iff.mpr hz
    have hn₂ := norm_pos_iff.mpr hz'
    have hh : 0 < Real.sin ((z+d).arg-z.arg) := by
      apply Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hc)
      have hpz : 0 < z.arg := by
        have hzz := Complex.arg_nonneg_iff.2 hi.le
        by_contra! h
        have hh := Complex.sin_arg z
        rw [le_antisymm h hzz, Real.sin_zero] at hh
        linarith only [hh, div_pos hi hn₁]
      linarith only [hpz, Complex.arg_le_pi (z+d)]
    rw [Real.sin_sub, Complex.sin_arg, Complex.sin_arg, Complex.cos_arg hz, Complex.cos_arg hz'] at hh
    have hdet : 0 < d.im * z.re - z.im * d.re := by
      simp only [Complex.add_im, Complex.add_re] at hh
      field_simp [hn₁.ne', hn₂.ne'] at hh
      nlinarith only [hh]
    have h₁ := mul_le_mul_of_nonneg_left hy' hdi
    have h₂ := mul_le_mul_of_nonneg_left hd' hi.le
    have h₃ : d.im * ((-z.im) / Real.sqrt 3) = z.im * ((-d.im) / Real.sqrt 3) := by ring
    linarith only [h₁, h₂, h₃, hdet]
  rw [mo_root _ _ hz] at hp
  rw [mo_root _ _ hz, mo_root _ _ hz']
  have hc : 0 ≤ Real.cos (z.arg * a) :=
    (pos_of_mul_pos_right hp (Real.rpow_nonneg (norm_nonneg _) _)).le
  have hc' : Real.cos (z.arg*a) ≤ Real.cos ((z+d).arg*a) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact mul_nonneg (Complex.arg_nonneg_iff.2 hi'.le) ha.le
    · calc
        _ ≤ z.arg * 1 := mul_le_mul_of_nonneg_left hA (Complex.arg_nonneg_iff.2 hi.le)
        _ ≤ _ := by simpa using Complex.arg_le_pi z
    · exact mul_le_mul_of_nonneg_right harg ha.le
  exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hn ha.le) hc' hc (Real.rpow_nonneg (norm_nonneg _) _)

lemma mo_scale (z : ℂ) (hz : z ≠ 0) (a r : ℝ) (hr : 0 < r) :
    (((r:ℂ)*z) ^ (a:ℂ)).re = r^a * (z ^ (a:ℂ)).re := by
  rw [mo_root _ _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hz), mo_root _ _ hz,
    Complex.arg_real_mul z hr, norm_mul, Complex.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg z)]
  ring

noncomputable def mo_P (t u : ℝ) : ℝ := ∑' n : ℕ, u^n / (((n:ℝ)+1)^t)
lemma mo_Psum {t u : ℝ} (ht : 1 < t) (hu : 0 ≤ u) (hU : u ≤ 1) : Summable (fun n : ℕ => u^n / (((n:ℝ)+1)^t)) := by
  refine (mo_ps t ht).of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
  rw [← one_div]
  exact div_le_div_of_nonneg_right (pow_le_one₀ hu hU) (by positivity)
lemma mo_Ppos {t u : ℝ} (ht : 1 < t) (hu : 0 ≤ u) (hU : u ≤ 1) : 0 < mo_P t u := by
  have h := (mo_Psum ht hu hU).le_tsum 0 (fun n _ => by positivity)
  simp at h
  exact zero_lt_one.trans_le h
lemma mo_Pmono {t u : ℝ} (ht : 1 < t) (hu : 0 ≤ u) (hU : u ≤ 1) : mo_P t u ≤ mo_P t 1 := by
  exact (mo_Psum ht hu hU).tsum_le_tsum (fun n => by gcongr) (mo_Psum ht zero_le_one le_rfl)
lemma mo_Peq (t u : ℝ) : polylog t (u:ℂ) = ((u * mo_P t u : ℝ):ℂ) := by
  simp only [polylog, mo_P, mo_coeff]
  rw [Complex.ofReal_mul, Complex.ofReal_tsum, ← tsum_mul_left]
  congr 1
  funext n
  rw [Complex.ofReal_div, Complex.ofReal_pow, pow_succ]
  ring
lemma mo_f3 (s u : ℝ) (hs : 0 < s) (hu : 0 ≤ u) (hU : u ≤ 1) (z : ℂ) (hz : z^3 = (u:ℂ)) :
    f 3 z s = 1/3 * (u * mo_P (s+1) u) ^ (s+1)⁻¹ := by
  have hp := mo_Ppos (t := s+1) (by linarith) hu hU
  rw [f, hz, mo_Peq]
  change (1/3 : ℝ) * (((u * mo_P (s+1) u : ℝ) : ℂ)^(((s+1)⁻¹ : ℝ):ℂ)).re = _
  rw [← Complex.ofReal_cpow (mul_nonneg hu hp.le), Complex.ofReal_re]
lemma mo_f1 (s : ℝ) (z : ℂ) : f 1 z s = ((polylog (s+1) z)^(((s+1)⁻¹ : ℝ):ℂ)).re := by
  simp [f]

lemma mo_bound {t b : ℝ} (ht : b ≤ t) {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖z^(n+1) / (↑(((n:ℝ)+1)^t) : ℂ)‖ ≤ (((n:ℝ)+1)^b)⁻¹ := by
  have hn : 1 ≤ (n:ℝ)+1 := by simp
  have hp : 0 < ((n:ℝ)+1)^t := by positivity
  rw [norm_div, norm_pow, Complex.norm_of_nonneg hp.le]
  exact (div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) hp.le).trans
    (by simpa [one_div] using inv_anti₀ (Real.rpow_pos_of_pos (by positivity) b) (Real.rpow_le_rpow_of_exponent_le hn ht))

lemma mo_cont {z : ℂ} (hz : ‖z‖ ≤ 1) : ContinuousOn (fun t => polylog t z) (Ioi 1) := by
  intro t ht
  let b := (1+t)/2
  have hbt : b < t := by dsimp [b]; linarith [show 1 < t from ht]
  have hb : 1 < b := by dsimp [b]; linarith [show 1 < t from ht]
  have hC : ContinuousOn (fun t => polylog t z) (Ici b) := by
    simp only [polylog, mo_coeff]
    refine continuousOn_tsum (u := fun n : ℕ => (((n:ℝ)+1)^b)⁻¹) ?_ (mo_ps b hb) ?_
    · intro n
      have hp : 0 < (n : ℝ) + 1 := by positivity
      apply Continuous.continuousOn
      apply continuous_const.div (Complex.continuous_ofReal.comp (Real.continuous_const_rpow hp.ne'))
      intro a; exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp _).ne'
    · intro n a ha; exact mo_bound ha hz n
  exact (hC t hbt.le |>.continuousAt (Ici_mem_nhds hbt)).continuousWithinAt

lemma mo_lim {z : ℂ} (hz : ‖z‖ ≤ 1) : Tendsto (fun t => polylog (t+1) z) atTop (𝓝 z) := by
  let g : ℕ → ℂ := fun n => if n = 0 then z else 0
  have he : ∑' n, g n = z := by simp [g, tsum_ite_eq]
  conv_rhs => rw [← he]
  simp only [polylog, mo_coeff]
  refine tendsto_tsum_of_dominated_convergence (mo_ps 2 (by norm_num)) (g := g) ?_ ?_
  · intro n
    cases n with
    | zero => simpa [g] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => z) atTop (𝓝 z))
    | succ n =>
      let a := (n.succ : ℝ) + 1
      have hn : 1 < a := lt_add_of_pos_left _ (Nat.cast_pos.mpr (Nat.succ_pos _))
      have hl : 0 < Real.log a := Real.log_pos hn
      have h : Tendsto (fun t : ℝ => Real.log a * (t+1)) atTop atTop :=
        (tendsto_const_mul_atTop_iff_pos (tendsto_atTop_add_const_right _ 1 tendsto_id)).2 hl
      have ht : Tendsto (fun t : ℝ => (a^(t+1 : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa only [Real.rpow_def_of_pos (show 0 < a by linarith), Function.comp_def] using
          tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp h)
      have hh := ((Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.comp ht).const_mul (z^(n.succ+1))
      simpa [g, a, Function.comp_def, div_eq_mul_inv] using hh
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht n
    exact mo_bound (show (2:ℝ) ≤ t+1 by linarith) hz n

lemma mo_contF (k : ℕ) (z : ℂ) (hz : ‖z^k‖ ≤ 1)
    (hsl : ∀ s : ℝ, 0 < s → polylog (s+1) (z^k) ∈ Complex.slitPlane) :
    ContinuousOn (f k z) (Ioi 0) := by
  have hp : ContinuousOn (fun s : ℝ => polylog (s+1) (z^k)) (Ioi 0) :=
    (mo_cont hz).comp (continuousOn_id.add continuousOn_const) (fun s hs => by
      change 1 < s+1; exact lt_add_of_pos_left _ hs)
  intro s hs
  have he : ContinuousWithinAt (fun x : ℝ => (((x+1)⁻¹ : ℝ) : ℂ)) (Ioi 0) s := by
    have hne : (s + 1 : ℝ) ≠ 0 := by linarith [show 0 < s from hs]
    exact (Complex.continuous_ofReal.continuousAt.comp ((continuous_id.add continuous_const).continuousAt.inv₀ hne)).continuousWithinAt
  let P := fun x : ℝ => (polylog (x+1) (z^k), (↑((x+1)⁻¹) : ℂ))
  have hPair : ContinuousWithinAt P (Ioi 0) s := (hp s hs).prodMk he
  have hPow := continuousAt_cpow (p := P s) (hsl s hs)
  have hComp := hPow.comp_continuousWithinAt (f := P) hPair
  have hRe := Complex.continuous_re.continuousAt.comp_continuousWithinAt hComp
  exact continuousWithinAt_const.mul hRe

lemma mo_limF (k : ℕ) (z : ℂ) (hz : ‖z^k‖ ≤ 1) (hsl : z^k ∈ Complex.slitPlane) :
    Tendsto (f k z) atTop (𝓝 (1/(k:ℝ))) := by
  have ht : Tendsto (fun s : ℝ => (s+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
  have he : Tendsto (fun s : ℝ => (((s+1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0:ℂ)) := by
    have H := (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.comp ht
    rw [Complex.ofReal_zero] at H
    exact H
  have hh := (continuousAt_cpow (p := (z^k, (0:ℂ))) hsl).tendsto.comp ((mo_lim hz).prodMk_nhds he)
  have hc := Complex.continuous_re.continuousAt.tendsto.comp hh
  have H := hc.const_mul (1/(k:ℝ))
  simp only [Complex.cpow_zero, Complex.one_re, mul_one] at H
  unfold f
  exact H

lemma mo_Uone (t : ℝ) : mo_U t 1 = polylog t omega := by simp [mo_U]

lemma mo_side (c s : ℝ) (hc : 0 < c) (hs : c < s)
    (hu : ∀ t : ℝ, 0 < t → f 1 omega t = f 3 1 t → t = c) : f 3 1 s < f 1 omega s := by
  have hn₁ : ‖omega^1‖ ≤ 1 := by simp [mo_on]
  have hn₂ : ‖(1:ℂ)^3‖ ≤ 1 := by simp
  have hc₁ := mo_contF 1 omega hn₁ (fun x hx => by
    rw [pow_one, ← mo_Uone]; exact Or.inr (mo_Ubounds (x+1) (by linarith)).1.ne')
  have hc₂ := mo_contF 3 1 hn₂ (fun x hx => by
    rw [one_pow, ← Complex.ofReal_one, mo_Peq]
    apply Or.inl
    simp only [Complex.ofReal_re, one_mul]
    exact mo_Ppos (by linarith) zero_le_one le_rfl)
  let G := fun x : ℝ => f 1 omega x - f 3 1 x
  have hG : ContinuousOn G (Ioi 0) := hc₁.sub hc₂
  have hlim₁ := mo_limF 1 omega hn₁ (by rw [pow_one, mo_om]; exact Or.inr (by change Real.sqrt 3/2 ≠ 0; positivity))
  have hlim₂ := mo_limF 3 1 hn₂ (by simp [Complex.slitPlane])
  have hl : Tendsto G atTop (𝓝 (2/3 : ℝ)) := by
    convert hlim₁.sub hlim₂ using 1 <;> norm_num
  obtain ⟨T,hT,ht⟩ := ((eventually_ge_atTop s).and (hl.eventually (Ioi_mem_nhds (show (0:ℝ) < 2/3 by norm_num)))).exists
  by_contra! h
  have hm : 0 ∈ Icc (G s) (G T) := ⟨sub_nonpos.mpr h, le_of_lt ht⟩
  obtain ⟨x,hx,hx0⟩ := intermediate_value_Icc hT (hG.mono (fun x hx => hc.trans (hs.trans_le hx.1))) hm
  have hxc := hu x (hc.trans (hs.trans_le hx.1)) (sub_eq_zero.mp hx0)
  linarith [hx.1]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_218158.main := by
  intro c hc he hu s r hs hr hR
  have hpos : 0 < s := hc.trans hs
  have ht : 1 < s+1 := by linarith
  let a : ℝ := (s+1)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : a ≤ 1 := inv_le_one₀ (by linarith : (0:ℝ) < s+1) |>.2 ht.le
  have hbound := mo_side c s hc hs hu
  have hz₁ := mo_Ubounds (s+1) ht
  have hd := mo_Uinc (s+1) r ht hr hR.le
  have h3 := mo_f3 s 1 hpos zero_le_one le_rfl 1 (by simp)
  have h3pos : 0 < f 3 1 s := by
    rw [h3, one_mul]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (mo_Ppos ht zero_le_one le_rfl) a)
  have hp : 0 < ((mo_U (s+1) 1) ^ (a:ℂ)).re := by
    rw [mo_Uone, ← mo_f1]; exact h3pos.trans hbound
  have hgeo := mo_geo hz₁.1 hz₁.2.1 hz₁.2.2 hd.1 hd.2 a ha hA hp
  rw [add_sub_cancel] at hgeo
  have hdi : 0 ≤ (mo_U (s+1) r - mo_U (s+1) 1).im := by linarith only [hd.1, hd.2]
  have hU : mo_U (s+1) r ≠ 0 := by
    intro h
    simp only [h, Complex.sub_im, Complex.zero_im] at hdi
    linarith only [hdi, hz₁.1]
  have hL : f 1 ((r:ℂ)*omega) s = r^a * ((mo_U (s+1) r) ^ (a:ℂ)).re := by
    rw [mo_f1, ← mo_scale _ hU _ r hr]
    have heq : (r:ℂ) * mo_U (s+1) r = polylog (s+1) ((r:ℂ)*omega) := by
      unfold mo_U; field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne']
    rw [heq]
  have hpow : (r^3 : ℝ) ≤ r := by
    calc
      _ = r*r^2 := by ring
      _ ≤ r := mul_le_of_le_one_right hr.le (pow_le_one₀ hr.le hR.le)
  have hRR : (r^3 : ℝ) ≤ 1 := hpow.trans hR.le
  have hRn : (0:ℝ) ≤ r^3 := by positivity
  have hP := mo_Pmono ht hRn hRR
  have hp1 := mo_Ppos ht zero_le_one le_rfl
  have hRhs : f 3 ((r:ℂ)*omega) s ≤ r^a * f 3 1 s := by
    rw [mo_f3 s (r^3) hpos hRn hRR _ (by rw [mul_pow, mo_om3, mul_one, Complex.ofReal_pow]), h3, one_mul]
    have hf := Real.rpow_le_rpow (mul_nonneg hRn (mo_Ppos ht hRn hRR).le)
      (mul_le_mul hpow hP (mo_Ppos ht hRn hRR).le hr.le) ha.le
    rw [Real.mul_rpow hr.le hp1.le] at hf
    change (1/3:ℝ)*((r^3)*mo_P (s+1) (r^3))^a ≤ r^a*(1/3 * (mo_P (s+1) 1)^a)
    linarith only [hf]
  rw [hL]
  apply hRhs.trans_lt
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hbound (Real.rpow_pos_of_pos hr a))
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le a)
  rw [mo_f1, ← mo_Uone]
  exact hgeo