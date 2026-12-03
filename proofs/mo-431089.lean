import OMAStatements.S_mo_431089

open MeasureTheory Filter Set Complex
open scoped Topology

namespace OMA.S_mo_431089

lemma right_slit {z : ℂ} (h : 0 < z.re) : z ∈ slitPlane := Or.inl h

lemma u0 (z : ℂ) (hz : 0 < z.re) : tricomiU 0 1 z = 1 := by
  classical
  let s : Set ℂ := {z | 0 < z.re}
  have hs : IsOpen s := isOpen_lt continuous_const continuous_re
  have hc : IsPreconnected s := (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : (1 : ℂ) ∈ s := by norm_num [s]
  have he : ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u slitPlane ∧
      (∀ z ∈ slitPlane, z * deriv (deriv u) z + (1 - z) * deriv u z - 0 * u z = 0) ∧
      Tendsto (fun x : ℝ => u (x : ℂ) / Complex.cpow (x : ℂ) (-0)) atTop (𝓝 1) ∧
      (∀ z ∉ slitPlane, u z = 0) := by
    let u := slitPlane.indicator (fun _ : ℂ => (1 : ℂ))
    have hou : ∀ z ∈ slitPlane, u =ᶠ[𝓝 z] (fun _ => 1) := by
      intro x hx
      filter_upwards [isOpen_slitPlane.mem_nhds hx] with w hw
      exact indicator_of_mem hw _
    have hdu : ∀ z ∈ slitPlane, deriv u z = 0 := by
      intro x hx
      rw [(hou x hx).deriv_eq, deriv_const]
    refine ⟨u, ?_, ?_, ?_, fun x hx => indicator_of_notMem hx _⟩
    · exact fun x hx => analyticAt_const.congr (hou x hx).symm
    · intro x hx
      have hh : deriv u =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [isOpen_slitPlane.mem_nhds hx] with y hy using hdu y hy
      rw [hh.deriv_eq, deriv_const, hdu x hx]
      ring
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simpa only [neg_zero, cpow_eq_pow, cpow_zero, div_one] using
        (indicator_of_mem (right_slit (z := (x : ℂ)) (by simpa using hx)) (fun _ => (1 : ℂ))).symm
  obtain ⟨ha, ho, ht, _⟩ := Classical.epsilon_spec he
  let u := tricomiU 0 1
  change AnalyticOnNhd ℂ u slitPlane at ha
  change ∀ x ∈ slitPlane, x * deriv (deriv u) x + (1 - x) * deriv u x - 0 * u x = 0 at ho
  change Tendsto (fun x : ℝ => u (x : ℂ) / Complex.cpow (x : ℂ) (-0)) atTop (𝓝 1) at ht
  have hu : Tendsto (fun x : ℝ => u (x : ℂ)) atTop (𝓝 1) := by simpa using ht
  let v := fun x : ℂ => x * Complex.exp (-x) * deriv u x
  have hd (x : ℂ) (hx : x ∈ s) : HasDerivAt v 0 x := by
    have hax := ha x (right_slit hx)
    have hh := ((hasDerivAt_id x).mul ((Complex.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).mul hax.deriv.differentiableAt.hasDerivAt
    change HasDerivAt v ((1 * Complex.exp (-x) + x * (Complex.exp (-x) * -1)) * deriv u x + x * Complex.exp (-x) * deriv (deriv u) x) x at hh
    have hx' := ho x (right_slit hx)
    have hr : (1 * Complex.exp (-x) + x * (Complex.exp (-x) * -1)) * deriv u x + x * Complex.exp (-x) * deriv (deriv u) x = 0 := by
      linear_combination Complex.exp (-x) * hx'
    rwa [hr] at hh
  have hv (x : ℂ) (hx : x ∈ s) : v x = v 1 :=
    hs.is_const_of_deriv_eq_zero hc (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) hx h1
  have hzero : v 1 = 0 := by
    by_contra hn
    have hup (x : ℝ) (hx : 1 ≤ x) : HasDerivAt (fun y : ℝ => (u (y : ℂ) / v 1).re - y) (Real.exp x / x - 1) x := by
      have hx0 : 0 < x := by linarith
      have hxs : (x : ℂ) ∈ s := by simpa [s] using hx0
      have hxne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
      have hdx : deriv u (x : ℂ) / v 1 = (Real.exp x / x : ℝ) := by
        have hh := hv (x : ℂ) hxs
        change (x : ℂ) * Complex.exp (-(x : ℂ)) * deriv u (x : ℂ) = v 1 at hh
        rw [ofReal_div, ofReal_exp]
        apply (div_eq_iff hn).2
        rw [← hh, Complex.exp_neg]
        field_simp [hxne, Complex.exp_ne_zero]
      have hh := (((ha _ (right_slit hxs)).differentiableAt.hasDerivAt).div_const (v 1)).real_of_complex
      rw [hdx, ofReal_re] at hh
      exact hh.sub (hasDerivAt_id x)
    have hm : MonotoneOn (fun y : ℝ => (u (y : ℂ) / v 1).re - y) (Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      · exact fun x hx => (hup x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hup x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : 1 ≤ x := interior_subset hx
        rw [(hup x hx').deriv, sub_nonneg, le_div_iff₀ (by linarith : 0 < x), one_mul]
        linarith [Real.add_one_le_exp x]
    have ht' : Tendsto (fun x : ℝ => (u (x : ℂ) / v 1).re) atTop (𝓝 ((1 : ℂ) / v 1).re) :=
      continuous_re.continuousAt.tendsto.comp (hu.div_const _)
    have hb := (tendsto_order.1 ht').2 _ (lt_add_one (((1 : ℂ) / v 1).re))
    obtain ⟨x, hx, hx'⟩ := (hb.and (eventually_gt_atTop (max 1 (((1 : ℂ) / v 1).re + 2 - (u 1 / v 1).re)))).exists
    have hle : (1 : ℝ) ≤ x := (le_max_left _ _).trans hx'.le
    have hm' := hm (mem_Ici.mpr (le_refl (1 : ℝ))) (mem_Ici.mpr hle) hle
    simp only [ofReal_one] at hm'
    have hlt := (le_max_right (1 : ℝ) (((1 : ℂ) / v 1).re + 2 - (u 1 / v 1).re)).trans_lt hx'
    linarith
  have hconst (x : ℂ) (hx : x ∈ s) : u x = u 1 := by
    apply hs.is_const_of_deriv_eq_zero hc (fun x hx => (ha x (right_slit hx)).differentiableAt.differentiableWithinAt) _ hx h1
    intro y hy
    have hh := (hv y hy).trans hzero
    change y * Complex.exp (-y) * deriv u y = 0 at hh
    have hym : y ≠ 0 := by intro h; simp [s, h] at hy
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hym (Complex.exp_ne_zero _))
  have ht'' : Tendsto (fun _ : ℝ => u 1) atTop (𝓝 1) := by
    apply hu.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact hconst _ (by simpa [s] using hx)
  exact (hconst z hz).trans (tendsto_nhds_unique tendsto_const_nhds ht'')

noncomputable def testQ : ℂ := 1 + 3 * I
noncomputable def testA : ℂ := 3 - 3 * I
noncomputable def testD : ℂ := 1 - 3 * I
noncomputable def testF (v : ℂ) : ℂ := Complex.exp (-testA * (v.re : ℂ)^2 - testD * (v.im : ℂ)^2)
noncomputable def testC (z : ℂ) : ℂ := 2 * testA * (z.re : ℂ) - 2 * I * testQ * (z.im : ℂ)
noncomputable def testE (z : ℂ) : ℂ := 2 * testD * (z.im : ℂ) + 2 * I * testQ * (z.re : ℂ)
noncomputable def testR (z : ℂ) : ℂ := -testA * (z.re : ℂ)^2 - testD * (z.im : ℂ)^2
noncomputable def testK : ℂ := ((Real.pi : ℂ) / 4) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / 2) ^ (1 / 2 : ℂ)
noncomputable def testOut (z : ℂ) : ℂ := testK * Complex.exp (testR z + testC z ^ 2 / 16 + testE z ^ 2 / 8)

lemma test_mem : MemLp testF 2 volume := by
  have hc : Continuous testF := by unfold testF; fun_prop
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
  have k (z : ℂ) : ‖testF z‖ ^ 2 = Real.exp (-6 * z.re ^ 2) * Real.exp (-2 * z.im ^ 2) := by
    rw [testF, Complex.norm_exp, pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp [testA, testD, Complex.sub_re, Complex.mul_re, Complex.mul_im, pow_two]
    ring
  simp_rw [k]
  exact Complex.volume_preserving_equiv_real_prod.integrable_comp_of_integrable
    ((integrable_exp_neg_mul_sq (by norm_num : 0 < (6 : ℝ))).mul_prod
      (integrable_exp_neg_mul_sq (by norm_num : 0 < (2 : ℝ))))

lemma testOut_norm (z : ℂ) : ‖testOut z‖ = ‖testK‖ * Real.exp (z.re ^ 2 + 3 * z.re * z.im - 3 * z.im ^ 2) := by
  rw [testOut, norm_mul, Complex.norm_exp]
  congr 2
  simp [testR, testC, testE, testA, testD, testQ, pow_two, div_eq_mul_inv,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.inv_re, Complex.inv_im]
  ring

lemma test_alg (z w : ℂ) : testF (z - w) * Complex.exp (-(4 * testQ / 4) * (normSq w : ℂ) - (I * (4 * testQ) / 2) * ((z * star w).im : ℂ)) =
    Complex.exp (-(4 : ℂ) * (w.re : ℂ)^2 + testC z * (w.re : ℂ) + testR z) *
    Complex.exp (-(2 : ℂ) * (w.im : ℂ)^2 + testE z * (w.im : ℂ) + 0) := by
  rw [testF, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp [testR, testC, testE, testQ, testA, testD, Complex.sub_re, Complex.sub_im, Complex.mul_im,
    RCLike.star_def, Complex.normSq_apply]
  ring

lemma test_integral (z : ℂ) :
    (∫ w : ℂ, twistedIntegrand (4 * testQ) (4 * testQ) testF z w) = testOut z := by
  let F := fun x : ℝ => Complex.exp (-(4 : ℂ) * (x : ℂ)^2 + testC z * (x : ℂ) + testR z)
  let G := fun y : ℝ => Complex.exp (-(2 : ℂ) * (y : ℂ)^2 + testE z * (y : ℂ) + 0)
  calc
    _ = ∫ w : ℂ, F w.re * G w.im := by
      apply integral_congr_ae
      filter_upwards [ae_iff.2 (show (volume : Measure ℂ) {w | ¬w ≠ 0} = 0 by simp)] with w hw
      have hq : (4 * testQ / 2 : ℂ).re = 2 := by norm_num [testQ, div_eq_mul_inv, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.inv_re, Complex.inv_im]
      have hp : 0 < ((4 * testQ / 2) * (normSq w : ℂ)).re := by
        simpa only [Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, hq] using
          mul_pos (by norm_num : (0 : ℝ) < 2) (normSq_pos.mpr hw)
      have hu := u0 _ hp
      simp only [twistedIntegrand, sub_self, zero_div, hu, mul_one]
      exact test_alg z w
    _ = ∫ p : ℝ × ℝ, F p.1 * G p.2 ∂(volume.prod volume) :=
      Complex.volume_preserving_equiv_real_prod.integral_comp' (fun p => F p.1 * G p.2)
    _ = (∫ x : ℝ, F x) * (∫ y : ℝ, G y) := integral_prod_mul F G
    _ = _ := by
      unfold F G testOut testK
      rw [integral_cexp_quadratic (b := -(4 : ℂ)) (by norm_num), integral_cexp_quadratic (b := -(2 : ℂ)) (by norm_num)]
      rw [← mul_mul_mul_comm, ← Complex.exp_add]
      simp only [neg_neg]
      congr 2; ring

lemma testOut_notMem : ¬ MemLp testOut 2 volume := by
  intro h
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  let S : Set (ℝ × ℝ) := Ici 3 ×ˢ Icc 0 1
  have hs : MeasurableSet S := measurableSet_Ici.prod measurableSet_Icc
  let T := Complex.measurableEquivRealProd ⁻¹' S
  have ht : MeasurableSet T := Complex.measurableEquivRealProd.measurable hs
  have htop : (volume : Measure ℂ) T = ⊤ := calc
    _ = (volume.prod volume) S := Complex.volume_preserving_equiv_real_prod.measure_preimage hs.nullMeasurableSet
    _ = ⊤ := by simp [S, Measure.prod_prod, Real.volume_Ici, Real.volume_Icc]
  have hk : testK ≠ 0 := by
    unfold testK
    apply mul_ne_zero <;> apply Complex.cpow_ne_zero_iff.mpr <;> left <;>
      exact div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)
  have hkn : 0 < ‖testK‖ := norm_pos_iff.mpr hk
  have hb : IntegrableOn (fun _ : ℂ => ‖testK‖ ^ 2) T volume := by
    apply hi.integrableOn.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem ht] with z hz
    change 3 ≤ z.re ∧ 0 ≤ z.im ∧ z.im ≤ 1 at hz
    have hp : 0 ≤ z.re ^ 2 + 3 * z.re * z.im - 3 * z.im ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ z.re by linarith [hz.1]) hz.2.1,
        mul_nonneg hz.2.1 (show 0 ≤ 1 - z.im by linarith [hz.2.2]),
        mul_nonneg (show 0 ≤ z.re by linarith [hz.1]) (show 0 ≤ z.re - 3 by linarith [hz.1])]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), testOut_norm]
    have he : 1 ≤ Real.exp (z.re ^ 2 + 3 * z.re * z.im - 3 * z.im ^ 2) := Real.one_le_exp_iff.mpr hp
    exact pow_le_pow_left₀ hkn.le (le_mul_of_one_le_right hkn.le he) 2
  rcases integrable_const_iff.mp hb with hh | hh
  · exact (ne_of_gt (pow_pos hkn 2)) hh
  · have hh' := hh.measure_univ_lt_top
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, htop] at hh'
    exact (lt_irrefl _ hh')

end OMA.S_mo_431089

open OMA.S_mo_431089 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431089.main) := by
  intro h
  let f := test_mem.toLp testF
  have hR : 0 < (4 * testQ : ℂ).re := by norm_num [testQ, Complex.mul_re, Complex.add_re]
  have hI : 0 < (4 * testQ : ℂ).im := by norm_num [testQ, Complex.mul_im, Complex.add_im]
  obtain ⟨g, hg⟩ := h _ (4 * testQ) hR hI f
  apply testOut_notMem
  refine MemLp.ae_eq (f := fun z => g z) ?_ (Lp.memLp g)
  filter_upwards [hg] with z hz
  rw [hz.2, ← test_integral z]
  apply integral_congr_ae
  have hf := (Measure.measurePreserving_sub_left (volume : Measure ℂ) z).quasiMeasurePreserving.ae_eq_comp (test_mem.coeFn_toLp)
  filter_upwards [hf] with w hw
  simp only [Function.comp_apply] at hw
  change f (z - w) = testF (z - w) at hw
  simp only [twistedIntegrand, hw]