import OMAStatements.S_mo_199031

open Filter MeasureTheory Set
open scoped BigOperators Topology
open intervalIntegral OMA.S_mo_199031

lemma mo199031_tail_bound (x v : ℝ) (hx : x ≤ -1)
    (hv : Tendsto (fun a : ℝ => ∫ y in a..x, Real.sin (y ^ 2 - x ^ 2)) atBot (𝓝 v)) :
    -1 / (4 * x) ≤ v := by
  let S (y : ℝ) := Real.sin (y ^ 2 - x ^ 2)
  let C (y : ℝ) := Real.cos (y ^ 2 - x ^ 2)
  let F (y : ℝ) := -C y / (2 * y) + (1 - S y) / (4 * y ^ 3)
  let D (y : ℝ) := S y + 3 * (S y - 1) / (4 * y ^ 4)
  have hd (y : ℝ) (hy : y ≠ 0) : HasDerivAt F (D y) y := by
    have hp := ((hasDerivAt_id y).pow 2).sub_const (x ^ 2)
    have h2 := (hasDerivAt_id y).const_mul (2 : ℝ)
    have h4 := ((hasDerivAt_id y).pow 3).const_mul (4 : ℝ)
    have hcos := hp.cos.neg.div h2 (mul_ne_zero (by norm_num) hy)
    have hsin := ((hasDerivAt_const y (1 : ℝ)).sub hp.sin).div h4
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hy))
    convert hcos.add hsin using 1 <;> first | rfl | (simp only [D, S, Pi.pow_apply, Pi.neg_apply, Pi.sub_apply, id_eq]; field_simp [hy] <;> ring)
  have hFx : -1 / (4 * x) ≤ F x := by
    dsimp [F, S, C]
    rw [sub_self, Real.sin_zero, Real.cos_zero, sub_zero]
    have hx0 : x ≠ 0 := by linarith
    have hxneg : 0 < -x := by linarith
    apply sub_nonneg.mp
    rw [show -1 / (2 * x) + 1 / (4 * x ^ 3) - (-1 / (4 * x)) =
        (x ^ 2 - 1) / (4 * (-x) ^ 3) by field_simp [hx0] <;> ring]
    exact div_nonneg (by nlinarith [sq_nonneg (x + 1)]) (by positivity)
  have ht : Tendsto (fun a : ℝ => (1 : ℝ) / (2 * a)) atBot (𝓝 0) :=
    (tendsto_id.const_mul_atBot (by norm_num : 0 < (2 : ℝ))).const_div_atBot 1
  have hlim : Tendsto (fun a : ℝ => F x + 1 / (2 * a)) atBot (𝓝 (F x)) := by
    simpa only [add_zero] using tendsto_const_nhds.add ht
  apply hFx.trans (le_of_tendsto_of_tendsto hlim hv ?_)
  filter_upwards [eventually_le_atBot x] with a ha
  have hy0 (y : ℝ) (hy : y ∈ uIcc a x) : y ≠ 0 := by
    rw [uIcc_of_le ha] at hy
    have := hy.2
    linarith
  have hcS : Continuous S := by dsimp [S]; fun_prop
  have hi : IntervalIntegrable D volume a x := by
    apply ContinuousOn.intervalIntegrable
    exact hcS.continuousOn.add (((hcS.continuousOn.sub continuousOn_const).const_mul 3).div
      (by fun_prop) (fun y hy => mul_ne_zero (by norm_num) (pow_ne_zero _ (hy0 y hy))))
  have hInt := integral_mono_on ha hi (hcS.intervalIntegrable a x) (fun y _ => show D y ≤ S y by
    have hz : 3 * (S y - 1) / (4 * y ^ 4) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (Real.sin_le_one _))) (by positivity)
    dsimp [D]
    linarith only [hz])
  rw [integral_eq_sub_of_hasDerivAt (fun y hy => hd y (hy0 y hy)) hi] at hInt
  have ha0 : a < 0 := by linarith
  have hFa : F a ≤ -(1 / (2 * a)) := by
    have hc : -C a / (2 * a) ≤ -(1 / (2 * a)) := by
      rw [← neg_div]
      exact div_le_div_of_nonpos_of_le (by linarith) (neg_le_neg (Real.cos_le_one _))
    have hh : a ^ 3 ≤ 0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) ha0.le]
    have hz : (1 - S a) / (4 * a ^ 3) ≤ 0 := div_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (Real.sin_le_one _)) (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hh)
    dsimp [F]
    linarith only [hc, hz]
  exact (by linarith : F x + 1 / (2 * a) ≤ F x - F a).trans hInt

lemma mo199031_bad : ¬ ∃ v, IsIteratedFromNegInf 2
      (fun s => Real.sin ((s 1) ^ 2 - (s 0) ^ 2)) (-1) v := by
  rintro ⟨v, g, hg, hi, hv⟩
  have hbound (x : ℝ) (hx : x ≤ -1) : -1 / (4 * x) ≤ g x := by
    obtain ⟨k, hk, _, ht⟩ := hg x
    have hfun : k = fun y => Real.sin (y ^ 2 - x ^ 2) := by
      funext y
      exact hk y
    rw [hfun] at ht
    exact mo199031_tail_bound x (g x) hx ht
  have hcomp : ∀ᶠ a : ℝ in atBot, Real.log a / 4 ≤ ∫ z in a..(-1), g z := by
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with a ha
    let f := fun x : ℝ => -1 / (4 * x)
    have hne (x : ℝ) (hx : x ∈ uIcc a (-1)) : x ≠ 0 := by
      rw [uIcc_of_le ha] at hx
      have := hx.2
      linarith
    have hf : IntervalIntegrable f volume a (-1) := by
      apply ContinuousOn.intervalIntegrable
      exact continuousOn_const.div (by fun_prop) (fun x hx => mul_ne_zero (by norm_num) (hne x hx))
    have hI : (∫ z in a..(-1), f z) = Real.log a / 4 := by
      have hd (x : ℝ) (hx : x ∈ uIcc a (-1)) :
          HasDerivAt (fun z : ℝ => - Real.log z / 4) (f x) x := by
        convert ((Real.hasDerivAt_log (hne x hx)).neg.div_const 4) using 1 <;>
          first | rfl | (simp only [f]; ring)
      rw [integral_eq_sub_of_hasDerivAt hd hf, Real.log_neg_eq_log, Real.log_one]
      ring
    rw [← hI]
    exact integral_mono_on ha hf (hi a ha) (fun x hx => hbound x hx.2)
  have hlog : Tendsto (fun a : ℝ => Real.log a / 4) atBot atTop := by
    have h := Real.tendsto_log_atTop.comp (tendsto_neg_atBot_atTop : Tendsto (fun a : ℝ => -a) atBot atTop)
    have h' : Tendsto (fun a : ℝ => Real.log a) atBot atTop := by
      simpa [Function.comp_def, Real.log_neg_eq_log] using h
    simpa [div_eq_mul_inv] using h'.atTop_mul_pos (by norm_num : 0 < (4 : ℝ)⁻¹) tendsto_const_nhds
  have hlo : ∀ᶠ a : ℝ in atBot, v + 1 ≤ Real.log a / 4 := (tendsto_atTop.1 hlog) _
  have hhi : ∀ᶠ a : ℝ in atBot, (∫ z in a..(-1), g z) < v + 1 :=
    (tendsto_order.1 hv).2 _ (by linarith)
  obtain ⟨a, ha, hb, hc⟩ := (hlo.and (hcomp.and hhi)).exists
  exact (not_lt_of_ge (ha.trans hb)) hc

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199031.main) := by
  intro h
  obtain ⟨v, _, g, l, r, hg, _⟩ := h 2 (by omega)
  let c : ℝ := Real.sqrt (1 + Real.pi / 2)
  have hc : c ^ 2 = 1 + Real.pi / 2 := Real.sq_sqrt (by linarith [Real.pi_pos])
  obtain ⟨k, hk, _, _⟩ := hg c
  have h2 := hk (-1)
  apply mo199031_bad
  refine ⟨k (-1), ?_⟩
  convert h2 using 1
  funext s
  simp only [Fin.sum_univ_two, pairPhase]
  show Real.sin ((s 1) ^ 2 - (s 0) ^ 2) = Real.cos (c ^ 2 - (-1 : ℝ) ^ 2 + ((s 0) ^ 2 - (s 1) ^ 2))
  rw [hc]
  rw [show 1 + Real.pi / 2 - (-1 : ℝ) ^ 2 + (s 0 ^ 2 - s 1 ^ 2) = Real.pi / 2 - (s 1 ^ 2 - s 0 ^ 2) by ring]
  exact (Real.cos_pi_div_two_sub _).symm