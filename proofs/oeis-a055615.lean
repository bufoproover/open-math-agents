import OMAStatements.S_oeis_a055615

open Filter Set MeasureTheory Complex Asymptotics
open OMA.S_oeis_a055615
open scoped Topology

namespace OMA.Ref615

lemma coeff (n : ℕ) : ‖(a n : ℂ)‖ ≤ (n : ℝ) := by
  have hm : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  rw [a, Int.cast_mul, Int.cast_natCast, norm_mul, Complex.norm_natCast,
    ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  simpa using mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)

noncomputable def term (n : ℕ) (t : ℝ) : ℂ := (a n : ℂ) * (Real.exp (-t) : ℂ) ^ n

noncomputable def F (t : ℝ) : ℂ := ∑' n, term n t

lemma term_bound (n : ℕ) {t c : ℝ} (hc : c ≤ t) :
    ‖term n t‖ ≤ (n : ℝ) * Real.exp (-c) ^ n := by
  rw [term, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  gcongr
  exact coeff n

lemma summable_bound {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => (n : ℝ) * Real.exp (-t) ^ n) := by
  have hr : ‖Real.exp (-t)‖ < 1 := by
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_lt_one_iff]
    linarith
  simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr

lemma F_sum {t : ℝ} (ht : 0 < t) : HasSum (fun n => term n t) (F t) :=
  ((summable_bound ht).of_norm_bounded (fun n => term_bound n le_rfl)).hasSum

lemma F_eq (t : ℝ) : F t = ((∑' n : ℕ, (a n : ℝ) * Real.exp (-t) ^ n : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  simp [F, term]

lemma F_cont : ContinuousOn F (Ioi 0) := by
  intro t ht
  have htp : 0 < t := ht
  have u : ContinuousOn F (Ioi (t/2)) := by
    exact continuousOn_tsum (fun n => (by unfold term; fun_prop : Continuous (term n)).continuousOn)
      (summable_bound (by linarith : 0 < t/2)) (fun n _ hx => term_bound n (le_of_lt hx))
  exact (u.continuousAt (Ioi_mem_nhds (by linarith : t/2 < t))).continuousWithinAt

lemma F_lim (h : Tendsto (fun b : ℝ => ∑' n : ℕ, (a n : ℝ) * b ^ n)
    (𝓝[<] 1) (𝓝 (-12))) : Tendsto F (𝓝[>] 0) (𝓝 (-12 : ℂ)) := by
  have e : Tendsto (fun t : ℝ => Real.exp (-t)) (𝓝[>] 0) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have he : Continuous (fun t : ℝ => Real.exp (-t)) := by fun_prop
      simpa using he.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0) (a := (0 : ℝ)))
    · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
      exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  convert Complex.continuous_ofReal.continuousAt.tendsto.comp (h.comp e) using 1
  · ext t
    exact F_eq t
  · simp

lemma F_top : F =O[atTop] (fun t : ℝ => Real.exp (-t)) := by
  let B := ∑' n : ℕ, (n : ℝ) * Real.exp (-1) ^ n
  refine IsBigO.of_bound (B * Real.exp 1) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hpos : 0 < t := by linarith
  have hb : Summable (fun n : ℕ => (n : ℝ) * Real.exp (-1) ^ n * Real.exp (1 - t)) :=
    (summable_bound (by norm_num : (0 : ℝ) < 1)).mul_right _
  have htS := (summable_bound hpos).of_nonneg_of_le (fun n => norm_nonneg (term n t)) (fun n => term_bound n le_rfl)
  calc
    ‖F t‖ ≤ ∑' n, ‖term n t‖ := norm_tsum_le_tsum_norm htS
    _ ≤ ∑' n : ℕ, (n : ℝ) * Real.exp (-1) ^ n * Real.exp (1 - t) := by
      refine Summable.tsum_le_tsum (fun n => ?_) htS hb
      rcases n with _ | n
      · simp [term, a]
      · refine (term_bound (n+1) le_rfl).trans ?_
        simp only [pow_succ _ n, mul_assoc]
        rw [← Real.exp_add, show -1 + (1-t) = -t by ring]
        gcongr
    _ = B * Real.exp 1 * ‖Real.exp (-t)‖ := by
      rw [tsum_mul_right, Real.norm_eq_abs, Real.abs_exp, mul_assoc, ← Real.exp_add]
      rfl

lemma F_holo (h : Tendsto F (𝓝[>] 0) (𝓝 (-12 : ℂ))) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin F) s := by
  refine mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := 0)
    (F_cont.locallyIntegrableOn measurableSet_Ioi) ?_ (by linarith) ?_ hs
  · exact F_top.trans (by simpa using (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0 : ℝ) < 1) (-(s.re+1))).isBigO)
  · simpa using h.isBigO_one ℝ

lemma F_mellin {s : ℂ} (hs : 2 < s.re) :
    mellin F s = Gamma s * LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (s - 1) := by
  have hz : 0 < s.re := by linarith
  have h := hasSum_mellin (a := fun n : ℕ => (a n : ℂ)) (p := fun n : ℕ => (n : ℝ))
    (F := F) (fun n => by cases n with
      | zero => exact Or.inl (by simp [a])
      | succ n => exact Or.inr (by positivity)) hz
    (fun t ht => by
      convert F_sum ht using 1
      ext n
      have hnt : Real.exp (-(n : ℝ)*t) = Real.exp (-t)^n := by
        rw [show -(n : ℝ)*t = (n : ℝ)*(-t) by ring, Real.exp_nat_mul]
      simp only [term, ← Complex.ofReal_pow, hnt])
    (by
      have H := Real.summable_nat_rpow.mpr (show 1 - s.re < -1 by linarith)
      refine H.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
      rcases n with _ | n
      · simp [a, Real.zero_rpow (show 1 - s.re ≠ 0 by linarith)]
      · refine (div_le_div_of_nonneg_right (coeff _) (by positivity)).trans_eq ?_
        rw [Real.rpow_sub (by positivity), Real.rpow_one])
  rw [← h.tsum_eq, LSeries, ← tsum_mul_left]
  congr 1
  ext n
  rcases n with _ | n
  · simp [a, LSeries.term]
  · have hn : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [LSeries.term, Nat.succ_ne_zero, if_false, a, Int.cast_mul, Int.cast_natCast, Complex.ofReal_natCast]
    rw [Complex.cpow_sub _ _ hn, Complex.cpow_one]
    field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hn)]

lemma F_identity (s : ℂ) (hs : 2 < s.re) : mellin F s * riemannZeta (s-1) = Gamma s := by
  have h1 : 1 < (s-1).re := by simp only [sub_re, one_re]; linarith
  rw [F_mellin hs, mul_assoc, mul_comm (LSeries _ _) (riemannZeta _), ← LSeries_one_eq_riemannZeta h1,
    LSeries_one_mul_Lseries_moebius h1, mul_one]

noncomputable def xi (z : ℂ) : ℂ := z * (z - 1) * completedRiemannZeta₀ z + 1

lemma xi_symm (z : ℂ) : xi (1-z) = xi z := by
  rw [xi, xi, completedRiemannZeta₀_one_sub]; ring

lemma xi_diff : Differentiable ℂ xi :=
  ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add_const 1

lemma xi_eq {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1) :
    xi z = z * (z - 1) * completedRiemannZeta z := by
  rw [xi, completedRiemannZeta_eq]
  field_simp [sub_ne_zero.mpr h1, sub_ne_zero.mpr (Ne.symm h1)]
  ring

lemma xi_right {z : ℂ} (hz : 1 < z.re) :
    xi z = z * (z-1) * (Gammaℝ z * riemannZeta z) := by
  have h0 : z ≠ 0 := by intro h; norm_num [h] at hz
  have h1 : z ≠ 1 := by intro h; simp [h] at hz
  rw [xi_eq h0 h1, riemannZeta_def_of_ne_zero h0, mul_div_left_comm,
    div_self (Gammaℝ_ne_zero_of_re_pos (by linarith)), mul_one]

lemma xi_two : xi 2 = (Real.pi : ℂ)/3 := by
  rw [xi_right (by norm_num : 1 < (2 : ℂ).re), riemannZeta_two, Gammaℝ_def]
  rw [show -(2 : ℂ) / 2 = -1 by norm_num, show (2 : ℂ) / 2 = 1 by norm_num,
    cpow_neg_one, Gamma_one, mul_one]
  field_simp [Real.pi_ne_zero]
  ring

lemma gammaR_diff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Gammaℝ z := by
  have h := (differentiable_Gammaℝ_inv z).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
  change DifferentiableAt ℂ (fun s : ℂ => (Gammaℝ s)⁻¹⁻¹) z at h
  simpa only [inv_inv] using h

lemma xi_ne_of_mellin (M : ℂ → ℂ)
    (hM : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ M z)
    (hId : ∀ z : ℂ, 2 < z.re → M z * riemannZeta (z - 1) = Gamma z) (w : ℂ) : xi w ≠ 0 := by
  let U := {z : ℂ | 0 < z.re}
  let f := fun z : ℂ => M z * xi (z - 1)
  let g := fun z : ℂ => Gamma z * ((z - 2) * (2 * (Real.pi : ℂ)) * Gammaℝ (z + 1))
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : IsPreconnected U := (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear 0).isPreconnected
  have hf : DifferentiableOn ℂ f U := fun z hz => ((hM z hz).mul (xi_diff.differentiableAt.comp z (differentiableAt_id.sub_const 1))).differentiableWithinAt
  have hg : DifferentiableOn ℂ g U := by
    intro z (hz : 0 < z.re)
    apply DifferentiableAt.differentiableWithinAt
    have hg1 : DifferentiableAt ℂ Gamma z := differentiableAt_Gamma z (fun n hn => by
      rw [hn, neg_re, natCast_re] at hz
      linarith [Nat.cast_nonneg (α := ℝ) n])
    have hg2 : DifferentiableAt ℂ (fun z : ℂ => Gammaℝ (z + 1)) z :=
      (gammaR_diff (by simpa using (show 0 < z.re + 1 by linarith))).comp z (differentiableAt_id.add_const 1)
    exact hg1.mul (((differentiableAt_id.sub_const 2).mul_const _).mul hg2)
  have he : f =ᶠ[𝓝 (3 : ℂ)] g := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (3 : ℂ) ∈ {z : ℂ | 2 < z.re} by norm_num)] with z (hz : 2 < z.re)
    have h1 : 1 < (z - 1).re := by simp only [sub_re, one_re]; linarith
    have h0 : z - 1 ≠ 0 := by intro h; norm_num [h] at h1
    have hγ := Gammaℝ_add_two h0
    rw [show z - 1 + 2 = z + 1 by ring] at hγ
    have hγ' : Gammaℝ (z + 1) * (2 * (Real.pi : ℂ)) = Gammaℝ (z - 1) * (z - 1) := by
      rw [hγ]
      field_simp [Real.pi_ne_zero]
    dsimp [f,g]
    rw [xi_right h1, show z - 1 - 1 = z - 2 by ring, mul_assoc (z-2), mul_comm (2 * (Real.pi : ℂ)), hγ']
    calc
      _ = (M z * riemannZeta (z - 1)) * ((z - 2) * (Gammaℝ (z - 1) * (z - 1))) := by ring
      _ = _ := by rw [hId z hz]
  have heq := (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU) hc (z₀ := 3) (by norm_num [U]) he
  have hr (v : ℂ) (hv : 0 ≤ v.re) : xi v ≠ 0 := by
    by_cases h1 : v = 1
    · simp [h1, xi]
    have hv' : v+1 ∈ U := by simp [U]; linarith
    have hh := heq hv'
    change M (v+1) * xi (v+1-1) = _ at hh
    rw [add_sub_cancel_right] at hh
    intro hz
    rw [hz, mul_zero] at hh
    have hg1 := Gamma_ne_zero_of_re_pos (s := v+1) hv'
    have hg2 := Gammaℝ_ne_zero_of_re_pos (s := v+1+1) (by simp; linarith)
    have hg3 : v+1-2 ≠ 0 := by contrapose! h1; linear_combination h1
    have hg4 : (2 : ℂ) * Real.pi ≠ 0 := by simp [Real.pi_ne_zero]
    exact (mul_ne_zero hg1 (mul_ne_zero (mul_ne_zero hg3 hg4) hg2)) hh.symm
  by_cases hw : 0 ≤ w.re
  · exact hr w hw
  · rw [← xi_symm]
    exact hr (1-w) (by simp; linarith)

lemma norm_gamma_bound {z : ℂ} {r : ℝ} (hr : 1 ≤ r) (hz : 1 ≤ z.re) (hz' : z.re ≤ r) :
    ‖Gamma z‖ ≤ 2 * (2*r) ^ r := by
  have hrp : 0 < r := by linarith
  have hK : 0 < 2*r := by positivity
  have hK' : 1 ≤ (2*r) ^ r := Real.one_le_rpow (by linarith) hrp.le
  have hp : 0 < z.re := by linarith
  rw [Complex.Gamma_eq_integral hp, Complex.GammaIntegral]
  have hI : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (z-1) : ℝ → ℂ) (Ioi 0) := Complex.GammaIntegral_convergent hp
  have hb : IntegrableOn (fun t : ℝ => Real.exp (-(1/2*t))) (Ioi 0) := by
    have H := (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1))
    simp only [sub_self, Real.rpow_zero, mul_one] at H
    exact (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => Real.exp (-t)) 0 (by norm_num : (0:ℝ)<1/2)).mpr (by simpa using H)
  calc
    _ ≤ ∫ t : ℝ in Ioi 0, ‖(Real.exp (-t) : ℂ) * (t : ℂ) ^ (z-1)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ in Ioi 0, (2*r) ^ r * Real.exp (-(1/2*t)) := by
      apply setIntegral_mono_on hI.norm (hb.const_mul _) measurableSet_Ioi
      intro t (ht : 0 < t)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
        Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]
      by_cases ht1 : t ≤ 1
      · calc
          _ ≤ Real.exp (-(1/2*t)) * 1 := mul_le_mul (Real.exp_le_exp.mpr (by linarith))
            (Real.rpow_le_one ht.le ht1 (by linarith)) (by positivity) (by positivity)
          _ ≤ _ := by rw [mul_one]; exact le_mul_of_one_le_left (Real.exp_pos _).le hK'
      · have H : Real.log t - Real.log (2*r) ≤ t/(2*r) := by
          have h := Real.log_le_sub_one_of_pos (div_pos ht hK)
          rw [Real.log_div ht.ne' hK.ne'] at h
          linarith
        have Hd : r * (t/(2*r)) = t/2 := by field_simp
        have Hpow : t ^ r ≤ (2*r) ^ r * Real.exp (t/2) := by
          rw [Real.rpow_def_of_pos ht, Real.rpow_def_of_pos hK, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hh := mul_le_mul_of_nonneg_left H hrp.le
          rw [Hd] at hh
          nlinarith
        calc
          _ ≤ Real.exp (-t) * t ^ r := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge ht1) (by linarith)) (by positivity)
          _ ≤ Real.exp (-t) * ((2*r)^r * Real.exp (t/2)) := by gcongr
          _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ = _ := by
      rw [integral_const_mul]
      have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := 1/2) (by norm_num) (by norm_num)
      norm_num at hh
      rw [hh, mul_comm]

lemma norm_zeta_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 2 ≤ z.re → ‖riemannZeta z‖ ≤ C := by
  let u := fun n : ℕ => 1 / ((n : ℝ)+1) ^ (2 : ℝ)
  have hu : Summable u := by
    have h := Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))
    simpa [u, Function.comp_def, Real.rpow_two, Nat.cast_succ] using h.comp_injective Nat.succ_injective
  refine ⟨∑' n, u n, tsum_nonneg (fun n => by dsimp [u]; positivity), fun z hz => ?_⟩
  have hz' : 1 < z.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz']
  have hb (n : ℕ) : ‖(1 : ℂ) / ((n : ℂ)+1) ^ z‖ ≤ u n := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_one, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    dsimp [u]
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hz)
  have hs := hu.of_nonneg_of_le (fun n : ℕ => norm_nonneg ((1 : ℂ) / ((n : ℂ)+1) ^ z)) hb
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hb hu)

lemma lambda_strip : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 2 → ‖completedRiemannZeta₀ z‖ ≤ C := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  have hi (s : ℂ) : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s-1) * P.f_modif t) (Ioi 0) := by
    have hh : MellinConvergent P.f_modif s := (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
    simpa only [MellinConvergent, smul_eq_mul] using hh
  let D (t : ℝ) := ‖(t : ℂ) ^ ((0 : ℂ)-1) * P.f_modif t‖ + ‖(t : ℂ) ^ ((1 : ℂ)-1) * P.f_modif t‖
  have hD : IntegrableOn D (Ioi 0) := (hi 0).norm.add (hi 1).norm
  refine ⟨∫ t : ℝ in Ioi 0, D t, integral_nonneg (fun t => add_nonneg (norm_nonneg _) (norm_nonneg _)), fun z hz hz' => ?_⟩
  change ‖mellin P.f_modif (z/2) / 2‖ ≤ _
  rw [norm_div, norm_ofNat]
  have hef : ‖mellin P.f_modif (z/2)‖ ≤ ∫ t : ℝ in Ioi 0, D t := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [smul_eq_mul]
    apply setIntegral_mono_on (hi (z/2)).norm hD measurableSet_Ioi
    intro t (ht : 0 < t)
    simp only [D, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, zero_re, div_ofNat_re]
    by_cases h : t ≤ 1
    · apply le_add_of_le_of_nonneg _ (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _))
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge ht h (by linarith)) (norm_nonneg _)
    · apply le_add_of_nonneg_of_le (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _))
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by linarith)) (norm_nonneg _)
  linarith [norm_nonneg (mellin P.f_modif (z / 2))]

lemma xi_bound : ∃ C : ℝ, 1 ≤ C ∧
    ∀ r : ℝ, 2 ≤ r → ∀ z : ℂ, ‖z‖ ≤ r-1 → ‖xi z‖ ≤ C * (2*r)^(r+2) := by
  obtain ⟨A, hA, hstrip⟩ := lambda_strip
  obtain ⟨B, hB, hzeta⟩ := norm_zeta_bound
  refine ⟨1+A+2*B, by linarith, ?_⟩
  intro r hr z hz
  have hrp : 0 < r := by linarith
  have hK : 1 ≤ (2*r)^r := Real.one_le_rpow (by linarith) hrp.le
  have hpow : (2*r) ^ (r+2) = (2*r)^r * (2*r)^2 := by rw [Real.rpow_add (by positivity), Real.rpow_two]
  have H (v : ℂ) (hv : ‖v‖ ≤ r) (hvr : 0 ≤ v.re) : ‖xi v‖ ≤ (1 + A + 2*B) * (2*r)^(r+2) := by
    have hv1 : ‖v-1‖ ≤ 2*r := by
      have hx := norm_sub_le v (1 : ℂ)
      rw [norm_one] at hx
      linarith
    have hv2 : ‖v‖ ≤ 2*r := by linarith
    have hprod : ‖v‖ * ‖v-1‖ ≤ (2*r)^2 := by rw [pow_two]; gcongr
    rw [hpow]
    by_cases h : v.re ≤ 2
    · rw [xi]
      calc
        _ ≤ ‖v * (v-1) * completedRiemannZeta₀ v‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ (2*r)^2 * A + 1 := by rw [norm_mul, norm_mul, norm_one]; gcongr; exact hstrip v hvr h
        _ ≤ (2*r)^2 * (1+A+2*B) := by
          have hk1 : 1 ≤ (2*r)^2 := one_le_pow₀ (by linarith) (n := 2)
          nlinarith [mul_nonneg hB (sq_nonneg (2*r))]
        _ ≤ _ := by
          rw [mul_comm ((2*r)^2)]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hK) (by linarith)
    · have h2v : 2 ≤ v.re := le_of_not_ge h
      have hre : (v/2).re ≤ r := by rw [div_ofNat_re]; linarith [Complex.re_le_norm v]
      have hγ := norm_gamma_bound (by linarith) (by rw [div_ofNat_re]; linarith) hre
      have hπ : ‖(Real.pi : ℂ) ^ (-v/2)‖ ≤ 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, div_ofNat_re, neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
      rw [xi_right (by linarith : 1 < v.re), Gammaℝ_def, norm_mul, norm_mul, norm_mul, norm_mul]
      calc
        _ ≤ (2*r)^2 * ((1 * (2*(2*r)^r)) * B) := by gcongr; exact hzeta v h2v
        _ ≤ _ := by
          have he : (2*r)^2 * ((1 * (2*(2*r)^r)) * B) = (2*B) * ((2*r)^r * (2*r)^2) := by ring
          rw [he]
          gcongr
          linarith
  by_cases h : 0 ≤ z.re
  · exact H z (by linarith) h
  · rw [← xi_symm]
    apply H
    · have ht := norm_sub_le (1 : ℂ) z
      rw [norm_one] at ht
      linarith
    · rw [sub_re, one_re]; linarith

lemma get_growth {f g : ℂ → ℂ} {C : ℝ} (hC : 1 ≤ C) (he : ∀ z, Complex.exp (g z) = f z)
    (hB : ∀ r : ℝ, 2 ≤ r → ∀ z : ℂ, ‖z‖ ≤ r-1 → ‖f z‖ ≤ C * (2*r) ^ (r+2)) :
    ∀ c : ℂ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℝ in atTop, ∀ w ∈ Metric.ball c (2 * R),
      (g w - g c).re ≤ K * R ^ (3 / 2 : ℝ) := by
  intro c
  let D := Real.log C + |(g c).re|
  have hD : 0 ≤ D := add_nonneg (Real.log_nonneg hC) (abs_nonneg _)
  refine ⟨D + 54, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ‖c‖] with R hR hc
  intro w hw
  have hp : 0 < R := by linarith
  have hw' : ‖w‖ ≤ 4*R - 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hh := norm_add_le (w-c) c
    rw [sub_add_cancel] at hh
    linarith
  have hb := hB (4*R) (by linarith) w hw'
  rw [← he w, Complex.norm_exp, show 2 * (4*R) = 8*R by ring] at hb
  have hh := Real.log_le_log (Real.exp_pos _) hb
  rw [Real.log_exp, Real.log_mul (by linarith : C ≠ 0) (by positivity : (8*R) ^ (4*R+2) ≠ 0),
    Real.log_rpow (by positivity : 0 < 8*R)] at hh
  have hS : 1 ≤ Real.sqrt R := by simpa using Real.sqrt_le_sqrt hR
  have hlog : Real.log (8*R) ≤ 9*Real.sqrt R := by
    have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)
    have ht := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hp)
    rw [Real.log_sqrt hp.le] at ht
    rw [Real.log_mul (by norm_num : (8:ℝ) ≠ 0) hp.ne']
    linarith
  have hprod : (4*R+2) * Real.log (8*R) ≤ 54 * (R * Real.sqrt R) := by
    calc
      _ ≤ (4*R+2) * (9*Real.sqrt R) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ (6*R) * (9*Real.sqrt R) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hpow : R ^ (3/2 : ℝ) = R * Real.sqrt R := by
    rw [Real.sqrt_eq_rpow, show (3/2 : ℝ) = 1+1/2 by norm_num, Real.rpow_add hp, Real.rpow_one]
  have hprod' : 1 ≤ R * Real.sqrt R := one_le_mul_of_one_le_of_one_le hR hS
  have hd := le_mul_of_one_le_right hD hprod'
  rw [sub_re, hpow]
  dsimp [D] at hd ⊢
  nlinarith [neg_abs_le (g c).re]

lemma entire_log {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∀ z, f z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, Complex.exp (g z) = f z := by
  have hd : Differentiable ℂ (fun z => deriv f z / f z) := hf.deriv.div hf h0
  obtain ⟨g, hg0, hg⟩ := hd.isExactOn_univ.with_val_at 0 (Complex.log (f 0))
  have hdg (z : ℂ) := hg z (mem_univ z)
  refine ⟨g, fun z => (hdg z).differentiableAt, fun z => ?_⟩
  have hr (z : ℂ) : HasDerivAt (fun w => Complex.exp (-g w) * f w) 0 z := by
    have hk : HasDerivAt (fun w => Complex.exp (-g w) * f w)
        (Complex.exp (-g z) * -(deriv f z / f z) * f z + Complex.exp (-g z) * deriv f z) z :=
      ((hdg z).neg.cexp.mul (hf z).hasDerivAt)
    convert hk using 1
    field_simp [h0 z]
    ring
  have hval : Complex.exp (-g z) * f z = 1 := by
    rw [is_const_of_deriv_eq_zero (fun w => (hr w).differentiableAt) (fun w => (hr w).deriv) z 0,
      hg0, Complex.exp_neg, Complex.exp_log (h0 0), inv_mul_cancel₀ (h0 0)]
  rw [Complex.exp_neg, inv_mul_eq_div, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at hval
  exact hval.symm

lemma log_affine {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hG : ∀ c : ℂ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℝ in atTop, ∀ w ∈ Metric.ball c (2 * R),
      (g w - g c).re ≤ K * R ^ (3 / 2 : ℝ)) :
    ∃ A B : ℂ, ∀ z, g z = A * z + B := by
  have hz (c : ℂ) : iteratedDeriv 2 g c = 0 := by
    obtain ⟨K, hK, hR⟩ := hG c
    let f := fun z : ℂ => g (c + z) - g c
    have hgc : Differentiable ℂ (fun z : ℂ => g (c+z)) := hg.comp ((differentiable_const (c := c)).add differentiable_id)
    have hf : Differentiable ℂ f := hgc.sub_const _
    have hf0 : f 0 = 0 := by simp [f]
    have hbound : ∀ᶠ R : ℝ in atTop, ‖iteratedDeriv 2 f 0‖ ≤ (4*K) * R ^ (-(1 / 2) : ℝ) := by
      filter_upwards [hR, eventually_gt_atTop (0 : ℝ)] with R hR hRp
      have hB (w : ℂ) (hw : w ∈ Metric.sphere (0 : ℂ) R) : ‖f w‖ ≤ 2 * (K * R ^ (3/2 : ℝ)) := by
        have hw' : ‖w‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hw
        have hb : w ∈ Metric.ball (0 : ℂ) (2*R) := by rw [Metric.mem_ball, dist_zero_right, hw']; linarith
        have hh := Complex.borelCaratheodory_zero (mul_pos hK (Real.rpow_pos_of_pos hRp _)) hf.differentiableOn
          (fun z hz => hR (c+z) (by simpa [Metric.mem_ball, dist_eq_norm] using hz)) (by positivity) hb hf0
        rw [hw', show 2*R-R = R by ring, mul_div_cancel_right₀ _ hRp.ne'] at hh
        exact hh
      have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hRp
        hf.differentiableOn.diffContOnCl hB
      norm_num at hh
      refine hh.trans_eq ?_
      rw [show (-(1/2) : ℝ) = 3/2-2 by norm_num, Real.rpow_sub hRp, Real.rpow_two]; ring
    have hlim : Tendsto (fun R : ℝ => (4*K) * R ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).const_mul (4*K)
    have hzero := norm_le_zero_iff.mp (ge_of_tendsto hlim hbound)
    have hd : deriv f = deriv (fun z : ℂ => g (c+z)) := funext fun z => ((hgc z).hasDerivAt.sub_const (g c)).deriv
    have he : iteratedDeriv 2 f = iteratedDeriv 2 (fun z : ℂ => g (c+z)) := by
      rw [iteratedDeriv_succ' (n := 1) (f := f), iteratedDeriv_succ' (n := 1) (f := fun z : ℂ => g (c+z)), hd]
    simpa [he, iteratedDeriv_comp_const_add] using hzero
  have hz' (z : ℂ) : deriv (deriv g) z = 0 := by simpa [iteratedDeriv_succ'] using hz z
  have he (z : ℂ) := is_const_of_deriv_eq_zero hg.deriv hz' z 0
  let p := fun z : ℂ => g z - deriv g 0 * z
  have hp (z : ℂ) : HasDerivAt p 0 z := by
    have hh : HasDerivAt p (deriv g z - deriv g 0 * 1) z :=
      (hg z).hasDerivAt.sub ((hasDerivAt_id z).const_mul (deriv g 0))
    simpa [he z] using hh
  refine ⟨deriv g 0, g 0, fun z => ?_⟩
  have hh := is_const_of_deriv_eq_zero (fun x => (hp x).differentiableAt) (fun x => (hp x).deriv) z 0
  simpa [p, sub_eq_iff_eq_add, add_comm] using hh

lemma not_xi_zeroFree (h : ∀ z, xi z ≠ 0) : False := by
  obtain ⟨C, hC, hB⟩ := xi_bound
  obtain ⟨g, hg, he⟩ := entire_log xi_diff h
  obtain ⟨A, B, ha⟩ := log_affine hg (get_growth hC he hB)
  have hnorm (z : ℂ) : ‖xi z‖ = Real.exp (A*z+B).re := by
    rw [← he z, ha z, Complex.norm_exp]
  have hs : ‖xi 1‖ = ‖xi 0‖ := by simpa using congrArg norm (xi_symm 0)
  rw [hnorm, hnorm, mul_one, mul_zero, zero_add] at hs
  have hs' := Real.exp_injective hs
  rw [add_re] at hs'
  have hAr : A.re = 0 := by linarith
  have hh : ‖xi 2‖ = ‖xi 0‖ := by
    rw [hnorm, hnorm]
    congr 1
    norm_num [add_re, mul_re, hAr]
  rw [xi_two, show xi 0 = 1 by simp [xi], norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_ofNat] at hh
  linarith [Real.pi_gt_three]

end OMA.Ref615

open OMA.Ref615

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a055615.main) := by
  intro h
  exact not_xi_zeroFree (xi_ne_of_mellin (mellin F) (fun _ => F_holo (F_lim h.2)) F_identity)