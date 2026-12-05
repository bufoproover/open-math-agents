import OMAStatements.S_mo_386245

open Complex Set MeasureTheory Filter HurwitzZeta ArithmeticFunction OMA.S_mo_386245
open scoped Topology BigOperators
namespace ZHalf

lemma kernel_ge_one {x : ℝ} (hx : 0 < x) : 1 ≤ evenKernel 0 x := by
  have h := (hasSum_int_evenKernel₀ 0 hx).tsum_eq
  simp at h
  have hj : (0 : ℝ) ≤ ∑' n : ℤ, if n = 0 then 0 else Real.exp (-(Real.pi * (n : ℝ)^2 * x)) := by
    apply tsum_nonneg
    intro n
    split_ifs <;> positivity
  linarith

noncomputable abbrev P := hurwitzEvenFEPair 0

lemma kernel_re_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ (P.f_modif x).re := by
  rcases lt_trichotomy x 1 with h | rfl | h
  · rw [WeakFEPair.f_modif, Pi.add_apply, indicator_of_notMem (notMem_Ioi.mpr h.le),
      indicator_of_mem (mem_Ioo.mpr ⟨hx, h⟩), zero_add]
    change 0 ≤ ((evenKernel 0 x : ℂ) - ((1 : ℂ) * ↑(x ^ (-(1 / 2 : ℝ)))) • (1 : ℂ)).re
    simp only [one_mul, smul_eq_mul, mul_one, sub_re, ofReal_re, sub_nonneg]
    rw [evenKernel_functional_equation, ← evenKernel_eq_cosKernel_of_zero, Real.rpow_neg hx.le]
    simpa [one_div] using mul_le_mul_of_nonneg_left (kernel_ge_one (one_div_pos.mpr hx))
      (show 0 ≤ (x ^ (1 / 2 : ℝ))⁻¹ by positivity)
  · simp [WeakFEPair.f_modif]
  · rw [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem (mem_Ioi.mpr h),
      indicator_of_notMem (notMem_Ioo_of_ge h.le), add_zero]
    simpa [hurwitzEvenFEPair] using kernel_ge_one hx

lemma kernel_integrable (s : ℂ) : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) • P.f_modif x) (Ioi 0) :=
  (P.isStrongFEPair_toStrongFEPair.hasMellin s).1

noncomputable def integrand (r x : ℝ) : ℝ := (((x : ℂ) ^ ((r : ℂ) - 1)) • P.f_modif x).re

lemma integrand_re {x : ℝ} (hx : 0 < x) (r : ℝ) :
    integrand r x = x ^ (r - 1) * (P.f_modif x).re := by
  unfold integrand
  rw [← ofReal_one, ← ofReal_sub, ← ofReal_cpow hx.le, smul_eq_mul, re_ofReal_mul]

lemma completed_integral (r : ℝ) : 2 * (completedRiemannZeta₀ (2 * ↑r)).re = ∫ x : ℝ in Ioi 0, integrand r x := by
  change 2 * (mellin P.f_modif (2 * ↑r / 2) / 2).re = _
  rw [mul_div_cancel_left₀ _ two_ne_zero, div_re, normSq_ofNat]
  have hi : (∫ x : ℝ in Ioi 0, (x : ℂ) ^ ((r : ℂ) - 1) • P.f_modif x).re = ∫ x : ℝ in Ioi 0, integrand r x :=
    (integral_re (kernel_integrable (r : ℂ))).symm
  unfold mellin
  rw [hi]
  norm_num <;> ring

lemma completed_half_le : (completedRiemannZeta₀ (1 / 2)).re ≤ (completedRiemannZeta₀ 1).re := by
  have h0 := completedRiemannZeta₀_one_sub 0
  simp only [sub_zero] at h0
  have hi (r : ℝ) : IntegrableOn (integrand r) (Ioi 0) := (kernel_integrable (r : ℂ)).re
  have h₁ : 2 * (completedRiemannZeta₀ 0).re = ∫ x in Ioi 0, integrand 0 x := by convert completed_integral 0 using 3 <;> norm_num
  have h₂ : 2 * (completedRiemannZeta₀ 1).re = ∫ x in Ioi 0, integrand (1/2) x := by convert completed_integral (1/2) using 3 <;> norm_num
  have h₃ : 2 * (completedRiemannZeta₀ (1/2)).re = ∫ x in Ioi 0, integrand (1/4) x := by convert completed_integral (1/4) using 3 <;> norm_num
  have leI := setIntegral_mono_on ((hi (1/4)).const_mul 2) ((hi 0).add (hi (1/2))) measurableSet_Ioi
    (fun x (hx : 0 < x) => show 2 * integrand (1/4) x ≤ integrand 0 x + integrand (1/2) x by
      rw [integrand_re hx, integrand_re hx, integrand_re hx]
      have E (u v : ℝ) : x ^ u * x ^ v = x ^ (u + v) := (Real.rpow_add hx _ _).symm
      have A : (x ^ (-1/2 : ℝ)) ^ (2 : ℕ) = x ^ (-1 : ℝ) := by rw [sq, E]; norm_num
      have B : (x ^ (-1/4 : ℝ)) ^ (2 : ℕ) = x ^ (-1/2 : ℝ) := by rw [sq, E]; norm_num
      have C : x ^ (-1/2 : ℝ) * x ^ (-1/4 : ℝ) = x ^ (-3/4 : ℝ) := by rw [E]; norm_num
      have H : 2 * x ^ (-3/4 : ℝ) ≤ x ^ (-1 : ℝ) + x ^ (-1/2 : ℝ) := by
        nlinarith only [A, B, C, sq_nonneg (x ^ (-1/2 : ℝ) - x ^ (-1/4 : ℝ))]
      have J := mul_le_mul_of_nonneg_right H (kernel_re_nonneg hx)
      rw [show (1/4 - 1 : ℝ) = -3/4 by norm_num, show (0 - 1 : ℝ) = -1 by norm_num,
        show (1/2 - 1 : ℝ) = -1/2 by norm_num]
      linarith only [J])
  change (∫ x in Ioi 0, 2 * integrand (1/4) x) ≤ ∫ x in Ioi 0, integrand 0 x + integrand (1/2) x at leI
  rw [integral_const_mul, integral_add (hi 0) (hi (1/2)), ← h₁, ← h₂, ← h₃, ← h0] at leI
  linarith

lemma log_eq (x : ℝ) (hx : 0 ≤ x) : Complex.log (x : ℂ) = ↑(Real.log x) := (Complex.ofReal_log hx).symm

lemma zeta_half_ne : riemannZeta (1 / 2) ≠ 0 := by
  rw [riemannZeta_eq_completedRiemannZeta₀ (by norm_num : (1/2 : ℂ) ≠ 0)]
  apply div_ne_zero
  · intro h
    have H := congrArg Complex.re h
    norm_num at H
    have hbound := completed_half_le
    rw [completedRiemannZeta₀_one] at hbound
    have lp : 0 ≤ Real.log (4 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hlog : Complex.log (4 * (Real.pi : ℂ)) = ↑(Real.log (4 * Real.pi)) := by
      simpa using log_eq (4 * Real.pi) (by positivity)
    rw [hlog] at hbound
    simp at hbound
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  · apply mul_ne_zero
    · exact cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_pos.ne'))
    · apply Gamma_ne_zero
      intro n h
      have hh := congrArg Complex.re h
      norm_num at hh
      linarith [Nat.cast_nonneg (α := ℝ) n]

noncomputable def fac (s : ℂ) : ℂ := 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Gamma s * cos (↑Real.pi * s / 2)

lemma half_value : logDeriv riemannZeta (1 / 2) =
    ↑((Real.eulerMascheroniConstant + Real.log (8 * Real.pi) + Real.pi / 2) / 2) := by
  let h : ℂ := 1/2
  change logDeriv riemannZeta h = _
  have hh : (1 : ℂ) - h = h := by dsimp [h]; ring
  have H : (0 : ℝ) < h.re := by norm_num [h]
  have hne : h ≠ 1 := by norm_num [h]
  have ev : (fun s : ℂ => riemannZeta (1 - s)) =ᶠ[𝓝 h] fun s => fac s * riemannZeta s := by
    have A : ∀ᶠ s : ℂ in 𝓝 h, 0 < s.re := (isOpen_lt continuous_const continuous_re).mem_nhds H
    filter_upwards [A, compl_singleton_mem_nhds hne] with s hs hs'
    refine riemannZeta_one_sub (fun n hn => ?_) hs'
    rw [hn] at hs
    simp at hs
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have fh : fac h = 1 := by
    have he := ev.eq_of_nhds
    change riemannZeta (1-h) = fac h * riemannZeta h at he
    rw [hh] at he
    exact mul_right_cancel₀ zeta_half_ne (he.symm.trans (one_mul _).symm)
  have log8 : Complex.log (2 * (Real.pi : ℂ)) + 2 * Complex.log 2 = ↑(Real.log (8 * Real.pi)) := by
    have LL := Real.log_mul (by positivity : (2 * Real.pi) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0)
    rw [show 2 * Real.pi * 4 = 8 * Real.pi by ring, show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)] at LL
    have e₁ : Complex.log (2 * (Real.pi : ℂ)) = ↑(Real.log (2 * Real.pi)) := by simpa using log_eq (2 * Real.pi) (by positivity)
    have e₂ : Complex.log 2 = ↑(Real.log 2) := by simp
    rw [e₁, e₂]
    exact_mod_cast (show Real.log (2 * Real.pi) + 2 * Real.log 2 = Real.log (8 * Real.pi) by linarith)
  have trig : sin (↑Real.pi * h / 2) = cos (↑Real.pi * h / 2) := by
    rw [show ↑Real.pi * h / 2 = ↑(Real.pi / 4) by dsimp [h]; push_cast; ring,
      ← ofReal_sin, ← ofReal_cos, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hd₀ := (hasDerivAt_id h).neg.const_cpow (c := 2 * (Real.pi : ℂ))
    (Or.inl (by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)))
  have hd₁ := Complex.hasDerivAt_Gamma_one_half
  have hd₂ := (((hasDerivAt_id h).const_mul (Real.pi : ℂ)).div_const 2).ccos
  have hfac : HasDerivAt fac (fac h * (-(↑Real.eulerMascheroniConstant + ↑(Real.log (8 * Real.pi)) + ↑Real.pi / 2))) h := by
    let D := ((hd₀.const_mul 2).mul hd₁).mul hd₂
    have H' : HasDerivAt fac _ h := D
    convert H' using 2
    simp only [fac, id_eq, Pi.mul_apply, Pi.neg_apply, trig]
    have hg : Gamma h = (↑√Real.pi : ℂ) := by
      rw [show h = ↑(1/2 : ℝ) by simp [h], Gamma_ofReal, Real.Gamma_one_half_eq]
    rw [← hg, ← log8]
    ring
  have hz' := (differentiableAt_riemannZeta hne).hasDerivAt
  have hm : HasDerivAt (fun s : ℂ => 1 - s) (-1) h := by simpa using (hasDerivAt_id h).const_sub 1
  have hl := (show HasDerivAt riemannZeta (deriv riemannZeta h) (1 - h) by rw [hh]; exact hz').comp h hm
  have hr := (hfac.mul hz').congr_of_eventuallyEq ev
  have he := hl.unique hr
  rw [fh] at he
  simp only [one_mul, mul_neg, mul_one] at he
  rw [logDeriv_apply]
  push_cast
  apply (div_eq_iff (show riemannZeta h ≠ 0 from zeta_half_ne)).2
  change _ = _ * riemannZeta h
  linear_combination (norm := ring_nf) (-1 / 2 : ℂ) * he

lemma reg_eq {s : ℂ} (hs : s ≠ 1) (hn : riemannZeta₁ s ≠ 0) :
    logDeriv riemannZeta s = logDeriv riemannZeta₁ s - (s - 1)⁻¹ := by
  have ev : riemannZeta =ᶠ[𝓝 s] fun t => (t - 1)⁻¹ * riemannZeta₁ t := by
    filter_upwards [compl_singleton_mem_nhds hs] with t ht
    exact riemannZeta_eq_inv_sub_mul ht
  have A := sub_ne_zero.mpr hs
  have h := ((hasDerivAt_id s).sub_const 1).inv A
  have D : deriv (fun t => (t - 1)⁻¹ * riemannZeta₁ t) s = _ :=
    (h.mul (differentiable_riemannZeta₁ s).hasDerivAt).deriv
  rw [logDeriv_apply, ev.deriv_eq, ev.eq_of_nhds, D, logDeriv_apply]
  dsimp
  field_simp
  ring

noncomputable def q : ℝ := (2 : ℝ) ^ (-(2/5) : ℝ)
noncomputable def vm (n : ℕ) : ℂ := ↑(vonMangoldt n)
noncomputable def major : ℝ := ∑' n, ‖LSeries.term vm (6/5) n‖

lemma major_nonneg : 0 ≤ major := tsum_nonneg (fun _ => norm_nonneg _)
lemma qpos : 0 < q := by unfold q; positivity
lemma qlt : q < 1 := by
  unfold q
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

lemma re_bound (k : ℕ) {s : ℂ} (hs : 2/5 < s.re) :
    (6/5 : ℝ) + (k : ℝ) * (2/5) ≤ ((↑(k+3 : ℕ) : ℂ) * s).re := by
  rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Nat.cast_add, Nat.cast_ofNat]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hs.le)]

lemma decay (k : ℕ) {s : ℂ} (hs : 2/5 < s.re) :
    ‖logDeriv riemannZeta ((↑(k+3 : ℕ) : ℂ) * s)‖ ≤ major * q ^ k := by
  let w := (↑(k+3 : ℕ) : ℂ) * s
  have LE : (6/5 : ℝ) + (k : ℝ) * (2/5) ≤ w.re := re_bound k hs
  have hl : 1 < w.re := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hv : LSeriesSummable vm (6/5) := LSeriesSummable_vonMangoldt (by norm_num)
  have hw : LSeriesSummable vm w := LSeriesSummable_vonMangoldt hl
  change ‖logDeriv riemannZeta w‖ ≤ _
  rw [logDeriv_apply, ← norm_neg, ← neg_div, ← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hl]
  unfold LSeries major
  rw [← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm hw.norm).trans (hw.norm.tsum_le_tsum (fun n => ?_) (hv.norm.mul_right _))
  rcases n with _ | _ | n
  · simp
  · simp [vm, LSeries.term]
  · rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    simp only [Nat.succ_ne_zero, if_false]
    rw [show (6/5 : ℂ).re = 6/5 by norm_num]
    have N : (2 : ℝ) ≤ ↑(n + 2 : ℕ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have np : (0 : ℝ) < ↑(n + 2 : ℕ) := by positivity
    change ‖vm (n+2)‖ / (↑(n+2 : ℕ) : ℝ) ^ w.re ≤ _
    have hq : q ^ k = ((2 : ℝ) ^ ((k : ℝ) * (2/5)))⁻¹ := by
      rw [q, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      rw [show (-(2/5)) * (k : ℝ) = -((k : ℝ) * (2/5)) by ring, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    rw [hq, ← div_eq_mul_inv, div_div]
    apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    calc
      _ ≤ (↑(n+2 : ℕ) : ℝ) ^ (6/5 : ℝ) * (↑(n+2 : ℕ) : ℝ) ^ ((k : ℝ) * (2/5)) := by gcongr
      _ = (↑(n+2 : ℕ) : ℝ) ^ ((6/5 : ℝ) + (k : ℝ) * (2/5)) := (Real.rpow_add np _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) LE

lemma norm_moebius (n : ℕ) : ‖(moebius n : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  exact_mod_cast (abs_moebius_le_one (n := n))

noncomputable def coeff (m n : ℕ) : ℂ := (moebius m : ℂ) * Complex.exp (-(n : ℂ)/2) / (n : ℂ)

lemma coeff_bound (m : ℕ) {n : ℕ} (hn : 0 < n) : ‖coeff m n‖ ≤ 1 := by
  rw [coeff, norm_div, norm_mul, Complex.norm_exp, Complex.norm_natCast]
  have h : Real.exp ((-(n : ℂ) / 2).re) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    norm_num [Complex.div_re, Complex.normSq_ofNat]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  apply (div_le_iff₀ (by exact_mod_cast hn)).2
  calc
    _ ≤ 1 * 1 := mul_le_mul (norm_moebius m) h (Real.exp_pos _).le zero_le_one
    _ ≤ _ := by norm_num; exact_mod_cast hn

lemma a_bound (d : ℕ) : ‖a d‖ ≤ d := by
  rw [a]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ d.divisors, (1 : ℝ) := Finset.sum_le_sum (fun n hn => coeff_bound _ (Nat.pos_of_mem_divisors hn))
    _ ≤ _ := by simpa using (show (d.divisors.card : ℝ) ≤ d by exact_mod_cast Nat.card_divisors_le_self d)

lemma log_analytic {z : ℂ} (hz : z ≠ 1) (h : riemannZeta z ≠ 0) : AnalyticAt ℂ (logDeriv riemannZeta) z := by
  have A := analyticOn_riemannZeta z (show z ∈ {1}ᶜ from hz)
  change AnalyticAt ℂ (fun x => deriv riemannZeta x / riemannZeta x) z
  exact A.deriv.div A h

noncomputable def tail (s : ℂ) := ∑' k : ℕ, a (k+3) * logDeriv riemannZeta ((↑(k+3 : ℕ) : ℂ) * s)

lemma tail_major : Summable (fun k : ℕ => ((k : ℝ)+3) * (major * q^k)) := by
  have hq : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg qpos.le] using qlt
  have Hg := summable_geometric_of_lt_one qpos.le qlt
  have Hk : Summable (fun k : ℕ => (k : ℝ) * q^k) := by
    simpa [abs_of_pos qpos] using summable_norm_pow_mul_geometric_of_norm_lt_one 1 hq
  refine ((Hk.add (Hg.mul_left 3)).mul_left major).congr fun k => ?_
  change major * ((k : ℝ) * q^k + 3 * q^k) = _
  ring

lemma tail_bound (k : ℕ) {s : ℂ} (hs : 2/5 < s.re) :
    ‖a (k+3) * logDeriv riemannZeta ((↑(k+3 : ℕ) : ℂ) * s)‖ ≤ ((k : ℝ)+3) * (major * q^k) := by
  rw [norm_mul]
  exact mul_le_mul (by simpa using a_bound (k+3)) (decay k hs) (norm_nonneg _) (by positivity)

lemma tail_analytic : AnalyticAt ℂ tail (1/2) := by
  let U := {s : ℂ | (2/5 : ℝ) < s.re}
  have hu : IsOpen U := isOpen_lt continuous_const continuous_re
  have hm : (1/2 : ℂ) ∈ U := by change (2/5 : ℝ) < (1/2 : ℂ).re; norm_num
  apply (Complex.differentiableOn_tsum_of_summable_norm tail_major ?_ hu ?_).analyticOnNhd hu _ hm
  · intro k s hs
    have H : 1 < ((↑(k+3 : ℕ) : ℂ) * s).re := by
      linarith [re_bound k hs, Nat.cast_nonneg (α := ℝ) k]
    have hz : (↑(k+3 : ℕ) : ℂ) * s ≠ 1 := by intro e; rw [e, one_re] at H; linarith
    have A := (log_analytic hz (riemannZeta_ne_zero_of_one_lt_re H)).comp
      (show AnalyticAt ℂ (fun z : ℂ => (↑(k+3 : ℕ) : ℂ) * z) s by fun_prop)
    exact (analyticAt_const.mul A).differentiableAt.differentiableWithinAt
  · exact fun k s hs => tail_bound k hs

lemma regroup (s : ℂ) {B : ℝ}
    (hb : ∀ n : ℕ+, ‖logDeriv riemannZeta ((n : ℕ) * s)‖ ≤ B * q ^ (n : ℕ)) :
    F s = ∑' d : ℕ+, a d * logDeriv riemannZeta ((d : ℕ) * s) := by
  let f (p : ℕ+ × ℕ+) : ℂ := coeff p.1 p.2 * logDeriv riemannZeta (↑((p.1 : ℕ) * (p.2 : ℕ)) * s)
  have hq : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg qpos.le] using qlt
  have hnorm : Summable (fun p => ‖f p‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((summable_prod_mul_pow 0 hq).mul_left B)
    intro p
    simp only [pow_zero, one_mul]
    unfold f
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right (coeff_bound _ p.2.pos) (norm_nonneg _)).trans ?_
    simpa using hb (p.1 * p.2)
  have hf : Summable f := hnorm.of_norm
  calc
    F s = ∑' p : ℕ+ × ℕ+, f p := by
      rw [hf.tsum_prod]
      unfold F
      rw [tsum_pnat_eq_tsum_succ (f := fun i : ℕ => ∑' j : ℕ+, coeff i j * logDeriv riemannZeta (↑(i * (j : ℕ)) * s))]
      apply tsum_congr
      intro i
      rw [tsum_pnat_eq_tsum_succ (f := fun j : ℕ => coeff (i+1) j * logDeriv riemannZeta (↑((i+1)*j) * s)), ← tsum_mul_left]
      apply tsum_congr
      intro j
      simp only [coeff, Nat.cast_mul]
      ring
    _ = ∑' n : ℕ+, a n * logDeriv riemannZeta ((n : ℕ) * s) := by
      rw [← sigmaAntidiagonalEquivProd.tsum_eq]
      have hs : Summable (fun p => f (sigmaAntidiagonalEquivProd p)) := sigmaAntidiagonalEquivProd.summable_iff.mpr hf
      rw [hs.tsum_sigma]
      apply tsum_congr
      intro n
      have hterm (x : ↥(n : ℕ).divisorsAntidiagonal) : f (sigmaAntidiagonalEquivProd ⟨n,x⟩) =
          coeff x.val.1 x.val.2 * logDeriv riemannZeta ((n : ℕ) * s) := by
        change coeff x.val.1 x.val.2 * logDeriv riemannZeta (↑(x.val.1 * x.val.2) * s) = _
        rw [(Nat.mem_divisorsAntidiagonal.mp x.property).1]
      simp_rw [hterm]
      rw [tsum_fintype, ← Finset.sum_mul]
      congr 1
      change (∑ x ∈ (n : ℕ).divisorsAntidiagonal.attach, coeff x.val.1 x.val.2) = a n
      calc
        _ = ∑ x ∈ (n : ℕ).divisorsAntidiagonal, coeff x.1 x.2 :=
          Finset.sum_attach _ (fun x : ℕ × ℕ => coeff x.1 x.2)
        _ = a n := Nat.sum_divisorsAntidiagonal' coeff

lemma decomposition (s : ℂ) (hs : 2/5 < s.re) :
    F s = a 1 * logDeriv riemannZeta s + a 2 * logDeriv riemannZeta (2*s) + tail s := by
  let B := ‖logDeriv riemannZeta s‖ / q + ‖logDeriv riemannZeta (2*s)‖ / q^2 + major / q^3
  have hd : 0 ≤ ‖logDeriv riemannZeta s‖ / q := div_nonneg (norm_nonneg _) qpos.le
  have he : 0 ≤ ‖logDeriv riemannZeta (2*s)‖ / q^2 := div_nonneg (norm_nonneg _) (pow_nonneg qpos.le _)
  have hm : 0 ≤ major / q^3 := div_nonneg major_nonneg (pow_nonneg qpos.le _)
  have hb (n : ℕ+) : ‖logDeriv riemannZeta ((n : ℕ) * s)‖ ≤ B * q ^ (n : ℕ) := by
    have hp := n.pos
    generalize hn : (n : ℕ) = d at hp ⊢
    rcases d with _ | _ | _ | k
    · omega
    · norm_num
      apply (div_le_iff₀ qpos).mp
      dsimp [B]
      linarith
    · norm_num
      apply (div_le_iff₀ (pow_pos qpos 2)).mp
      dsimp [B]
      linarith
    · change ‖logDeriv riemannZeta ((↑(k+3 : ℕ) : ℂ) * s)‖ ≤ B * q ^ (k+3)
      refine (decay k hs).trans ?_
      rw [pow_add, mul_comm (q^k), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg qpos.le _)
      apply (div_le_iff₀ (pow_pos qpos 3)).mp
      dsimp [B]
      linarith
  rw [regroup s hb, tsum_pnat_eq_tsum_succ (f := fun d : ℕ => a d * logDeriv riemannZeta ((d : ℂ)*s))]
  have HT := (tail_major.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => tail_bound k hs)).of_norm
  have T : Summable (fun i : ℕ => a (i+1) * logDeriv riemannZeta (↑(i+1 : ℕ) * s)) :=
    (summable_nat_add_iff 2).mp (by simpa [Nat.add_assoc] using HT)
  rw [← T.sum_add_tsum_nat_add 2]
  simp [Finset.sum_range_succ, tail, Nat.add_assoc, one_add_one_eq_two]

lemma small_coeff : a 1 = Complex.exp (-(1/2)) ∧ a 2 = 2 * logCorrection := by
  constructor
  · norm_num [a, moebius_apply_one, neg_div]
  · have hd : (2 : ℕ).divisors = {1, 2} := by decide
    rw [a, hd, Finset.sum_insert (by simp), Finset.sum_singleton]
    norm_num [ArithmeticFunction.moebius_apply_prime Nat.prime_two, ArithmeticFunction.moebius_apply_one, logCorrection, neg_div]
    have hs : Real.sqrt (Real.exp 1) = Real.exp (1/2) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_log (Real.exp_pos 1), ← Real.exp_mul]; simp
    rw [hs]
    simp only [ofReal_exp, ofReal_div, ofReal_one, ofReal_ofNat, ← Complex.exp_neg]
    ring

end ZHalf

open ZHalf

theorem OMA.solution : type_of% @OMA.S_mo_386245.main := by
  let G (s : ℂ) := a 1 * logDeriv riemannZeta s + a 2 * logDeriv riemannZeta₁ (2*s) + tail s
  have H : AnalyticAt ℂ (logDeriv riemannZeta₁) 1 := by
    have A := differentiable_riemannZeta₁.analyticAt (z := 1)
    change AnalyticAt ℂ (fun s => deriv riemannZeta₁ s / riemannZeta₁ s) 1
    exact A.deriv.div A (by simp)
  have ht : AnalyticAt ℂ (fun s : ℂ => (2 : ℂ) * s) (1/2) := by fun_prop
  have E : (2 : ℂ) * (1/2) = 1 := by norm_num
  have Ht : AnalyticAt ℂ (fun s : ℂ => logDeriv riemannZeta₁ (2*s)) (1/2) := (E.symm ▸ H).comp ht
  refine ⟨G, ((analyticAt_const.mul (log_analytic (by norm_num) zeta_half_ne)).add
    (analyticAt_const.mul Ht)).add tail_analytic, ?_, ?_⟩
  · have hn : ∀ᶠ s : ℂ in 𝓝 (1/2), riemannZeta₁ (2*s) ≠ 0 := by
      have tmp := (ht.continuousAt.tendsto.eventually (E.symm ▸ riemannZeta₁_ne_zero_of_near_one))
      exact tmp
    have hh : ∀ᶠ s : ℂ in 𝓝 (1/2), (2/5 : ℝ) < s.re :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : (2/5 : ℝ) < (1/2 : ℂ).re)
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds, hh.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hR hne
    change s ≠ (1/2 : ℂ) at hne
    have NZ : (2 : ℂ) * s ≠ 1 := by intro h; apply hne; linear_combination h / 2
    change G s = F s + logCorrection / (s-1/2)
    rw [decomposition s hR, reg_eq NZ hs]
    dsimp [G]
    rw [small_coeff.2]
    have A : s - 1/2 ≠ 0 := sub_ne_zero.mpr hne
    have B : (2 : ℂ) * s - 1 ≠ 0 := sub_ne_zero.mpr NZ
    field_simp
    ring
  · dsimp [G]
    rw [half_value, E, logDeriv_apply, deriv_riemannZeta₁_one, riemannZeta₁_one, div_one,
      small_coeff.1, tail]
    push_cast
    simp [div_eq_mul_inv]
    ring
