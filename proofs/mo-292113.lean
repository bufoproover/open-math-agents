import OMAStatements.S_mo_292113

open MeasureTheory Set Filter AddCircle
open scoped BigOperators Topology ENNReal Pointwise ComplexConjugate

namespace OMA

noncomputable def bbExp (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)
noncomputable def bbOmega (L : ℝ) (j : ℤ) : ℝ := 2 * Real.pi * j / L
noncomputable def bbChar (μ : Measure ℝ) (w : ℝ) : ℂ := ∫ t, bbExp (w * t) ∂μ
noncomputable def bbF (μ : Measure ℝ) (L t : ℝ) : ℂ := (μ.real (Iic t) : ℂ) - (μ.real univ / L : ℝ) * (t : ℂ)

lemma bbExp_cont : Continuous bbExp := by unfold bbExp; fun_prop
lemma bbExp_norm (t : ℝ) : ‖bbExp t‖ = 1 := by simp [bbExp, Complex.norm_exp]
lemma bbExp_add (s t : ℝ) : bbExp (s + t) = bbExp s * bbExp t := by
  simp [bbExp, add_mul, Complex.exp_add]
lemma bbExp_neg (t : ℝ) : bbExp (-t) = conj (bbExp t) := by
  unfold bbExp
  rw [← Complex.exp_conj]
  simp [mul_neg, neg_mul]
lemma bbChar_neg (μ : Measure ℝ) [IsFiniteMeasure μ] (w : ℝ) : bbChar μ (-w) = conj (bbChar μ w) := by
  have hi : Integrable (fun t : ℝ => bbExp (w * t)) μ :=
    Integrable.of_bound (bbExp_cont.comp (by fun_prop)).aestronglyMeasurable 1 (Eventually.of_forall fun t => (bbExp_norm _).le)
  simp only [bbChar, neg_mul, bbExp_neg]
  exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hi
lemma bbOmega_neg (L : ℝ) (j : ℤ) : bbOmega L (-j) = -bbOmega L j := by simp [bbOmega, neg_div]
lemma bbFourier (L : ℝ) (j : ℤ) (t : ℝ) : fourier j (t : AddCircle L) = bbExp (bbOmega L j * t) := by
  rw [fourier_coe_apply]; congr 1; simp only [bbOmega, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_intCast]; ring

lemma bbCDF_cont (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] {L : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc 0 L) : ContinuousOn (fun t => μ.real (Iic t)) (Icc 0 L) := by
  have hi : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const _
  refine (hi.continuous_primitive (-1)).continuousOn.congr ?_
  intro t ht
  change μ.real (Iic t) = ∫ x in (-1 : ℝ)..t, (1 : ℝ) ∂μ
  rw [intervalIntegral.integral_of_le (show -1 ≤ t by linarith [ht.1]), setIntegral_const, smul_eq_mul, mul_one]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hμ] with x hx
  apply propext
  exact ⟨fun hx' => ⟨by linarith [hx.1], hx'⟩, fun hx' => hx'.2⟩

lemma bbFubini (μ : Measure ℝ) [IsFiniteMeasure μ] (L : ℝ) (hL : 0 < L)
    (c : ℂ) (hc : ∀ x : ℝ, ‖Complex.exp (c * x)‖ = 1) :
    (∫ t in (0 : ℝ)..L, Complex.exp (c * t) * (μ.real (Iic t) : ℂ)) =
    ∫ x, (∫ t in (0 : ℝ)..L, (Ici x).indicator (fun t : ℝ => Complex.exp (c * t)) t) ∂μ := by
  simp only [intervalIntegral.integral_of_le hL.le]
  let ν := volume.restrict (Ioc (0 : ℝ) L)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let f : ℝ × ℝ → ℂ := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => Complex.exp (c * p.1))
  have hm : Measurable f := (by fun_prop : Continuous (fun p : ℝ × ℝ => Complex.exp (c * p.1))).measurable.indicator (measurableSet_le measurable_snd measurable_fst)
  have hf : Integrable (Function.uncurry (fun t x => f (t,x))) (ν.prod μ) := Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun p => by
    change ‖f p‖ ≤ 1
    by_cases hp : p.2 ≤ p.1 <;> simp [f, hp, hc])
  change (∫ t, Complex.exp (c * t) * (μ.real (Iic t) : ℂ) ∂ν) = ∫ x, (∫ t, f (t,x) ∂ν) ∂μ
  rw [← integral_integral_swap hf]
  apply integral_congr_ae
  filter_upwards with t
  have hh : (fun x => f (t, x)) = (Iic t).indicator (fun _ : ℝ => Complex.exp (c * t)) := by
    ext x
    simp [f, indicator_apply]
  rw [hh, integral_indicator measurableSet_Iic, setIntegral_const, Complex.real_smul, mul_comm]

lemma bbCutIntegral {L x : ℝ} (hx : x ∈ Icc 0 L) (c : ℂ) (hL : 0 < L) (hc : c ≠ 0) :
    (∫ t in (0 : ℝ)..L, (Ici x).indicator (fun t : ℝ => Complex.exp (c * t)) t) =
      (Complex.exp (c * L) - Complex.exp (c * x)) / c := by
  by_cases h : x = 0
  · subst x
    rw [← integral_exp_mul_complex hc]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hL.le] at ht
    exact indicator_of_mem (show t ∈ Ici (0 : ℝ) from ht.1) _
  · rw [intervalIntegral.integral_of_le hL.le, ← integral_indicator measurableSet_Ioc]
    have hh : (Ioc (0 : ℝ) L).indicator ((Ici x).indicator fun t : ℝ => Complex.exp (c * t)) =
        (Icc x L).indicator (fun t : ℝ => Complex.exp (c * t)) := by
      funext t
      have hx₀ := lt_of_le_of_ne hx.1 (Ne.symm h)
      have he : (0 < t ∧ t ≤ L) ∧ x ≤ t ↔ x ≤ t ∧ t ≤ L :=
        ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hx₀.trans_le h.1, h.2⟩, h.1⟩⟩
      simp only [indicator_apply, mem_Ioc, mem_Ici, mem_Icc, ← he, ite_and]
    rw [hh, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx.2, integral_exp_mul_complex hc]

lemma bbLinearIntegral (L : ℝ) (c : ℂ) (hc : c ≠ 0) (h1 : Complex.exp (c * L) = 1) :
    (∫ t in (0 : ℝ)..L, (t : ℂ) * Complex.exp (c * t)) = (L : ℂ) / c := by
  let v : ℝ → ℂ := fun t => Complex.exp (c * t) / c
  have hv (t) (_ : t ∈ uIcc (0 : ℝ) L) : HasDerivAt v (Complex.exp (c * t)) t := by
    have h : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul c
    simpa [v, hc, mul_div_cancel_right₀] using h.cexp.div_const c
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := L)
    (fun t _ => (hasDerivAt_id t).ofReal_comp) hv
    ((continuous_const : Continuous (fun _ : ℝ => (1 : ℂ))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t : ℝ => Complex.exp (c * t))).intervalIntegrable _ _)
  simp only [id_eq, Complex.ofReal_one, one_mul] at h
  rw [h]
  simp only [v, Complex.ofReal_zero, zero_mul, sub_zero, h1]
  rw [intervalIntegral.integral_div, integral_exp_mul_complex hc]
  simp [h1, div_eq_mul_inv]

lemma bbFourierCoeff {L : ℝ} (hL : 0 < L) [Fact (0 < L)] (μ : Measure ℝ)
    [IsFiniteMeasure μ] [NullSingletonClass μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc 0 L) {j : ℤ} (hj : j ≠ 0) :
    fourierCoeff (AddCircle.liftIoc L 0 (bbF μ L)) j = bbChar μ (-bbOmega L j) / (2 * (Real.pi : ℂ) * j * Complex.I) := by
  let F := bbF μ L
  let D : ℂ := 2 * (Real.pi : ℂ) * j * Complex.I
  let c : ℂ := -D / L
  have hDn : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) (by exact_mod_cast hj)) Complex.I_ne_zero
  have hLn : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hcc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hDn) hLn
  have hc (x : ℝ) : ‖Complex.exp (c * x)‖ = 1 := by
    simp [c, D, div_eq_mul_inv, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have h1 : Complex.exp (c * L) = 1 := by
    have he : c * (L : ℂ) = ((-j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [c, D]; push_cast; field_simp [hLn]
    rw [he, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  have hker (t : ℝ) : fourier (-j) (t : AddCircle L) = Complex.exp (c * t) := by
    rw [fourier_coe_apply]; congr 1; push_cast; simp [c, D]; ring
  change fourierCoeff (AddCircle.liftIoc L 0 F) j = _
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  have he : (∫ t in (0 : ℝ)..L, fourier (-j) (t : AddCircle L) • AddCircle.liftIoc L 0 F (t : AddCircle L)) =
      ∫ t in (0 : ℝ)..L, Complex.exp (c * t) * F t := by
    simp only [intervalIntegral.integral_of_le hL.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [AddCircle.liftIoc_zero_coe_apply ht, hker, smul_eq_mul]
  rw [he]
  have hC : ContinuousOn (fun t : ℝ => Complex.exp (c * t) * (μ.real (Iic t) : ℂ)) (Icc 0 L) :=
    (by fun_prop : Continuous (fun t : ℝ => Complex.exp (c * t))).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn (bbCDF_cont μ hμ))
  have hD : Continuous (fun t : ℝ => ((μ.real univ / L : ℝ) : ℂ) * ((t : ℂ) * Complex.exp (c * t))) := by fun_prop
  have hadd : (fun t : ℝ => Complex.exp (c * t) * F t) = fun t : ℝ =>
    Complex.exp (c * t) * (μ.real (Iic t) : ℂ) - ((μ.real univ / L : ℝ) : ℂ) * ((t : ℂ) * Complex.exp (c * t)) := by
    funext t; dsimp [F, bbF]; ring
  rw [hadd, intervalIntegral.integral_sub (hC.intervalIntegrable_of_Icc hL.le) (hD.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, bbLinearIntegral L c hcc h1, bbFubini μ L hL c hc]
  have hcut : (∫ x, (∫ t in (0 : ℝ)..L, (Ici x).indicator (fun t : ℝ => Complex.exp (c * t)) t) ∂μ) =
      ∫ x : ℝ, (1 - Complex.exp (c * x)) / c ∂μ := by
    apply integral_congr_ae
    filter_upwards [hμ] with t ht
    rw [bbCutIntegral ht c hL hcc, h1]
  have hchar : (∫ x : ℝ, Complex.exp (c * x) ∂μ) = bbChar μ (-bbOmega L j) := by
    congr 1
    funext x
    unfold bbExp bbOmega
    congr 1
    push_cast
    simp [c, D]; ring
  rw [hcut, integral_div, integral_sub (integrable_const _) (Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => (hc x).le)), integral_const, hchar]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, mul_one]
  change _ = bbChar μ (-bbOmega L j) / D
  dsimp only [c]
  field_simp [hLn, hDn] <;> ring

lemma bbFseries {L : ℝ} (hL : 0 < L) (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc 0 L) (s : ℝ) (hs : s ∈ Icc 0 L)
    (habs : Summable (fun k : ℕ => ‖bbChar μ (bbOmega L ((k : ℤ) + 1))‖ / (2 * Real.pi * ((k : ℝ) + 1)))) :
    HasSum (fun k : ℕ => ((1 - bbExp (-(bbOmega L ((k : ℤ) + 1) * s))) *
      bbChar μ (bbOmega L ((k : ℤ) + 1))).im / (Real.pi * ((k : ℝ) + 1)))
      (μ.real (Iic s) - μ.real univ / L * s) := by
  letI : Fact (0 < L) := ⟨hL⟩
  let F := bbF μ L
  have hz : μ.real (Iic 0) = 0 := by
    have he : μ (Iic 0) = μ {0} := measure_congr (by
      filter_upwards [hμ] with t ht
      apply propext
      change t ≤ 0 ↔ t = 0
      exact ⟨fun h => le_antisymm h ht.1, fun h => h.le⟩)
    simp [Measure.real, he]
  have htop : μ.real (Iic L) = μ.real univ := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hμ] with t ht
    apply propext
    change t ∈ Iic L ↔ t ∈ (univ : Set ℝ)
    exact ⟨fun _ => mem_univ t, fun _ => ht.2⟩
  have h0 : F 0 = 0 := by simp [F, bbF, hz]
  have h1 : F L = 0 := by simp [F, bbF, htop, hL.ne']
  have hfc : ContinuousOn F (Icc 0 L) :=
    (Complex.continuous_ofReal.comp_continuousOn (bbCDF_cont μ hμ)).sub (by fun_prop)
  let f : C(AddCircle L, ℂ) := ⟨AddCircle.liftIoc L 0 F, AddCircle.liftIoc_zero_continuous (h0.trans h1.symm) hfc⟩
  have hf (t : ℝ) (ht : t ∈ Icc 0 L) : f (t : AddCircle L) = F t := by
    change AddCircle.liftIoc L 0 F (t : AddCircle L) = F t
    by_cases ht₀ : t = 0
    · subst t
      have hL0 : ((L : ℝ) : AddCircle L) = ((0 : ℝ) : AddCircle L) := by simp
      rw [← hL0]
      exact (AddCircle.liftIoc_zero_coe_apply (f := F) ⟨hL, le_rfl⟩).trans (h1.trans h0.symm)
    · exact AddCircle.liftIoc_zero_coe_apply (f := F) ⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀), ht.2⟩
  let a := fourierCoeff (⇑f)
  have ha (j : ℤ) (hj : j ≠ 0) : a j = bbChar μ (-bbOmega L j) / (2 * (Real.pi : ℂ) * j * Complex.I) := bbFourierCoeff hL μ hμ hj
  have haNeg (j : ℤ) (hj : j ≠ 0) : a (-j) = conj (a j) := by
    rw [ha _ (neg_ne_zero.mpr hj), ha _ hj, bbOmega_neg, neg_neg, bbChar_neg]
    simp [mul_neg, neg_mul, show conj (2 : ℂ) = 2 by exact map_ofNat _ _]
  have hn (k : ℕ) : ‖a (-((k : ℤ) + 1))‖ = ‖bbChar μ (bbOmega L ((k : ℤ) + 1))‖ / (2 * Real.pi * ((k : ℝ) + 1)) := by
    have hjn : ‖((-((k : ℤ) + 1) : ℤ) : ℂ)‖ = (k : ℝ) + 1 := by
      rw [Int.cast_neg, norm_neg, ← Complex.ofReal_intCast, Complex.norm_real]
      push_cast
      exact abs_of_nonneg (by positivity)
    rw [ha _ (by omega), bbOmega_neg, neg_neg, norm_div, norm_mul, norm_mul, norm_mul, hjn]
    simp [abs_of_pos Real.pi_pos]
  have habs' : Summable (fun j : ℤ => ‖a j‖) := by
    apply Summable.of_add_one_of_neg_add_one
    · exact habs.congr fun k => by rw [← hn, haNeg _ (by omega), Complex.norm_conj]
    · exact habs.congr fun k => (hn k).symm
  have has := has_pointwise_sum_fourier_series_of_summable habs'.of_norm (s : AddCircle L)
  have has0 := has_pointwise_sum_fourier_series_of_summable habs'.of_norm ((0 : ℝ) : AddCircle L)
  rw [hf s hs] at has
  rw [hf 0 ⟨le_rfl, hL.le⟩, h0] at has0
  let g : ℤ → ℂ := fun j => a j * (fourier j (s : AddCircle L) - 1)
  have hgs : HasSum g (F s) := by
    simpa only [g, mul_sub, mul_one, AddCircle.coe_zero, fourier_eval_zero, sub_zero, smul_eq_mul] using has.sub has0
  have hg0 : g 0 = 0 := by simp [g]
  have hpair := hgs.nat_add_neg
  rw [hg0, add_zero] at hpair
  have hp := (hasSum_nat_add_iff' 1).mpr hpair
  simp only [Finset.sum_range_one, Nat.cast_zero, neg_zero, hg0, add_zero, sub_zero, Nat.cast_add, Nat.cast_one] at hp
  have hh := Complex.reCLM.hasSum hp
  have hres : (F s).re = μ.real (Iic s) - μ.real univ / L * s := by simp [F, bbF, Complex.mul_re]
  change HasSum (fun k : ℕ => (g ((k : ℤ) + 1) + g (-((k : ℤ) + 1))).re) (F s).re at hh
  rw [hres] at hh
  apply hh.congr_fun
  intro k
  let j : ℤ := (k : ℤ) + 1
  have hj : j ≠ 0 := by dsimp [j]; omega
  have hgn : g j = conj (g (-j)) := by
    rw [show g (-j) = conj (g j) by
      dsimp only [g]
      rw [haNeg j hj, bbFourier, bbFourier, bbOmega_neg, neg_mul, bbExp_neg]
      simp]
    simp
  change _ = (g j + g (-j)).re
  rw [hgn, Complex.add_re, Complex.conj_re]
  have he : g (-j) = ((1 - bbExp (-(bbOmega L j * s))) * bbChar μ (bbOmega L j)) / (2 * (Real.pi : ℂ) * j * Complex.I) := by
    dsimp only [g]
    rw [ha _ (neg_ne_zero.mpr hj), bbOmega_neg, neg_neg, bbFourier, bbOmega_neg, neg_mul]
    push_cast
    simp only [mul_neg, neg_mul, div_neg]
    ring
  rw [he]
  have he' (z : ℂ) (p : ℝ) : (z / ((p : ℂ) * Complex.I)).re = z.im / p := by
    rw [mul_comm (p : ℂ), ← div_div, div_eq_mul_inv z Complex.I, Complex.inv_I, Complex.div_ofReal_re]
    simp
  rw [show 2 * (Real.pi : ℂ) * (j : ℂ) = ((2 * Real.pi * ((k : ℝ) + 1) : ℝ) : ℂ) by simp [j], he']
  dsimp only [j]
  have hkn : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hkn] <;> ring

lemma bbFresnel (w a b : ℝ) :
    S_mo_292113.fresnelFactor w a b = ∫ t in a..b, bbExp (w * t ^ 2) := by
  have h : IntervalIntegrable (fun t : ℝ => bbExp (w * t ^ 2)) volume a b :=
    (bbExp_cont.comp (by fun_prop)).intervalIntegrable _ _
  apply Complex.ext
  · change _ = Complex.reCLM (∫ t in a..b, bbExp (w * t ^ 2))
    rw [← Complex.reCLM.intervalIntegral_comp_comm h]
    simp only [S_mo_292113.fresnelFactor, Complex.reCLM_apply, bbExp, Complex.exp_re,
      Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
      Real.exp_zero, one_mul]
  · change _ = Complex.imCLM (∫ t in a..b, bbExp (w * t ^ 2))
    rw [← Complex.imCLM.intervalIntegral_comp_comm h]
    simp only [S_mo_292113.fresnelFactor, Complex.imCLM_apply, bbExp, Complex.exp_im,
      Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
      Real.exp_zero, one_mul]

lemma bbDeriv (w : ℝ) (x : ℝ) : HasDerivAt (fun t : ℝ => bbExp (w * t ^ 2))
    (bbExp (w * x ^ 2) * ((2 * w * x : ℝ) : ℂ) * Complex.I) x := by
  have h : HasDerivAt (fun y : ℝ => w * y ^ 2) (2 * w * x) x := by
    simpa [Pi.pow_apply, id, mul_comm, mul_left_comm, mul_assoc] using (((hasDerivAt_id x).pow 2).const_mul w)
  convert (h.ofReal_comp.mul_const Complex.I).cexp using 1 <;> simp only [bbExp] <;> ring

lemma bbTail {b : ℝ} (hb : 1 ≤ b) : ‖∫ t in 1..b, bbExp (t ^ 2)‖ ≤ 3 := by
  let u : ℝ → ℂ := fun t => (t : ℂ)⁻¹ * (2 * Complex.I)⁻¹
  let u' : ℝ → ℂ := fun t => -((t : ℂ) ^ 2)⁻¹ * (2 * Complex.I)⁻¹
  let v : ℝ → ℂ := fun t => bbExp (t ^ 2)
  let v' : ℝ → ℂ := fun t => bbExp (t ^ 2) * ((2 * 1 * t : ℝ) : ℂ) * Complex.I
  have ht₀ (t : ℝ) (ht : t ∈ uIcc 1 b) : 0 < t := by rw [uIcc_of_le hb] at ht; linarith [ht.1]
  have hu (t) (ht : t ∈ uIcc 1 b) : HasDerivAt u (u' t) t := by
    simpa [u, u', id, div_eq_mul_inv] using (((hasDerivAt_id t).ofReal_comp.inv (by exact_mod_cast (ht₀ t ht).ne')).mul_const ((2 * Complex.I)⁻¹))
  have hv (t) (_ : t ∈ uIcc 1 b) : HasDerivAt v (v' t) t := by simpa [v, v'] using bbDeriv 1 t
  have huc : ContinuousOn u' (uIcc 1 b) := by
    apply (ContinuousOn.inv₀ (by fun_prop : ContinuousOn (fun t : ℝ => (t : ℂ) ^ 2) _) ?_).neg.mul continuousOn_const
    exact fun t ht => pow_ne_zero _ (by exact_mod_cast (ht₀ t ht).ne')
  have hvc : Continuous v' := ((bbExp_cont.comp (by fun_prop)).mul (by fun_prop)).mul continuous_const
  have heq : (∫ t in 1..b, bbExp (t ^ 2)) = (∫ t in 1..b, u t * v' t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast (ht₀ t ht).ne'
    simp only [u, v', Complex.ofReal_mul, Complex.ofReal_ofNat, mul_one]
    field_simp [ht', Complex.I_ne_zero]
  have hn (t : ℝ) (ht : 1 ≤ t) : ‖u t * v t‖ ≤ 1 := by
    simp only [u, v, norm_mul, norm_inv, bbExp_norm, mul_one, Complex.norm_ofNat, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ t)]
    linarith [inv_le_one_of_one_le₀ ht]
  have hInv : IntervalIntegrable (fun t : ℝ => t⁻¹ ^ 2) volume 1 b := by
    apply ContinuousOn.intervalIntegrable
    exact (continuousOn_id.inv₀ fun t ht => (ht₀ t ht).ne').pow _
  have hn' : ‖∫ t in 1..b, u' t * v t‖ ≤ 1 := by
    calc
      _ ≤ ∫ t in 1..b, ‖u' t * v t‖ := intervalIntegral.norm_integral_le_integral_norm hb
      _ ≤ ∫ t in 1..b, t⁻¹ ^ 2 := by
        apply intervalIntegral.integral_mono_on hb
        · exact ((huc.mul (bbExp_cont.comp (by fun_prop)).continuousOn).intervalIntegrable).norm
        · exact hInv
        · intro t ht
          simp only [u', v, norm_mul, norm_neg, norm_inv, norm_pow, bbExp_norm, mul_one,
            Complex.norm_ofNat, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [ht.1] : 0 ≤ t), inv_pow]
          linarith [inv_nonneg.mpr (sq_nonneg t)]
      _ ≤ 1 := by
        have he : (∫ t : ℝ in 1..b, t⁻¹ ^ 2) = -b⁻¹ - (-1 : ℝ) := by
          have H (t) (ht : t ∈ uIcc 1 b) : HasDerivAt (fun t : ℝ => -t⁻¹) (t⁻¹ ^ 2) t := by
            convert ((hasDerivAt_id t).inv (ht₀ t ht).ne').neg using 1 <;> first | rfl | simp [id, inv_pow, div_eq_mul_inv]
          simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt H hInv
        rw [he]
        linarith [inv_nonneg.mpr (show 0 ≤ b by linarith)]
  rw [heq, intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv huc.intervalIntegrable (hvc.intervalIntegrable _ _)]
  exact (norm_sub_le _ _).trans (by linarith [norm_sub_le (u b * v b) (u 1 * v 1), hn b hb, hn 1 le_rfl])

lemma bbPrimitive (b : ℝ) : ‖∫ t in 0..b, bbExp (t ^ 2)‖ ≤ 4 := by
  have hci : Continuous (fun t : ℝ => bbExp (t ^ 2)) := bbExp_cont.comp (by fun_prop)
  have h (b : ℝ) (hb : 0 ≤ b) : ‖∫ t in 0..b, bbExp (t ^ 2)‖ ≤ 4 := by
    have h₁ (x : ℝ) : ‖∫ t in 0..x, bbExp (t ^ 2)‖ ≤ |x| := by
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x) (C := 1)
        (fun t _ => (bbExp_norm (t ^ 2)).le)
    by_cases h₂ : 1 ≤ b
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hci.intervalIntegrable (μ := volume) 0 1)
        (hci.intervalIntegrable 1 b)]
      exact (norm_add_le _ _).trans (by linarith [h₁ 1, bbTail h₂, abs_one (α := ℝ)])
    · exact (h₁ b).trans (by rw [abs_of_nonneg hb]; linarith)
  by_cases hb : 0 ≤ b
  · exact h b hb
  · have hh := h (-b) (by linarith)
    have he := intervalIntegral.integral_comp_neg (a := b) (b := 0) (fun t => bbExp (t ^ 2))
    simp only [even_two.neg_pow, neg_zero] at he
    rw [← he, intervalIntegral.integral_symm (0 : ℝ) b, norm_neg] at hh
    exact hh

lemma bbBound {w : ℝ} (hw : 0 < w) (a b : ℝ) :
    ‖∫ t in a..b, bbExp (w * t ^ 2)‖ ≤ 8 / Real.sqrt w := by
  have hp := Real.sqrt_pos.2 hw
  have he : (fun t : ℝ => bbExp (w * t ^ 2)) = fun t => bbExp ((Real.sqrt w * t) ^ 2) := by
    funext t
    rw [mul_pow, Real.sq_sqrt hw.le]
  rw [he, intervalIntegral.integral_comp_mul_left (fun t => bbExp (t ^ 2)) hp.ne', norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp), div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hp.le)
  have hci : Continuous (fun t : ℝ => bbExp (t ^ 2)) := bbExp_cont.comp (by fun_prop)
  have hh (a b : ℝ) : (∫ t in a..b, bbExp (t ^ 2)) = (∫ t in 0..b, bbExp (t ^ 2)) - ∫ t in 0..a, bbExp (t ^ 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hci.intervalIntegrable (μ := volume) 0 a) (hci.intervalIntegrable a b)]
    abel
  rw [hh]
  exact (norm_sub_le _ _).trans (by linarith [bbPrimitive (Real.sqrt w * b), bbPrimitive (Real.sqrt w * a)])

lemma bbBoundSeries (L C : ℝ) (hL : 0 < L) :
    Summable (fun k : ℕ => C / (Real.sqrt (2 * Real.pi * ((k : ℝ) + 1) / L) * (2 * Real.pi * ((k : ℝ) + 1)))) := by
  have hc : 0 < 2 * Real.pi / L := by positivity
  have h : Summable (fun k : ℕ => 1 / ((k : ℝ) ^ (3 / 2 : ℝ))) := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hs := (summable_nat_add_iff 1).mpr h
  have hss := hs.mul_left (C / (Real.sqrt (2 * Real.pi / L) * (2 * Real.pi)))
  apply hss.congr
  intro k
  push_cast
  have hpos : 0 < (k : ℝ) + 1 := by positivity
  rw [show 2 * Real.pi * ((k : ℝ) + 1) / L = (2 * Real.pi / L) * ((k : ℝ) + 1) by ring,
    Real.sqrt_mul hc.le, Real.sqrt_eq_rpow ((k : ℝ) + 1),
    show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add hpos, Real.rpow_one]
  field_simp

noncomputable def bbQ {n : ℕ} (z : Fin n → ℝ) : ℝ := ∑ j, z j ^ 2
lemma bbQ_cont {n : ℕ} : Continuous (@bbQ n) := by unfold bbQ; fun_prop
lemma bbQ_norm {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : bbQ z.ofLp = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [bbQ, Real.norm_eq_abs, sq_abs]
lemma bbNull {n : ℕ} (hn : 0 < n) (c : ℝ) : volume {z : Fin n → ℝ | bbQ z = c} = 0 := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  change volume (bbQ ⁻¹' {c}) = 0
  rw [← hp.measure_preimage (bbQ_cont.measurable (measurableSet_singleton c)).nullMeasurableSet]
  by_cases hc : 0 ≤ c
  · have hset : (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' (bbQ ⁻¹' {c}) = Metric.sphere 0 (Real.sqrt c) := by
      ext y
      change bbQ y.ofLp = c ↔ y ∈ Metric.sphere 0 (Real.sqrt c)
      rw [bbQ_norm, Metric.mem_sphere, dist_zero_right]
      calc
        ‖y‖ ^ 2 = c ↔ ‖y‖ ^ 2 = (Real.sqrt c) ^ 2 := by rw [Real.sq_sqrt hc]
        _ ↔ ‖y‖ = Real.sqrt c := sq_eq_sq₀ (norm_nonneg y) (Real.sqrt_nonneg c)
    rw [hset]
    exact volume.addHaar_sphere _ _
  · have he : bbQ ⁻¹' {c} = (∅ : Set (Fin n → ℝ)) := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hh : 0 ≤ bbQ z := Finset.sum_nonneg fun i _ => sq_nonneg (z i)
      exact hc (hh.trans_eq hz)
    simp [he]

lemma bbScale {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    let a : Fin n → ℝ := fun i => -(x i) / r
    let b : Fin n → ℝ := fun i => (1 - x i) / r
    let B := Set.univ.pi (fun i => Icc (a i) (b i))
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real (S_mo_292113.ballCubeIntersection r x) =
       r ^ n * (volume : Measure (Fin n → ℝ)).real (B ∩ bbQ ⁻¹' Iic 1) := by
  dsimp only
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  let B := Set.univ.pi (fun i : Fin n => Icc (-(x i) / r) ((1 - x i) / r))
  let S := e ⁻¹' (B ∩ bbQ ⁻¹' Iic 1)
  have hs : MeasurableSet (B ∩ bbQ ⁻¹' Iic 1) :=
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).inter (bbQ_cont.measurable measurableSet_Iic)
  have he : (volume : Measure (EuclideanSpace ℝ (Fin n))) S = volume (B ∩ bbQ ⁻¹' Iic 1) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage hs.nullMeasurableSet
  have hset : S_mo_292113.ballCubeIntersection r x = (fun y : EuclideanSpace ℝ (Fin n) => x + y) '' (r • S) := by
    ext z
    constructor
    · rintro ⟨hz, hbox⟩
      refine ⟨z - x, ⟨r⁻¹ • (z - x), ?_, ?_⟩, by abel⟩
      · change (r⁻¹ • (z - x) : EuclideanSpace ℝ (Fin n)).ofLp ∈ B ∩ bbQ ⁻¹' Iic 1
        constructor
        · simp only [B, Set.mem_univ_pi, Set.mem_Icc, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          intro i
          have hi : 0 ≤ z i ∧ z i ≤ 1 := hbox i
          constructor <;> rw [← div_eq_inv_mul, div_le_div_iff_of_pos_right hr] <;> linarith [hi.1, hi.2]
        · change bbQ (r⁻¹ • (z - x) : EuclideanSpace ℝ (Fin n)).ofLp ≤ 1
          rw [bbQ_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
          have hh : ‖z - x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
          have hle : r⁻¹ * ‖z - x‖ ≤ 1 := by rw [← div_eq_inv_mul, div_le_iff₀ hr, one_mul]; exact hh
          nlinarith [mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg (z - x))]
      · change r • (r⁻¹ • (z - x)) = z - x
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
      change u.ofLp ∈ B ∩ bbQ ⁻¹' Iic 1 at hu
      rcases hu with ⟨hu, hq⟩
      change bbQ u.ofLp ≤ 1 at hq
      rw [bbQ_norm] at hq
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        exact mul_le_of_le_one_right hr.le (by nlinarith [norm_nonneg u])
      · intro i
        have hi := Set.mem_univ_pi.mp hu i
        change -(x i) / r ≤ u i ∧ u i ≤ (1 - x i) / r at hi
        have h₁ := (div_le_iff₀ hr).mp hi.1
        have h₂ := (le_div_iff₀ hr).mp hi.2
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        constructor <;> nlinarith
  rw [hset]
  change (volume ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' (r • S))).toReal = _
  have H : (fun y : EuclideanSpace ℝ (Fin n) => x + y) '' (r • S) = (fun y => -x + y) ⁻¹' (r • S) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [add_assoc] using hy
    · intro h
      exact ⟨-x + z, h, by abel⟩
  rw [H, measure_preimage_add, Measure.addHaar_smul, he]
  simp [ENNReal.toReal_mul, abs_of_pos hr, ENNReal.toReal_ofReal (pow_nonneg hr.le _), Measure.real, B]

lemma bbProd {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i) (w : ℝ) :
    (∫ z in Set.univ.pi (fun i => Icc (a i) (b i)), bbExp (w * bbQ z)) =
      ∏ i, ∫ t in a i..b i, bbExp (w * t ^ 2) := by
  classical
  let f : (i : Fin n) → ℝ → ℂ := fun i => (Icc (a i) (b i)).indicator (fun t => bbExp (w * t ^ 2))
  have he (z : Fin n → ℝ) : bbExp (w * bbQ z) = ∏ i, bbExp (w * z i ^ 2) := by
    simp only [bbQ, Finset.mul_sum]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp [bbExp]
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, bbExp_add, ih]
  rw [← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc)]
  have hf : (Set.univ.pi (fun i => Icc (a i) (b i))).indicator (fun z => bbExp (w * bbQ z)) = fun z => ∏ i, f i (z i) := by
    funext z
    by_cases hz : ∀ i, z i ∈ Icc (a i) (b i)
    · rw [indicator_of_mem (Set.mem_univ_pi.mpr hz), he]
      apply Finset.prod_congr rfl
      intro i _
      exact (indicator_of_mem (hz i) (fun t : ℝ => bbExp (w * t ^ 2))).symm
    · obtain ⟨i, hi⟩ := not_forall.mp hz
      simp only [indicator_apply, Set.mem_univ_pi, hz, if_false]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [f, hi]
  rw [hf, integral_fintype_prod_volume_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (hab i), integral_Icc_eq_integral_Ioc]

lemma bbMass {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i) :
    (volume : Measure (Fin n → ℝ)).real (Set.univ.pi (fun i => Icc (a i) (b i))) = ∏ i, (b i - a i) := by
  rw [Measure.real, volume_pi_pi]
  simp [Real.volume_Icc, ENNReal.toReal_prod, sub_nonneg.mpr (hab _)]

lemma bbQ_le {n : ℕ} (a b z : Fin n → ℝ) (hz : z ∈ Set.univ.pi (fun i => Icc (a i) (b i))) :
    bbQ z ≤ ∑ i, max (a i ^ 2) (b i ^ 2) := by
  apply Finset.sum_le_sum
  intro i _
  have hi := Set.mem_univ_pi.mp hz i
  by_cases h : 0 ≤ z i
  · exact (pow_le_pow_left₀ h hi.2 2).trans (le_max_right _ _)
  · have hh : 0 ≤ -z i := by linarith
    have hle := pow_le_pow_left₀ hh (neg_le_neg hi.1) 2
    simp only [even_two.neg_pow] at hle
    exact hle.trans (le_max_left _ _)

noncomputable def bbPush {n : ℕ} (a b : Fin n → ℝ) : Measure ℝ :=
  Measure.map bbQ (volume.restrict (Set.univ.pi (fun i => Icc (a i) (b i))))

lemma bbPushFinite {n : ℕ} (a b : Fin n → ℝ) : IsFiniteMeasure (bbPush a b) := by
  have h : IsCompact (Set.univ.pi (fun i : Fin n => Icc (a i) (b i))) := isCompact_univ_pi fun _ => isCompact_Icc
  letI : IsFiniteMeasure (volume.restrict (Set.univ.pi (fun i : Fin n => Icc (a i) (b i)))) := ⟨by simpa using h.measure_lt_top⟩
  unfold bbPush
  infer_instance

lemma bbPushAtoms {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ) : NullSingletonClass (bbPush a b) := by
  constructor
  intro t
  rw [bbPush, Measure.map_apply bbQ_cont.measurable (measurableSet_singleton t)]
  exact le_antisymm ((Measure.restrict_le_self _).trans_eq (bbNull hn t)) bot_le

lemma bbPushIic {n : ℕ} (a b : Fin n → ℝ) (t : ℝ) :
    (bbPush a b).real (Iic t) = volume.real (Set.univ.pi (fun i => Icc (a i) (b i)) ∩ bbQ ⁻¹' Iic t) := by
  simp [bbPush, Measure.real, Measure.map_apply bbQ_cont.measurable measurableSet_Iic,
    Measure.restrict_apply (bbQ_cont.measurable measurableSet_Iic), inter_comm]

lemma bbPushUniv {n : ℕ} (a b : Fin n → ℝ) :
    (bbPush a b).real univ = volume.real (Set.univ.pi (fun i => Icc (a i) (b i))) := by
  simp [bbPush, Measure.real, Measure.map_apply bbQ_cont.measurable MeasurableSet.univ]

lemma bbPushAE {n : ℕ} (a b : Fin n → ℝ) (L : ℝ)
    (hL : ∀ z ∈ Set.univ.pi (fun i => Icc (a i) (b i)), bbQ z ≤ L) :
    ∀ᵐ t ∂bbPush a b, t ∈ Icc 0 L := by
  unfold bbPush
  apply (ae_map_iff bbQ_cont.measurable.aemeasurable (show MeasurableSet (Icc (0 : ℝ) L) from measurableSet_Icc)).mpr
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Icc)] with z hz
  exact ⟨Finset.sum_nonneg (fun i _ => sq_nonneg (z i)), hL z hz⟩

lemma bbPushProd {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i) (w : ℝ) :
    bbChar (bbPush a b) w = ∏ i, ∫ t in a i..b i, bbExp (w * t ^ 2) := by
  unfold bbChar bbPush
  have hc : Continuous (fun t : ℝ => bbExp (w * t)) := bbExp_cont.comp (by fun_prop)
  rw [integral_map bbQ_cont.measurable.aemeasurable hc.aestronglyMeasurable]
  exact bbProd a b hab w

lemma bbPushBound {n : ℕ} (i : Fin n) (a b : Fin n → ℝ) (hab : ∀ j, a j ≤ b j) {w : ℝ} (hw : 0 < w) :
    ‖bbChar (bbPush a b) w‖ ≤ (8 * ∏ j ∈ Finset.univ.erase i, (b j - a j)) / Real.sqrt w := by
  classical
  rw [bbPushProd a b hab, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [mul_comm (8 : ℝ), mul_div_assoc]
  calc
    _ ≤ (8 / Real.sqrt w) * ∏ j ∈ Finset.univ.erase i, ‖∫ t in a j..b j, bbExp (w * t ^ 2)‖ :=
      mul_le_mul_of_nonneg_right (bbBound hw _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ ≤ _ := by
      rw [mul_comm (8 / Real.sqrt w)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro j _
      simpa [abs_of_nonneg (sub_nonneg.mpr (hab j))] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := a j) (b := b j) (C := 1) (fun t _ => (bbExp_norm (w * t ^ 2)).le)

end OMA

open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_292113.main := by
  intro n hn r hr x hinter
  let i : Fin n := ⟨0, hn⟩
  letI : Nonempty (Fin n) := ⟨i⟩
  constructor
  · rintro rfl
    have H : (volume : Measure (EuclideanSpace ℝ (Fin n))) (S_mo_292113.ballCubeIntersection 0 x) = 0 := by
      apply measure_mono_null _ (measure_singleton x)
      simpa [S_mo_292113.ballCubeIntersection, Metric.closedBall_zero] using
        (inter_subset_left : Metric.closedBall x 0 ∩ {z | ∀ j : Fin n, 0 ≤ z j ∧ z j ≤ 1} ⊆ Metric.closedBall x 0)
    simp [Measure.real, H]
  · intro hr'
    let a : Fin n → ℝ := fun j => -(x j) / r
    let b : Fin n → ℝ := fun j => (1 - x j) / r
    let L : ℝ := ∑ j, max (a j ^ 2) (b j ^ 2)
    let s : ℝ := min 1 L
    have hab (j) : a j < b j := by dsimp [a, b]; rw [div_lt_div_iff_of_pos_right hr']; linarith
    have hL : 0 < L := by
      have hh : 0 < max (a i ^ 2) (b i ^ 2) := by
        by_cases h : a i = 0
        · exact (sq_pos_of_pos (h ▸ hab i)).trans_le (le_max_right _ _)
        · exact (sq_pos_of_ne_zero h).trans_le (le_max_left _ _)
      exact hh.trans_le (Finset.single_le_sum (fun j _ => (sq_nonneg (a j)).trans (le_max_left _ (b j ^ 2))) (Finset.mem_univ i))
    have hs : s ∈ Icc 0 L := ⟨le_min (by norm_num) hL.le, min_le_right _ _⟩
    let μ := bbPush a b
    letI : IsFiniteMeasure μ := bbPushFinite a b
    letI : NullSingletonClass μ := bbPushAtoms hn a b
    have hμ : ∀ᵐ t ∂μ, t ∈ Icc 0 L := bbPushAE a b L (fun z hz => bbQ_le a b z hz)
    let C : ℝ := 8 * ∏ j ∈ Finset.univ.erase i, (b j - a j)
    have hw (k : ℕ) : bbOmega L ((k : ℤ) + 1) = 2 * Real.pi * ((k : ℝ) + 1) / L := by simp [bbOmega]
    have habs : Summable (fun k : ℕ => ‖bbChar μ (bbOmega L ((k : ℤ) + 1))‖ / (2 * Real.pi * ((k : ℝ) + 1))) := by
      apply (bbBoundSeries L C hL).of_nonneg_of_le (fun _ => by positivity) ?_
      intro k
      rw [hw, ← div_div C]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact bbPushBound i a b (fun j => (hab j).le) (by positivity)
    have h := (bbFseries hL μ hμ s hs habs).mul_left (r ^ n)
    have hcut : μ.real (Iic s) = μ.real (Iic 1) := by
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [hμ] with t ht
      apply propext
      exact ⟨fun h => h.trans (min_le_left _ _), fun h => le_min h ht.2⟩
    have hV : volume.real (S_mo_292113.ballCubeIntersection r x) = r ^ n * μ.real (Iic s) := by
      rw [hcut, bbPushIic]
      exact bbScale x hr'
    have hM : μ.real univ = ∏ j, (b j - a j) := (bbPushUniv a b).trans (bbMass a b fun j => (hab j).le)
    have hp (w : ℝ) : bbChar μ w = ∏ j, S_mo_292113.fresnelFactor w (a j) (b j) := by
      simpa only [bbFresnel] using bbPushProd a b (fun j => (hab j).le) w
    change HasSum (fun k : ℕ => let w := 2 * Real.pi * ((k : ℝ) + 1) / L
      ; r ^ n * ((1 - bbExp (-(w * s))) *
      (∏ j, S_mo_292113.fresnelFactor w (a j) (b j))).im / (Real.pi * ((k : ℝ) + 1)))
      (volume.real (S_mo_292113.ballCubeIntersection r x) - r ^ n * (s / L) * (∏ j, (b j - a j)))
    rw [hV, ← hM, show r ^ n * μ.real (Iic s) - r ^ n * (s / L) * μ.real univ = r ^ n * (μ.real (Iic s) - μ.real univ / L * s) by ring]
    simpa only [hp, hw, mul_div_assoc] using h