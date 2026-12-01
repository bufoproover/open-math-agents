import OMAStatements.S_mo_122593

namespace Src.S_mo_122593
open MeasureTheory

noncomputable def dispersion (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, Complex.ofReal (g t) / (z - Complex.I * Complex.ofReal t) ∂volume

def Claim : Prop :=
    ∀ g : ℝ → ℝ,
      Function.Even g →
      AntitoneOn g (Set.Ici (0 : ℝ)) →
      (∀ t : ℝ, 0 ≤ g t) →
      Integrable g volume →
      (∫ t : ℝ, g t ∂volume) = 1 →
      ∀ y : ℝ,
        (1 / dispersion g (1 + Complex.I * Complex.ofReal y)).re ≤
          1 / (dispersion g 1).re 

end Src.S_mo_122593


open MeasureTheory Set

noncomputable def cg : ℝ → ℝ :=
  fun t => (Set.Icc (-10:ℝ) 10).indicator (fun _ => (1/40:ℝ)) t +
    (Set.Icc (-((10:ℝ)⁻¹:ℝ)) ((10:ℝ)⁻¹)).indicator (fun _ => (5/2:ℝ)) t

lemma mem_Icc_sym_of_nonneg {R t : ℝ} (ht : 0 ≤ t) :
    (t ∈ Set.Icc (-R) R ↔ t ≤ R) := by
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨by linarith [ht], h⟩

lemma mem_Icc_sym_neg (R t : ℝ) :
    ((-t) ∈ Set.Icc (-R) R ↔ t ∈ Set.Icc (-R) R) := by
  constructor <;> intro h <;> exact ⟨by linarith [h.1,h.2], by linarith [h.1,h.2]⟩

lemma cg_eq_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    cg t = (if t ≤ 10 then (1/40:ℝ) else 0) + (if t ≤ (10:ℝ)⁻¹ then (5/2:ℝ) else 0) := by
  unfold cg
  by_cases h1 : t ≤ 10
  · rw [Set.indicator_of_mem ((mem_Icc_sym_of_nonneg ht).2 h1)]
    by_cases h2 : t ≤ ((10:ℝ)⁻¹:ℝ)
    · rw [Set.indicator_of_mem ((mem_Icc_sym_of_nonneg ht).2 h2)]
      simp [h1,h2]
    · rw [Set.indicator_of_notMem (fun h => h2 ((mem_Icc_sym_of_nonneg ht).1 h))]
      simp [h1,h2]
  · rw [Set.indicator_of_notMem (fun h => h1 ((mem_Icc_sym_of_nonneg ht).1 h))]
    by_cases h2 : t ≤ ((10:ℝ)⁻¹:ℝ)
    · rw [Set.indicator_of_mem ((mem_Icc_sym_of_nonneg ht).2 h2)]
      simp [h1,h2]
    · rw [Set.indicator_of_notMem (fun h => h2 ((mem_Icc_sym_of_nonneg ht).1 h))]
      simp [h1,h2]

lemma cg_even : Function.Even cg := by
  intro t
  unfold cg
  have h1 := mem_Icc_sym_neg 10 t
  have h2 := mem_Icc_sym_neg ((10:ℝ)⁻¹:ℝ) t
  by_cases hm1 : t ∈ Set.Icc (-10:ℝ) 10 <;> by_cases hm2 : t ∈ Set.Icc (-((10:ℝ)⁻¹:ℝ)) ((10:ℝ)⁻¹)
  · rw [Set.indicator_of_mem (h1.2 hm1), Set.indicator_of_mem (h2.2 hm2),
      Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
  · rw [Set.indicator_of_mem (h1.2 hm1), Set.indicator_of_notMem (fun h => hm2 (h2.1 h)),
      Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2]
  · rw [Set.indicator_of_notMem (fun h => hm1 (h1.1 h)), Set.indicator_of_mem (h2.2 hm2),
      Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2]
  · rw [Set.indicator_of_notMem (fun h => hm1 (h1.1 h)), Set.indicator_of_notMem (fun h => hm2 (h2.1 h)),
      Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]

lemma cg_antitone : AntitoneOn cg (Set.Ici (0:ℝ)) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := ha0.trans hab
  rw [cg_eq_of_nonneg ha0, cg_eq_of_nonneg hb0]
  split_ifs <;> norm_num <;> linarith

lemma cg_nonneg (t : ℝ) : 0 ≤ cg t := by
  unfold cg
  apply add_nonneg
  · apply Set.indicator_nonneg
    intro x hx; norm_num
  · apply Set.indicator_nonneg
    intro x hx; norm_num

lemma cg_integrable : Integrable cg volume := by
  unfold cg
  apply Integrable.add
  · rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp)
  · rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp)

lemma cg_integral : (∫ t : ℝ, cg t ∂volume) = 1 := by
  unfold cg
  rw [integral_add]
  · rw [integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc]
    simp [Real.volume_Icc]
    norm_num
  · rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp)
  · rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp)

noncomputable def den (t : ℝ) : ℝ := 1 + (5 - t)^2
noncomputable def KR (t : ℝ) : ℝ := (den t)⁻¹
noncomputable def KI (t : ℝ) : ℝ := (t - 5) / den t
noncomputable def KF (t : ℝ) : ℝ := (1 + t^2)⁻¹

lemma den_pos (t : ℝ) : 0 < den t := by
  unfold den
  have h := sq_nonneg (5 - t)
  linarith

lemma K_eq (t : ℝ) :
    (1 + Complex.I * Complex.ofReal (5:ℝ) - Complex.I * Complex.ofReal t)⁻¹ = (KR t : ℂ) + Complex.I * (KI t : ℂ) := by
  have hd : (den t:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (den_pos t))
  have hR : (KR t:ℂ) + Complex.I * (KI t:ℂ) = (den t:ℂ)⁻¹ * (1 + Complex.I * Complex.ofReal (t - 5:ℝ)) := by
    unfold KR KI
    push_cast
    ring
  have hD : (1:ℂ) + Complex.I * Complex.ofReal (5:ℝ) - Complex.I * Complex.ofReal t = 1 - Complex.I * Complex.ofReal (t - 5:ℝ) := by
    push_cast
    ring
  rw [hR, hD]
  apply (eq_inv_of_mul_eq_one_right ?_).symm
  have hprod : (1 - Complex.I * Complex.ofReal (t - 5:ℝ)) * (1 + Complex.I * Complex.ofReal (t - 5:ℝ)) = (den t:ℂ) := by
    apply Complex.ext_iff.2
    constructor <;> simp [den, pow_two] <;> ring
  calc
    (1 - Complex.I * Complex.ofReal (t - 5:ℝ)) * ((den t:ℂ)⁻¹ * (1 + Complex.I * Complex.ofReal (t - 5:ℝ)))
        = (den t:ℂ)⁻¹ * ((1 - Complex.I * Complex.ofReal (t - 5:ℝ)) * (1 + Complex.I * Complex.ofReal (t - 5:ℝ))) := by ring
    _ = (den t:ℂ)⁻¹ * (den t:ℂ) := by rw [hprod]
    _ = 1 := inv_mul_cancel₀ hd

lemma den_cont : Continuous den := by
  unfold den
  continuity

lemma KR_cont : Continuous KR := by
  unfold KR
  exact den_cont.inv₀ (fun x => ne_of_gt (den_pos x))

lemma KI_cont : Continuous KI := by
  unfold KI
  exact (continuous_id.sub continuous_const).div den_cont (fun x => ne_of_gt (den_pos x))

lemma KF_cont : Continuous KF := by
  unfold KF
  apply Continuous.inv₀
  · continuity
  · intro x
    have h := sq_nonneg x
    linarith

lemma cg_mul_integral {h : ℝ → ℝ}
    (h1 : IntegrableOn h (Set.Icc (-10:ℝ) 10) volume)
    (h2 : IntegrableOn h (Set.Icc (-((10:ℝ)⁻¹:ℝ)) ((10:ℝ)⁻¹)) volume) :
    (∫ t : ℝ, cg t * h t ∂volume) =
      (1/40:ℝ) * (∫ t in Set.Icc (-10:ℝ) 10, h t ∂volume) +
      (5/2:ℝ) * (∫ t in Set.Icc (-((10:ℝ)⁻¹:ℝ)) ((10:ℝ)⁻¹), h t ∂volume) := by
  have e : (fun t => cg t * h t) =
      (fun t => (Set.Icc (-10:ℝ) 10).indicator (fun t => (1/40:ℝ) * h t) t +
        (Set.Icc (-((10:ℝ)⁻¹:ℝ)) ((10:ℝ)⁻¹)).indicator (fun t => (5/2:ℝ) * h t) t) := by
    funext t
    unfold cg
    rw [add_mul]
    congr 1
    · rw [← Set.indicator_mul_left]
    · rw [← Set.indicator_mul_left]
  rw [e]
  rw [integral_add]
  · rw [integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc]
    congr 1
    · rw [integral_const_mul]
    · rw [integral_const_mul]
  · exact IntegrableOn.integrable_indicator (h1.const_mul _) measurableSet_Icc
  · exact IntegrableOn.integrable_indicator (h2.const_mul _) measurableSet_Icc

noncomputable def KFI (t : ℝ) : ℝ := t / (1 + t^2)

lemma F_eq (t : ℝ) :
    (1 - Complex.I * Complex.ofReal t)⁻¹ = (KF t : ℂ) + Complex.I * Complex.ofReal (KFI t) := by
  have hd0 : (0:ℝ) < 1 + t^2 := by
    have h := sq_nonneg t
    linarith
  have hd : ((1 + t^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hd0
  have hR : (KF t:ℂ) + Complex.I * Complex.ofReal (KFI t) =
      ((1 + t^2:ℝ):ℂ)⁻¹ * (1 + Complex.I * Complex.ofReal t) := by
    unfold KF KFI
    push_cast
    ring
  rw [hR]
  apply (eq_inv_of_mul_eq_one_right ?_).symm
  have hprod : (1 - Complex.I * Complex.ofReal t) * (1 + Complex.I * Complex.ofReal t) =
      ((1 + t^2:ℝ):ℂ) := by
    apply Complex.ext_iff.2
    constructor <;> simp [pow_two] <;> ring
  calc
    (1 - Complex.I * Complex.ofReal t) * (((1 + t^2:ℝ):ℂ)⁻¹ * (1 + Complex.I * Complex.ofReal t))
        = ((1 + t^2:ℝ):ℂ)⁻¹ * ((1 - Complex.I * Complex.ofReal t) * (1 + Complex.I * Complex.ofReal t)) := by ring
    _ = ((1 + t^2:ℝ):ℂ)⁻¹ * ((1 + t^2:ℝ):ℂ) := by rw [hprod]
    _ = 1 := inv_mul_cancel₀ hd

lemma cg_mul_inv_integrable {D : ℝ → ℂ} (hDc : Continuous D)
    (hne : ∀ t, D t ≠ 0) (hbound : ∀ t, ‖(D t)⁻¹‖ ≤ 1) :
    Integrable (fun t => (cg t:ℂ) * (D t)⁻¹) volume := by
  apply Integrable.mul_bdd (cg_integrable.ofReal : Integrable (fun t => (cg t:ℂ)) volume)
  · exact (hDc.inv₀ hne).aestronglyMeasurable
  · exact Filter.Eventually.of_forall hbound

lemma cg_div_integrable {D : ℝ → ℂ} (hDc : Continuous D)
    (hne : ∀ t, D t ≠ 0) (hbound : ∀ t, ‖(D t)⁻¹‖ ≤ 1) :
    Integrable (fun t => (cg t:ℂ) / D t) volume := by
  convert cg_mul_inv_integrable hDc hne hbound using 1
  ext t
  rw [div_eq_mul_inv]

lemma norm_inv_le_one_of_re_eq_one {D : ℝ → ℂ} (hre : ∀ t, (D t).re = 1) :
    ∀ t, ‖(D t)⁻¹‖ ≤ 1 := by
  intro t
  rw [norm_inv]
  apply inv_le_one_of_one_le₀
  have := Complex.re_le_norm (D t)
  rw [hre t] at this
  exact this

lemma hne_of_re_eq_one {D : ℝ → ℂ} (hre : ∀ t, (D t).re = 1) : ∀ t, D t ≠ 0 := by
  intro t h
  have := hre t
  rw [h] at this
  simp at this

lemma cg_div_re5 (t : ℝ) :
    ((cg t:ℂ) / (1 + Complex.I * Complex.ofReal (5:ℝ) - Complex.I * Complex.ofReal t)).re =
      cg t * KR t := by
  rw [div_eq_mul_inv, K_eq]
  simp

lemma cg_div_im5 (t : ℝ) :
    ((cg t:ℂ) / (1 + Complex.I * Complex.ofReal (5:ℝ) - Complex.I * Complex.ofReal t)).im =
      cg t * KI t := by
  rw [div_eq_mul_inv, K_eq]
  simp

lemma cg_div_re1 (t : ℝ) :
    ((cg t:ℂ) / (1 - Complex.I * Complex.ofReal t)).re = cg t * KF t := by
  rw [div_eq_mul_inv, F_eq]
  simp

lemma disp5_int : Integrable
    (fun t => (cg t:ℂ) / (1 + Complex.I * Complex.ofReal (5:ℝ) - Complex.I * Complex.ofReal t)) volume := by
  apply cg_div_integrable
  · continuity
  · apply hne_of_re_eq_one
    intro t
    simp
  · apply norm_inv_le_one_of_re_eq_one
    intro t
    simp

lemma disp1_int : Integrable
    (fun t => (cg t:ℂ) / (1 - Complex.I * Complex.ofReal t)) volume := by
  apply cg_div_integrable
  · continuity
  · apply hne_of_re_eq_one
    intro t
    simp
  · apply norm_inv_le_one_of_re_eq_one
    intro t
    simp

lemma disp5_re :
    (Src.S_mo_122593.dispersion cg (1 + Complex.I * Complex.ofReal (5:ℝ))).re =
      ∫ t : ℝ, cg t * KR t ∂volume := by
  unfold Src.S_mo_122593.dispersion
  refine (integral_re disp5_int).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with t
  exact cg_div_re5 t

lemma disp5_im :
    (Src.S_mo_122593.dispersion cg (1 + Complex.I * Complex.ofReal (5:ℝ))).im =
      ∫ t : ℝ, cg t * KI t ∂volume := by
  unfold Src.S_mo_122593.dispersion
  refine (integral_im disp5_int).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with t
  exact cg_div_im5 t

lemma disp1_re :
    (Src.S_mo_122593.dispersion cg 1).re = ∫ t : ℝ, cg t * KF t ∂volume := by
  unfold Src.S_mo_122593.dispersion
  refine (integral_re disp1_int).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with t
  exact cg_div_re1 t

lemma setIntegral_Icc_eq_interval {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ t in Set.Icc a b, h t ∂volume) = ∫ t in a..b, h t := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

lemma KR_hasDerivAt (t : ℝ) :
    HasDerivAt (fun u => -Real.arctan (5 - u)) (KR t) t := by
  have hs : HasDerivAt (fun u : ℝ => 5 - u) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 5
  have ha := (Real.hasDerivAt_arctan' (5 - t)).comp t hs
  have := ha.neg
  refine this.congr_deriv ?_
  unfold KR den
  ring

lemma KF_hasDerivAt (t : ℝ) :
    HasDerivAt Real.arctan (KF t) t := by
  simpa [KF] using Real.hasDerivAt_arctan' t

lemma KI_hasDerivAt (t : ℝ) :
    HasDerivAt (fun u => (1/2:ℝ) * Real.log (den u)) (KI t) t := by
  have hs : HasDerivAt (fun u : ℝ => 5 - u) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 5
  have hpow := hs.pow 2
  have hden := (hasDerivAt_const t (1:ℝ)).add hpow
  have hlog := hden.log (ne_of_gt (den_pos t))
  have := hlog.const_mul (1/2:ℝ)
  refine this.congr_deriv ?_
  unfold KI
  rw [div_eq_mul_inv]
  dsimp [den]
  ring

lemma KR_interval (a b : ℝ) :
    (∫ t in a..b, KR t) = -Real.arctan (5 - b) - (-Real.arctan (5 - a)) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    exact KR_hasDerivAt x
  · exact KR_cont.intervalIntegrable a b

lemma KF_interval (a b : ℝ) :
    (∫ t in a..b, KF t) = Real.arctan b - Real.arctan a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    exact KF_hasDerivAt x
  · exact KF_cont.intervalIntegrable a b

lemma KI_interval (a b : ℝ) :
    (∫ t in a..b, KI t) = (1/2:ℝ) * Real.log (den b) - (1/2:ℝ) * Real.log (den a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    exact KI_hasDerivAt x
  · exact KI_cont.intervalIntegrable a b

lemma interval_lower_const {h : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hint : IntervalIntegrable h volume a b)
    (hh : ∀ t ∈ Set.Icc a b, c ≤ h t) : (b - a) * c ≤ ∫ t in a..b, h t := by
  have := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint hh
  simpa [intervalIntegral.integral_const, smul_eq_mul] using this

lemma interval_upper_const {h : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hint : IntervalIntegrable h volume a b)
    (hh : ∀ t ∈ Set.Icc a b, h t ≤ c) : (∫ t in a..b, h t) ≤ (b - a) * c := by
  have := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const hh
  simpa [intervalIntegral.integral_const, smul_eq_mul] using this

lemma Ab_eval : (∫ t in (-10:ℝ)..10, KR t) = Real.arctan 15 + Real.arctan 5 := by
  have h := KR_interval (-10) 10
  norm_num [Real.arctan_neg] at h
  exact h.trans (add_comm _ _)

lemma Bb_eval : (∫ t in (-10:ℝ)..10, KI t) = (1/2:ℝ) * Real.log 26 - (1/2:ℝ) * Real.log 226 := by
  have h := KI_interval (-10) 10
  norm_num [den] at h
  exact h

lemma arctan_le_self {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have h0 := Real.arctan_nonneg.2 hx
  have hlt := Real.arctan_lt_pi_div_two x
  have := Real.le_tan h0 hlt
  rwa [Real.tan_arctan] at this

lemma Ab_lower : (431/150:ℝ) < ∫ t in (-10:ℝ)..10, KR t := by
  rw [Ab_eval]
  have h15 := Real.arctan_inv_of_pos (show (0:ℝ) < 15 by norm_num)
  have h5 := Real.arctan_inv_of_pos (show (0:ℝ) < 5 by norm_num)
  have hu15 : Real.arctan (15:ℝ)⁻¹ ≤ 15⁻¹ := arctan_le_self (by norm_num)
  have hu5 : Real.arctan (5:ℝ)⁻¹ ≤ 5⁻¹ := arctan_le_self (by norm_num)
  have hpi := Real.pi_gt_d2
  norm_num at h15 h5 hu15 hu5 hpi ⊢
  linarith

lemma Ab_upper : (∫ t in (-10:ℝ)..10, KR t) < 63/20 := by
  rw [Ab_eval]
  have h15 := Real.arctan_lt_pi_div_two (15:ℝ)
  have h5 := Real.arctan_lt_pi_div_two (5:ℝ)
  have hpi := Real.pi_lt_d2
  norm_num at h15 h5 hpi ⊢
  linarith

lemma Fn_lower : (20/101:ℝ) ≤ ∫ t in (-(10:ℝ)⁻¹)..(10:ℝ)⁻¹, KF t := by
  have h := interval_lower_const (h := KF) (a := -(10:ℝ)⁻¹) (b := (10:ℝ)⁻¹) (c := 100/101)
    (by norm_num) (KF_cont.intervalIntegrable _ _) ?_
  · norm_num at h ⊢
    exact h
  · intro t ht
    unfold KF
    have ht2 : t^2 ≤ (10:ℝ)⁻¹^2 := sq_le_sq' ht.1 ht.2
    have hden : 1 + t^2 ≤ 101/100 := by
      norm_num at ht2 ⊢
      linarith
    have hpos : (0:ℝ) < 1 + t^2 := by nlinarith [sq_nonneg t]
    have := (inv_le_inv₀ (show (0:ℝ) < 101/100 by norm_num) hpos).2 hden
    norm_num at this ⊢
    exact this

lemma An_lower : (1/140:ℝ) ≤ ∫ t in (-(10:ℝ)⁻¹)..(10:ℝ)⁻¹, KR t := by
  have h := interval_lower_const (h := KR) (a := -(10:ℝ)⁻¹) (b := (10:ℝ)⁻¹) (c := 1/28)
    (by norm_num) (KR_cont.intervalIntegrable _ _) ?_
  · norm_num at h ⊢
    exact h
  · intro t ht
    unfold KR den
    have hsq := sq_le_sq' (show (-(51/10:ℝ)) ≤ 5 - t by linarith [ht.2])
      (show (5:ℝ) - t ≤ 51/10 by linarith [ht.1])
    have hden : 1 + (5 - t)^2 ≤ 28 := by
      norm_num at hsq ⊢
      linarith
    have := (inv_le_inv₀ (show (0:ℝ) < 28 by norm_num) (den_pos t)).2 ?_
    · simpa [den] using this
    · unfold den
      exact hden

lemma An_upper : (∫ t in (-(10:ℝ)⁻¹)..(10:ℝ)⁻¹, KR t) ≤ 1/125 := by
  have h := interval_upper_const (h := KR) (a := -(10:ℝ)⁻¹) (b := (10:ℝ)⁻¹) (c := (25:ℝ)⁻¹)
    (by norm_num) (KR_cont.intervalIntegrable _ _) ?_
  · norm_num at h ⊢
    exact h
  · intro t ht
    unfold KR
    have hsq := (sq_le_sq₀ (show (0:ℝ) ≤ 49/10 by norm_num)
      (show (0:ℝ) ≤ 5 - t by linarith [ht.2])).2 (show (49/10:ℝ) ≤ 5 - t by linarith [ht.2])
    have hden : (25:ℝ) ≤ den t := by
      unfold den
      norm_num at hsq ⊢
      linarith
    exact (inv_le_inv₀ (den_pos t) (show (0:ℝ) < 25 by norm_num)).2 hden

lemma Bn_bound : |∫ t in (-(10:ℝ)⁻¹)..(10:ℝ)⁻¹, KI t| ≤ 1/25 := by
  have hlow := interval_lower_const (h := KI) (a := -(10:ℝ)⁻¹) (b := (10:ℝ)⁻¹) (c := -(1/5:ℝ))
    (by norm_num) (KI_cont.intervalIntegrable _ _) ?_
  · have hupp := interval_upper_const (h := KI) (a := -(10:ℝ)⁻¹) (b := (10:ℝ)⁻¹) (c := 1/5)
      (by norm_num) (KI_cont.intervalIntegrable _ _) ?_
    · norm_num at hlow hupp ⊢
      exact abs_le.2 ⟨hlow, hupp⟩
    · intro t ht
      unfold KI
      rw [div_le_iff₀ (den_pos t)]
      unfold den
      nlinarith [ht.1, ht.2, sq_nonneg t]
  · intro t ht
    unfold KI
    rw [le_div_iff₀ (den_pos t)]
    unfold den
    nlinarith [ht.1, ht.2, sq_nonneg t]

lemma Fb_lower : (1:ℝ) ≤ ∫ t in (-10:ℝ)..10, KF t := by
  have hsmall := interval_lower_const (h := KF) (a := -1) (b := 1) (c := 1/2)
    (by norm_num) (KF_cont.intervalIntegrable _ _) ?_
  · have hmono := intervalIntegral.integral_mono_interval (μ := volume) (f := KF)
      (show (-10:ℝ) ≤ -1 by norm_num) (show (-1:ℝ) ≤ 1 by norm_num) (show (1:ℝ) ≤ 10 by norm_num)
      (Filter.Eventually.of_forall (fun t => by
        unfold KF
        exact inv_nonneg.2 (by nlinarith [sq_nonneg t])))
      (KF_cont.intervalIntegrable (-10) 10)
    norm_num at hsmall ⊢
    exact hsmall.trans hmono
  · intro t ht
    unfold KF
    have ht2 : t^2 ≤ (1:ℝ)^2 := sq_le_sq' ht.1 ht.2
    have hden : 1 + t^2 ≤ 2 := by
      simp only [one_pow] at ht2
      linarith
    have hpos : (0:ℝ) < 1 + t^2 := by nlinarith [sq_nonneg t]
    have := (inv_le_inv₀ (show (0:ℝ) < 2 by norm_num) hpos).2 hden
    norm_num at this ⊢
    exact this

lemma Bb_bound : |∫ t in (-10:ℝ)..10, KI t| < 2 := by
  rw [Bb_eval]
  have hr : (0:ℝ) < 113/13 := by norm_num
  have hlogpos : 0 < Real.log (113/13) := Real.log_pos (by norm_num)
  have hsqrtlt : Real.sqrt (113/13) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrtpos := Real.sqrt_pos.2 hr
  have hlogle := Real.log_le_sub_one_of_pos hsqrtpos
  have hsqrtlog := Real.log_sqrt (le_of_lt hr)
  have hloglt : Real.log (113/13) < 4 := by linarith
  have hdiv := Real.log_div (show (26:ℝ) ≠ 0 by norm_num) (show (226:ℝ) ≠ 0 by norm_num)
  have hratio : (26:ℝ)/226 = (113/13)⁻¹ := by norm_num
  have hlogeq : Real.log 26 - Real.log 226 = -Real.log (113/13) := by
    rw [← hdiv, hratio, Real.log_inv]
  have hBb : (1/2:ℝ) * Real.log 26 - (1/2:ℝ) * Real.log 226 = -(1/2:ℝ) * Real.log (113/13) := by
    linarith [hlogeq]
  rw [hBb]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

lemma A_lower : (17/200:ℝ) < ∫ t : ℝ, cg t * KR t ∂volume := by
  rw [cg_mul_integral (KR_cont.integrableOn_Icc) (KR_cont.integrableOn_Icc)]
  rw [setIntegral_Icc_eq_interval (by norm_num : (-10:ℝ) ≤ 10),
    setIntegral_Icc_eq_interval (by norm_num : -(10:ℝ)⁻¹ ≤ (10:ℝ)⁻¹)]
  have hAb := Ab_lower
  have hAn := An_lower
  linarith

lemma A_upper : (∫ t : ℝ, cg t * KR t ∂volume) < 1/10 := by
  rw [cg_mul_integral (KR_cont.integrableOn_Icc) (KR_cont.integrableOn_Icc)]
  rw [setIntegral_Icc_eq_interval (by norm_num : (-10:ℝ) ≤ 10),
    setIntegral_Icc_eq_interval (by norm_num : -(10:ℝ)⁻¹ ≤ (10:ℝ)⁻¹)]
  have hAb := Ab_upper
  have hAn := An_upper
  linarith

lemma F_lower : (1/2:ℝ) < ∫ t : ℝ, cg t * KF t ∂volume := by
  rw [cg_mul_integral (KF_cont.integrableOn_Icc) (KF_cont.integrableOn_Icc)]
  rw [setIntegral_Icc_eq_interval (by norm_num : (-10:ℝ) ≤ 10),
    setIntegral_Icc_eq_interval (by norm_num : -(10:ℝ)⁻¹ ≤ (10:ℝ)⁻¹)]
  have hFb := Fb_lower
  have hFn := Fn_lower
  linarith

lemma B_bound : |∫ t : ℝ, cg t * KI t ∂volume| < 3/20 := by
  rw [cg_mul_integral (KI_cont.integrableOn_Icc) (KI_cont.integrableOn_Icc)]
  rw [setIntegral_Icc_eq_interval (by norm_num : (-10:ℝ) ≤ 10),
    setIntegral_Icc_eq_interval (by norm_num : -(10:ℝ)⁻¹ ≤ (10:ℝ)⁻¹)]
  have hBb := Bb_bound
  have hBn := Bn_bound
  have htri := abs_add_le ((1/40:ℝ) * (∫ t in (-10:ℝ)..10, KI t))
    ((5/2:ℝ) * (∫ t in (-(10:ℝ)⁻¹)..(10:ℝ)⁻¹, KI t))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/40),
    abs_of_pos (by norm_num : (0:ℝ) < 5/2)] at htri
  linarith

theorem Task.claim_fails : ¬ Src.S_mo_122593.Claim := by
  intro hclaim
  have hineq := hclaim cg cg_even cg_antitone cg_nonneg cg_integrable cg_integral 5
  set A := ∫ t : ℝ, cg t * KR t ∂volume
  set B := ∫ t : ℝ, cg t * KI t ∂volume
  set F := ∫ t : ℝ, cg t * KF t ∂volume
  have hAre : (Src.S_mo_122593.dispersion cg (1 + Complex.I * Complex.ofReal (5:ℝ))).re = A :=
    disp5_re
  have hBim : (Src.S_mo_122593.dispersion cg (1 + Complex.I * Complex.ofReal (5:ℝ))).im = B :=
    disp5_im
  have hFre : (Src.S_mo_122593.dispersion cg 1).re = F := disp1_re
  have hAlow : (17/200:ℝ) < A := A_lower
  have hAup : A < 1/10 := A_upper
  have hFlow : (1/2:ℝ) < F := F_lower
  have hB : |B| < 3/20 := B_bound
  have hApos : 0 < A := by linarith
  have hFpos : 0 < F := by linarith
  have hnorm : 0 < A^2 + B^2 := by
    have hsq := sq_pos_of_pos hApos
    nlinarith [sq_nonneg B]
  have hA2 : A^2 < 1/100 := by
    have habs : |A| < |(1/10:ℝ)| := by
      rw [abs_of_pos hApos, abs_of_pos (by norm_num : (0:ℝ) < 1/10)]
      exact hAup
    have := sq_lt_sq.2 habs
    norm_num at this ⊢
    exact this
  have hB2 : B^2 < 9/400 := by
    have habs : |B| < |(3/20:ℝ)| := by
      rw [abs_of_pos (by norm_num : (0:ℝ) < 3/20)]
      exact hB
    have := sq_lt_sq.2 habs
    norm_num at this ⊢
    exact this
  have hnorm_lt : A^2 + B^2 < 13/400 := by linarith
  have hFA : (17/400:ℝ) < F * A := by nlinarith [hAlow, hFlow, hApos]
  have hnorm_lt_FA : A^2 + B^2 < F * A := by linarith
  have hnormSq : Complex.normSq (Src.S_mo_122593.dispersion cg (1 + Complex.I * Complex.ofReal (5:ℝ))) = A^2 + B^2 := by
    rw [Complex.normSq_apply, hAre, hBim]
    ring
  have hre : (1 / Src.S_mo_122593.dispersion cg (1 + Complex.I * Complex.ofReal (5:ℝ))).re =
      A / (A^2 + B^2) := by
    rw [one_div, Complex.inv_re, hAre, hnormSq]
  rw [hre, hFre] at hineq
  have hlt : (1:ℝ) / F < A / (A^2 + B^2) := by
    rw [div_lt_div_iff₀ hFpos hnorm]
    simpa [mul_comm] using hnorm_lt_FA
  exact not_le_of_gt hlt hineq

namespace Src.S_mo_122593

theorem dispersion_eq (g : ℝ → ℝ) (z : ℂ) :
    OMA.S_mo_122593.dispersion g z = dispersion g z := by
  unfold OMA.S_mo_122593.dispersion dispersion
  congr 1
  funext t
  rw [mul_comm (t : ℂ) Complex.I]

theorem dispersion_one_re_nonneg (g : ℝ → ℝ) (hg : ∀ t, 0 ≤ g t) :
    0 ≤ (dispersion g 1).re := by
  unfold dispersion
  by_cases hint : Integrable (fun t : ℝ => Complex.ofReal (g t) / (1 - Complex.I * Complex.ofReal t)) volume
  · refine le_of_le_of_eq ?_ (integral_re hint)
    apply integral_nonneg
    intro t
    have hre : (1 - Complex.I * Complex.ofReal t).re = 1 := by simp
    simp only [Pi.zero_apply, RCLike.re_to_complex, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, zero_div, add_zero, hre, mul_one]
    exact div_nonneg (hg t) (Complex.normSq_nonneg _)
  · rw [integral_undef hint, Complex.zero_re]

theorem inv_re_le (z : ℂ) (hz : 0 ≤ z.re) : (z⁻¹).re ≤ 1 / z.re := by
  rw [Complex.inv_re]
  rcases hz.eq_or_lt with h | h
  · rw [← h]
    simp
  · have hn : 0 < Complex.normSq z := Complex.normSq_pos.2 (fun h0 => by simp [h0] at h)
    rw [div_le_div_iff₀ hn h, Complex.normSq_apply]
    nlinarith [mul_self_nonneg z.im]

end Src.S_mo_122593

theorem OMA.solution : type_of% @OMA.S_mo_122593.main := by
  intro H
  apply Task.claim_fails
  intro g hev hanti hnn hint hone y
  have h := H g hnn hint hone hev hanti y
  rw [Src.S_mo_122593.dispersion_eq, Src.S_mo_122593.dispersion_eq, mul_comm (y : ℂ) Complex.I] at h
  rw [one_div]
  exact h.trans (Src.S_mo_122593.inv_re_le _ (Src.S_mo_122593.dispersion_one_re_nonneg g hnn))
