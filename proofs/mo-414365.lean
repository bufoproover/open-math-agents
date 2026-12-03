import OMAStatements.S_mo_414365
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

open MeasureTheory Set Complex Filter Function
open scoped Topology FourierTransform ComplexConjugate

namespace OMA

noncomputable def etaSet : Set ℝ := ⋃ n : ℕ, Ioc (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2)
noncomputable def etaKernel : ℝ → ℂ := etaSet.indicator (fun _ => 1)

lemma etaSet_meas : MeasurableSet etaSet := MeasurableSet.iUnion (fun _ => measurableSet_Ioc)

lemma etaSet_gt_one {x : ℝ} (hx : x ∈ etaSet) : 1 < x := by
  obtain ⟨n, hn, _⟩ := mem_iUnion.mp hx
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma etaKernel_norm (x : ℝ) : ‖etaKernel x‖ ≤ 1 := by
  by_cases hx : x ∈ etaSet <;> simp [etaKernel, hx]

lemma etaKernel_meas : Measurable etaKernel := measurable_const.indicator etaSet_meas

lemma etaKernel_smul (s : ℂ) (x : ℝ) :
    (x : ℂ) ^ (s - 1) • etaKernel x = etaSet.indicator (fun y : ℝ => (y : ℂ) ^ (s - 1)) x := by
  by_cases hx : x ∈ etaSet <;> simp [etaKernel, hx, smul_eq_mul]

lemma etaKernel_conv {s : ℂ} (hs : s.re < 0) : MellinConvergent etaKernel s := by
  have H : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
  unfold MellinConvergent
  simp_rw [etaKernel_smul]
  exact (H.mono_set (fun _ h => etaSet_gt_one h)).integrable_indicator etaSet_meas |>.integrableOn

lemma etaKernel_diff {s : ℂ} (hs : s.re < 0) : DifferentiableAt ℂ (mellin etaKernel) s := by
  apply mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := s.re - 1)
  · intro x hx
    refine ⟨Icc (x - 1) (x + 1), mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
    refine (integrableOn_const (C := (1 : ℝ)) (isCompact_Icc.measure_lt_top.ne)).mono' etaKernel_meas.aestronglyMeasurable ?_
    exact Eventually.of_forall etaKernel_norm
  · apply Asymptotics.IsBigO.of_bound 1
    exact Eventually.of_forall (fun x => by simpa using etaKernel_norm x)
  · exact hs
  · apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with x hx
    simp [etaKernel, show x ∉ etaSet from fun h => (etaSet_gt_one h).not_gt hx]
  · linarith

lemma etaKernel_integral {s : ℂ} (hs : s.re < 0) :
    mellin etaKernel s = ∑' n : ℕ, (((2 * (n : ℝ) + 2 : ℝ) : ℂ) ^ s - ((2 * (n : ℝ) + 1 : ℝ) : ℂ) ^ s) / s := by
  have hsub : etaSet ⊆ Ioi (0 : ℝ) := fun _ hx => zero_lt_one.trans (etaSet_gt_one hx)
  rw [mellin]
  simp_rw [etaKernel_smul]
  rw [setIntegral_indicator etaSet_meas, inter_eq_right.mpr hsub]
  have hdis : Pairwise (Disjoint on (fun n : ℕ => Ioc (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt h)
      linarith [hi.2, hj.1]
    · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt h)
      linarith [hj.2, hi.1]
  rw [etaSet, integral_iUnion (fun _ => measurableSet_Ioc) hdis]
  · congr 1
    funext n
    rw [← intervalIntegral.integral_of_le (by linarith), integral_cpow]
    · simp
    · right
      constructor
      · have hs0 : s ≠ 0 := by intro h; simp [h] at hs
        exact fun h => hs0 (by linear_combination h)
      · rw [uIcc_of_le (by linarith)]
        simp only [mem_Icc, not_and]
        intro h
        linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact (integrableOn_Ioi_cpow_of_lt (a := s - 1) (by simp; linarith) zero_lt_one).mono_set
      (fun _ hx => etaSet_gt_one hx)

lemma summableCpow {s : ℂ} (hs : 1 < s.re) : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
  apply Summable.of_norm
  have he : (fun n : ℕ => ‖((n + 1 : ℕ) : ℂ) ^ (-s)‖) = fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ s.re := by
    funext n
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re, Real.rpow_neg (Nat.cast_nonneg _), one_div]
  rw [he]
  exact (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)

set_option maxHeartbeats 1000000 in
lemma etaEval_aux {s : ℂ} (hs : 1 < s.re) :
    mellin etaKernel (-s) = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s / s := by
  rw [etaKernel_integral (by simp; linarith : (-s).re < 0)]
  let f : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) ^ (-s)
  have hf : Summable f := summableCpow hs
  have hz : ∑' n, f n = riemannZeta s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    simp [f, cpow_neg, one_div]
  have he : Summable (fun n : ℕ => f (2 * n + 1)) := hf.comp_injective (show Injective (fun n : ℕ => 2 * n + 1) from by intro a b h; dsimp at h; omega)
  have ho : Summable (fun n : ℕ => f (2 * n)) := hf.comp_injective (show Injective (fun n : ℕ => 2 * n) from by intro a b h; dsimp at h; omega)
  have hadd : (∑' n : ℕ, f (2 * n)) + (∑' n : ℕ, f (2 * n + 1)) = ∑' n, f n := tsum_even_add_odd ho he
  have hfactor : (∑' n : ℕ, f (2 * n + 1)) = (2 : ℂ) ^ (-s) * riemannZeta s := by
    rw [← hz, ← tsum_mul_left]
    congr 1
    funext n
    change ((2 * n + 1 + 1 : ℕ) : ℂ) ^ (-s) = (2 : ℂ) ^ (-s) * ((n + 1 : ℕ) : ℂ) ^ (-s)
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, Nat.cast_mul]
    simpa only [Nat.cast_ofNat] using natCast_mul_natCast_cpow 2 (n + 1) (-s)
  have hpow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, cpow_add _ _ (by norm_num), cpow_one]
  have heq : (fun n : ℕ => (((2 * (n : ℝ) + 2 : ℝ) : ℂ) ^ (-s) - ((2 * (n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)) / (-s)) =
      fun n => (f (2 * n + 1) - f (2 * n)) / (-s) := by
    funext n
    simp [f, Nat.cast_add, Nat.cast_mul]
    ring_nf
  rw [heq, tsum_div_const, he.tsum_sub ho, hpow]
  have hodd : (∑' n : ℕ, f (2 * n)) = riemannZeta s - (2 : ℂ) ^ (-s) * riemannZeta s := by
    rw [← hfactor, ← hz, ← hadd]
    ring
  rw [hodd, hfactor]
  ring

lemma etaEval {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    mellin etaKernel (-s) = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s / s := by
  let U : Set ℂ := {w | 0 < w.re}
  have ho : IsOpen U := continuous_re.isOpen_preimage _ isOpen_Ioi
  have hc : Convex ℝ U := convex_halfSpace_re_gt 0
  let F : ℂ → ℂ := fun w => (w - 1) * w * mellin etaKernel (-w)
  let G : ℂ → ℂ := fun w => (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta₁ w
  have hF : DifferentiableOn ℂ F U := by
    intro w hw
    change 0 < w.re at hw
    have hh : DifferentiableAt ℂ (fun v : ℂ => mellin etaKernel (-v)) w :=
      (etaKernel_diff (by simpa using hw : (-w).re < 0)).comp w (by fun_prop)
    exact ((show DifferentiableAt ℂ (fun v : ℂ => (v - 1) * v) w from by fun_prop).mul hh).differentiableWithinAt
  have hG : DifferentiableOn ℂ G U := by
    intro w hw
    have hp : DifferentiableAt ℂ (fun v : ℂ => (2 : ℂ) ^ (1 - v)) w := by
      simp_rw [cpow_def_of_ne_zero (show (2 : ℂ) ≠ 0 by norm_num)]
      fun_prop
    exact (((differentiableAt_const _).sub hp).mul differentiable_riemannZeta₁.differentiableAt).differentiableWithinAt
  have hh : F =ᶠ[𝓝 (2 : ℂ)] G := by
    filter_upwards [(continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (show (2 : ℂ).re ∈ Ioi (1 : ℝ) by norm_num)] with w hw
    change 1 < w.re at hw
    have hw0 : w ≠ 0 := by intro h; norm_num [h] at hw
    have hw1 : w ≠ 1 := by intro h; norm_num [h] at hw
    dsimp [F, G]
    rw [etaEval_aux hw, riemannZeta_eq_inv_sub_mul hw1]
    field_simp [hw0, sub_ne_zero.mpr hw1]
  have h := (hF.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq (hG.analyticOnNhd ho) hc.isPreconnected (show (2 : ℂ) ∈ U by norm_num [U]) hh hs
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  dsimp [F, G] at h
  rw [riemannZeta_eq_inv_sub_mul hs1]
  field_simp [hs0, sub_ne_zero.mpr hs1]
  linear_combination h

lemma eta_inversion : ¬ VerticalIntegrable (mellin etaKernel) (-1 / 2) := by
  intro hi
  have hc : MellinConvergent etaKernel ((-1 / 2 : ℝ) : ℂ) := etaKernel_conv (by norm_num)
  let F : ℝ → ℂ := mellinInv (-1 / 2) (mellin etaKernel)
  let g : ℝ → ℂ := fun y => mellin etaKernel (↑(-1 / 2 : ℝ) + 2 * (Real.pi : ℂ) * (y : ℂ) * I)
  have hg : Integrable g := by
    simpa [g, VerticalIntegrable, ofReal_mul, mul_assoc] using hi.comp_mul_left' (show (2 * Real.pi) ≠ 0 by positivity)
  have hFourier : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
  have hcont : ContinuousAt F 1 := by
    refine ContinuousAt.congr_of_eventuallyEq (f := fun x : ℝ => (x : ℂ) ^ (-((-1 / 2 : ℝ) : ℂ)) • (𝓕 g) (Real.log x)) ?_ ?_
    · exact (continuousAt_ofReal_cpow_const _ _ (Or.inr one_ne_zero)).smul (hFourier.continuousAt.comp (Real.continuousAt_log one_ne_zero))
    · filter_upwards [Ioi_mem_nhds zero_lt_one] with x hx
      change mellinInv (-1 / 2) (mellin etaKernel) x = _
      rw [mellinInv_eq_fourierInv _ _ hx, Real.fourierInv_eq_fourier_neg, neg_neg]
  have hl (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : etaKernel x = 0 := by
    exact indicator_of_notMem (fun h => (etaSet_gt_one h).not_gt hx.2) _
  have hr (x : ℝ) (hx : x ∈ Ioo (1 : ℝ) 2) : etaKernel x = 1 := by
    apply indicator_of_mem
    refine mem_iUnion.mpr ⟨0, ?_⟩
    simpa using ⟨hx.1, hx.2.le⟩
  have hlF : EqOn F (fun _ => 0) (Ioo (0 : ℝ) 1) := by
    intro x hx
    change mellinInv (-1 / 2) (mellin etaKernel) x = 0
    rw [mellinInv_mellin_eq _ _ hx.1 hc hi, hl x hx]
    refine ContinuousAt.congr_of_eventuallyEq (f := fun _ : ℝ => (0 : ℂ)) continuousAt_const ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using hl y hy
  have hrF : EqOn F (fun _ => 1) (Ioo (1 : ℝ) 2) := by
    intro x hx
    change mellinInv (-1 / 2) (mellin etaKernel) x = 1
    rw [mellinInv_mellin_eq _ _ (zero_lt_one.trans hx.1) hc hi, hr x hx]
    refine ContinuousAt.congr_of_eventuallyEq (f := fun _ : ℝ => (1 : ℂ)) continuousAt_const ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using hr y hy
  have key (a b : ℝ) (c : ℂ) (hab : a < b) (h1 : (1 : ℝ) ∈ Icc a b)
      (h : EqOn F (fun _ => c) (Ioo a b)) : F 1 = c := by
    have hcl : (1 : ℝ) ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
    have hne : (𝓝[Ioo a b] (1 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have ht : Tendsto F (𝓝[Ioo a b] (1 : ℝ)) (𝓝 (F 1)) := hcont.continuousWithinAt
    have htc : Tendsto F (𝓝[Ioo a b] (1 : ℝ)) (𝓝 c) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx using (h hx).symm)
    exact tendsto_nhds_unique ht htc
  have h0 := key 0 1 0 (by norm_num) (by norm_num) hlF
  have h1 := key 1 2 1 (by norm_num) (by norm_num) hrF
  exact zero_ne_one (h0.symm.trans h1)

noncomputable def zline (t : ℝ) : ℂ := 1 / 2 + (t : ℂ) * I
@[simp] lemma zline_re (t : ℝ) : (zline t).re = 1 / 2 := by norm_num [zline, div_re, mul_re]
@[simp] lemma zline_im (t : ℝ) : (zline t).im = t := by norm_num [zline, div_im, mul_im]
lemma zline_ne_one (t : ℝ) : zline t ≠ 1 := by intro h; have := congrArg re h; norm_num at this
lemma zline_ne_zero (t : ℝ) : zline t ≠ 0 := by intro h; have := congrArg re h; norm_num at this
lemma zline_conj (t : ℝ) : conj (zline t) = zline (-t) := by apply Complex.ext <;> simp
lemma zline_cont : Continuous zline := by unfold zline; fun_prop

lemma zeta_line_cont : Continuous (fun t => riemannZeta (zline t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (differentiableAt_riemannZeta (zline_ne_one t)).continuousAt.comp zline_cont.continuousAt

lemma gamma_line_cont : Continuous (fun t => Gamma (zline t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  refine (differentiableAt_Gamma (zline t) ?_).continuousAt.comp zline_cont.continuousAt
  intro n h
  have := congrArg re h
  simp at this
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma zline_norm_bound (t : ℝ) : ‖zline t‖ ≤ 1 + |t| := by
  unfold zline
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_I, mul_one, norm_real, norm_div]
  norm_num

lemma eta_factor (t : ℝ) : ‖(2 : ℂ) ^ (1 - zline t)‖ = (2 : ℝ) ^ (1 / 2 : ℝ) := by
  rw [← ofReal_ofNat, norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

lemma eta_line (t : ℝ) : mellin etaKernel (-(zline t)) = (1 - (2 : ℂ) ^ (1 - zline t)) * riemannZeta (zline t) / zline t :=
  etaEval (by simp) (zline_ne_one t)

lemma eta_mellin_bound (t : ℝ) : ‖mellin etaKernel (-(zline t))‖ ≤ 2 := by
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ (-zline t - 1) • etaKernel x
  have he : (Ioi (0 : ℝ)).indicator f = (Ioi (1 : ℝ)).indicator f := by
    funext x
    by_cases hx : 1 < x
    · have hp : 0 < x := zero_lt_one.trans hx
      simp [hx, hp]
    · have hn : x ∉ etaSet := fun h => hx (etaSet_gt_one h)
      by_cases hp : 0 < x <;> simp [hx, hp, f, etaKernel, hn]
  change ‖∫ x in Ioi (0 : ℝ), f x‖ ≤ 2
  rw [← integral_indicator measurableSet_Ioi, he, integral_indicator measurableSet_Ioi]
  have h : IntegrableOn (fun x : ℝ => x ^ (-3 / 2 : ℝ)) (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  calc
    _ ≤ ∫ x in Ioi (1 : ℝ), x ^ (-3 / 2 : ℝ) := by
      apply norm_integral_le_of_norm_le h
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x hx
      have hp : 0 < x := zero_lt_one.trans hx
      change ‖(x : ℂ) ^ (-zline t - 1) • etaKernel x‖ ≤ x ^ (-3 / 2 : ℝ)
      rw [norm_smul, norm_cpow_eq_rpow_re_of_pos hp]
      norm_num
      exact mul_le_of_le_one_right (Real.rpow_nonneg hp.le _) (etaKernel_norm x)
    _ = 2 := by rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]; norm_num

lemma zeta_line_bound : ∃ C > 0, ∀ t : ℝ, ‖riemannZeta (zline t)‖ ≤ C * (1 + |t|) := by
  let d : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ) - 1
  have hd : 0 < d := sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num))
  refine ⟨2 / d, by positivity, fun t => ?_⟩
  have hfac : d ≤ ‖1 - (2 : ℂ) ^ (1 - zline t)‖ := by
    have h := norm_sub_norm_le ((2 : ℂ) ^ (1 - zline t)) 1
    simpa only [d, eta_factor, norm_one, norm_sub_rev] using h
  have h := eta_mellin_bound t
  rw [eta_line, norm_div, norm_mul, div_le_iff₀ (norm_pos_iff.mpr (zline_ne_zero t))] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  calc
    _ ≤ ‖1 - (2 : ℂ) ^ (1 - zline t)‖ * ‖riemannZeta (zline t)‖ := by rw [mul_comm]; gcongr
    _ ≤ 2 * ‖zline t‖ := h
    _ ≤ _ := by gcongr; exact zline_norm_bound t

lemma zeta_div_integrable {p : ℕ} (hp : 1 < p)
    (hi : Integrable (fun t : ℝ => ‖riemannZeta (zline t)‖ ^ p)) :
    Integrable (fun t : ℝ => riemannZeta (zline t) / zline t) := by
  let r : ℝ := p
  have hr : 1 < r := by dsimp [r]; exact_mod_cast hp
  let q := r.conjExponent
  have hq : r.HolderConjugate q := Real.HolderConjugate.conjExponent hr
  have hq' : 1 < q := (Real.holderConjugate_iff.mp hq.symm).1
  have hj : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-q)) := integrable_one_add_norm (by simpa using hq')
  refine ((hi.div_const r).add (hj.div_const q) |>.const_mul 3).mono' ?_ ?_
  · exact (zeta_line_cont.div zline_cont zline_ne_zero).aestronglyMeasurable
  · filter_upwards with t
    have h₀ : 0 < ‖zline t‖ := norm_pos_iff.mpr (zline_ne_zero t)
    have h₁ : 1 + ‖t‖ ≤ 3 * ‖zline t‖ := by
      have h₁ := abs_re_le_norm (zline t)
      have h₂ := abs_im_le_norm (zline t)
      norm_num at h₁ h₂
      rw [Real.norm_eq_abs]
      linarith
    have hy := Real.young_inequality_of_nonneg (a := ‖riemannZeta (zline t)‖) (b := (1 + ‖t‖)⁻¹)
      (norm_nonneg _) (by positivity) hq
    rw [show r = (p : ℝ) from rfl, Real.rpow_natCast, ← Real.rpow_neg_one (1 + ‖t‖), ← Real.rpow_mul (by positivity), neg_one_mul] at hy
    rw [Real.rpow_neg_one] at hy
    rw [norm_div]
    calc
      ‖riemannZeta (zline t)‖ / ‖zline t‖ ≤ 3 * (‖riemannZeta (zline t)‖ * (1 + ‖t‖)⁻¹) := by
        rw [← div_eq_mul_inv, ← mul_div_assoc]
        exact (div_le_div_iff₀ h₀ (by positivity)).2 (by nlinarith [mul_le_mul_of_nonneg_left h₁ (norm_nonneg (riemannZeta (zline t)))])
      _ ≤ _ := mul_le_mul_of_nonneg_left hy (by norm_num)

lemma zeta_power_diverges {p : ℕ} (hp : 1 < p) :
    ¬ Integrable (fun t : ℝ => ‖riemannZeta (zline t)‖ ^ p) := by
  intro hi
  have hd := zeta_div_integrable hp hi
  have hz (t : ℝ) : ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I = -zline (-t) := by
    apply Complex.ext <;> norm_num [div_re, div_im, mul_re, mul_im]
  apply eta_inversion
  change Integrable (fun t : ℝ => mellin etaKernel (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))
  simp_rw [hz]
  apply Integrable.comp_neg (f := fun t : ℝ => mellin etaKernel (-zline t))
  refine (hd.norm.const_mul (1 + (2 : ℝ) ^ (1 / 2 : ℝ))).mono' ?_ ?_
  · have h : Continuous (mellin etaKernel ∘ (fun t : ℝ => -zline t)) := by
      rw [continuous_iff_continuousAt]
      intro t
      have ha : ContinuousAt (mellin etaKernel) (-zline t) :=
        (etaKernel_diff (s := -zline t) (by simp)).continuousAt
      have hb : ContinuousAt (fun x : ℝ => -zline x) t := zline_cont.neg.continuousAt
      exact ContinuousAt.comp (f := fun x : ℝ => -zline x) (g := mellin etaKernel) ha hb
    exact h.aestronglyMeasurable
  · filter_upwards with t
    rw [eta_line, mul_div_assoc, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa [eta_factor] using norm_sub_le (1 : ℂ) ((2 : ℂ) ^ (1 - zline t))

lemma gamma_line_sq (t : ℝ) : ‖Gamma (zline t)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * t) := by
  have hc : 1 - zline t = conj (zline t) := by apply Complex.ext <;> norm_num
  have h := congrArg norm (Gamma_mul_Gamma_one_sub (zline t))
  rw [hc, Gamma_conj, norm_mul, norm_conj, ← pow_two, norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le] at h
  convert h using 2
  have hz : (Real.pi : ℂ) * zline t = (Real.pi : ℂ) / 2 + ((Real.pi * t : ℝ) : ℂ) * I := by push_cast; unfold zline; ring
  rw [hz, sin_add, sin_pi_div_two, cos_pi_div_two, one_mul, zero_mul, add_zero, cos_mul_I, ← ofReal_cosh, norm_real]
  exact (abs_of_pos (Real.cosh_pos _)).symm

lemma gamma_line_bounds (t : ℝ) :
    Real.sqrt Real.pi * Real.exp (-(Real.pi / 2) * |t|) ≤ ‖Gamma (zline t)‖ ∧
    ‖Gamma (zline t)‖ ≤ Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |t|) := by
  have H : Real.cosh (Real.pi * t) = Real.cosh (Real.pi * |t|) := by
    calc
      _ = Real.cosh |Real.pi * t| := (Real.cosh_abs _).symm
      _ = _ := by rw [abs_mul, abs_of_pos Real.pi_pos]
  have hp : 0 < Real.exp (Real.pi * |t|) := Real.exp_pos _
  have hm : 0 < Real.exp (-(Real.pi * |t|)) := Real.exp_pos _
  have hle : Real.exp (-(Real.pi * |t|)) ≤ Real.exp (Real.pi * |t|) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg Real.pi_pos.le (abs_nonneg t)])
  have htwice : 2 * (-(Real.pi / 2) * |t|) = -(Real.pi * |t|) := by ring
  have hexp : Real.exp (-(Real.pi / 2) * |t|) ^ 2 = (Real.exp (Real.pi * |t|))⁻¹ := by
    rw [← Real.exp_nat_mul]; norm_cast; rw [htwice, Real.exp_neg]
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le, hexp, gamma_line_sq, H, Real.cosh_eq, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), hexp, gamma_line_sq, H, Real.cosh_eq, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) hp).2
    nlinarith [mul_nonneg Real.pi_pos.le hm.le]

lemma even_integrable {f : ℝ → ℝ} (hf : Function.Even f) (hi : IntegrableOn f (Ioi 0)) : Integrable f := by
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ)]
  have hi' : IntegrableOn f (Ioi (-(0 : ℝ))) := by simpa only [neg_zero] using hi
  have hn := hi'.comp_neg_Iio
  rw [show (fun x : ℝ => f (-x)) = f from funext hf] at hn
  have hs : IntegrableOn f ({0} : Set ℝ) := by
    apply (integrableOn_singleton_iff (by simp)).2
    right
    simp
  have he : Ici (0 : ℝ) = Ioi 0 ∪ {0} := by
    ext x
    simp [le_iff_eq_or_lt, eq_comm]
  rw [he]
  exact hn.union (hi.union hs)

lemma poly_exp_integrable (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => (1 + |t|) ^ n * Real.exp (-a * |t|)) := by
  apply even_integrable
  · intro x
    simp [abs_neg]
  · have hE : IntegrableOn (fun t : ℝ => Real.exp (-(a / 2) * t)) (Ioi 0) := integrableOn_exp_mul_Ioi (by linarith) _
    let C := (n.factorial : ℝ) / (a / 2) ^ n * Real.exp (a / 2)
    refine (hE.const_mul C).mono' (by fun_prop) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    have h : 0 ≤ t := ht.le
    rw [abs_of_nonneg h, Real.norm_of_nonneg (by positivity)]
    have H := Real.pow_div_factorial_le_exp ((a / 2) * (1 + t)) (by positivity) n
    rw [mul_pow, div_le_iff₀ (by positivity)] at H
    have H' : (1 + t) ^ n ≤ (n.factorial : ℝ) / (a / 2) ^ n * Real.exp ((a / 2) * (1 + t)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      simpa [mul_comm] using H
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right H' (Real.exp_pos _).le
      _ = C * Real.exp (-(a / 2) * t) := by
        dsimp [C]
        simp only [mul_assoc, ← Real.exp_add]
        congr 2
        ring

noncomputable def lineWeight (k : ℕ) (b : ℝ) (t : ℝ) : ℝ :=
   ‖Gamma (zline t)‖ ^ k * ‖riemannZeta (zline t)‖ ^ (2 * k) * Real.exp (t * b)

lemma lineWeight_cont (k : ℕ) (b : ℝ) : Continuous (lineWeight k b) := by
  unfold lineWeight
  have hG := gamma_line_cont
  have hZ := zeta_line_cont
  fun_prop

lemma lineWeight_norm (k : ℕ) (s L : ℂ) (t : ℝ) :
    ‖Complex.exp (I * s / 2) * (Gamma (zline t) ^ k * riemannZeta (zline t) ^ (2 * k) * Complex.exp (-(zline t) * L)) * I‖ =
      Real.exp ((I * s / 2).re - L.re / 2) * lineWeight k L.im t := by
  simp only [lineWeight, norm_mul, norm_I, mul_one, norm_pow, norm_exp, mul_re, neg_re, neg_im, zline_re, zline_im]
  rw [show -(1 / 2 : ℝ) * L.re - -t * L.im = -L.re / 2 + t * L.im by ring,
    show (I * s / 2).re - L.re / 2 = (I * s / 2).re + -L.re / 2 by ring]
  simp only [Real.exp_add]
  ring

lemma lineWeight_reflect (k : ℕ) (b t : ℝ) : lineWeight k b (-t) = lineWeight k (-b) t := by
  simp [lineWeight, ← zline_conj, Gamma_conj, riemannZeta_conj, neg_mul, mul_neg]

lemma lineWeight_ge (k : ℕ) (b : ℝ) (hb : (k : ℝ) * Real.pi / 2 ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    (Real.sqrt Real.pi) ^ k * ‖riemannZeta (zline t)‖ ^ (2 * k) ≤ lineWeight k b t := by
  have hh := pow_le_pow_left₀ (by positivity) (gamma_line_bounds t).1 k
  rw [mul_pow, ← Real.exp_nat_mul, abs_of_nonneg ht] at hh
  calc
    _ ≤ (Real.sqrt Real.pi) ^ k * ‖riemannZeta (zline t)‖ ^ (2 * k) * Real.exp (((k : ℝ) * (-(Real.pi / 2) * t)) + t * b) := by
      apply le_mul_of_one_le_right (by positivity)
      exact Real.one_le_exp (by nlinarith [mul_nonneg ht (sub_nonneg.mpr hb)])
    _ = ((Real.sqrt Real.pi) ^ k * Real.exp ((k : ℝ) * (-(Real.pi / 2) * t))) * ‖riemannZeta (zline t)‖ ^ (2 * k) * Real.exp (t * b) := by rw [Real.exp_add]; ring
    _ ≤ _ := by unfold lineWeight; gcongr

lemma lineWeight_le (k : ℕ) (b C : ℝ) (hC : 0 < C)
    (hZ : ∀ t : ℝ, ‖riemannZeta (zline t)‖ ≤ C * (1 + |t|)) (t : ℝ) :
    lineWeight k b t ≤ (Real.sqrt (2 * Real.pi) ^ k * C ^ (2 * k)) *
      ((1 + |t|) ^ (2 * k) * Real.exp (-((k : ℝ) * Real.pi / 2 - |b|) * |t|)) := by
  have he : Real.exp (t * b) ≤ Real.exp (|t| * |b|) := Real.exp_le_exp.mpr (by rw [← abs_mul]; exact le_abs_self _)
  calc
    _ ≤ (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |t|)) ^ k * (C * (1 + |t|)) ^ (2 * k) * Real.exp (|t| * |b|) := by unfold lineWeight; gcongr <;> first | exact (gamma_line_bounds t).2 | exact hZ t
    _ = _ := by
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul, show -((k : ℝ) * Real.pi / 2 - |b|) * |t| = (k : ℝ) * (-(Real.pi / 2) * |t|) + |t| * |b| by ring, Real.exp_add]
      ring

lemma lineWeight_iff (k : ℕ) (hk : 0 < k) (b : ℝ) :
    Integrable (lineWeight k b) ↔ |b| < (k : ℝ) * Real.pi / 2 := by
  constructor
  · intro hi
    by_contra! hb
    have hn : Integrable (lineWeight k |b|) := by
      by_cases h : 0 ≤ b
      · rwa [abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h)]
        exact hi.comp_neg.congr (Eventually.of_forall (lineWeight_reflect k b))
    have hD : 0 < Real.sqrt Real.pi ^ k := by positivity
    apply zeta_power_diverges (p := 2 * k) (by omega)
    apply even_integrable
    · intro t
      simp [← zline_conj, riemannZeta_conj]
    · refine ((hn.integrableOn (s := Ioi 0)).const_mul (Real.sqrt Real.pi ^ k)⁻¹).mono' (zeta_line_cont.norm.pow _).aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with t ht
      rw [Real.norm_of_nonneg (by positivity)]
      exact (le_inv_mul_iff₀ hD).2 (lineWeight_ge k |b| hb ht.le)
  · intro hb
    obtain ⟨C, hC, hZ⟩ := zeta_line_bound
    refine ((poly_exp_integrable (2 * k) (sub_pos.mpr hb)).const_mul (Real.sqrt (2 * Real.pi) ^ k * C ^ (2 * k))).mono' (lineWeight_cont k b).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (by unfold lineWeight; positivity)]
    exact lineWeight_le k b C hC hZ t

end OMA

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_414365.main := by
  intro k hk s L hL
  let F : ℝ → ℂ := fun t => Complex.exp (I * s / 2) * (Gamma (OMA.zline t) ^ k * riemannZeta (OMA.zline t) ^ (2 * k) * Complex.exp (-(OMA.zline t) * L)) * I
  change Integrable F ↔ _
  rw [← OMA.lineWeight_iff k hk L.im]
  let c := Real.exp ((I * s / 2).re - L.re / 2)
  have hc : c ≠ 0 := Real.exp_ne_zero _
  have hn : (fun t => ‖F t‖) = fun t => c * OMA.lineWeight k L.im t := funext (OMA.lineWeight_norm k s L)
  have hF : Continuous F := by
    have hG := OMA.gamma_line_cont
    have hZ := OMA.zeta_line_cont
    have hz := OMA.zline_cont
    dsimp [F]
    fun_prop
  constructor
  · intro hi
    have h := hi.norm
    rw [hn] at h
    simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using h.const_mul c⁻¹
  · intro hi
    exact (hi.const_mul c).mono' hF.aestronglyMeasurable (Eventually.of_forall (fun t => (congrFun hn t).le))