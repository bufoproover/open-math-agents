import OMAStatements.S_mo_396080

open OMA.S_mo_396080
open scoped BigOperators

namespace TruncProof

lemma mem_disk (z : ℂ) : z ∈ disc ↔ ‖z‖ < 1 := by simp [disc, Metric.mem_ball, dist_zero_right]

lemma floorx : Nat.floor (5 / 2 : ℝ) = 2 := by
  rw [Nat.floor_eq_iff (by norm_num)]
  norm_num

lemma indicesx : ((Finset.range 3).product (Finset.range 3)).filter
      (fun nm : ℕ × ℕ => (1 : ℝ) * (nm.1 : ℝ) + (3 / 2 : ℝ) * (nm.2 : ℝ) ≤ 5 / 2) =
    ({(0,0), (1,0), (2,0), (0,1), (1,1)} : Finset (ℕ × ℕ)) := by
  classical
  apply Finset.ext
  intro ij
  rcases ij with ⟨i,j⟩
  rw [Finset.mem_filter]
  change ((i,j) ∈ ((Finset.range 3) ×ˢ (Finset.range 3)) ∧ _) ↔ _
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hi,hj⟩,h⟩
    interval_cases i <;> interval_cases j <;> norm_num at *
  · intro h
    rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num

lemma norm_coeff {f : ℂ → ℂ} (R : NNReal) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 (R : ℝ))) (n : ℕ) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤
      ((2 * Real.pi)⁻¹ * ∫ θ in 0..2 * Real.pi, ‖f (circleMap 0 R θ)‖) * |(R : ℝ)|⁻¹ ^ n := by
  have hp := (hf.hasFPowerSeriesOnBall hR).hasFPowerSeriesAt
  have hq := hp.eq_formalMultilinearSeries (hp.analyticAt.hasFPowerSeriesAt)
  have he : ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ ‖cauchyPowerSeries f 0 R n‖ := by
    conv_lhs => rw [show iteratedDeriv n f 0 / (n.factorial : ℂ) = (cauchyPowerSeries f 0 R n) (fun _ => 1) by rw [hq]; simp [FormalMultilinearSeries.ofScalars]]
    simpa using (cauchyPowerSeries f 0 R n).le_opNorm (fun _ => (1 : ℂ))
  exact he.trans (norm_cauchyPowerSeries_le f 0 R n)

lemma circle_cont {f : ℂ → ℂ} {R : ℝ} (hd : DifferentiableOn ℂ f (Metric.closedBall 0 R))
    (hR : 0 ≤ R) : Continuous (fun θ : ℝ => ‖f (circleMap 0 R θ)‖) :=
  (hd.continuousOn.comp_continuous (continuous_circleMap 0 R)
    (fun θ => Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 hR θ))).norm

lemma half_bound {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f disc) {B : ℝ}
    (hb : ∀ z ∈ disc, ‖f z‖ ≤ B) (n : ℕ) : ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ B * 2 ^ n := by
  have hs : Metric.closedBall (0 : ℂ) ((1 : ℝ) / 2) ⊆ disc := Metric.closedBall_subset_ball (by norm_num)
  have hd : DifferentiableOn ℂ f (Metric.closedBall 0 (((1 / 2 : NNReal) : ℝ))) := by
    push_cast
    exact hf.differentiableOn.mono hs
  have h := norm_coeff (1 / 2) (by norm_num) hd n
  rw [NNReal.coe_div, NNReal.coe_one] at h
  norm_num only [NNReal.coe_ofNat, abs_of_pos (show (0:ℝ) < 1/2 by norm_num), one_div, inv_inv] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (show 0 ≤ 2 * Real.pi by positivity)
    ((circle_cont (hf.differentiableOn.mono hs) (by norm_num)).intervalIntegrable 0 (2 * Real.pi))
    (intervalIntegrable_const (c := B))
    (fun θ _ => hb _ (hs (Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 (by norm_num) θ))))
  rw [intervalIntegral.integral_const] at hi
  simp only [sub_zero, smul_eq_mul] at hi
  calc
    _ ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * B) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = B := by field_simp [Real.pi_ne_zero]

lemma slice0 {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc) :
    AnalyticOnNhd ℂ (fun z => f (z, 0)) disc := by
  intro z hz
  have hg : AnalyticAt ℂ (fun t : ℂ => (t, (0 : ℂ))) z := analyticAt_id.prod analyticAt_const
  exact (hf (z, 0) ⟨hz, by simp [disc]⟩).fun_comp (x := z) (f := fun t : ℂ => (t, (0 : ℂ))) hg

lemma sliceV {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc) {z : ℂ} (hz : z ∈ disc) :
    AnalyticOnNhd ℂ (fun w => f (z, w)) disc := by
  intro w hw
  have hg : AnalyticAt ℂ (fun t : ℂ => (z, t)) w := analyticAt_const.prod analyticAt_id
  exact (hf (z, w) ⟨hz, hw⟩).fun_comp hg

lemma slice1 {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc) :
    AnalyticOnNhd ℂ (fun z => deriv (fun w => f (z, w)) 0) disc := by
  intro z hz
  have hnear : ∀ᶠ w in nhds z, w ∈ disc := Metric.isOpen_ball.mem_nhds hz
  have h (w : ℂ) (hw : w ∈ disc) : deriv (fun t => f (w, t)) 0 = fderiv ℂ f (w, 0) (0, 1) := by
    have hd := (hf (w, 0) ⟨hw, by simp [disc]⟩).differentiableAt.hasFDerivAt
    have hg : HasFDerivAt (fun t : ℂ => (w,t)) (ContinuousLinearMap.inr ℂ ℂ ℂ) 0 := hasFDerivAt_prodMk_right w 0
    simpa [Function.comp_def] using (hd.comp 0 hg).hasDerivAt.deriv
  have hg : AnalyticAt ℂ (fun t : ℂ => (t, (0 : ℂ))) z := analyticAt_id.prod analyticAt_const
  have ha : AnalyticAt ℂ (fun w : ℂ => fderiv ℂ f (w, 0) (0, 1)) z := by
    have hb := ((hf (z, 0) ⟨hz, by simp [disc]⟩).fderiv).fun_comp (x := z) (f := fun t : ℂ => (t, (0 : ℂ))) hg
    exact ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : ℂ × ℂ)).analyticAt (fderiv ℂ f (z,0))).fun_comp
      (x := z) (f := fun t : ℂ => fderiv ℂ f (t,0)) hb
  apply ha.congr
  filter_upwards [hnear] with w hw using (h w hw).symm

lemma mix_bound {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc)
    (hb : ∀ p ∈ bidisc, ‖f p‖ ≤ 1) {n m : ℕ} (hn : n ≤ 2) (hm : m ≤ 1) :
    ‖iteratedDeriv n (fun z : ℂ => iteratedDeriv m (fun w : ℂ => f (z, w)) 0) 0 /
        ((n.factorial : ℂ) * (m.factorial : ℂ))‖ ≤ 8 := by
  have hpow : (2 : ℝ) ^ n ≤ 4 := by interval_cases n <;> norm_num
  interval_cases m
  · simp only [Nat.factorial_zero, Nat.cast_one, mul_one, iteratedDeriv_zero]
    have h := half_bound (slice0 hf) (fun z hz => hb (z,0) ⟨hz, by simp [disc]⟩) n
    linarith
  · simp only [Nat.factorial_one, Nat.cast_one, mul_one, iteratedDeriv_one]
    have hv (z : ℂ) (hz : z ∈ disc) : ‖deriv (fun w => f (z,w)) 0‖ ≤ 2 := by
      simpa using half_bound (sliceV hf hz) (fun w hw => hb (z,w) ⟨hz,hw⟩) 1
    exact (half_bound (slice1 hf) hv n).trans (by linarith)

lemma bid_bdd : BddAbove {r : ℝ | ∃ f : ℂ × ℂ → ℂ,
    AnalyticOnNhd ℂ f bidisc ∧ (∀ p ∈ bidisc, ‖f p‖ ≤ 1) ∧
      ∃ p ∈ bidisc, r = ‖bidiscTrunc 1 (3/2) (5/2) f p‖} := by
  classical
  refine ⟨∑ _nm ∈ ({(0,0), (1,0), (2,0), (0,1), (1,1)} : Finset (ℕ × ℕ)), (8 : ℝ), ?_⟩
  rintro _ ⟨f, hf, hb, p, hp, rfl⟩
  have hp' : p.1 ∈ disc ∧ p.2 ∈ disc := hp
  unfold bidiscTrunc
  simp only [floorx]
  change ‖∑ nm ∈ ((Finset.range 3).product (Finset.range 3)).filter _, _‖ ≤ _
  rw [indicesx]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro nm hnm
  have hm : nm.1 ≤ 2 ∧ nm.2 ≤ 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnm
    rcases hnm with (rfl|rfl|rfl|rfl|rfl) <;> norm_num
  have h1 := pow_le_one₀ (norm_nonneg p.1) ((mem_disk p.1).mp hp'.1).le (n := nm.1)
  have h2 := pow_le_one₀ (norm_nonneg p.2) ((mem_disk p.2).mp hp'.2).le (n := nm.2)
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  calc
    _ ≤ (8 : ℝ) * 1 * 1 := by gcongr; exact mix_bound hf hb hm.1 hm.2
    _ = 8 := by norm_num

noncomputable def ker (z : ℂ) := 1 + (1 / 2 : ℂ) * z + (3 / 8 : ℂ) * z ^ 2
noncomputable def weight (z : ℂ) := (89 / 64 : ℂ) + (11 / 8 : ℂ) * z + (3 / 4 : ℂ) * z ^ 2

lemma kerSq {z : ℂ} (hz : ‖z‖ = 1) : ‖ker z‖ ^ 2 = (weight z).re := by
  have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at h
    nlinarith only [h]
  rw [Complex.sq_norm]
  simp [ker, weight, Complex.normSq_apply, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring_nf
  linear_combination ((9/64 : ℝ) * (z.re^2 + z.im^2 + 1) + 1/4 + 3/8*z.re) * hn

lemma ker_int : (2 * Real.pi)⁻¹ * ∫ θ in 0..2 * Real.pi, ‖ker (circleMap 0 1 θ)‖ ^ 2 = 89 / 64 := by
  have hd : Differentiable ℂ weight := by unfold weight; fun_prop
  have havg := (show DiffContOnCl ℂ weight (Metric.ball (0 : ℂ) |(1 : ℝ)|) from hd.diffContOnCl).circleAverage
  have hb : CircleIntegrable weight 0 1 := hd.continuous.continuousOn.circleIntegrable (by norm_num)
  have h := Complex.reCLM.circleAverage_comp_comm hb
  rw [havg] at h
  change Real.circleAverage (fun z => (weight z).re) 0 1 = (weight 0).re at h
  have h0 : (weight 0).re = 89 / 64 := by norm_num [weight]
  rw [h0, Real.circleAverage] at h
  simp only [smul_eq_mul] at h
  rw [← h]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  apply kerSq
  simp

lemma scalej (f : ℂ → ℂ) (z : ℂ) (hf : AnalyticAt ℂ f 0) :
    deriv (fun t : ℂ => f (z * t)) 0 = z * deriv f 0 ∧
    iteratedDeriv 2 (fun t : ℂ => f (z * t)) 0 = z ^ 2 * iteratedDeriv 2 f 0 := by
  have hd (g : ℂ → ℂ) (t : ℂ) (hg : DifferentiableAt ℂ g (z*t)) :
      deriv (fun s : ℂ => g (z * s)) t = z * deriv g (z*t) := by
    simpa [Function.comp_def, mul_comm] using (hg.hasDerivAt.comp t ((hasDerivAt_id t).const_mul z)).deriv
  have ha : DifferentiableAt ℂ f (z * 0) := by simpa using hf.differentiableAt
  refine ⟨by simpa using hd f 0 ha, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have h : deriv (fun t : ℂ => f (z*t)) =ᶠ[nhds 0] fun t => z * deriv f (z*t) := by
    have hnear := hf.eventually_analyticAt
    have ht : Filter.Tendsto (fun t : ℂ => z*t) (nhds 0) (nhds 0) := by
      simpa [ContinuousAt] using (show ContinuousAt (fun t : ℂ => z*t) 0 by fun_prop)
    filter_upwards [ht.eventually hnear] with t ht using hd f t ht.differentiableAt
  rw [h.deriv_eq, deriv_const_mul_field, hd]
  · simp [pow_two, mul_assoc]
  · simpa using hf.deriv.differentiableAt

lemma ker_jets : ker 0 = 1 ∧ deriv ker 0 = 1/2 ∧ iteratedDeriv 2 ker 0 = 3/4 := by
  have hj (z : ℂ) : deriv ker z = 1/2 + (3/4 : ℂ)*z := by
    have h := (((hasDerivAt_id z).const_mul (1/2 : ℂ)).const_add 1).add (((hasDerivAt_id z).pow 2).const_mul (3/8 : ℂ))
    have he := h.deriv
    change deriv ker z = _ at he
    rw [he]
    norm_num
    ring
  refine ⟨by norm_num [ker], by simpa using hj 0, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext hj]
  simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (3/4 : ℂ)).const_add (1/2)).deriv

lemma product_jet {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    iteratedDeriv 2 (fun z => ker z * ker z * g z) 0 / 2 =
      g 0 + deriv g 0 + iteratedDeriv 2 g 0 / 2 := by
  have hk : ContDiff ℂ (2 : WithTop ℕ∞) ker := by unfold ker; fun_prop
  have hk' : ContDiffAt ℂ ((2 : ℕ) : WithTop ℕ∞) ker 0 := hk.contDiffAt
  have hg' : ContDiffAt ℂ ((2 : ℕ) : WithTop ℕ∞) g 0 := hg.contDiffAt
  rw [iteratedDeriv_fun_mul (hk'.mul hk') hg']
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  rw [iteratedDeriv_fun_mul hk' hk']
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose, iteratedDeriv_one, iteratedDeriv_zero]
  obtain ⟨h0,h1,h2⟩ := ker_jets
  have hd : DifferentiableAt ℂ ker 0 := hk'.differentiableAt (by norm_num)
  rw [deriv_fun_mul hd hd, h0, h1, h2]
  ring

lemma disk_point {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f disc) (hb : ∀ z ∈ disc, ‖f z‖ ≤ 1)
    {z : ℂ} (hz : z ∈ disc) : ‖discTrunc (5/2) f z‖ ≤ 89 / 64 := by
  let g (t : ℂ) := f (z*t)
  let H (t : ℂ) := ker t * ker t * g t
  have hmem (t : ℂ) (ht : t ∈ Metric.closedBall (0 : ℂ) 1) : z*t ∈ disc := by
    have ht' : ‖t‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
    rw [mem_disk, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ht').trans_lt ((mem_disk z).mp hz)
  have hg (t : ℂ) (ht : t ∈ Metric.closedBall (0 : ℂ) 1) : AnalyticAt ℂ g t :=
    (hf (z*t) (hmem t ht)).fun_comp (f := fun t : ℂ => z*t) (x := t) (by fun_prop)
  have hk (t : ℂ) : AnalyticAt ℂ ker t := by unfold ker; fun_prop
  have hH : DifferentiableOn ℂ H (Metric.closedBall 0 1) :=
    fun t ht => (((hk t).mul (hk t)).mul (hg t ht)).differentiableAt.differentiableWithinAt
  have hI := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (show 0 ≤ 2 * Real.pi by positivity)
    ((circle_cont hH (by norm_num)).intervalIntegrable 0 (2 * Real.pi))
    ((show Continuous (fun θ : ℝ => ‖ker (circleMap 0 1 θ)‖ ^ 2) from
      ((((show Continuous ker by unfold ker; fun_prop).comp (continuous_circleMap 0 1)).norm).pow 2)).intervalIntegrable 0 (2 * Real.pi))
    (fun θ _ => show ‖H (circleMap 0 1 θ)‖ ≤ ‖ker (circleMap 0 1 θ)‖ ^ 2 from by
      change ‖ker (circleMap 0 1 θ) * ker (circleMap 0 1 θ) * g (circleMap 0 1 θ)‖ ≤ _
      rw [norm_mul, norm_mul, pow_two]
      apply mul_le_of_le_one_right (by positivity)
      exact hb _ (hmem _ (Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 (by norm_num) θ))))
  have hc := norm_coeff 1 (by norm_num) (by simpa using hH) 2
  norm_num only [NNReal.coe_one, abs_one, inv_one, one_pow, mul_one, Nat.factorial, Nat.cast_ofNat] at hc
  have hs : ‖iteratedDeriv 2 H 0 / (2 : ℂ)‖ ≤ 89 / 64 := hc.trans (by
    rw [← ker_int]
    exact mul_le_mul_of_nonneg_left hI (by positivity))
  have hj := scalej f z (hf 0 (by simp [disc]))
  have he : discTrunc (5/2) f z = iteratedDeriv 2 H 0 / 2 := by
    change _ = iteratedDeriv 2 (fun t => ker t * ker t * g t) 0 / 2
    rw [product_jet (hg 0 (by simp)), discTrunc, floorx]
    norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one, g, hj.1, hj.2]
    ring
  rw [he]
  exact hs

lemma disk_upper : truncationNorm disc (discTrunc (5/2)) ≤ 89 / 64 := by
  unfold truncationNorm
  apply csSup_le
  · refine ⟨_, (fun _ : ℂ => (0 : ℂ)), ?_, ?_, (0 : ℂ), ?_, rfl⟩
    · exact fun z _ => analyticAt_const
    · simp
    · simp [disc]
  · rintro _ ⟨f, hf, hb, z, hz, rfl⟩
    exact disk_point hf hb hz

noncomputable def mob (a : ℝ) (z : ℂ) : ℂ := ((a : ℂ) + z) / (1 + (a : ℂ) * z)

lemma den_ne {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : ‖z‖ < 1) : 1 + (a : ℂ) * z ≠ 0 := by
  intro h
  have h' : (a : ℂ) * z = -1 := by linear_combination h
  have hn : ‖(a : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |a| * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ha.le (norm_nonneg _)
      _ < 1 := by simpa using hz
  simp [h'] at hn

lemma mob_norm {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : ‖z‖ < 1) : ‖mob a z‖ ≤ 1 := by
  have ha' : a ^ 2 ≤ 1 := by nlinarith [sq_abs a, abs_nonneg a]
  have hz' : Complex.normSq z ≤ 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg z]
  unfold mob
  rw [norm_div, div_le_one (norm_pos_iff.mpr (den_ne ha hz))]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm]
  have he : Complex.normSq (1 + (a : ℂ) * z) - Complex.normSq ((a : ℂ) + z) = (1 - a^2) * (1 - Complex.normSq z) := by
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  linarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hz')]

lemma mob_first {a : ℝ} {z : ℂ} (h : 1 + (a : ℂ) * z ≠ 0) : HasDerivAt (mob a) ((1 - (a : ℂ)^2) / (1 + (a : ℂ)*z)^2) z := by
  have hd := (((hasDerivAt_id z).const_add (a : ℂ)).div (((hasDerivAt_id z).const_mul (a : ℂ)).const_add 1) h)
  change HasDerivAt (mob a) ((1 * (1 + (a : ℂ) * z) - ((a : ℂ) + z) * ((a : ℂ) * 1)) / (1 + (a : ℂ) * z)^2) z at hd
  convert hd using 1 <;> ring

lemma mob_second (a : ℝ) : iteratedDeriv 2 (mob a) 0 = -2 * (a : ℂ) * (1 - (a : ℂ)^2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h : (deriv (mob a)) =ᶠ[nhds (0 : ℂ)] fun z => (1 - (a : ℂ)^2) / (1 + (a : ℂ)*z)^2 := by
    have ho : IsOpen {z : ℂ | 1 + (a : ℂ)*z ≠ 0} := isOpen_ne.preimage (by fun_prop)
    filter_upwards [ho.mem_nhds (show (0 : ℂ) ∈ {z : ℂ | 1 + (a : ℂ)*z ≠ 0} by simp)] with z hz
    exact (mob_first hz).deriv
  rw [Filter.EventuallyEq.deriv_eq h]
  have h' := ((hasDerivAt_const (0 : ℂ) (1 - (a : ℂ)^2)).div ((((hasDerivAt_id (0 : ℂ)).const_mul (a : ℂ)).const_add 1).pow 2) (by simp)).deriv
  change deriv (fun z : ℂ => (1 - (a : ℂ)^2) / (1 + (a : ℂ)*z)^2) 0 = _ at h'
  rw [h']
  simp
  ring

noncomputable def witnessF (p : ℂ × ℂ) := mob (1 / 2) p.1 * mob (7 / 20) p.2

lemma mob_analytic {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : ‖z‖ < 1) : AnalyticAt ℂ (mob a) z := by
  unfold mob
  exact AnalyticAt.div (by fun_prop) (by fun_prop) (den_ne ha hz)

lemma wfA : AnalyticOnNhd ℂ witnessF bidisc := by
  intro p hp
  have hp' : p.1 ∈ disc ∧ p.2 ∈ disc := hp
  have hh₁ : AnalyticAt ℂ (fun p : ℂ × ℂ => mob (1 / 2) p.1) p :=
    (mob_analytic (by norm_num) ((mem_disk p.1).mp hp'.1)).fun_comp analyticAt_fst
  have hh₂ : AnalyticAt ℂ (fun p : ℂ × ℂ => mob (7 / 20) p.2) p :=
    (mob_analytic (by norm_num) ((mem_disk p.2).mp hp'.2)).fun_comp analyticAt_snd
  exact hh₁.mul hh₂

lemma wfB : ∀ p ∈ bidisc, ‖witnessF p‖ ≤ 1 := by
  intro p hp
  have hp' : p.1 ∈ disc ∧ p.2 ∈ disc := hp
  rw [witnessF, norm_mul]
  exact mul_le_one₀ (mob_norm (by norm_num) ((mem_disk p.1).mp hp'.1)) (norm_nonneg _) (mob_norm (by norm_num) ((mem_disk p.2).mp hp'.2))

lemma wfEval : ‖bidiscTrunc 1 (3 / 2) (5 / 2) witnessF ((999 / 1000 : ℂ), (999 / 1000 : ℂ))‖ > 89 / 64 := by
  unfold bidiscTrunc
  simp only [floorx]
  change ‖∑ nm ∈ ((Finset.range 3).product (Finset.range 3)).filter _, _‖ > _
  rw [indicesx]
  have h1 (a : ℝ) : deriv (mob a) 0 = 1 - (a : ℂ)^2 := by simpa using (mob_first (a := a) (z := 0) (by simp)).deriv
  have h0 (a : ℝ) : mob a 0 = (a : ℂ) := by simp [mob]
  simp [witnessF, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, iteratedDeriv_one, h1, h0, mob_second]
  apply lt_of_lt_of_le _ (Complex.re_le_norm _)
  norm_num [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.sub_im, pow_two]

end TruncProof

open TruncProof

theorem OMA.solution : type_of% @OMA.S_mo_396080.main := by
  refine ⟨1, 3/2, 5/2, by norm_num, by norm_num, by norm_num, ?_⟩
  have hp : ((999/1000 : ℂ), (999/1000 : ℂ)) ∈ bidisc := by
    have h : (999/1000 : ℂ) ∈ disc := by rw [mem_disk]; norm_num
    exact ⟨h,h⟩
  exact (disk_upper.trans_lt wfEval).trans_le (le_csSup bid_bdd ⟨witnessF, wfA, wfB, _, hp, rfl⟩)
