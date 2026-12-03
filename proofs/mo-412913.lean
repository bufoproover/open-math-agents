import OMAStatements.S_mo_412913

open Set Filter MeasureTheory Complex intervalIntegral

namespace OMA.S_mo_412913

lemma gammaDiff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Complex.Gamma z := by
  apply Complex.differentiableAt_Gamma
  intro n h
  have he := congrArg Complex.re h
  simp at he
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma gammaAn {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ Complex.Gamma z := by
  have hd : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} :=
    fun w hw => (gammaDiff hw).differentiableWithinAt
  have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact hd.analyticAt (ho.mem_nhds hz)

lemma fAn {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ F z := by
  let h := gammaAn hz
  change AnalyticAt ℂ (fun w => Complex.sin (Complex.Gamma w) ^ 2 * deriv Complex.Gamma w /
    Complex.exp (Complex.sin (Complex.Gamma w) ^ 2)) z
  have hs : AnalyticAt ℂ (fun w => Complex.sin (Complex.Gamma w) ^ 2) z :=
    ((Complex.differentiable_sin.analyticAt _).comp h).pow 2
  exact (hs.mul h.deriv).div ((Complex.differentiable_exp.analyticAt _).comp hs) (Complex.exp_ne_zero _)

lemma gammaRDeriv {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ Real.Gamma x := by
  apply Real.differentiableAt_Gamma
  intro n h
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma derivGammaR {x : ℝ} (hx : 0 < x) :
    deriv Complex.Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) := by
  have h := (gammaDiff (z := (x : ℂ)) (by simpa)).hasDerivAt.comp_ofReal
  apply h.unique
  simpa only [Complex.Gamma_ofReal] using (gammaRDeriv hx).hasDerivAt.ofReal_comp

lemma fReal {x : ℝ} (hx : 0 < x) :
    F (x : ℂ) = ((Real.sin (Real.Gamma x) ^ 2 * deriv Real.Gamma x /
      Real.exp (Real.sin (Real.Gamma x) ^ 2) : ℝ) : ℂ) := by
  simp only [F, Complex.Gamma_ofReal, derivGammaR hx, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sin, Complex.ofReal_exp]

lemma fRe {x : ℝ} (hx : 0 < x) : (F (x : ℂ)).im = 0 := by rw [fReal hx, Complex.ofReal_im]

lemma gammaDerivLower {a : ℝ} (ha : 0 < a) :
    Real.log a * Real.Gamma (a + 1) ≤ deriv Real.Gamma (a + 1) := by
  have hb : 0 < a + 1 := by linarith
  have hc := (gammaRDeriv hb).hasDerivAt.log (Real.Gamma_pos_of_pos hb).ne'
  have h := Real.convexOn_log_Gamma.slope_le_of_hasDerivAt (show a ∈ Ioi 0 from ha)
    (show a + 1 ∈ Ioi 0 from hb) (by linarith : a < a + 1) hc
  change slope (Real.log ∘ Real.Gamma) a (a + 1) ≤ deriv Real.Gamma (a + 1) / Real.Gamma (a + 1) at h
  have hs : slope (Real.log ∘ Real.Gamma) a (a + 1) = Real.log a := by
    simp [slope, Real.Gamma_add_one ha.ne', Real.log_mul ha.ne' (Real.Gamma_pos_of_pos ha).ne']
  rwa [hs, le_div_iff₀ (Real.Gamma_pos_of_pos hb)] at h

lemma gammaDerivNonneg {x : ℝ} (hx : 2 < x) : 0 ≤ deriv Real.Gamma x := by
  have h := gammaDerivLower (show 0 < x - 1 by linarith)
  rw [sub_add_cancel] at h
  exact (mul_nonneg (Real.log_nonneg (by linarith)) (Real.Gamma_pos_of_pos (by linarith)).le).trans h

lemma fBounds {x : ℝ} (hx : 2 < x) : 0 ≤ (F (x : ℂ)).re ∧ (F (x : ℂ)).re ≤ deriv Real.Gamma x := by
  rw [fReal (by linarith : 0 < x), Complex.ofReal_re]
  have he : 1 ≤ Real.exp (Real.sin (Real.Gamma x) ^ 2) := Real.one_le_exp (sq_nonneg _)
  have hs : Real.sin (Real.Gamma x) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (Real.Gamma x), sq_nonneg (Real.cos (Real.Gamma x))]
  have hd := gammaDerivNonneg hx
  refine ⟨by positivity, (div_le_iff₀ (Real.exp_pos _)).2 ?_⟩
  calc
    _ ≤ 1 * deriv Real.Gamma x := mul_le_mul_of_nonneg_right hs hd
    _ ≤ _ := by rw [one_mul, mul_comm]; exact le_mul_of_one_le_left hd he

lemma gammaGeOne {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.Gamma x := by
  rw [← Real.Gamma_two]
  exact Real.Gamma_strictMonoOn_Ici.monotoneOn (by norm_num : (2:ℝ) ∈ Ici 2) hx hx

lemma chooseA (B : ℝ) (hB : 3 < B) : ∃ a : ℝ, B ≤ a ∧ Real.sin (Real.Gamma (a+1)) = 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.Gamma (B+1) / (2*Real.pi))
  let v := Real.pi / 2 + n * (2 * Real.pi)
  have hv : Real.Gamma (B+1) ≤ v := by
    have he := (div_lt_iff₀ (show 0 < 2*Real.pi by positivity)).mp hn
    dsimp [v]
    linarith [Real.pi_pos]
  let U := max (B+1) v
  have hU : B+1 ≤ U+1 := by dsimp [U]; linarith [le_max_left (B+1) v]
  have hU3 : 2 ≤ U := by dsimp [U]; linarith [le_max_left (B+1) v]
  have hvg : v ≤ Real.Gamma (U+1) := by
    rw [Real.Gamma_add_one (by linarith : U ≠ 0)]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right (by linarith) (gammaGeOne hU3))
  have hc : ContinuousOn Real.Gamma (Icc (B+1) (U+1)) := fun x hx =>
    (gammaRDeriv (by linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc hU hc (show v ∈ Icc _ _ from ⟨hv,hvg⟩)
  refine ⟨x-1, by linarith [hx.1], ?_⟩
  rw [sub_add_cancel, hxe]
  simpa [v, nsmul_eq_mul] using (Real.sin_periodic.nat_mul n) (Real.pi / 2)

lemma fConj (z : ℂ) : F (starRingEnd ℂ z) = starRingEnd ℂ (F z) := by
  have h : (fun w => starRingEnd ℂ (Complex.Gamma (starRingEnd ℂ w))) = Complex.Gamma := by
    funext w
    simp [Complex.Gamma_conj]
  have hd : deriv Complex.Gamma (starRingEnd ℂ z) = starRingEnd ℂ (deriv Complex.Gamma z) := by
    have he := congrFun (deriv_conj_conj (f := Complex.Gamma)) (starRingEnd ℂ z)
    simpa [h, Function.comp_def] using he
  simp only [F, Complex.Gamma_conj, hd, Complex.sin_conj, map_div₀, map_mul, map_pow]
  rw [← map_pow, Complex.exp_conj]

lemma gammaBound {z : ℂ} (hz : 0 < z.re) : ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, Real.Gamma_eq_integral hz]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp [Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos ht]

lemma fStrip {a : ℝ} (ha : 3 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Icc a (a + 1) → ‖F z‖ ≤ C := by
  let M := Real.Gamma (a + 2)
  have mpos : 0 < M := Real.Gamma_pos_of_pos (by linarith)
  have hm : ∀ z : ℂ, z.re ∈ Icc (a - 1) (a + 2) → ‖Complex.Gamma z‖ ≤ M := by
    intro z hz
    refine (gammaBound (by linarith [hz.1])).trans (Real.Gamma_strictMonoOn_Ici.monotoneOn ?_ ?_ hz.2)
    · exact le_trans (by linarith : 2 ≤ a - 1) hz.1
    · exact show 2 ≤ a + 2 by linarith
  refine ⟨(Real.exp M)^2 * M * Real.exp ((Real.exp M)^2), by positivity, ?_⟩
  intro z hz
  have hb : ∀ w ∈ Metric.closedBall z 1, w.re ∈ Icc (a - 1) (a + 2) := by
    intro w hw
    have he := (Complex.abs_re_le_norm (w - z)).trans (show ‖w - z‖ ≤ 1 by simpa [dist_eq_norm] using hw)
    rw [Complex.sub_re] at he
    exact ⟨by linarith [(abs_le.mp he).1, hz.1], by linarith [(abs_le.mp he).2, hz.2]⟩
  have hd : ‖deriv Complex.Gamma z‖ ≤ M := by
    have hdiff : DifferentiableOn ℂ Complex.Gamma (Metric.closedBall z 1) := by
      intro w hw
      exact (gammaDiff (by linarith [(hb w hw).1])).differentiableWithinAt
    simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1)
      (hdiff.diffContOnCl_ball Subset.rfl) (fun w hw => hm w (hb w (Metric.sphere_subset_closedBall hw)))
  have hg := hm z ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hsin : ‖Complex.sin (Complex.Gamma z)‖ ≤ Real.exp M := by
    rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, neg_mul]
    norm_num
    have h1 := Complex.abs_im_le_norm (Complex.Gamma z)
    have h2 : ∀ t : ℂ, t.re ≤ M → ‖Complex.exp t‖ ≤ Real.exp M := by
      intro t ht
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ht
    have h3 := h2 (-(Complex.Gamma z * Complex.I)) (by simp [Complex.mul_re]; linarith [(abs_le.mp h1).2])
    have h4 := h2 (Complex.Gamma z * Complex.I) (by simp [Complex.mul_re]; linarith [(abs_le.mp h1).1])
    linarith [norm_sub_le (Complex.exp (-(Complex.Gamma z * Complex.I))) (Complex.exp (Complex.Gamma z * Complex.I))]
  have hs : ‖Complex.sin (Complex.Gamma z) ^ 2‖ ≤ (Real.exp M)^2 := by
    rw [norm_pow]
    gcongr
  unfold F
  simp only [div_eq_mul_inv, ← Complex.exp_neg, norm_mul, Complex.norm_exp, Complex.neg_re]
  gcongr
  exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hs)

noncomputable def kk : ℂ := -(2 * (Real.pi : ℂ) * Complex.I)
noncomputable def dd (z : ℂ) : ℂ := Complex.exp (kk * z) - 1
noncomputable def zz (t y : ℝ) : ℂ := (t : ℂ) + (y : ℂ) * Complex.I

@[local simp] lemma zzRe (t y : ℝ) : (zz t y).re = t := by simp [zz, Complex.mul_re]
@[local simp] lemma zzIm (t y : ℝ) : (zz t y).im = y := by simp [zz, Complex.mul_im]
@[local simp] lemma zzZero (t : ℝ) : zz t 0 = (t : ℂ) := by simp [zz]

lemma kkNe : kk ≠ 0 := neg_ne_zero.mpr Complex.two_pi_I_ne_zero

lemma ddD (z : ℂ) : HasDerivAt dd (Complex.exp (kk*z) * kk) z := by
  change HasDerivAt (fun w : ℂ => Complex.exp (kk*w) - 1) _ z
  simpa only [mul_one, id_eq] using (((hasDerivAt_id z).const_mul kk).cexp.sub_const (1:ℂ))

lemma ddZero {z : ℂ} (hz : z.re ∈ Icc 0 1) (h : dd z = 0) : z = 0 ∨ z = 1 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h)
  have he : z = -(n : ℂ) := by
    apply (mul_left_cancel₀ kkNe)
    rw [hn]
    simp [kk]
    ring
  have hr : z.re = -(n : ℝ) := by simp [he]
  have h0 : (0 : ℤ) ≤ -n := by exact_mod_cast (show (0 : ℝ) ≤ -(n : ℝ) by linarith [hz.1])
  have h1 : -n ≤ (1 : ℤ) := by exact_mod_cast (show -(n : ℝ) ≤ 1 by linarith [hz.2])
  have hn' : n = 0 ∨ n = -1 := by omega
  rcases hn' with hn' | hn' <;> simp [he, hn']

noncomputable def den (y : ℝ) := Real.exp (2 * Real.pi * y) - 1

lemma ddSide {t : ℝ} (ht : t = 0 ∨ t = 1) (y : ℝ) : dd (zz t y) = (den y : ℂ) := by
  have ha : Complex.exp (kk * (t : ℂ)) = 1 := by
    rcases ht with rfl | rfl <;> simp [kk, Complex.exp_neg]
  have hb : kk * ((y : ℂ) * Complex.I) = (↑(2 * Real.pi * y) : ℂ) := by
    push_cast
    unfold kk
    calc
      _ = -(2 * (Real.pi : ℂ) * y) * (Complex.I * Complex.I) := by ring
      _ = _ := by simp
  simp [den, dd, zz, mul_add, Complex.exp_add, ha, hb]

lemma denNe {y : ℝ} (hy : 0 < y) : den y ≠ 0 := by
  unfold den
  exact sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr (by positivity)))

lemma expTail {y : ℝ} (hy : 1 ≤ y) : Real.exp (2 * Real.pi * y) - 1 ≥ Real.exp (2*y) := by
  have h1 : 1 ≤ Real.exp y - 1 := by linarith [Real.add_one_le_exp y]
  have h2 : 1 ≤ Real.exp (2*y) := Real.one_le_exp (by linarith)
  have h3 : Real.exp (3*y) ≤ Real.exp (2 * Real.pi * y) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr (show (3 : ℝ) ≤ Real.pi from Real.pi_gt_three.le)) (show 0 ≤ y by linarith)]
  rw [show 3*y = 2*y + y by ring, Real.exp_add] at h3
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

lemma ddTail {z : ℂ} (hz : 1 ≤ z.im) : Real.exp (2*z.im) ≤ ‖dd z‖ := by
  have he := norm_sub_le (Complex.exp (kk * z) - 1) (-(1 : ℂ))
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one, Complex.norm_exp] at he
  have hr : (kk * z).re = 2*Real.pi*z.im := by simp [kk, Complex.mul_re, Complex.mul_im]
  rw [hr] at he
  unfold dd
  linarith [expTail hz]

noncomputable def qq (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  if dd z = 0 then deriv g z / deriv dd z else g z / dd z

lemma qqCont {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) (hz : dd z = 0 → g z = 0) :
    ContinuousAt (qq g) z := by
  have hdd : Differentiable ℂ dd := fun w => (ddD w).differentiableAt
  by_cases h : dd z = 0
  · have hdc : ContinuousAt (dslope dd z) z := (Complex.differentiableOn_dslope (s := univ) univ_mem).2
        hdd.differentiableOn |>.continuousOn.continuousAt univ_mem
    have hs : {w | AnalyticAt ℂ g w} ∈ nhds z := hg.eventually_analyticAt
    have hgc : ContinuousAt (dslope g z) z := ((Complex.differentiableOn_dslope hs).2
      (fun w (hw : AnalyticAt ℂ g w) => hw.differentiableAt.differentiableWithinAt)).continuousOn.continuousAt hs
    have hn : dslope dd z z ≠ 0 := by
      rw [dslope_same, (ddD z).deriv]
      exact mul_ne_zero (Complex.exp_ne_zero _) kkNe
    apply (hgc.div hdc hn).congr
    filter_upwards [hdc.eventually_ne hn] with w hw
    by_cases hwz : w = z
    · subst w
      simp [qq, h, dslope_same]
    · rw [dslope_of_ne _ hwz, slope, h, vsub_eq_sub, sub_zero, smul_eq_mul] at hw
      have hwd : dd w ≠ 0 := fun he => hw (by simp [he])
      change dslope g z w / dslope dd z w = qq g w
      rw [qq, if_neg hwd, dslope_of_ne _ hwz, dslope_of_ne _ hwz]
      simp only [slope, hz h, h, vsub_eq_sub, sub_zero, smul_eq_mul]
      field_simp [sub_ne_zero.mpr hwz, hwd]
  · apply (hg.continuousAt.div (hdd z).continuousAt h).congr
    filter_upwards [(hdd z).continuousAt.eventually_ne h] with w hw
    simp [qq, hw]

lemma qqDiff {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) (h : dd z ≠ 0) :
    DifferentiableAt ℂ (qq g) z := by
  have hd := (ddD z).differentiableAt
  apply (hg.differentiableAt.div hd h).congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually_ne h] with w hw
  simp [qq, hw]

lemma qqTail {g : ℂ → ℂ} {z : ℂ} {C : ℝ} (hC : 0 ≤ C) (hz : 1 ≤ z.im)
    (hg : ‖g z‖ ≤ C * (1 + z.im)) : ‖qq g z‖ ≤ C * Real.exp (-z.im) := by
  have hd := ddTail hz
  have hp : 0 < ‖dd z‖ := (Real.exp_pos _).trans_le hd
  rw [qq, if_neg (norm_pos_iff.mp hp), norm_div, div_le_iff₀ hp]
  calc
    _ ≤ C * (1 + z.im) := hg
    _ ≤ C * Real.exp z.im := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _ |>.trans_eq' (by ring)) hC
    _ = C * Real.exp (-z.im) * Real.exp (2*z.im) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

lemma intTail {v : ℝ → ℂ} {C : ℝ} (hc : ContinuousOn v (Ici 0))
    (hb : ∀ y : ℝ, 1 ≤ y → ‖v y‖ ≤ C * Real.exp (-y)) : IntegrableOn v (Ioi 0) := by
  have h1 : IntegrableOn v (Icc 0 1) := (hc.mono (fun _ hx => hx.1)).integrableOn_Icc
  have h2 : IntegrableOn (fun y : ℝ => C * Real.exp (-y)) (Ioi 1) := (integrableOn_exp_neg_Ioi 1).const_mul C
  have h3 : IntegrableOn v (Ioi 1) := by
    apply h2.mono' ((hc.mono (fun y (hy : 1 < y) => (show (0:ℝ) ≤ y by linarith))).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with y hy
    exact hb y (le_of_lt hy)
  exact (h1.union h3).mono_set (by intro y hy; exact (le_or_gt y 1).elim (fun h => Or.inl ⟨le_of_lt hy,h⟩) Or.inr)

lemma rayInt {g : ℂ → ℂ} {t C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ y : ℝ, 0 ≤ y → AnalyticAt ℂ g (zz t y))
    (hz : ∀ y : ℝ, 0 ≤ y → dd (zz t y) = 0 → g (zz t y) = 0)
    (hb : ∀ y : ℝ, 1 ≤ y → ‖g (zz t y)‖ ≤ C*(1+y)) :
    IntegrableOn (fun y => qq g (zz t y)) (Ioi 0) := by
  apply intTail (C := C)
  · intro y hy
    exact ((qqCont (hg y hy) (hz y hy)).comp (by unfold zz; fun_prop)).continuousWithinAt
  · intro y hy
    simpa using qqTail hC (z := zz t y) (by simpa) (by simpa using hb y hy)

lemma bottom {g : ℂ → ℂ} {t : ℝ} (ht : t ∈ Ioo 0 1) (hg : (g (t : ℂ)).im = 0) :
    (qq g (t : ℂ)).re = -(g (t : ℂ)).re / 2 := by
  have hn : dd (t : ℂ) ≠ 0 := by
    intro he
    rcases ddZero (z := (t : ℂ)) (by simpa using Ioo_subset_Icc_self ht) he with he | he
    · have hh := congrArg Complex.re he
      simp at hh
      linarith [ht.1]
    · have hh := congrArg Complex.re he
      simp at hh
      linarith [ht.2]
  let E := Complex.exp (kk * t)
  have hE : Complex.normSq E = 1 := by
    rw [← Complex.norm_mul_self_eq_normSq, Complex.norm_exp]
    simp [kk, Complex.mul_re]
  have hd : 0 < Complex.normSq (dd (t : ℂ)) := Complex.normSq_pos.mpr hn
  have hnorm : Complex.normSq (dd (t : ℂ)) = 2 * (1 - E.re) := by
    change Complex.normSq (E - 1) = _
    rw [Complex.normSq_apply] at hE ⊢
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    nlinarith
  rw [qq, if_neg hn, Complex.div_re, hg, zero_mul, zero_div, add_zero, hnorm]
  change (g (t : ℂ)).re * (E - 1).re / (2 * (1-E.re)) = _
  rw [Complex.sub_re, Complex.one_re]
  have hh : 1 - E.re ≠ 0 := by rw [hnorm] at hd; linarith
  field_simp
  <;> ring

lemma contour {g : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ z : ℂ, z.re ∈ Icc 0 1 → AnalyticAt ℂ g z) (h0 : g 0 = 0) (h1 : g 1 = 0)
    (hr : ∀ t ∈ Icc (0:ℝ) 1, (g (t : ℂ)).im = 0)
    (hb : ∀ z : ℂ, z.re ∈ Icc 0 1 → 1 ≤ z.im → ‖g z‖ ≤ C*(1+z.im)) :
    (∫ y in Ioi (0 : ℝ), (qq g (zz 0 y)).im) - (∫ y in Ioi (0 : ℝ), (qq g (zz 1 y)).im) =
      (∫ t in (0:ℝ)..1, (g (t : ℂ)).re) / 2 := by
  have hc : ∀ z : ℂ, z.re ∈ Icc 0 1 → ContinuousAt (qq g) z := by
    intro z hz
    apply qqCont (hg z hz)
    intro he
    rcases ddZero hz he with rfl | rfl <;> assumption
  have hvi (t : ℝ) (ht : t ∈ Icc 0 1) : IntegrableOn (fun y => qq g (zz t y)) (Ioi 0) := by
    apply intTail (C := C)
    · intro y _
      exact ((hc _ (by simpa using ht)).comp (by unfold zz; fun_prop)).continuousWithinAt
    · intro y hy
      simpa using qqTail hC (z := zz t y) (by simpa) (hb _ (by simpa using ht) (by simpa))
  have htc (T : ℝ) : ContinuousOn (fun t => qq g (zz t T)) (Icc 0 1) := by
    intro t ht
    exact ((hc _ (by simpa using ht)).comp (by unfold zz; fun_prop)).continuousWithinAt
  have hlim : Tendsto (fun T : ℝ => ∫ t in (0:ℝ)..1, qq g (zz t T)) atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht : Tendsto (fun T : ℝ => C * Real.exp (-T)) atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    have hbnd := norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := C * Real.exp (-T)) (f := fun t => qq g (zz t T))
    simpa using hbnd (fun t ht => by
      rw [uIoc_of_le (by norm_num)] at ht
      simpa using qqTail hC (z := zz t T) (by simpa) (hb _ (by simpa using Ioc_subset_Icc_self ht) (by simpa)))
  have hrect (T : ℝ) (hT : 0 < T) :
      (∫ t in (0:ℝ)..1, qq g (zz t 0)) - (∫ t in (0:ℝ)..1, qq g (zz t T)) +
        Complex.I * (∫ y in 0..T, qq g (zz 1 y)) - Complex.I * (∫ y in 0..T, qq g (zz 0 y)) = 0 := by
    have he := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable (qq g)
      0 (zz 1 T) ∅ countable_empty (by
        intro w hw
        apply (hc w _).continuousWithinAt
        simpa [Complex.mem_reProdIm, uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hw.1) (by
        intro w hw
        have hi : w.re ∈ Ioo (0:ℝ) 1 := by
          simpa [Complex.mem_reProdIm, min_eq_left (by norm_num : (0:ℝ) ≤ 1), max_eq_right (by norm_num : (0:ℝ) ≤ 1)] using hw.1.1
        apply qqDiff (hg _ (Ioo_subset_Icc_self hi))
        intro he
        rcases ddZero (Ioo_subset_Icc_self hi) he with rfl | rfl <;> norm_num at hi)
    simp only [zero_re, zero_im, zzRe, zzIm, smul_eq_mul] at he
    simpa only [zz] using he
  have hid : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
  have hla := intervalIntegral_tendsto_integral_Ioi 0 (hvi 0 (by norm_num)) hid
  have hlb := intervalIntegral_tendsto_integral_Ioi 0 (hvi 1 (by norm_num)) hid
  have he := ((tendsto_const_nhds (x := ∫ t in (0:ℝ)..1, qq g (zz t 0))).sub hlim |>.add (hlb.const_mul Complex.I)).sub (hla.const_mul Complex.I)
  have hfin := tendsto_nhds_unique he ((tendsto_const_nhds (x := (0:ℂ))).congr' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact (hrect T hT).symm))
  have HH := congrArg Complex.re hfin
  simp only [sub_zero, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, Complex.zero_re] at HH
  have hcB : IntervalIntegrable (fun t => qq g (zz t 0)) volume 0 1 := (htc 0).intervalIntegrable_of_Icc (by norm_num)
  have heB : (∫ t in (0:ℝ)..1, qq g (zz t 0)).re = -(∫ t in (0:ℝ)..1, (g (t : ℂ)).re) / 2 := by
    rw [show (∫ t in (0:ℝ)..1, qq g (zz t 0)).re = ∫ t in (0:ℝ)..1, (qq g (zz t 0)).re from
      (Complex.reCLM.intervalIntegral_comp_comm hcB).symm]
    rw [integral_congr_Ioo_of_le (by norm_num : (0:ℝ) ≤ 1) (g := fun t => -(g (t : ℂ)).re / 2) (by
      intro t ht
      simpa using bottom ht (hr _ (Ioo_subset_Icc_self ht)))]
    simp [intervalIntegral.integral_div, intervalIntegral.integral_neg]
  rw [heB] at HH
  rw [show (∫ y in Ioi (0:ℝ), (qq g (zz 0 y)).im) = (∫ y in Ioi (0:ℝ), qq g (zz 0 y)).im from
      Complex.imCLM.integral_comp_comm (hvi 0 (by norm_num)),
    show (∫ y in Ioi (0:ℝ), (qq g (zz 1 y)).im) = (∫ y in Ioi (0:ℝ), qq g (zz 1 y)).im from
      Complex.imCLM.integral_comp_comm (hvi 1 (by norm_num))]
  linarith

noncomputable def W (x y : ℝ) := (F (zz x y)).im / den y

lemma qqSide {g : ℂ → ℂ} {t y : ℝ} (ht : t = 0 ∨ t = 1) (hy : 0 < y) :
    (qq g (zz t y)).im = (g (zz t y)).im / den y := by
  rw [qq, ddSide ht y, if_neg (by exact_mod_cast denNe hy)]
  exact Complex.div_ofReal_im _ _

lemma shiftAn {a : ℝ} {z : ℂ} (hz : 0 < a + z.re) : AnalyticAt ℂ (fun w => F ((a : ℂ) + w)) z := by
  exact (fAn (z := (a : ℂ) + z) (by simpa using hz)).comp (analyticAt_const.add analyticAt_id)

lemma wInt {a : ℝ} (ha : 3 < a) : IntegrableOn (W a) (Ioi 0) := by
  obtain ⟨C, hC, hB⟩ := fStrip ha
  let g := fun z : ℂ => F ((a : ℂ) + z) - F (a : ℂ)
  have hg : IntegrableOn (fun y => qq g (zz 0 y)) (Ioi 0) :=
    rayInt (t := 0) (C := 2*C) (by positivity) (fun y _ =>
      (shiftAn (by simp; linarith)).sub analyticAt_const) (by
      intro y _ hy
      have he : zz 0 y = 0 := by
        rcases ddZero (z := zz 0 y) (by norm_num) hy with he | he
        · exact he
        · have h := congrArg Complex.re he
          norm_num at h
      simp [he, g]) (by
      intro y hy
      have h1 := hB ((a : ℂ) + zz 0 y) (by simp)
      have h2 := hB (a : ℂ) (by simp)
      have h3 := norm_sub_le (F ((a : ℂ) + zz 0 y)) (F (a : ℂ))
      dsimp [g]
      nlinarith [mul_nonneg hC (show 0 ≤ y by linarith)])
  apply (Complex.imCLM.integrable_comp hg).congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
  change (qq g (zz 0 y)).im = W a y
  rw [qqSide (Or.inl rfl) hy]
  simp [W, g, zz, fRe (show 0 < a by linarith)]

lemma iRe {a : ℝ} : (I a).re = 2 * (∫ y in Ioi (0 : ℝ), W a y) := by
  have hfun : ∀ y ∈ Ioi (0:ℝ), integrand a y = (((2 * W a y : ℝ) : ℂ) * Complex.I) := by
    intro y hy
    have hc : (a : ℂ) - (y : ℂ) * Complex.I = starRingEnd ℂ (zz a y) := by
      apply Complex.ext <;> simp [zz, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    rw [integrand, hc, fConj]
    change (F (zz a y) - starRingEnd ℂ (F (zz a y))) / (den y : ℂ) = _
    apply Complex.ext
    · simp [Complex.div_ofReal_re, Complex.mul_re]
    · simp [Complex.div_ofReal_im, Complex.mul_im, W]
      ring
  have hh : (∫ y in Ioi (0:ℝ), ((2*W a y:ℝ):ℂ)) = Complex.ofReal (∫ y in Ioi (0:ℝ), 2*W a y) := by
    exact _root_.integral_ofReal (f := fun y : ℝ => 2*W a y)
  unfold I
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, MeasureTheory.integral_mul_const, hh, MeasureTheory.integral_const_mul]
  simp [Complex.mul_re, Complex.mul_im]

noncomputable def gg (a : ℝ) (z : ℂ) := F ((a : ℂ) + z) - F (a : ℂ) -
  z * (F ((a : ℂ) + 1) - F (a : ℂ))

lemma APEq (a : ℝ) (ha : 3 < a) :
    (I (a+1) - I a).re = ((F (a : ℂ)).re + (F ((a+1 : ℝ) : ℂ)).re) / 2 - (∫ t in a..a+1, (F (t : ℂ)).re) := by
  obtain ⟨C, hC, hB⟩ := fStrip ha
  let d := F ((a : ℂ) + 1) - F (a : ℂ)
  have hD : d.im = 0 := by
    change (F ((a : ℂ) + 1)).im - (F (a : ℂ)).im = 0
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, fRe (by linarith : 0 < a+1), fRe (by linarith : 0 < a), sub_zero]
  have hAn : ∀ z : ℂ, z.re ∈ Icc 0 1 → AnalyticAt ℂ (gg a) z := by
    intro z hz
    exact ((shiftAn (by linarith [hz.1])).sub analyticAt_const).sub (analyticAt_id.mul analyticAt_const)
  have h0 : gg a 0 = 0 := by simp [gg]
  have h1 : gg a 1 = 0 := by simp [gg]
  have hRe : ∀ t ∈ Icc (0:ℝ) 1, (gg a (t : ℂ)).im = 0 := by
    intro t ht
    change (F ((a : ℂ) + (t : ℂ)) - F (a : ℂ) - (t : ℂ) * d).im = 0
    have hft : (F ((a : ℂ) + (t : ℂ))).im = 0 := by
      rw [← Complex.ofReal_add]; exact fRe (by linarith [ht.1])
    simp [Complex.mul_im, hD, hft, fRe (by linarith : 0 < a)]
  have hfa : ‖F (a : ℂ)‖ ≤ C := hB _ (by simp)
  have hfb : ‖F ((a : ℂ) + 1)‖ ≤ C := hB _ (by simp)
  have hd : ‖d‖ ≤ 2*C := by have := norm_sub_le (F ((a : ℂ) + 1)) (F (a : ℂ)); dsimp [d]; linarith
  have hB' : ∀ z : ℂ, z.re ∈ Icc 0 1 → 1 ≤ z.im → ‖gg a z‖ ≤ (4*C)*(1+z.im) := by
    intro z hz hy
    have hF := hB ((a : ℂ) + z) ⟨by simp [hz.1], by simp only [Complex.add_re, Complex.ofReal_re]; linarith [hz.2]⟩
    have hz' : ‖z‖ ≤ 1 + z.im := by
      have he : ((z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I = z := by apply Complex.ext <;> simp
      have hf := norm_add_le ((z.re : ℝ) : ℂ) ((z.im : ℂ) * Complex.I)
      rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hz.1, Real.norm_of_nonneg (by linarith : 0 ≤ z.im)] at hf
      linarith [hz.2]
    have hmul : ‖z * d‖ ≤ (1 + z.im) * (2*C) := by
      rw [norm_mul]
      exact mul_le_mul hz' hd (norm_nonneg _) (by linarith)
    have hsub := norm_sub_le (F ((a : ℂ) + z)) (F (a : ℂ))
    have hf := norm_sub_le (F ((a : ℂ) + z) - F (a : ℂ)) (z * d)
    change ‖F ((a : ℂ) + z) - F (a : ℂ) - z * d‖ ≤ _
    nlinarith [mul_nonneg hC (show 0 ≤ z.im by linarith)]
  have hi (t : ℝ) (ht : t = 0 ∨ t = 1) : IntegrableOn (fun y => (qq (gg a) (zz t y)).im) (Ioi 0) := by
    have ht' : t ∈ Icc (0:ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
    apply Complex.imCLM.integrable_comp
    apply rayInt (C := 4*C) (by positivity)
    · intro y _
      exact hAn _ (by simpa)
    · intro y _ hy
      rcases ddZero (z := zz t y) (by simpa) hy with he | he <;> rw [he] <;> assumption
    · intro y hy
      simpa using hB' (zz t y) (by simpa) (by simpa)
  have hside : ∀ y ∈ Ioi (0:ℝ), (qq (gg a) (zz 0 y)).im - (qq (gg a) (zz 1 y)).im = W a y - W (a+1) y := by
    intro y hy
    rw [qqSide (Or.inl rfl) hy, qqSide (Or.inr rfl) hy]
    have he (t : ℝ) : (gg a (zz t y)).im = (F (zz (a+t) y)).im - y*d.re := by
      change (F ((a : ℂ) + zz t y) - F (a : ℂ) - zz t y * d).im = _
      have he' : (a : ℂ) + zz t y = zz (a+t) y := by simp [zz, add_assoc]
      rw [he']
      simp [Complex.mul_im, hD, fRe (by linarith : 0 < a)]
    rw [he, he, add_zero]
    unfold W
    ring
  have hc := contour (g := gg a) (C := 4*C) (by positivity) hAn h0 h1 hRe hB'
  rw [← MeasureTheory.integral_sub (hi 0 (Or.inl rfl)) (hi 1 (Or.inr rfl)),
    setIntegral_congr_fun measurableSet_Ioi hside, MeasureTheory.integral_sub (wInt ha)
      (wInt (by linarith : 3 < a+1))] at hc
  have hbot : (∫ t in (0:ℝ)..1, (gg a (t : ℂ)).re) =
      (∫ t in a..a+1, (F (t : ℂ)).re) - ((F (a : ℂ)).re + (F ((a+1 : ℝ) : ℂ)).re) / 2 := by
    have hcB : ContinuousOn (fun t : ℝ => (F ((a+t : ℝ) : ℂ)).re) (Icc 0 1) := by
      intro t ht
      apply ContinuousAt.continuousWithinAt
      exact continuous_re.continuousAt.comp ((fAn (by simpa using (show 0 < a+t by linarith [ht.1]))).continuousAt.comp (by fun_prop))
    have he : ∀ t : ℝ, (gg a (t : ℂ)).re = (F ((a+t : ℝ) : ℂ)).re - (F (a : ℂ)).re - t*d.re := by
      intro t
      simp [gg, d, Complex.mul_re]
    have hint : IntervalIntegrable (fun t : ℝ => t*d.re) volume 0 1 := by
      apply Continuous.intervalIntegrable
      fun_prop
    have hf := hcB.intervalIntegrable_of_Icc (by norm_num : (0:ℝ) ≤ 1) (μ := volume)
    have hs : IntervalIntegrable (fun t : ℝ => (F ((a+t : ℝ) : ℂ)).re - (F (a : ℂ)).re) volume 0 1 := hf.sub intervalIntegrable_const
    simp_rw [he]
    rw [intervalIntegral.integral_sub hs hint, intervalIntegral.integral_sub hf intervalIntegrable_const,
      show (∫ t in (0:ℝ)..1, (F ((a+t : ℝ) : ℂ)).re) = ∫ t in a..a+1, (F (t : ℂ)).re from by
        simpa only [add_zero] using (intervalIntegral.integral_comp_add_left (a := 0) (b := 1) (fun t : ℝ => (F (t : ℂ)).re) a),
      intervalIntegral.integral_mul_const, integral_id]
    simp [d, ← Complex.ofReal_one, ← Complex.ofReal_add]
    ring
  rw [hbot] at hc
  rw [Complex.sub_re, iRe, iRe]
  linarith

lemma disproveCore (h : Tendsto I atTop (nhds 0)) : False := by
  have he := (Metric.tendsto_nhds.mp h) (1/2) (by norm_num)
  obtain ⟨A,hA⟩ := eventually_atTop.mp he
  let B := max 4 (max A (Real.exp (4 * Real.exp 1)))
  have hB : 3 < B := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  obtain ⟨a, ha, hsin⟩ := chooseA B hB
  have ha3 := hB.trans_le ha
  have haA : A ≤ a := (le_max_left A _).trans ((le_max_right 4 _).trans ha)
  have haE : Real.exp (4 * Real.exp 1) ≤ a := (le_max_right A _).trans ((le_max_right 4 _).trans ha)
  have hl := Real.log_le_log (Real.exp_pos _) haE
  rw [Real.log_exp] at hl
  have hg := gammaDerivLower (show 0 < a by linarith)
  have hg1 := gammaGeOne (show 2 ≤ a+1 by linarith)
  have ha1 : 0 < Real.Gamma (a+1) := by linarith
  have hF1 : 4 * Real.Gamma (a+1) ≤ (F (((a+1):ℝ) : ℂ)).re := by
    rw [fReal (by linarith : 0 < a+1), Complex.ofReal_re, hsin, one_pow, one_mul, le_div_iff₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right hl ha1.le]
  have hcont : ContinuousOn (fun t : ℝ => (F (t : ℂ)).re) (Icc a (a+1)) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    exact continuous_re.continuousAt.comp ((fAn (by simpa using (show 0 < t by linarith [ht.1]))).continuousAt.comp continuous_ofReal.continuousAt)
  have hcont' : ContinuousOn (deriv Real.Gamma) (Icc a (a+1)) := by
    have haux : ContinuousOn (fun t : ℝ => (deriv Complex.Gamma (t : ℂ)).re) (Icc a (a+1)) := by
      intro t ht
      apply ContinuousAt.continuousWithinAt
      exact continuous_re.continuousAt.comp ((gammaAn (by simpa using (show 0 < t by linarith [ht.1]))).deriv.continuousAt.comp continuous_ofReal.continuousAt)
    apply haux.congr
    intro t ht
    simp [derivGammaR (by linarith [ht.1] : 0 < t)]
  have hInt : (∫ t in a..a+1, (F (t : ℂ)).re) ≤ Real.Gamma (a+1) := by
    calc
      _ ≤ ∫ t in a..a+1, deriv Real.Gamma t :=
        integral_mono_on (by linarith) (hcont.intervalIntegrable_of_Icc (by linarith))
          (hcont'.intervalIntegrable_of_Icc (by linarith)) (fun x hx => (fBounds (by linarith [hx.1])).2)
      _ = Real.Gamma (a+1) - Real.Gamma a :=
        integral_eq_sub_of_hasDerivAt (fun x hx => (gammaRDeriv (by rw [uIcc_of_le (by linarith)] at hx; linarith [hx.1])).hasDerivAt)
          (hcont'.intervalIntegrable_of_Icc (by linarith))
      _ ≤ _ := sub_le_self _ (Real.Gamma_pos_of_pos (by linarith)).le
  have hlarge := APEq a ha3
  have hnonneg := (fBounds (show 2 < a by linarith)).1
  have hsmall : ‖I (a+1) - I a‖ < 1 := by
    have h1 := hA a haA
    have h2 := hA (a+1) (by linarith)
    rw [dist_zero_right] at h1 h2
    linarith [norm_sub_le (I (a+1)) (I a)]
  have := Complex.abs_re_le_norm (I (a+1) - I a)
  linarith [le_abs_self (I (a+1) - I a).re]

end OMA.S_mo_412913

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412913.main) := by
  exact OMA.S_mo_412913.disproveCore