import OMAStatements.S_mo_233882

open OMA.S_mo_233882 MeasureTheory Set Filter
open scoped ContDiff Topology Matrix.Norms.Frobenius BigOperators

namespace Spike

abbrev E := Point 5
noncomputable def e : E := EuclideanSpace.single 0 1
noncomputable def L : E →L[ℝ] ℝ := EuclideanSpace.proj 0
@[simp] lemma en : ‖e‖ = 1 := by simp [e]
@[simp] lemma Le : L e = 1 := by simp [L, e]
lemma Lbound (x : E) : |L x| ≤ ‖x‖ := PiLp.norm_apply_le x 0
@[simp] lemma Ln : ‖L‖ = 1 := by
  apply le_antisymm
  · exact L.opNorm_le_bound (by norm_num) (fun x => by simpa using Lbound x)
  · simpa using L.le_opNorm e

noncomputable def A : Set E := Metric.ball ((3/4 : ℝ) • e) (1/32)
noncomputable def B : Set E := Metric.ball ((1/8 : ℝ) • e) (1/32)

lemma near {x : E} {a : ℝ} (ha : 0 ≤ a) (hx : x ∈ Metric.ball (a • e) (1/32)) :
    a - 1/32 < L x ∧ L x < a + 1/32 ∧ ‖x‖ < a + 1/32 := by
  have hd : ‖x - a • e‖ < 1/32 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hp := (Lbound (x - a • e)).trans_lt hd
  rw [map_sub, map_smul, Le, smul_eq_mul, mul_one] at hp
  have hn := norm_add_le (x - a • e) (a • e)
  rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, en, mul_one] at hn
  exact ⟨by linarith [(abs_lt.mp hp).1], by linarith [(abs_lt.mp hp).2], by linarith⟩

lemma bad {f : E → ℝ} (hf : Continuous f) (h0 : f 0 = 1)
    (hout : ∀ x, 1/16 < ‖x‖ → f x = L x) {ε : ℝ} (he : ε ≤ 1/4) :
    A ×ˢ B ⊆ {p : E × E | p.1 ∈ Metric.ball 0 1 ∧ p.2 ∈ Metric.ball 0 1 ∧
      ε < abs (abs (f p.2 - f p.1) - Metric.infDist p.2 {z | z ∈ Metric.ball 0 2 ∧ f z = f p.1})} := by
  intro p hp
  rcases p with ⟨x,y⟩
  have hx : x ∈ A := hp.1
  have hy : y ∈ B := hp.2
  obtain ⟨hx₁,hx₂,hxn⟩ := near (by norm_num : 0 ≤ (3/4 : ℝ)) hx
  obtain ⟨hy₁,hy₂,hyn⟩ := near (by norm_num : 0 ≤ (1/8 : ℝ)) hy
  have ux : f x = L x := hout x (by linarith [(le_abs_self (L x)).trans (Lbound x)])
  have uy : f y = L y := hout y (by linarith [(le_abs_self (L y)).trans (Lbound y)])
  have ht : f ((1/8 : ℝ) • e) = 1/8 := by
    rw [hout _ (by norm_num [norm_smul]), map_smul, Le, smul_eq_mul, mul_one]
  have hc : Continuous (fun t : ℝ => f (t • e)) := hf.comp (continuous_id.smul continuous_const)
  have hm : f x ∈ Icc (f ((1/8 : ℝ) • e)) (f ((0 : ℝ) • e)) := by
    rw [ht, zero_smul, h0, ux]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t, htz, htval⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1/8 by norm_num) hc.continuousOn hm
  have hz : ‖t • e‖ ≤ 1/8 := by simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg htz.1] using htz.2
  have hzmem : t • e ∈ {z : E | z ∈ Metric.ball 0 2 ∧ f z = f x} :=
    ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith, htval⟩
  have hdist := Metric.infDist_le_dist_of_mem (x := y) hzmem
  have htri := norm_sub_le y (t • e)
  rw [dist_eq_norm] at hdist
  refine ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith,
    by rw [Metric.mem_ball, dist_zero_right]; linarith, ?_⟩
  change ε < abs (abs (f y - f x) - Metric.infDist y {z | z ∈ Metric.ball 0 2 ∧ f z = f x})
  apply lt_of_lt_of_le _ (le_abs_self _)
  rw [show f y - f x = L y - L x by rw [ux, uy]]
  linarith [neg_le_abs (L y - L x)]

lemma rect : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ ENNReal.ofReal ε ≤ volume (A ×ˢ B) := by
  have hp : 0 < volume (A ×ˢ B) := (Metric.isOpen_ball.prod Metric.isOpen_ball).measure_pos volume
    ⟨(((3/4 : ℝ) • e), ((1/8 : ℝ) • e)), Metric.mem_ball_self (by norm_num : 0 < (1/32 : ℝ)),
      Metric.mem_ball_self (by norm_num : 0 < (1/32 : ℝ))⟩
  obtain ⟨r, _, hr₀, hr⟩ := ENNReal.lt_iff_exists_real_btwn.mp hp
  refine ⟨min (1/4) r, lt_min (by norm_num) (ENNReal.ofReal_pos.mp hr₀), min_le_left _ _, ?_⟩
  exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans hr.le

noncomputable def bump : ContDiffBump (0 : E) := ⟨1/2, 1, by norm_num, by norm_num⟩
noncomputable def scale (a : ℝ) : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
noncomputable def w (a : ℝ) : E → ℝ := (bump : E → ℝ) ∘ scale a
noncomputable def u (a : ℝ) : E → ℝ := fun x => L x + w a x

lemma smoothw (a : ℝ) : ContDiff ℝ ∞ (w a) := bump.contDiff.comp (scale a).contDiff
lemma smoothu (a : ℝ) : ContDiff ℝ ∞ (u a) := L.contDiff.add (smoothw a)

lemma u0 (a : ℝ) : u a 0 = 1 := by
  have h : bump 0 = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [bump]))
  simpa [u, w, scale] using h

lemma uout {a : ℝ} (ha : 0 < a) {x : E} (hx : a⁻¹ < ‖x‖) : u a x = L x := by
  have hh : 1 ≤ a * ‖x‖ := by
    have := mul_le_mul_of_nonneg_left hx.le ha.le
    rwa [mul_inv_cancel₀ ha.ne'] at this
  have hw : bump (scale a x) = 0 := bump.zero_of_le_dist (by
    simpa [bump, scale, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha] using hh)
  simp [u, w, hw]

lemma uevent {a : ℝ} (ha : 0 < a) {x : E} (hx : a⁻¹ < ‖x‖) : u a =ᶠ[𝓝 x] (L : E → ℝ) := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  exact uout ha hy

lemma linear2 (x : E) : iteratedFDeriv ℝ 2 (L : E → ℝ) x = 0 := by
  have hl : fderiv ℝ (L : E → ℝ) = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
  ext m
  simp [iteratedFDeriv_two_apply, hl]

lemma finite_le (k : ℕ) : (k : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top)

lemma compbound {k : ℕ} {a : ℝ} (ha : 0 ≤ a) (x : E) {C : ℝ}
    (hC : ‖iteratedFDeriv ℝ k (bump : E → ℝ) (scale a x)‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (w a) x‖ ≤ C * a ^ k := by
  have hscale : ‖scale a‖ ≤ a := by
    apply ContinuousLinearMap.opNorm_le_bound _ ha
    intro y
    simp [scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans hC
  rw [w, (scale a).iteratedFDeriv_comp_right (show ContDiff ℝ ∞ (bump : E → ℝ) from bump.contDiff) x (finite_le k)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  gcongr

lemma workspace : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : E, ‖y‖ ≤ 1 →
    ‖iteratedFDeriv ℝ 1 (bump : E → ℝ) y‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 (bump : E → ℝ) y‖ ≤ C := by
  have hs : ContDiff ℝ ∞ (bump : E → ℝ) := bump.contDiff
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (hs.continuous_iteratedFDeriv (finite_le 1)).continuousOn
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (hs.continuous_iteratedFDeriv (finite_le 2)).continuousOn
  refine ⟨max 0 (max C D), le_max_left _ _, fun y hy => ?_⟩
  have hm : y ∈ Metric.closedBall (0 : E) 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  exact ⟨(hC y hm).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hD y hm).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

abbrev B₂ : Set E := Metric.ball 0 2

lemma hess_le {f : E → ℝ} {x : E} (hx : x ∈ B₂) (d : ℝ)
    (h : ‖iteratedFDeriv ℝ 2 f x‖ ≤ d) : ‖hessianMatrix f B₂ x‖ ^ 2 ≤ 25 * d ^ 2 := by
  have hp (i j : Fin 5) : ‖hessianMatrix f B₂ x i j‖ ≤ d := by
    simp only [hessianMatrix, Matrix.of_apply, iteratedFDerivWithin_of_isOpen 2 Metric.isOpen_ball hx]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_ |>.trans h
    simp [Fin.prod_univ_two]
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp_rw [Real.rpow_two]
  calc
    _ ≤ ∑ _i : Fin 5, ∑ _j : Fin 5, d ^ 2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hp i j) _
    _ = _ := by norm_num; ring

noncomputable def g (a : ℝ) (x : E) : ℝ := |‖fderivWithin ℝ (u a) B₂ x‖ ^ 2 - 1|
noncomputable def j (a : ℝ) (x : E) : ℝ := ‖hessianMatrix (u a) B₂ x‖ ^ 2

lemma integrands_out {a : ℝ} (ha : 0 < a) {x : E} (hx : x ∈ B₂) (hr : a⁻¹ < ‖x‖) :
    g a x = 0 ∧ j a x = 0 := by
  have hev := uevent ha hr
  have h₁ : fderivWithin ℝ (u a) B₂ x = L := by
    rw [fderivWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hx), hev.fderiv_eq]
    exact L.hasFDerivAt.fderiv
  have h₂ : iteratedFDerivWithin ℝ 2 (u a) B₂ x = 0 := by
    rw [iteratedFDerivWithin_of_isOpen 2 Metric.isOpen_ball hx, (hev.iteratedFDeriv ℝ 2).eq_of_nhds, linear2]
  constructor
  · simp [g, h₁]
  · have hh : hessianMatrix (u a) B₂ x = 0 := by
      ext i j
      simp [hessianMatrix, h₂]
    simp [j, hh]

lemma integrands_in {a C : ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C)
    (h : ∀ y : E, ‖y‖ ≤ 1 → ‖iteratedFDeriv ℝ 1 (bump : E → ℝ) y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 2 (bump : E → ℝ) y‖ ≤ C)
    {x : E} (hx : x ∈ B₂) (hr : ‖x‖ ≤ a⁻¹) :
    g a x ≤ (((C+1)^2 + 1) + 25*C^2) * a^4 ∧ j a x ≤ (((C+1)^2 + 1) + 25*C^2) * a^4 := by
  have ha₀ : 0 < a := by linarith
  have hax : ‖scale a x‖ ≤ 1 := by
    rw [show scale a x = a • x from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos ha₀]
    simpa [ha₀.ne'] using mul_le_mul_of_nonneg_left hr ha₀.le
  obtain ⟨h₁,h₂⟩ := h _ hax
  have hwa := compbound ha₀.le x h₁
  rw [norm_iteratedFDeriv_one, pow_one] at hwa
  have hd : ‖fderivWithin ℝ (u a) B₂ x‖ ≤ (C+1)*a^2 := by
    rw [fderivWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hx)]
    change ‖fderiv ℝ ((L : E → ℝ) + w a) x‖ ≤ _
    rw [fderiv_add L.differentiableAt ((smoothw a).differentiable (by simp) x), L.hasFDerivAt.fderiv]
    calc
      _ ≤ ‖L‖ + ‖fderiv ℝ (w a) x‖ := norm_add_le _ _
      _ ≤ 1 + C*a := by rw [Ln]; gcongr
      _ ≤ _ := by
        have hh : 0 ≤ a^2-a := by nlinarith [mul_nonneg ha₀.le (sub_nonneg.mpr ha)]
        nlinarith [mul_nonneg hC hh]
  have hi : ‖iteratedFDeriv ℝ 2 (u a) x‖ ≤ C*a^2 := by
    change ‖iteratedFDeriv ℝ 2 (fun y => L y + w a y) x‖ ≤ _
    have hw : ContDiff ℝ 2 (w a) := (smoothw a).of_le (finite_le 2)
    rw [fun_iteratedFDeriv_add_apply (L.contDiff.contDiffAt) hw.contDiffAt, linear2, zero_add]
    exact compbound ha₀.le x h₂
  have ha₄ : 1 ≤ a^4 := by
    calc
      (1 : ℝ) = 1^4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) ha _
  constructor
  · have hd₂ := pow_le_pow_left₀ (norm_nonneg _) hd 2
    unfold g
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (‖fderivWithin ℝ (u a) B₂ x‖),
      mul_nonneg (sq_nonneg C) (show 0 ≤ a^4 by positivity),
      mul_nonneg (sq_nonneg (C+1)) (show 0 ≤ a^4 by positivity)]
  · have hh := hess_le hx _ hi
    unfold j
    nlinarith [mul_nonneg (show 0 ≤ (C+1)^2+1 by positivity) (show 0 ≤ a^4 by positivity)]

lemma int_bound {f : E → ℝ} {a K : ℝ}
    (hin : ∀ x ∈ B₂, ‖x‖ ≤ a⁻¹ → f x ≤ K*a^4)
    (hout : ∀ x ∈ B₂, a⁻¹ < ‖x‖ → f x = 0) :
    (∫⁻ x in B₂, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal (K*a^4) * volume (Metric.closedBall (0 : E) a⁻¹) := by
  let S := Metric.closedBall (0 : E) a⁻¹
  calc
    _ ≤ ∫⁻ x in B₂, S.indicator (fun _ => ENNReal.ofReal (K*a^4)) x := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) Metric.isOpen_ball.measurableSet] with x hx
      by_cases hs : x ∈ S
      · rw [indicator_of_mem hs]
        exact ENNReal.ofReal_le_ofReal (hin x hx (by simpa [S, Metric.mem_closedBall, dist_zero_right] using hs))
      · rw [indicator_of_notMem hs, hout x hx (by simpa [S, Metric.mem_closedBall, dist_zero_right] using hs), ENNReal.ofReal_zero]
    _ ≤ ∫⁻ x : E, S.indicator (fun _ => ENNReal.ofReal (K*a^4)) x :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, lintegral_const, Measure.restrict_apply_univ]

lemma small {η : ℝ} (hη : 0 < η) : ∃ a : ℝ, 0 < a ∧ a⁻¹ ≤ 1/16 ∧
    (∫⁻ x in B₂, ENNReal.ofReal (g a x)) ≤ ENNReal.ofReal η ∧
    (∫⁻ x in B₂, ENNReal.ofReal (j a x)) ≤ ENNReal.ofReal η := by
  obtain ⟨C,hC,h⟩ := workspace
  let K := (C+1)^2+1+25*C^2
  let V := (volume (Metric.ball (0 : E) 1)).toReal
  let a := max 16 (K*V/η)
  have ha₁₆ : 16 ≤ a := le_max_left _ _
  have ha₁ : 1 ≤ a := by linarith
  have ha : 0 < a := by linarith
  have hV : ENNReal.ofReal V = volume (Metric.ball (0 : E) 1) := ENNReal.ofReal_toReal (measure_ball_lt_top.ne)
  have hvol : volume (Metric.closedBall (0 : E) a⁻¹) = ENNReal.ofReal (a⁻¹ ^ 5 * V) := by
    rw [Measure.addHaar_closedBall volume (0 : E) ((inv_pos.mpr ha).le), ← hV,
      ← ENNReal.ofReal_mul (by positivity)]
    simp
  have hka : K*V ≤ η*a := by
    have ht : K*V/η ≤ a := le_max_right _ _
    rw [div_le_iff₀ hη] at ht
    simpa [mul_comm] using ht
  have H : ENNReal.ofReal (K*a^4) * volume (Metric.closedBall (0 : E) a⁻¹) ≤ ENNReal.ofReal η := by
    rw [hvol, ← ENNReal.ofReal_mul (by dsimp [K]; positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = K*V/a := by field_simp
      _ ≤ _ := (div_le_iff₀ ha).2 hka
  refine ⟨a, ha, ?_, ?_, ?_⟩
  · exact inv_le_comm₀ ha (by norm_num) |>.2 (by norm_num; linarith)
  · exact (int_bound (fun _ hx hr => (integrands_in ha₁ hC h hx hr).1)
      (fun _ hx hr => (integrands_out ha hx hr).1)).trans H
  · exact (int_bound (fun _ hx hr => (integrands_in ha₁ hC h hx hr).2)
      (fun _ hx hr => (integrands_out ha hx hr).2)).trans H

end Spike

open Spike

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233882.main) := by
  intro h
  obtain ⟨ε, hε, hε', hv⟩ := rect
  obtain ⟨η,hη,H⟩ := h 5 ε hε
  obtain ⟨a,ha,ha',hg,hj⟩ := small hη
  have hbad := bad (smoothu a).continuous (u0 a) (fun _ hx => uout ha (ha'.trans_lt hx)) hε'
  exact (not_lt_of_ge (hv.trans (measure_mono hbad))) (H (u a) (smoothu a).contDiffOn hg hj)
