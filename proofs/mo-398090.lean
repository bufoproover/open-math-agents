import OMAStatements.S_mo_398090

open OMA.S_mo_398090 Set MeasureTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

namespace OMAWork
abbrev V := E 3
abbrev W := E 2
abbrev D := Gradient 3 2
abbrev P := WithLp 2 (W × ℝ)
abbrev sm : WithTop ℕ∞ := ↑(⊤ : ℕ∞)
def ball : Set V := Metric.ball 0 1
lemma ball_open : IsOpen ball := Metric.isOpen_ball
lemma unit_frontier : frontier ball = Metric.sphere 0 1 := frontier_ball 0 one_ne_zero
instance finiteBall : IsFiniteMeasure ((volume : Measure V).restrict ball) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
abbrev Test (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  TestFunction (⟨ball, ball_open⟩ : TopologicalSpace.Opens V) F ⊤

noncomputable def chart : V ≃ₗᵢ[ℝ] P := by
  have hd : Module.finrank ℝ P = 3 := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ W ℝ).toLinearEquiv.finrank_eq]
    simp [Module.finrank_prod]
  exact (((stdOrthonormalBasis ℝ P).reindex (finCongr hd)).repr).symm

lemma chart_at (x : V) (hx : ‖x‖ = 1) : ∃ e : V ≃ₗᵢ[ℝ] P, e x = WithLp.toLp 2 (0, -1) := by
  let w : P := WithLp.toLp 2 (0, -1)
  have hw : ‖w‖ = 1 := by
    have h := WithLp.prod_norm_sq_eq_of_L2 w
    change ‖w‖ ^ 2 = ‖(0 : W)‖ ^ 2 + ‖(-1 : ℝ)‖ ^ 2 at h
    norm_num at h
    rcases h with h | h
    · exact h
    · linarith [norm_nonneg w]
  let v := chart.symm w
  have hv : ‖x‖ = ‖v‖ := by rw [hx, chart.symm.norm_map, hw]
  exact ⟨((ℝ ∙ (x-v))ᗮ.reflection).trans chart, by
    change chart ((ℝ ∙ (x-v))ᗮ.reflection x) = w
    rw [Submodule.reflection_sub hv, LinearIsometryEquiv.apply_symm_apply]⟩

noncomputable def graph (a : W) : ℝ := 1 - Real.sqrt (1 - ‖a‖ ^ 2)
lemma graph_lip : LipschitzOnWith 1 graph (Metric.ball 0 (1/2)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  rw [Metric.mem_ball, dist_zero_right] at ha hb
  have ha' : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hb' : 0 ≤ 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  let s := Real.sqrt (1 - ‖a‖ ^ 2)
  let t := Real.sqrt (1 - ‖b‖ ^ 2)
  have hs : s ^ 2 = _ := Real.sq_sqrt ha'
  have ht : t ^ 2 = _ := Real.sq_sqrt hb'
  have hs' : (1/2 : ℝ) ≤ s := (Real.le_sqrt (by norm_num) ha').mpr (by nlinarith [norm_nonneg a])
  have ht' : (1/2 : ℝ) ≤ t := (Real.le_sqrt (by norm_num) hb').mpr (by nlinarith [norm_nonneg b])
  rw [Real.dist_eq]
  change |1 - s - (1 - t)| ≤ (↑(1 : ℝ≥0) : ℝ) * dist a b
  rw [show 1 - s - (1 - t) = t - s by ring, NNReal.coe_one, one_mul]
  have h₁ : |t - s| ≤ |t - s| * (t+s) := by nlinarith [abs_nonneg (t-s)]
  have h₂ : |t-s| * (t+s) = |‖a‖ - ‖b‖| * (‖a‖+‖b‖) := by
    rw [← abs_of_nonneg (show 0 ≤ t+s by linarith), ← abs_mul,
      ← abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)), ← abs_mul]
    congr 1
    nlinarith
  have h₃ : |‖a‖ - ‖b‖| ≤ dist a b := abs_norm_sub_norm_le _ _
  exact h₁.trans (h₂.le.trans (by nlinarith [abs_nonneg (‖a‖-‖b‖)]))

set_option maxHeartbeats 1000000 in
lemma lip_boundary : HasLipschitzBoundary ball := by
  intro x hx
  rw [unit_frontier, Metric.mem_sphere, dist_zero_right] at hx
  obtain ⟨e, he⟩ := chart_at x hx
  refine ⟨e, 1/2, 1, graph, by norm_num, by simp [graph], graph_lip, ?_⟩
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  let w : P := e (y-x)
  change y ∈ ball ↔ graph w.fst < w.snd
  have hw : ‖w‖ < 1/2 := by rwa [show ‖w‖ = ‖y-x‖ from e.norm_map _]
  have hp := WithLp.prod_norm_sq_eq_of_L2 w
  have h₀ := norm_nonneg w
  have hf : ‖w.fst‖ < 1/2 := by
    by_contra! h
    nlinarith [sq_nonneg ‖w.snd‖]
  have ha : ‖w.snd‖ < 1/2 := by
    by_contra! h
    nlinarith [sq_nonneg ‖w.fst‖]
  have hya : (e y).fst = w.fst := by simp [w, map_sub, he]
  have hyb : (e y).snd = w.snd - 1 := by simp [w, map_sub, he]
  have hsq := WithLp.prod_norm_sq_eq_of_L2 (e y)
  rw [e.norm_map, hya, hyb, Real.norm_eq_abs, sq_abs] at hsq
  have ht : 0 < 1-w.snd := by rw [Real.norm_eq_abs] at ha; linarith [(abs_lt.mp ha).2]
  let S := Real.sqrt (1 - ‖w.fst‖^2)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hSs : S ^ 2 = 1 - ‖w.fst‖^2 := Real.sq_sqrt (by nlinarith [norm_nonneg w.fst])
  change dist y 0 < 1 ↔ 1 - S < w.snd
  rw [dist_zero_right]
  constructor <;> intro h
  · by_contra! h'
    have h₁ : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
    have h₂ : S ^ 2 ≤ (1-w.snd)^2 := by gcongr; linarith
    nlinarith
  · by_contra! h'
    have h₁ : 1 ≤ ‖y‖ ^ 2 := by nlinarith
    have h₂ : (1-w.snd)^2 < S^2 := by gcongr; linarith
    nlinarith

lemma surface_positive : 0 < Measure.euclideanHausdorffMeasure 2 (frontier ball) := by
  let F : V → W := fun x => (chart x).fst
  have hF : LipschitzWith 1 F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul]
    exact (WithLp.dist_fst_le (chart x) (chart y)).trans (chart.isometry.dist_eq _ _).le
  have hsub : Metric.ball (0 : W) 1 ⊆ F '' Metric.sphere (0 : V) 1 := by
    intro a ha
    rw [Metric.mem_ball, dist_zero_right] at ha
    let b : P := WithLp.toLp 2 (a, Real.sqrt (1 - ‖a‖^2))
    refine ⟨chart.symm b, ?_, by simp [F, b]⟩
    rw [Metric.mem_sphere, dist_zero_right, chart.symm.norm_map]
    have h := WithLp.prod_norm_sq_eq_of_L2 b
    change ‖b‖^2 = ‖a‖^2 + ‖Real.sqrt (1 - ‖a‖^2)‖^2 at h
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by nlinarith [norm_nonneg a])] at h
    nlinarith [norm_nonneg b]
  rw [unit_frontier, Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
  apply ENNReal.mul_pos (by simpa using Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero 2)
  intro hz
  have h := hF.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) (Metric.sphere 0 1)
  have h' := (measure_mono hsub).trans h
  rw [show (2 : ℝ) = (↑(2:ℕ):ℝ) by norm_num, hz, mul_zero] at h'
  have hzero := nonpos_iff_eq_zero.mp h'
  have hh := congrArg (fun m : Measure W => m (Metric.ball 0 1)) (EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2)
  change (Measure.euclideanHausdorffMeasure 2) (Metric.ball (0 : W) 1) = volume (Metric.ball (0 : W) 1) at hh
  rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, hzero, smul_zero] at hh
  have hp : 0 < (volume : Measure W) (Metric.ball 0 1) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  exact hp.ne' hh.symm

noncomputable def t (x : V) : ℝ := 1 - ‖x‖ ^ 2
noncomputable def T (x : V) : V →L[ℝ] ℝ := -((2 : ℕ) • innerSL ℝ x)
lemma t_smooth : ContDiff ℝ sm t := contDiff_const.sub (contDiff_norm_sq ℝ)
lemma t_deriv (x : V) : HasFDerivAt t (T x) x := by
  unfold t T
  simpa [Pi.sub_def] using (hasFDerivAt_const (1 : ℝ) x).sub (hasFDerivAt_id x).norm_sq
lemma T_eval (x : V) (j : Fin 3) : T x (EuclideanSpace.single j 1) = -2 * x j := by
  simp [T, EuclideanSpace.inner_single_right, two_smul]; ring
lemma mem_ball_iff_t (x : V) : x ∈ ball ↔ 0 < t x := by
  change dist x 0 < 1 ↔ 0 < 1 - ‖x‖^2
  rw [dist_zero_right]
  constructor <;> intro h
  · nlinarith [norm_nonneg x]
  · by_contra! h'
    nlinarith
lemma t_range {x : V} (hx : x ∈ ball) : t x ∈ Ioc (0 : ℝ) 1 :=
  ⟨(mem_ball_iff_t x).mp hx, sub_le_self _ (sq_nonneg _)⟩

noncomputable def b (r : ℝ) := r^2 * Real.sin r⁻¹
noncomputable def d (r : ℝ) := 2*r*Real.sin r⁻¹ - Real.cos r⁻¹
lemma b_smooth {r : ℝ} (hr : r ≠ 0) : ContDiffAt ℝ sm b r :=
  (contDiffAt_id.pow 2).mul (Real.contDiff_sin.contDiffAt.comp r (contDiffAt_id.inv hr))
lemma b_deriv {r : ℝ} (hr : r ≠ 0) : HasDerivAt b (d r) r := by
  have hs : HasDerivAt (fun s : ℝ => Real.sin s⁻¹) (Real.cos r⁻¹ * (-(r^2)⁻¹)) r :=
    (Real.hasDerivAt_sin r⁻¹).comp r (hasDerivAt_inv hr)
  have h := ((hasDerivAt_id r).pow 2).fun_mul hs
  have he : 2 * r^(2-1) * Real.sin r⁻¹ + r^2 * (Real.cos r⁻¹ * (-(r^2)⁻¹)) = d r := by
    unfold d
    norm_num
    field_simp
    ring
  rw [← he]
  unfold b
  simpa only [id_eq, mul_one, Pi.pow_apply, Nat.cast_ofNat] using h

noncomputable def a (k : ℕ) : ℝ := (k : ℝ) + 1
lemma a_pos (k : ℕ) : 0 < a k := by unfold a; positivity
noncomputable def cut (k : ℕ) (r : ℝ) := Real.smoothTransition (a k*r-1) * b r
lemma cut_zero {k : ℕ} {r : ℝ} (h : a k*r ≤ 1) : cut k r = 0 := by
  simp [cut, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]
lemma trans_smooth : ContDiff ℝ sm Real.smoothTransition := Real.smoothTransition.contDiff
lemma arg_smooth (k : ℕ) : ContDiff ℝ sm (fun r => a k * r - 1) :=
  (contDiff_const.mul contDiff_id).sub contDiff_const
lemma cut_smooth (k : ℕ) : ContDiff ℝ sm (cut k) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr : r = 0
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have he : ∀ᶠ s : ℝ in 𝓝 r, a k * s < 1 := (isOpen_lt (continuous_const.mul continuous_id) continuous_const).mem_nhds (by simp [hr])
    filter_upwards [he] with s hs
    exact cut_zero hs.le
  · exact ((trans_smooth.comp (arg_smooth k)).contDiffAt).mul (b_smooth hr)
lemma agreement {k : ℕ} {r : ℝ} (h : 2 < a k*r) : cut k r = b r ∧ deriv (cut k) r = deriv b r := by
  have he : cut k =ᶠ[𝓝 r] b := by
    have hn : ∀ᶠ s in 𝓝 r, 2 < a k*s := (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds h
    filter_upwards [hn] with s hs
    simp [cut, Real.smoothTransition.one_of_one_le (show 1 ≤ a k * s - 1 by linarith)]
  exact ⟨he.eq_of_nhds, he.deriv_eq⟩
lemma transition_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |deriv Real.smoothTransition r| ≤ C := by
  have hc := trans_smooth.continuous_deriv (by simp : (1 : WithTop ℕ∞) ≤ sm)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) hc.continuousOn
  have h₀ := (norm_nonneg _).trans (hC 0 (by norm_num))
  refine ⟨C, h₀, ?_⟩
  intro r
  by_cases hr : r ∈ Icc (0:ℝ) 1
  · exact hC r hr
  · have he : deriv Real.smoothTransition r = 0 := by
      rcases (not_and_or.mp hr) with h | h
      · have hn := Iio_mem_nhds (lt_of_not_ge h)
        have hh : Real.smoothTransition =ᶠ[𝓝 r] (fun _ => 0) := by
          filter_upwards [hn] with s hs
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
        simpa using hh.deriv_eq
      · have hn := Ioi_mem_nhds (lt_of_not_ge h)
        have hh : Real.smoothTransition =ᶠ[𝓝 r] (fun _ => 1) := by
          filter_upwards [hn] with s hs
          exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
        simpa using hh.deriv_eq
    simpa [he] using h₀
lemma b_bound {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : |b r| ≤ 1 := by
  rw [b, abs_mul, abs_of_nonneg (sq_nonneg r)]
  have h : r^2 ≤ 1 := by nlinarith [hr.1, hr.2]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (sq_nonneg r)).trans (by simpa using h)
lemma d_bound {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : |d r| ≤ 3 := by
  unfold d
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hr.1)]
  have h := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one r⁻¹) (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hr.1)
  linarith [hr.2, Real.abs_cos_le_one r⁻¹]
lemma cut_bound (k : ℕ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : |cut k r| ≤ 1 := by
  rw [cut, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_mul (Real.smoothTransition.le_one _) (b_bound hr) (abs_nonneg _) (by norm_num)).trans (by norm_num)
lemma deriv_cut_bound {C : ℝ} (hC : 0 ≤ C) (h : ∀ r, |deriv Real.smoothTransition r| ≤ C)
    (k : ℕ) {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) : |deriv (cut k) r| ≤ 3 + 2*C := by
  by_cases hh : 2 < a k*r
  · rw [(agreement hh).2, (b_deriv hr.1.ne').deriv]
    linarith [d_bound ⟨hr.1.le, hr.2⟩]
  · have harg : HasDerivAt (fun s : ℝ => a k*s-1) (a k) r := by
      simpa using ((hasDerivAt_id r).const_mul (a k)).sub_const 1
    have htr := ((trans_smooth.differentiable (by simp) (a k*r-1)).hasDerivAt.comp r harg)
    have hd : deriv (cut k) r = (deriv Real.smoothTransition (a k*r-1)*a k)*b r + Real.smoothTransition (a k*r-1)*d r := (htr.fun_mul (b_deriv hr.1.ne')).deriv
    rw [hd]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (a_pos k).le, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    have hb : a k * |b r| ≤ 2 := by
      rw [b, abs_mul, abs_of_nonneg (sq_nonneg r), ← mul_assoc]
      have h₁ : a k * r ^ 2 ≤ 2 := by
        rw [pow_two, ← mul_assoc]
        exact (mul_le_mul (le_of_not_gt hh) hr.2 hr.1.le (by norm_num)).trans (by norm_num)
      exact (mul_le_mul h₁ (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [mul_assoc]
    have h₁ := mul_le_mul (h (a k*r-1)) hb (mul_nonneg (a_pos k).le (abs_nonneg _)) hC
    have h₂ := mul_le_mul (Real.smoothTransition.le_one (a k*r-1)) (d_bound ⟨hr.1.le, hr.2⟩) (abs_nonneg _) (by norm_num : 0 ≤ (1:ℝ))
    linarith

noncomputable def vec (r : ℝ) : W := r • EuclideanSpace.single 0 1
noncomputable def row (x : V) : D := WithLp.toLp 2 fun ij : Fin 2 × Fin 3 => if ij.1 = 0 then x ij.2 else 0
lemma vec_smooth : ContDiff ℝ sm vec := contDiff_id.smul contDiff_const
lemma vec_coord (r : ℝ) (i : Fin 2) : vec r i = if i = 0 then r else 0 := by
  simp [vec, EuclideanSpace.single, PiLp.smul_apply]
lemma row_cont : Continuous row := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 × Fin 3 => ℝ)).comp
  apply continuous_pi
  intro ij
  by_cases hi : ij.1 = 0
  · simp only [if_pos hi]
    exact (continuous_apply ij.2).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ))
  · simp only [if_neg hi]
    exact continuous_const
lemma row_norm (x : V) : ‖row x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp [EuclideanSpace.real_norm_sq_eq, row, Fintype.sum_prod_type]
lemma vec_norm (r : ℝ) : ‖vec r‖ = |r| := by simp [vec, norm_smul]

noncomputable def u (x : V) : W := vec (b (t x))
noncomputable def G (x : V) : D := (-2*d (t x)) • row x
noncomputable def uk (k : ℕ) (x : V) : W := vec (cut k (t x))
noncomputable def Gk (k : ℕ) (x : V) : D := (-2*deriv (cut k) (t x)) • row x
lemma uk_smooth (k : ℕ) : ContDiff ℝ sm (uk k) := vec_smooth.comp ((cut_smooth k).comp t_smooth)
lemma scalar_grad (φ : ℝ → ℝ) {x : V} {s : ℝ} (h : HasDerivAt φ s (t x)) (i : Fin 2) (j : Fin 3) :
    fderiv ℝ (fun y => (vec (φ (t y))) i) x (EuclideanSpace.single j 1) = ((-2*s) • row x) (i,j) := by
  by_cases hi : i = 0
  · have he : (fun y : V => (vec (φ (t y))) i) = φ ∘ t := by ext y; simp [vec_coord, hi]
    rw [he, (h.comp_hasFDerivAt x (t_deriv x)).fderiv]
    simp [row, hi, T_eval, mul_comm]
    ring
  · have he : (fun y : V => (vec (φ (t y))) i) = fun _ => (0 : ℝ) := by ext y; simp [vec_coord, hi]
    simp [he, row, hi]
lemma Gk_eq (k : ℕ) : smoothGradient (uk k) = Gk k := by
  funext x
  apply PiLp.ext
  intro ij
  have hs : HasFDerivAt (uk k) (fderiv ℝ (uk k) x) x := ((uk_smooth k).differentiable (by simp) x).hasFDerivAt
  have he := ((EuclideanSpace.proj ij.1 : W →L[ℝ] ℝ).hasFDerivAt.comp x hs).fderiv
  change (fderiv ℝ (uk k) x (EuclideanSpace.single ij.2 1)) ij.1 = Gk k x ij
  calc
    _ = fderiv ℝ (fun y => uk k y ij.1) x (EuclideanSpace.single ij.2 1) :=
      (congrArg (fun f : V →L[ℝ] ℝ => f (EuclideanSpace.single ij.2 1)) he).symm
    _ = _ := scalar_grad (cut k) (((cut_smooth k).differentiable (by simp) (t x)).hasDerivAt) _ _
lemma G_cont : ContinuousOn G ball := by
  have ht := t_smooth.continuous.continuousOn (s := ball)
  have ht' : ContinuousOn (fun x => (t x)⁻¹) ball := ht.inv₀ (fun x hx => (t_range hx).1.ne')
  have hs := Real.continuous_sin.comp_continuousOn ht'
  have hc := Real.continuous_cos.comp_continuousOn ht'
  exact (continuousOn_const.mul (((continuousOn_const.mul ht).mul hs).sub hc)).smul row_cont.continuousOn
lemma u_meas : Measurable u := by
  have ht := t_smooth.continuous.measurable
  exact vec_smooth.continuous.measurable.comp ((ht.pow_const 2).mul (Real.continuous_sin.measurable.comp ht.inv))
lemma G_meas : Measurable G := by
  have ht := t_smooth.continuous.measurable
  have hs := Real.continuous_sin.measurable.comp ht.inv
  have hc := Real.continuous_cos.measurable.comp ht.inv
  exact (measurable_const.mul (((measurable_const.mul ht).mul hs).sub hc)).smul row_cont.measurable
lemma Gk_cont (k : ℕ) : Continuous (Gk k) :=
  (continuous_const.mul (((cut_smooth k).continuous_deriv (by simp)).comp t_smooth.continuous)).smul row_cont
lemma row_bound {x : V} (hx : x ∈ ball) {s M : ℝ} (hs : |s| ≤ M) : ‖(-2*s) • row x‖ ≤ 2*M := by
  have h : ‖x‖ ≤ 1 := le_of_lt (by simpa only [ball, Metric.mem_ball, dist_zero_right] using hx)
  rw [norm_smul, row_norm, Real.norm_eq_abs, abs_mul]
  norm_num
  calc
    _ ≤ (2*|s|)*1 := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by linarith
lemma G_bound {x : V} (hx : x ∈ ball) : ‖G x‖ ≤ 6 := by
  have h := t_range hx
  exact row_bound hx (d_bound ⟨h.1.le, h.2⟩) |>.trans (by norm_num)
lemma same_at {x : V} (hx : x ∈ ball) {k : ℕ} (hk : 2 < a k * t x) : uk k x = u x ∧ Gk k x = G x := by
  have h := agreement hk
  exact ⟨congrArg vec h.1, by simp only [Gk, G, h.2, (b_deriv (t_range hx).1.ne').deriv]⟩

noncomputable def approx (k : ℕ) : Test W := by
  let S : Set V := {x | 1 ≤ a k * t x}
  have hclosed : IsClosed S := isClosed_le continuous_const (continuous_const.mul t_smooth.continuous)
  have hsub : S ⊆ ball := by
    intro x hx
    have hx' : 1 ≤ a k * t x := hx
    apply (mem_ball_iff_t x).mpr
    by_contra! hh
    linarith [mul_nonpos_of_nonneg_of_nonpos (a_pos k).le hh]
  have hK : IsCompact S := (isCompact_closedBall (0 : V) 1).of_isClosed_subset hclosed (hsub.trans Metric.ball_subset_closedBall)
  have hts : tsupport (uk k) ⊆ S := by
    apply closure_minimal _ hclosed
    intro x hx
    by_contra! hx'
    have hh : a k * t x < 1 := lt_of_not_ge hx'
    exact hx (by simp [uk, cut_zero hh.le, vec])
  exact ⟨uk k, uk_smooth k, hK.of_isClosed_subset isClosed_closure hts, hts.trans hsub⟩
lemma choose_large (K : Set V) (hK : IsCompact K) (h : ∀ x ∈ K, 0 < t x) :
    ∃ k, ∀ x ∈ K, 2 < a k*t x := by
  by_cases hne : K.Nonempty
  · obtain ⟨x, hx, hm⟩ := hK.exists_isMinOn hne t_smooth.continuous.continuousOn
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / t x)
    have h₁ := (div_lt_iff₀ (h x hx)).mp hk
    refine ⟨k, fun y hy => h₁.trans_le ?_⟩
    have hh : t x ≤ t y := hm hy
    have hat : (k : ℝ) ≤ a k := by unfold a; linarith
    exact mul_le_mul hat hh (h x hx).le (a_pos k).le
  · exact ⟨0, fun x hx => (hne ⟨x,hx⟩).elim⟩
lemma eventually_large {x : V} (h : 0 < t x) : ∀ᶠ k in atTop, 2 < a k * t x := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / t x)
  apply eventually_atTop.mpr
  refine ⟨k, fun l hl => ((div_lt_iff₀ h).mp hk).trans_le ?_⟩
  have hh : (k : ℝ) ≤ l := by exact_mod_cast hl
  exact mul_le_mul_of_nonneg_right (hh.trans (by unfold a; linarith)) h.le

lemma weak_eq (i : Fin 2) (j : Fin 3) (φ : Test ℝ) :
    (∫ x, u x i * fderiv ℝ φ.toFun x (EuclideanSpace.single j (1 : ℝ)) ∂(volume.restrict ball)) =
      -(∫ x, G x (i,j) * φ.toFun x ∂(volume.restrict ball)) := by
  let v := EuclideanSpace.single j (1 : ℝ)
  have hφ : ContDiff ℝ sm φ.toFun := φ.contDiff
  obtain ⟨k, hk⟩ := choose_large (tsupport φ.toFun) φ.hasCompactSupport
    (fun x hx => (mem_ball_iff_t x).mp (φ.tsupport_subset hx))
  let ψ : V → ℝ := fun x => uk k x i
  have hs : ContDiff ℝ sm ψ := (EuclideanSpace.proj i : W →L[ℝ] ℝ).contDiff.comp (uk_smooth k)
  have he (x : V) (hx : x ∈ tsupport φ.toFun) :
      u x i = ψ x ∧ G x (i,j) = fderiv ℝ ψ x v := by
    have h := same_at (φ.tsupport_subset hx) (hk x hx)
    exact ⟨congrArg (fun q : W => q i) h.1.symm,
      (congrArg (fun q : D => q (i,j)) h.2.symm).trans
        (scalar_grad (cut k) (((cut_smooth k).differentiable (by simp) (t x)).hasDerivAt) i j).symm⟩
  have hn : ∀ x ∉ tsupport φ.toFun, φ.toFun x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hn' : ∀ x ∉ tsupport φ.toFun, fderiv ℝ φ.toFun x v = 0 := by
    intro x hx
    have hh : x ∉ tsupport (fderiv ℝ φ.toFun) := fun h => hx (tsupport_fderiv_subset ℝ h)
    rw [image_eq_zero_of_notMem_tsupport hh]
    rfl
  have h₁ : (fun x => u x i * fderiv ℝ φ.toFun x v) = fun x => ψ x * fderiv ℝ φ.toFun x v := by
    funext x
    by_cases hx : x ∈ tsupport φ.toFun
    · rw [(he x hx).1]
    · rw [hn' x hx, mul_zero, mul_zero]
  have h₂ : (fun x => G x (i,j) * φ.toFun x) = fun x => fderiv ℝ ψ x v * φ.toFun x := by
    funext x
    by_cases hx : x ∈ tsupport φ.toFun
    · rw [(he x hx).2]
    · rw [hn x hx, mul_zero, mul_zero]
  change (∫ x in ball, u x i * fderiv ℝ φ.toFun x v) = -(∫ x in ball, G x (i,j) * φ.toFun x)
  rw [h₁, h₂]
  have hsf := (hs.continuous_fderiv (by simp : sm ≠ 0)).clm_apply continuous_const (g := fun _ => v)
  have hφf := (hφ.continuous_fderiv (by simp : sm ≠ 0)).clm_apply continuous_const (g := fun _ => v)
  have hsub : Function.support (fun x => ψ x * fderiv ℝ φ.toFun x v) ⊆ tsupport φ.toFun := by
    intro x hx
    by_contra h
    apply hx
    change ψ x * fderiv ℝ φ.toFun x v = 0
    rw [hn' x h, mul_zero]
  have hsub' : ∀ (f : V → ℝ), Function.support (fun x => f x * φ.toFun x) ⊆ tsupport φ.toFun := by
    intro f x hx
    by_contra h
    exact hx (by simp [hn x h])
  have hint {f : V → ℝ} (hf : Continuous f) (h : Function.support f ⊆ tsupport φ.toFun) : Integrable f :=
    hf.integrable_of_hasCompactSupport (φ.hasCompactSupport.mono' h)
  have hun {f : V → ℝ} (h : Function.support f ⊆ tsupport φ.toFun) : (∫ x in ball, f x) = ∫ x, f x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_contra hne
    exact hx (φ.tsupport_subset (h hne))
  rw [hun hsub, hun (hsub' _)]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hint (hsf.mul hφ.continuous) (hsub' _)) (hint (hs.continuous.mul hφf) hsub)
    (hint (hs.continuous.mul hφ.continuous) (hsub' _))
    (fun x _ => hs.differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)

lemma bounded_tendsto {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℕ → X → F} (hm : ∀ n, Measurable (f n)) {p M : ℝ} (hp : 0 < p)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ M)
    (he : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, f n x = 0) :
    Tendsto (fun n => eLpNorm (f n) (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ) atTop (𝓝 0) := by
    have hh := tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal M ^ p)
      (fun n => (hm n).enorm.pow_const p)
      (fun n => (hb n).mono fun x hx => ENNReal.rpow_le_rpow (by simpa [ofReal_norm] using ENNReal.ofReal_le_ofReal hx) hp.le)
      (by rw [lintegral_const]; exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top) (measure_ne_top _ _))
      (f := fun _ => 0) (he.mono fun x hx => by
        apply tendsto_const_nhds.congr'
        filter_upwards [hx] with n hn
        simp [hn, hp])
    simpa using hh
  have h := (ENNReal.continuous_rpow_const (y := 1/p)).continuousAt.tendsto.comp hlim
  have heq (n : ℕ) : eLpNorm (f n) (ENNReal.ofReal p) μ = (∫⁻ x, ‖f n x‖ₑ ^ p ∂μ) ^ (1/p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp] : ENNReal.ofReal p ≠ 0) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  simpa only [Function.comp_def, heq, ENNReal.zero_rpow_of_pos (by positivity : 0 < 1/p)] using h

lemma sobolev {p : ℝ} (hp : 0 < p) : IsZeroBoundarySobolevPair ball ball_open p u G := by
  let μ := (volume : Measure V).restrict ball
  have hmem : ∀ᵐ x ∂μ, x ∈ ball := ae_restrict_mem ball_open.measurableSet
  have hu (x : V) (hx : x ∈ ball) : ‖u x‖ ≤ 1 := by
    rw [u, vec_norm]
    exact b_bound ⟨(t_range hx).1.le, (t_range hx).2⟩
  refine ⟨MemLp.of_bound u_meas.aestronglyMeasurable 1 (hmem.mono hu),
    MemLp.of_bound G_meas.aestronglyMeasurable 6 (hmem.mono fun x hx => G_bound hx), weak_eq, ?_⟩
  obtain ⟨C, hC, hc⟩ := transition_bound
  have h₁ : Tendsto (fun k => eLpNorm (fun x => u x - uk k x) (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
    apply bounded_tendsto (fun k => u_meas.sub (uk_smooth k).continuous.measurable) (M := 2) hp
    · intro k
      filter_upwards [hmem] with x hx
      have hk : ‖uk k x‖ ≤ 1 := by
        rw [uk, vec_norm]
        exact cut_bound k ⟨(t_range hx).1.le, (t_range hx).2⟩
      exact (norm_sub_le _ _).trans (by linarith [hu x hx])
    · filter_upwards [hmem] with x hx
      filter_upwards [eventually_large (t_range hx).1] with k hk
      change u x - uk k x = 0
      rw [(same_at hx hk).1, sub_self]
  have h₂ : Tendsto (fun k => eLpNorm (fun x => G x - Gk k x) (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
    apply bounded_tendsto (fun k => G_meas.sub (Gk_cont k).measurable) (M := 6 + 2*(3+2*C)) hp
    · intro k
      filter_upwards [hmem] with x hx
      exact (norm_sub_le _ _).trans (add_le_add (G_bound hx) (row_bound hx (deriv_cut_bound hC hc k (t_range hx))))
    · filter_upwards [hmem] with x hx
      filter_upwards [eventually_large (t_range hx).1] with k hk
      change G x - Gk k x = 0
      rw [(same_at hx hk).2, sub_self]
  intro ε hε
  have hlim := h₁.add h₂
  have hn : Set.Iio ε ∈ 𝓝 ((0:ℝ≥0∞)+0) := Iio_mem_nhds (by simpa using hε)
  obtain ⟨k, hk⟩ := (hlim.eventually hn).exists
  refine ⟨approx k, ?_⟩
  change eLpNorm (fun x => u x - uk k x) (ENNReal.ofReal p) μ +
    eLpNorm (fun x => G x - smoothGradient (uk k) x) (ENNReal.ofReal p) μ < ε
  rw [Gk_eq]
  exact hk

noncomputable def phase (c : ℝ) (k : ℕ) := c + (↑(k+1) : ℝ) * (2*Real.pi)
lemma phase_gt {c : ℝ} (hc : 0 ≤ c) (k : ℕ) : 1 < phase c k := by
  have hk : (1:ℝ) ≤ ↑(k+1) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have h := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 2*Real.pi)
  unfold phase
  linarith [Real.pi_gt_three]
lemma phase_top (c : ℝ) : Tendsto (phase c) atTop atTop := by
  have hk : Tendsto (fun k : ℕ => ((k+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  exact tendsto_atTop_add_const_left _ c (hk.atTop_mul_const (by positivity))
noncomputable def radial (c : ℝ) (x : V) (k : ℕ) : V := Real.sqrt (1 - (phase c k)⁻¹) • x
lemma radial_facts {c : ℝ} (hc : 0 ≤ c) {x : V} (hx : ‖x‖ = 1) (k : ℕ) :
    radial c x k ∈ ball ∧ t (radial c x k) = (phase c k)⁻¹ := by
  have hp := phase_gt hc k
  have hi : 0 < (phase c k)⁻¹ := inv_pos.mpr (by linarith)
  have hi' : (phase c k)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hn : ‖radial c x k‖ = √(1 - (phase c k)⁻¹) := by
    rw [radial, norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq := Real.sq_sqrt (show 0 ≤ 1 - (phase c k)⁻¹ by linarith)
  constructor
  · change dist (radial c x k) 0 < 1
    rw [dist_zero_right, hn]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)
  · unfold t
    rw [hn, hsq]
    ring
lemma radial_limit (c : ℝ) (x : V) : Tendsto (radial c x) atTop (𝓝 x) := by
  have h₁ := tendsto_inv_atTop_zero.comp (phase_top c)
  have h₂ : Tendsto (fun k => 1 - (phase c k)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero, Function.comp_def] using tendsto_const_nhds.sub h₁
  have h₃ := Real.continuous_sqrt.continuousAt.tendsto.comp h₂
  unfold radial
  simpa only [Function.comp_def, Real.sqrt_one, one_smul] using h₃.smul (tendsto_const_nhds (x := x))
lemma radial_G {c : ℝ} (hc : 0 ≤ c) (hs : Real.sin c = 0) {x : V} (hx : ‖x‖ = 1) :
    Tendsto (fun k => G (radial c x k)) atTop (𝓝 ((2 * Real.cos c) • row x)) := by
  have he (k : ℕ) : G (radial c x k) = (2 * Real.cos c) • row (radial c x k) := by
    rw [G, (radial_facts hc hx k).2, d, inv_inv, phase, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, hs]
    ring_nf
  exact ((row_cont.continuousAt.tendsto.comp (radial_limit c x)).const_smul (2 * Real.cos c)).congr (fun k => (he k).symm)
lemma not_limit {x : V} (hx : ‖x‖ = 1) (w : D) : ¬ Tendsto G (𝓝[ball] x) (𝓝 w) := by
  intro h
  have hh {c : ℝ} (hc : 0 ≤ c) : Tendsto (radial c x) atTop (𝓝[ball] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨radial_limit c x, Eventually.of_forall fun k => (radial_facts hc hx k).1⟩
  have h₁ := tendsto_nhds_unique (h.comp (hh (c := 0) le_rfl)) (radial_G le_rfl Real.sin_zero hx)
  have h₂ := tendsto_nhds_unique (h.comp (hh Real.pi_pos.le)) (radial_G Real.pi_pos.le Real.sin_pi hx)
  have he : (2 : ℝ) • row x = (-2 : ℝ) • row x := by simpa using h₁.symm.trans h₂
  have hz : row x = 0 := by
    have hn := sub_smul (2 : ℝ) (-2 : ℝ) (row x)
    rw [he, sub_self] at hn
    exact (smul_eq_zero.mp hn).resolve_left (by norm_num)
  simpa [hz, hx] using row_norm x

lemma transfer_limit {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [PseudoMetricSpace F] {μ : Measure X} [μ.IsOpenPosMeasure]
    {S : Set X} (hS : IsOpen S) {G H : X → F} (hG : ContinuousOn G S)
    {x : X} (he : H =ᵐ[μ.restrict S] G) (hH : ContinuousWithinAt H S x) :
    Tendsto G (𝓝[S] x) (𝓝 (H x)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hh⟩ := Metric.continuousWithinAt_iff.mp hH (ε/2) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro y hyS hy
  by_contra! hbad
  have hy' : y ∈ S ∩ Metric.ball x δ := ⟨hyS, hy⟩
  have hl : ContinuousOn (fun z => dist (G z) (H x)) S := (continuous_id.dist continuous_const).comp_continuousOn hG
  let U := S ∩ Metric.ball x δ ∩ {z | ε/2 < dist (G z) (H x)}
  have hU : IsOpen U := (hl.mono inter_subset_left).isOpen_inter_preimage
    (hS.inter Metric.isOpen_ball) isOpen_Ioi
  have hyU : y ∈ U := ⟨hy', lt_of_lt_of_le (half_lt_self hε) hbad⟩
  have hsub : U ⊆ S := inter_subset_left.trans inter_subset_left
  have hpU : 0 < μ.restrict S U := by
    rw [Measure.restrict_apply hU.measurableSet, inter_eq_left.mpr hsub]
    exact hU.measure_pos _ ⟨y, hyU⟩
  have hzero : μ.restrict S U = 0 := by
    apply measure_mono_null _ (ae_iff.mp he)
    intro z hz hz'
    have hp : ε/2 < dist (G z) (H x) := hz.2
    rw [← hz'] at hp
    exact (not_lt_of_ge (hh hz.1.1 hz.1.2).le) hp
  exact hpU.ne' hzero

section
variable {n N : ℕ} {Ω : Set (E n)}
noncomputable def dens (p c : ℝ) (G : E n → Gradient n N) : Density Ω N :=
  fun x _ z => max c (‖z‖ ^ p) + min 1 ‖z - G x‖
lemma dens_eq (p c : ℝ) (u : E n → E N) (G H : E n → Gradient n N)
    {x : E n} (hx : x ∈ Ω) : energyDensity (dens (Ω := Ω) p c G) u H x =
    max c (‖H x‖ ^ p) + min 1 ‖H x - G x‖ := by
  classical
  simp [energyDensity, dens, subset_closure hx]
lemma dens_growth (p c : ℝ) (hp : 0 < p) (hc : 0 < c) (G : E n → Gradient n N) :
    ∀ (x : ↥(closure Ω)) (y : E N) (z : Gradient n N),
      ‖z‖ ^ p ≤ dens (Ω := Ω) p c G x y z ∧
      dens (Ω := Ω) p c G x y z ≤ (c+2) * (1 + ‖z‖^(2:ℕ))^(p/2) := by
  intro x y z
  have hz : ‖z‖ ^ p ≤ (1 + ‖z‖^(2:ℕ))^(p/2) := by
    calc
      _ = (‖z‖^(2:ℕ))^(p/2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]
        congr 1
        push_cast
        ring
      _ ≤ _ := Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
  have h₁ : 1 ≤ (1 + ‖z‖^(2:ℕ))^(p/2) := Real.one_le_rpow (by linarith [sq_nonneg ‖z‖]) (by positivity)
  have h₂ : c+1 ≤ (c+1) * (1 + ‖z‖^(2:ℕ))^(p/2) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ c+1)
  have h₃ := le_max_right c (‖z‖ ^ p)
  have h₄ : max c (‖z‖ ^ p) ≤ c + ‖z‖ ^ p := max_le (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg z) p)) (le_add_of_nonneg_left hc.le)
  have h₅ : 0 ≤ min 1 ‖z - G x‖ := le_min (by norm_num) (norm_nonneg _)
  have h₆ := min_le_left (1 : ℝ) ‖z - G x‖
  dsimp only [dens]
  constructor
  · linarith
  · have hh : c+2 = c+1+1 := by ring
    rw [hh, add_mul, one_mul]
    linarith
lemma dens_int {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (hΩ : IsOpen Ω)
    [IsFiniteMeasure ((volume : Measure (E n)).restrict Ω)]
    {G H : E n → Gradient n N} (hG : AEStronglyMeasurable G (volume.restrict Ω))
    (hH : MemLp H (ENNReal.ofReal p) (volume.restrict Ω)) (u : E n → E N) :
    Integrable (energyDensity (dens (Ω := Ω) p c G) u H) (volume.restrict Ω) := by
  let μ := (volume : Measure (E n)).restrict Ω
  have hi : Integrable (fun x => ‖H x‖ ^ p) μ := by
    have h := hH.integrable_norm_rpow (by simpa using hp) ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hp.le] using h
  have hj : AEStronglyMeasurable (fun x => min 1 ‖H x - G x‖) μ :=
    (aemeasurable_const.min ((hH.aestronglyMeasurable.sub hG).norm.aemeasurable)).aestronglyMeasurable
  have hk : Integrable (fun x => max c (‖H x‖ ^ p) + min 1 ‖H x-G x‖) μ := by
    apply Integrable.mono ((integrable_const (c+1)).add hi)
      ((aemeasurable_const.max hi.aemeasurable).aestronglyMeasurable.add hj)
    apply Eventually.of_forall
    intro x
    change |max c (‖H x‖ ^ p) + min 1 ‖H x-G x‖| ≤ |c+1+‖H x‖ ^ p|
    have hn := Real.rpow_nonneg (norm_nonneg (H x)) p
    rw [abs_of_nonneg (add_nonneg (hc.trans (le_max_left _ _)) (le_min (by norm_num) (norm_nonneg _))),
      abs_of_nonneg (by linarith)]
    have h₄ : max c (‖H x‖ ^ p) ≤ c + ‖H x‖ ^ p := max_le (le_add_of_nonneg_right hn) (le_add_of_nonneg_left hc)
    linarith [min_le_left (1 : ℝ) ‖H x-G x‖]
  exact hk.congr ((ae_restrict_mem hΩ.measurableSet).mono fun x hx => (dens_eq p c u G H hx).symm)
lemma dens_min {p c : ℝ} (hΩ : IsOpen Ω) {G H : E n → Gradient n N}
    {u v : E n → E N} (hG : ∀ x ∈ Ω, ‖G x‖ ^ p ≤ c)
    (hi : Integrable (energyDensity (dens (Ω := Ω) p c G) u G) (volume.restrict Ω))
    (hj : Integrable (energyDensity (dens (Ω := Ω) p c G) v H) (volume.restrict Ω)) :
    energy (dens (Ω := Ω) p c G) u G ≤ energy (dens (Ω := Ω) p c G) v H := by
  apply integral_mono_ae hi hj
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  rw [dens_eq p c u G G hx, dens_eq p c v G H hx, max_eq_left (hG x hx)]
  simpa using (le_max_left c (‖H x‖ ^ p)).trans (le_add_of_nonneg_right (le_min (by norm_num) (norm_nonneg _)))
end
end OMAWork

open OMAWork

theorem OMA.solution : type_of% @OMA.S_mo_398090.main := by
  let p : ℝ := 3/2
  have hp : 0 < p := by norm_num [p]
  let c : ℝ := (6 : ℝ) ^ p
  have hc : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  let f := dens (Ω := ball) p c G
  have hS := sobolev hp
  have hI (v : V → W) (H : V → D) (h : IsZeroBoundarySobolevPair ball ball_open p v H) :
      Integrable (energyDensity f v H) (volume.restrict ball) :=
    dens_int hp hc.le ball_open G_meas.aestronglyMeasurable h.2.1 v
  refine ⟨3, 2, by norm_num, by norm_num, p, by norm_num [p], by norm_num [p], ball, ball_open,
    Metric.isBounded_ball, lip_boundary, f, 1, c+2, one_pos, by positivity, ?_, hI, u, G, hS, ?_, ?_⟩
  · intro x y z
    obtain ⟨hl, hu⟩ := dens_growth (Ω := ball) p c hp hc G x y z
    exact ⟨by rw [one_mul]; exact hl, hu⟩
  · refine ⟨1, by norm_num, fun v H h _ => ?_⟩
    exact dens_min ball_open (fun x hx => Real.rpow_le_rpow (norm_nonneg _) (G_bound hx) hp.le)
      (hI u G hS) (hI v H h)
  · refine ⟨∅, frontier ball, by simp, by simp, by simp, surface_positive, ?_⟩
    intro x hx h
    obtain ⟨H, he, hH⟩ := h
    rw [unit_frontier, Metric.mem_sphere, dist_zero_right] at hx
    exact not_limit hx (H x) (transfer_limit ball_open G_cont he hH)
