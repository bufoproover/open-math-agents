import OMAStatements.S_mo_355645

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal
namespace Sharp645
open OMA.S_mo_355645

noncomputable def coord (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj i
noncomputable def Q (x : E3) : ℝ := 1 + ‖x‖ ^ 2
noncomputable def K (x : E3) : ℝ := -(x 2) * Q x ^ (-2 : ℝ)
noncomputable def W (x : E3) : ℝ := Q x ^ (-(1/2) : ℝ)
noncomputable def A (x : E3) : ℝ := Real.arctan (x 2)
noncomputable def F : E3 → ℝ := W * A
noncomputable def c : ℝ := 1 / (2 * (Real.pi + 1))
noncomputable def f (x : E3) : ℝ := c * F x
noncomputable def g (x y : E3) : ℝ := K (x-y) * f y
noncomputable def T (x : E3) : ℝ := ∫ y, g x y

lemma c_pos : 0 < c := by unfold c; positivity
lemma q_pos (x : E3) : 0 < Q x := by unfold Q; positivity
lemma coord_le (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i

lemma coord_norm (i : Fin 3) : ‖coord i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simp only [one_mul, Real.norm_eq_abs]
  exact coord_le x i

lemma q_deriv (x : E3) : HasFDerivAt Q ((2 : ℝ) • (innerSL ℝ x)) x := by
  have h : HasFDerivAt (fun y : E3 => ‖y‖ ^ 2) ((2 : ℕ) • (innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  change HasFDerivAt (fun y : E3 => 1 + ‖y‖ ^ 2) _ x
  rw [show (2 : ℝ) • (innerSL ℝ x) = (2 : ℕ) • (innerSL ℝ x) by rw [two_smul, two_nsmul]]
  exact h.const_add (1 : ℝ)

lemma q_smooth {n : WithTop ℕ∞} : ContDiff ℝ n Q :=
  contDiff_const.add (contDiff_norm_sq ℝ)

lemma qp_smooth {n : WithTop ℕ∞} (p : ℝ) : ContDiff ℝ n (fun x => Q x ^ p) :=
  (q_smooth (n := n)).rpow_const_of_ne (fun x => (q_pos x).ne')

lemma k_smooth {n : WithTop ℕ∞} : ContDiff ℝ n K :=
  (coord 2).contDiff.neg.mul (qp_smooth (-2))

lemma a_smooth {n : WithTop ℕ∞} : ContDiff ℝ n A :=
  Real.contDiff_arctan.comp (coord 2).contDiff

lemma F_smooth {n : WithTop ℕ∞} : ContDiff ℝ n F := (qp_smooth (-(1/2))).mul a_smooth
lemma f_smooth : ContDiff ℝ ∞ f := contDiff_const.mul F_smooth

lemma radius_le (x : E3) : horizontalRadius x ≤ ‖x‖ := by
  unfold horizontalRadius
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  apply Real.sqrt_le_sqrt
  simp only [Real.norm_eq_abs, sq_abs]
  linarith [sq_nonneg (x 2)]

lemma qp_deriv (x : E3) (p : ℝ) :
    ‖fderiv ℝ (fun y => Q y ^ p) x‖ = |p| * Q x ^ (p - 1) * (2 * ‖x‖) := by
  rw [((q_deriv x).rpow_const (p := p) (Or.inl (q_pos x).ne')).fderiv,
    norm_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (q_pos x) _),
    innerSL_apply_norm]
  norm_num

lemma qp_step (x : E3) (p : ℝ) : Q x ^ p = Q x ^ (p-1) * Q x := by
  calc
    _ = Q x ^ (p-1) * Q x ^ (1:ℝ) := by rw [← Real.rpow_add (q_pos x)]; congr 1; ring
    _ = _ := by rw [Real.rpow_one]

lemma k_deriv (x : E3) : ‖fderiv ℝ K x‖ ≤ 5 * Q x ^ (-2 : ℝ) := by
  change ‖fderiv ℝ ((-⇑(coord 2)) * (fun y => Q y ^ (-2 : ℝ))) x‖ ≤ _
  have hp := (qp_smooth (n := 1) (-2)).differentiable (by norm_num) x
  rw [fderiv_mul (coord 2).differentiableAt.neg hp]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, qp_deriv, fderiv_neg, (coord 2).fderiv, norm_neg,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (q_pos x) _), Pi.neg_apply, abs_neg]
  have hq : ‖x‖ ^ 2 ≤ Q x := by unfold Q; linarith
  have hxp : 0 ≤ Q x ^ (-3 : ℝ) := Real.rpow_nonneg (q_pos x).le _
  have ee : (-2:ℝ) - 1 = -3 := by norm_num
  have he := qp_step x (-2)
  rw [ee] at he ⊢
  rw [show |(2:ℝ)| = 2 by norm_num]
  calc
    _ ≤ ‖x‖ * (2 * Q x ^ (-3 : ℝ) * (2 * ‖x‖)) + Q x ^ (-2 : ℝ) * 1 := by
      have h₁ := mul_le_mul_of_nonneg_right (coord_le x 2) (show 0 ≤ 2 * Q x ^ (-3 : ℝ) * (2 * ‖x‖) by positivity)
      have h₂ := mul_le_mul_of_nonneg_left (coord_norm 2) (Real.rpow_nonneg (q_pos x).le (-2))
      exact add_le_add h₁ h₂
    _ = Q x ^ (-2 : ℝ) + 4 * (Q x ^ (-3 : ℝ) * ‖x‖ ^ 2) := by ring
    _ ≤ Q x ^ (-2 : ℝ) + 4 * (Q x ^ (-3 : ℝ) * Q x) := by gcongr
    _ = _ := by rw [← he]; ring

lemma k_size (x : E3) : |K x| ≤ ‖x‖ * Q x ^ (-2 : ℝ) := by
  rw [K, abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos (q_pos x) _)]
  exact mul_le_mul_of_nonneg_right (coord_le x 2) (Real.rpow_nonneg (q_pos x).le _)

lemma k_odd (x : E3) : K (-x) = - K x := by simp [K, Q, PiLp.neg_apply]

lemma q_neg_two (x : E3) : Q x ^ (-2 : ℝ) = 1 / Q x ^ (2 : ℕ) := by
  rw [Real.rpow_neg (q_pos x).le, Real.rpow_two, one_div]

lemma kernel : IsClassicalCZKernel K := by
  refine ⟨k_smooth.contDiffOn, ⟨5, by norm_num, ?_⟩, ?_⟩
  · intro z hz
    have h := norm_pos_iff.mpr hz
    have hq : ‖z‖ ^ 2 ≤ Q z := by unfold Q; linarith
    have hb : ‖z‖ ^ 4 ≤ Q z ^ 2 := by
      calc
        ‖z‖ ^ 4 = (‖z‖ ^ 2)^2 := by ring
        _ ≤ _ := by gcongr
    have h₁ : 1 / Q z ^ 2 ≤ 1 / ‖z‖ ^ 4 := one_div_le_one_div_of_le (by positivity) hb
    constructor
    · refine (k_size z).trans ?_
      rw [q_neg_two]
      calc
        _ ≤ ‖z‖ * (1 / ‖z‖ ^ 4) := mul_le_mul_of_nonneg_left h₁ h.le
        _ = 1 / ‖z‖ ^ 3 := by field_simp
        _ ≤ _ := by gcongr; norm_num
    · refine (k_deriv z).trans ?_
      rw [q_neg_two, ← mul_one_div (5:ℝ)]
      exact mul_le_mul_of_nonneg_left h₁ (by norm_num)
  · intro s t hs ht
    let D : Set E3 := {z | s < ‖z‖ ∧ ‖z‖ < t}
    have hm : MeasurableSet D := (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
    rw [← integral_indicator hm]
    have e (z : E3) : D.indicator K (-z) = -(D.indicator K z) := by
      by_cases hz : z ∈ D
      · have hn : -z ∈ D := by simpa [D] using hz
        rw [indicator_of_mem hn, indicator_of_mem hz, k_odd]
      · have hn : -z ∉ D := by simpa [D] using hz
        rw [indicator_of_notMem hn, indicator_of_notMem hz, neg_zero]
    have h := integral_neg_eq_self (D.indicator K) volume
    simp_rw [e, integral_neg] at h
    linarith

lemma w_pos (x : E3) : 0 < W x := Real.rpow_pos_of_pos (q_pos x) _
lemma w_eq (x : E3) : W x = 1 / Real.sqrt (Q x) := by
  simp only [W, Real.rpow_neg (q_pos x).le, Real.sqrt_eq_rpow, one_div]

lemma w_le (x : E3) : W x ≤ 2 / (1 + ‖x‖) := by
  rw [w_eq, div_le_div_iff₀ (Real.sqrt_pos.2 (q_pos x)) (by positivity)]
  simp only [one_mul]
  have ht : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  exact (one_add_norm_le_sqrt_two_mul_sqrt x).trans (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _))

lemma w_deriv (x : E3) : ‖fderiv ℝ W x‖ ≤ W x := by
  change ‖fderiv ℝ (fun y => Q y ^ (-(1/2) : ℝ)) x‖ ≤ W x
  rw [qp_deriv, W]
  rw [qp_step x (-(1/2))]
  have hq : ‖x‖ ≤ Q x := by unfold Q; nlinarith [sq_nonneg (‖x‖ - 1)]
  have hxp := Real.rpow_nonneg (q_pos x).le (-(1/2) - 1)
  calc
    _ = Q x ^ (-(1/2) - 1 : ℝ) * ‖x‖ := by norm_num; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hq hxp

lemma a_le (x : E3) : |A x| ≤ Real.pi := by
  have h := Real.arctan_lt_pi_div_two (x 2)
  have h' := Real.neg_pi_div_two_lt_arctan (x 2)
  have hp := Real.pi_pos
  change |Real.arctan (x 2)| ≤ _
  rw [abs_le]
  constructor <;> linarith

lemma a_deriv (x : E3) : ‖fderiv ℝ A x‖ ≤ 1 := by
  change ‖fderiv ℝ (Real.arctan ∘ ⇑(coord 2)) x‖ ≤ 1
  rw [((Real.hasDerivAt_arctan (coord 2 x)).comp_hasFDerivAt x (coord 2).hasFDerivAt).fderiv]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (1 + (coord 2 x)^2))]
  have h : 1 / (1 + (coord 2 x)^2) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  exact (mul_le_mul h (coord_norm 2) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma F_size (x : E3) : |F x| ≤ Real.pi * W x := by
  change |W x * A x| ≤ _
  rw [abs_mul, abs_of_pos (w_pos x), mul_comm Real.pi]
  exact mul_le_mul_of_nonneg_left (a_le x) (w_pos x).le

lemma F_deriv (x : E3) : ‖fderiv ℝ F x‖ ≤ (Real.pi + 1) * W x := by
  have hW : DifferentiableAt ℝ W x := (qp_smooth (n := 1) (-(1/2))).differentiable (by norm_num) x
  unfold F
  rw [fderiv_mul hW ((a_smooth (n := 1)).differentiable (by norm_num) x)]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (w_pos x)]
  have h₁ := mul_le_mul_of_nonneg_left (a_deriv x) (w_pos x).le
  have h₂ := mul_le_mul (a_le x) (w_deriv x) (norm_nonneg _) Real.pi_pos.le
  nlinarith

lemma f_bound (x : E3) : c * ((Real.pi + 1) * W x) ≤ 1 / (1 + horizontalRadius x) := by
  have hh : 0 ≤ horizontalRadius x := Real.sqrt_nonneg _
  calc
    _ = W x / 2 := by
      unfold c
      have he : Real.pi + 1 ≠ 0 := by positivity
      field_simp
    _ ≤ (2 / (1 + ‖x‖)) / 2 := div_le_div_of_nonneg_right (w_le x) (by norm_num)
    _ = 1 / (1 + ‖x‖) := by ring
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by linarith [radius_le x])

lemma f_size (x : E3) : |f x| ≤ 1 / (1 + horizontalRadius x) := by
  rw [f, abs_mul, abs_of_pos c_pos]
  refine le_trans (mul_le_mul_of_nonneg_left (F_size x) c_pos.le) ?_
  exact (mul_le_mul_of_nonneg_left (by linarith [w_pos x] : Real.pi * W x ≤ (Real.pi+1)*W x) c_pos.le).trans (f_bound x)

lemma f_deriv (x : E3) : ‖fderiv ℝ f x‖ ≤ 1 / (1 + horizontalRadius x) := by
  have h : HasFDerivAt F (fderiv ℝ F x) x := ((F_smooth (n := 1)).differentiable (by norm_num) x).hasFDerivAt
  have h' : HasFDerivAt f (c • fderiv ℝ F x) x := h.const_mul c
  rw [h'.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos c_pos]
  exact (mul_le_mul_of_nonneg_left (F_deriv x) c_pos.le).trans (f_bound x)

lemma dim : Module.finrank ℝ E3 = 3 := by simp

lemma q_ratio (x y : E3) : Q y ≤ (2 * Q x) * Q (x-y) := by
  have h : ‖y‖ ≤ ‖x‖ + ‖x-y‖ := by simpa using norm_sub_le x (x-y)
  have h' : ‖y‖^2 ≤ (‖x‖+‖x-y‖)^2 := by gcongr
  unfold Q
  nlinarith [sq_nonneg (‖x‖-‖x-y‖), mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖x-y‖)]

lemma k_weight (x : E3) : |K x| ≤ Q x ^ (-(3/2) : ℝ) := by
  refine (k_size x).trans ?_
  have hx : ‖x‖ ≤ Q x ^ (1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg x)]
    apply Real.sqrt_le_sqrt
    unfold Q
    linarith
  calc
    _ ≤ Q x ^ (1/2 : ℝ) * Q x ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg (q_pos x).le _)
    _ = _ := by rw [← Real.rpow_add (q_pos x)]; congr 1; ring

lemma g_integrable (x : E3) : Integrable (g x) := by
  let B := (2 * Q x) ^ (3/2 : ℝ)
  have hB : 0 < B := Real.rpow_pos_of_pos (by have := q_pos x; positivity) _
  have hi : Integrable (fun y : E3 => Q y ^ (-2 : ℝ)) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := E3) (μ := volume) (r := 4) (by rw [dim]; norm_num)
    convert h using 1
    norm_num [Q]
  refine (hi.const_mul (B * (c * Real.pi))).mono' ?_ (Eventually.of_forall fun y => ?_)
  · have hg : Continuous (g x) := ((k_smooth (n := 1)).continuous.comp (continuous_const.sub continuous_id)).mul f_smooth.continuous
    exact hg.aestronglyMeasurable
  rw [g, f, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos c_pos]
  have hq : (Q y / (2 * Q x)) ≤ Q (x-y) := (div_le_iff₀ (by have := q_pos x; positivity)).2 (by
    rw [mul_comm]; exact q_ratio x y)
  have hq' : Q (x-y) ^ (-(3/2) : ℝ) ≤ B * Q y ^ (-(3/2) : ℝ) := by
    refine (Real.rpow_le_rpow_of_nonpos (by have := q_pos y; have := q_pos x; positivity) hq (by norm_num)).trans_eq ?_
    rw [Real.div_rpow (q_pos y).le (by have := q_pos x; positivity), Real.rpow_neg (x := 2 * Q x) (by have := q_pos x; positivity)]
    simp only [B, div_inv_eq_mul, mul_comm]
  have hks := (k_weight (x-y)).trans hq'
  have hfs := mul_le_mul_of_nonneg_left (F_size y) c_pos.le
  calc
    _ ≤ B * Q y ^ (-(3/2) : ℝ) * (c * (Real.pi * W y)) :=
      mul_le_mul hks hfs (mul_nonneg c_pos.le (abs_nonneg _)) (mul_nonneg hB.le (Real.rpow_nonneg (q_pos y).le _))
    _ = _ := by
      change _ = (B * (c * Real.pi)) * Q y ^ (-2 : ℝ)
      rw [show Q y ^ (-2 : ℝ) = Q y ^ (-(3/2) : ℝ) * W y by
        rw [W, ← Real.rpow_add (q_pos y)]; congr 1; ring]
      ring

lemma pv (x : E3) : HasPrincipalValue K f x (T x) := by
  refine ⟨fun _ _ => (g_integrable x).integrableOn, ?_⟩
  let s (ε : ℝ) : Set E3 := {y | ε < ‖x-y‖}
  have hm (ε : ℝ) : MeasurableSet (s ε) := (isOpen_lt continuous_const (continuous_const.sub continuous_id).norm).measurableSet
  change Tendsto (fun ε => ∫ y in s ε, g x y) _ (𝓝 (∫ y, g x y))
  simp_rw [← integral_indicator (hm _)]
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖g x y‖)
  · exact Eventually.of_forall fun ε => (g_integrable x).aestronglyMeasurable.indicator (hm ε)
  · exact Eventually.of_forall fun ε => Eventually.of_forall fun y => by
      by_cases hy : y ∈ s ε <;> simp [hy]
  · exact (g_integrable x).norm
  · apply Eventually.of_forall
    intro y
    by_cases h : y = x
    · subst y
      have hz : g x x = 0 := by simp [g, K]
      simp [indicator_apply, hz]
    · have hp : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
      have hb : ∀ᶠ ε : ℝ in 𝓝 0, ε < ‖x-y‖ := eventually_lt_nhds hp
      have he : ∀ᶠ ε in nhdsWithin (0:ℝ) (Ioi 0), (s ε).indicator (g x) y = g x y := by
        filter_upwards [hb.filter_mono nhdsWithin_le_nhds] with ε hε
        exact indicator_of_mem (show y ∈ s ε from hε) _
      exact tendsto_const_nhds.congr' (he.mono fun _ h' => h'.symm)

noncomputable def E (i : Fin 3) : E3 := EuclideanSpace.single i 1
lemma E_norm (i : Fin 3) : ‖E i‖ = 1 := by simp [E]
lemma E_apply (i j : Fin 3) : E i j = if j = i then 1 else 0 := by simp [E]
noncomputable def ball (x : E3) (s : ℝ) : Set E3 := Metric.ball (x + s • E 2) (s/2)

lemma geom {x y : E3} {s : ℝ} (hx : x 2 = 0) (hs : 0 ≤ s) (hy : y ∈ ball x s) :
    s/2 < y 2 ∧ y 2 < 3*s/2 ∧ ‖x-y‖ ≤ 3*s/2 := by
  have hn : ‖y - (x + s • E 2)‖ < s/2 := by simpa [ball, Metric.mem_ball, dist_eq_norm] using hy
  have ha := (coord_le (y - (x + s • E 2)) 2).trans_lt hn
  have ee : E 2 2 = 1 := by simp [E_apply]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, hx, ee, smul_eq_mul, mul_one, zero_add] at ha
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ha
  refine ⟨by linarith, by linarith, ?_⟩
  have he : x-y = -(y - (x + s • E 2)) - s • E 2 := by abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_smul, E_norm 2, Real.norm_eq_abs, abs_of_nonneg hs, mul_one]
  linarith

lemma g_nonneg {x : E3} (hx : x 2 = 0) (y : E3) : 0 ≤ g x y := by
  have e : -(x-y) 2 = y 2 := by simp [PiLp.sub_apply, hx]
  have hm := Real.arctan_strictMono.monotone
  have hk := Real.rpow_nonneg (q_pos (x-y)).le (-2)
  have hf := w_pos y
  unfold g K f F
  rw [e]
  change 0 ≤ (y 2 * Q (x-y)^(-2:ℝ)) * (c * (W y * Real.arctan (y 2)))
  by_cases h : 0 ≤ y 2
  · have ht : 0 ≤ Real.arctan (y 2) := by simpa using hm h
    exact mul_nonneg (mul_nonneg h hk) (mul_nonneg c_pos.le (mul_nonneg hf.le ht))
  · have ht : Real.arctan (y 2) ≤ 0 := by simpa using hm (le_of_not_ge h)
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hk)
      (mul_nonpos_of_nonneg_of_nonpos c_pos.le (mul_nonpos_of_nonneg_of_nonpos hf.le ht))

noncomputable def m : ℝ := (volume : Measure E3).real (Metric.ball 0 1)
noncomputable def δ : ℝ := m * c * Real.arctan 1 / 1024

lemma m_pos : 0 < m := by
  apply ENNReal.toReal_pos
  · exact Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr zero_lt_one)
  · exact measure_ball_lt_top.ne

lemma atan_pos : 0 < Real.arctan 1 := by simpa using Real.arctan_strictMono (show (0:ℝ)<1 by norm_num)
lemma delta_pos : 0 < δ := by unfold δ; exact div_pos (mul_pos (mul_pos m_pos c_pos) atan_pos) (by norm_num)

lemma ball_vol (x : E3) (s : ℝ) (hs : 0 < s) : (volume : Measure E3).real (ball x s) = (s/2)^3 * m := by
  unfold ball m Measure.real
  rw [Measure.addHaar_ball_of_pos _ _ (by positivity), dim, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

lemma on_ball {x y : E3} {s R : ℝ} (hx : x 2 = 0) (hxn : ‖x‖ = R)
    (hs : 2 ≤ s) (hsR : s ≤ R) (hy : y ∈ ball x s) :
    c * Real.arctan 1 / (128 * s^3 * R) ≤ g x y := by
  obtain ⟨hl, hu, hn⟩ := geom hx (by linarith) hy
  have hs0 : 0 < s := by linarith
  have hR0 : 0 < R := by linarith
  have hq : Q (x-y) ≤ 4*s^2 := by
    unfold Q
    have hh : ‖x-y‖^2 ≤ (3*s/2)^2 := by gcongr
    nlinarith [sq_nonneg (s-2)]
  have hk : 1 / (32 * s^3) ≤ K (x-y) := by
    rw [K, q_neg_two, PiLp.sub_apply, hx, zero_sub, neg_neg]
    have hq₂ : Q (x-y)^2 ≤ (4*s^2)^2 := pow_le_pow_left₀ (q_pos (x-y)).le hq 2
    calc
      _ = (s/2) * (1 / (4*s^2)^2) := by field_simp; ring
      _ ≤ _ := mul_le_mul (le_of_lt hl) (one_div_le_one_div_of_le (by have := q_pos (x-y); positivity) hq₂) (by positivity) (by linarith)
  have hny : ‖y‖ ≤ R + 3*s/2 := by
    calc
      ‖y‖ = ‖x - (x-y)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
  have hw : 1 / (4*R) ≤ W y := by
    rw [w_eq]
    apply one_div_le_one_div_of_le (Real.sqrt_pos.2 (q_pos _))
    exact (sqrt_one_add_norm_sq_le y).trans (by linarith)
  have ha : Real.arctan 1 ≤ A y := Real.arctan_strictMono.monotone (by linarith)
  have hp : 0 < Real.arctan 1 := atan_pos
  calc
    _ = (1 / (32*s^3)) * (c * ((1 / (4*R)) * Real.arctan 1)) := by field_simp; ring
    _ ≤ _ := by
      change _ ≤ K (x-y) * (c * (W y * A y))
      exact mul_le_mul hk (mul_le_mul_of_nonneg_left (mul_le_mul hw ha hp.le (w_pos y).le) c_pos.le)
        (by have := c_pos; positivity) ((show 0 ≤ 1 / (32*s^3) by positivity).trans hk)

lemma per_ball {x : E3} {s R : ℝ}
    (hx : x 2 = 0) (hxn : ‖x‖ = R) (hs : 2 ≤ s) (hsR : s ≤ R) :
    δ / R ≤ ∫ y in ball x s, g x y := by
  have hs0 : 0 < s := by linarith
  have hR0 : 0 < R := by linarith
  have h := setIntegral_ge_of_const_le_real (s := ball x s) (μ := volume)
    (c := c * Real.arctan 1 / (128*s^3*R)) Metric.isOpen_ball.measurableSet measure_ball_lt_top.ne
    (fun _ hy => on_ball hx hxn hs hsR hy) (g_integrable x).integrableOn
  rw [ball_vol _ _ hs0] at h
  convert h using 1
  unfold δ
  field_simp
  ring

noncomputable def scale (i : ℕ) : ℝ := 4 ^ (i+1)
lemma scale_pos (i : ℕ) : 0 < scale i := by unfold scale; positivity
lemma scale_ge (i : ℕ) : 2 ≤ scale i := by
  unfold scale
  calc
    (2:ℝ) ≤ 4^(1:ℕ) := by norm_num
    _ ≤ 4^(i+1) := pow_le_pow_right₀ (by norm_num) (by omega)

lemma scale_sep {i j : ℕ} (hij : i < j) : 4 * scale i ≤ scale j := by
  unfold scale
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma balls_disj {x : E3} (hx : x 2 = 0) : Pairwise (fun i j => Disjoint (ball x (scale i)) (ball x (scale j))) := by
  intro i j hij
  suffices h : ∀ i j : ℕ, i < j → Disjoint (ball x (scale i)) (ball x (scale j)) by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h i j hlt
    · exact (h j i hgt).symm
  intro p q hpq
  rw [Set.disjoint_left]
  intro y hpy hqy
  have h₁ := (geom hx (scale_pos p).le hpy).2.1
  have h₂ := (geom hx (scale_pos q).le hqy).1
  linarith [scale_sep hpq, scale_pos p]

lemma growth (N : ℕ) : (N : ℝ)*δ / scale N ≤ T (scale N • E 0) := by
  classical
  let x := scale N • E 0
  have hx : x 2 = 0 := by simp [x, PiLp.smul_apply, E_apply]
  have hn : ‖x‖ = scale N := by simp [x, norm_smul, E_norm, abs_of_pos (scale_pos N)]
  let b (i : ℕ) := ball x (scale i)
  have hm (i : ℕ) : MeasurableSet (b i) := Metric.isOpen_ball.measurableSet
  have hd : (↑(Finset.range N) : Set ℕ).Pairwise (fun i j => Disjoint (b i) (b j)) := fun _ _ _ _ hij => balls_disj hx hij
  calc
    _ = ∑ i ∈ Finset.range N, δ / scale N := by simp [div_eq_mul_inv, mul_assoc]
    _ ≤ ∑ i ∈ Finset.range N, ∫ y in b i, g x y := by
      apply Finset.sum_le_sum
      intro i hi'
      have hil := Finset.mem_range.mp hi'
      exact per_ball hx hn (scale_ge i) (by linarith [scale_sep hil, scale_pos i])
    _ = ∫ y in ⋃ i ∈ Finset.range N, b i, g x y :=
      (integral_biUnion_finset _ (fun i _ => hm i) hd (fun _ _ => (g_integrable x).integrableOn)).symm
    _ ≤ _ := setIntegral_le_integral (g_integrable x) (ae_of_all _ (g_nonneg hx))

lemma unbounded (C : ℝ) (hC : 0 < C) : ∃ x, C / (1 + horizontalRadius x) < |T x| := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C/δ)
  let x := scale N • E 0
  have hr : horizontalRadius x = scale N := by
    unfold horizontalRadius
    simp [x, PiLp.smul_apply, E_apply, Real.sqrt_sq, (scale_pos N).le]
  refine ⟨x, ?_⟩
  rw [hr]
  have hp := scale_pos N
  have hn : C < (N : ℝ)*δ := (div_lt_iff₀ delta_pos).mp hN
  calc
    _ ≤ C / scale N := by gcongr; linarith
    _ < (N : ℝ)*δ / scale N := div_lt_div_of_pos_right hn hp
    _ ≤ T x := growth N
    _ ≤ _ := le_abs_self _

end Sharp645

open Sharp645 in
theorem OMA.solution : type_of% @OMA.S_mo_355645.main := by
  exact ⟨1, 1, K, f, T, by norm_num, by norm_num, by norm_num, by norm_num,
    kernel, f_smooth, by simpa using f_size, by simpa using f_deriv, pv, by simpa using unbounded⟩