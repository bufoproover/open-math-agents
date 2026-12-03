import OMAStatements.S_mo_419683

open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace Packet
abbrev E := EuclideanSpace ℝ (Fin 5)

noncomputable def cut : ContDiffBump (0 : E) := ⟨1, 3/2, by norm_num, by norm_num⟩
lemma cut_one (x : E) (hx : x ∈ Metric.ball 0 1) : cut x = 1 := by
  exact cut.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
lemma cut_supp : tsupport (⇑cut : E → ℝ) ⊆ Metric.ball 0 2 := by
  rw [cut.tsupport_eq]
  exact Metric.closedBall_subset_ball (by norm_num [cut])
lemma cut_le (x : E) : |cut x| ≤ 1 := by
  rw [abs_of_nonneg cut.nonneg]
  exact cut.le_one
noncomputable def ph (a : ℝ) : ℂ := Complex.exp (↑a * Complex.I)
lemma ph_add (a b : ℝ) : ph (a + b) = ph a * ph b := by
  simp [ph, add_mul, Complex.exp_add]
@[simp] lemma norm_ph (a : ℝ) : ‖ph a‖ = 1 := by
  simp [ph, Complex.norm_exp, Complex.mul_re]
lemma cont_ph : Continuous ph := by unfold ph; fun_prop
noncomputable def g (a : ℝ) (x : E) : ℝ := Real.exp (-a * ‖x‖ ^ 2)
lemma cont_g (a : ℝ) : Continuous (g a) := by unfold g; fun_prop
lemma int_g {a : ℝ} (ha : 0 < a) : Integrable (g a) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (a : ℂ)) (by simpa using ha) 0 (0 : E)).norm
  change Integrable (fun x : E => Real.exp (-a * ‖x‖ ^ 2))
  simpa [Complex.norm_exp, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg] using h
lemma g_split (a : ℝ) (x : E) : g a x = g (a / 2) x * g (a / 2) x := by
  unfold g
  rw [← Real.exp_add]
  congr 1
  ring
lemma g_le {a : ℝ} (ha : 0 ≤ a) (x : E) : g a x ≤ 1 := by
  unfold g
  exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha (sq_nonneg ‖x‖)])
lemma g_pos (a : ℝ) (x : E) : 0 < g a x := Real.exp_pos _
lemma g_pow {a : ℝ} (ha : 0 < a) (k : ℕ) (x : E) : ‖x‖ ^ (2 * k) * g a x ≤ (k.factorial : ℝ) / a ^ k := by
  have hp := Real.pow_div_factorial_le_exp (a * ‖x‖ ^ 2) (by positivity) k
  have hf : 0 < (k.factorial : ℝ) := by positivity
  have h := (div_le_iff₀ hf).mp hp
  apply (le_div_iff₀ (pow_pos ha k)).mpr
  calc
    ‖x‖ ^ (2 * k) * g a x * a ^ k = (a * ‖x‖ ^ 2) ^ k * (Real.exp (a * ‖x‖ ^ 2))⁻¹ := by
      rw [g, show -a * ‖x‖ ^ 2 = -(a * ‖x‖ ^ 2) from neg_mul _ _, Real.exp_neg, mul_pow, pow_mul]
      ring
    _ ≤ Real.exp (a * ‖x‖ ^ 2) * (k.factorial : ℝ) * (Real.exp (a * ‖x‖ ^ 2))⁻¹ :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by field_simp
lemma gauss_probe (z : E) : (∫ u : E, (g Real.pi u : ℂ) * ph (2 * Real.pi * inner ℝ z u)) = g Real.pi z := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) (2 * (Real.pi : ℂ) * Complex.I) z
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he : (2 * (Real.pi : ℂ) * Complex.I) ^ 2 * (‖z‖ : ℂ) ^ 2 / (4 * (Real.pi : ℂ)) = -(Real.pi : ℂ) * (‖z‖ : ℂ) ^ 2 := by
    rw [mul_pow, Complex.I_sq]
    field_simp
    ring
  rw [he, div_self hπ, Complex.one_cpow, one_mul] at h
  simp only [g, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
  rw [← h]
  apply integral_congr_ae
  filter_upwards [] with u
  simp only [ph, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_add]
  congr 2
  ring

noncomputable def amp (N : ℝ) (x : E) : ℝ := cut (N⁻¹ • x) / (1 + ‖x‖ ^ 2)
lemma cont_amp (N : ℝ) : Continuous (amp N) := by
  have hc : Continuous (⇑cut : E → ℝ) := cut.continuous
  unfold amp
  exact (hc.comp (by fun_prop)).div (by fun_prop) (fun x => by positivity)
lemma amp_le (N : ℝ) (x : E) : ‖amp N x‖ ≤ ‖cut (N⁻¹ • x)‖ := by
  rw [amp, norm_div, Real.norm_eq_abs (1 + ‖x‖ ^ 2), abs_of_nonneg (by positivity)]
  exact div_le_self (norm_nonneg _) (by linarith [sq_nonneg ‖x‖])
lemma int_cut {N : ℝ} (hN : 0 < N) : Integrable (fun x : E => cut (N⁻¹ • x)) := by
  have hc : Continuous (fun x : E => cut (N⁻¹ • x)) := cut.continuous.comp (by fun_prop)
  apply hc.integrable_of_hasCompactSupport
  apply (isCompact_closedBall (0 : E) (2 * N)).of_isClosed_subset (isClosed_tsupport _)
  unfold tsupport
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hh := cut_supp (subset_tsupport _ hx)
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN)] at hh
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_lt ((div_lt_iff₀ hN).mp (by simpa [div_eq_mul_inv, mul_comm] using hh))
lemma norm_cut_int {N : ℝ} (hN : 0 < N) : (∫ x : E, ‖cut (N⁻¹ • x)‖) = N ^ 5 * ∫ x : E, ‖cut x‖ := by
  simpa [E, EuclideanSpace, abs_of_pos hN, abs_pow, smul_eq_mul] using
    (volume : Measure E).integral_comp_inv_smul (fun x : E => ‖cut x‖) N

noncomputable def ker (n : ℝ) (v x : E) : ℂ := ph (2 * Real.pi * inner ℝ v x - Real.pi / n ^ 2 * ‖x‖ ^ 2) * (amp (2 * n ^ 2) x : ℂ)
noncomputable def J (n : ℝ) (v : E) : ℂ := ∫ x : E, ker n v x
noncomputable def probe (e : E) (n : ℝ) (u : E) : ℂ := (g Real.pi u : ℂ) * ph (-(2 * Real.pi * inner ℝ (n • e) u))
noncomputable def F (e : E) (n : ℝ) : ℂ := ∫ u : E, probe e n u * J n (e + n⁻¹ • u)

lemma ker_swap (e : E) (n : ℝ) (u x : E) :
    probe e n u * ker n (e + n⁻¹ • u) x = ((g Real.pi u : ℂ) * ph (2 * Real.pi * inner ℝ (n⁻¹ • x - n • e) u)) * ker n e x := by
  have h : -(2 * Real.pi * inner ℝ (n • e) u) + (2 * Real.pi * inner ℝ (e + n⁻¹ • u) x - Real.pi / n ^ 2 * ‖x‖ ^ 2) =
      2 * Real.pi * inner ℝ (n⁻¹ • x - n • e) u + (2 * Real.pi * inner ℝ e x - Real.pi / n ^ 2 * ‖x‖ ^ 2) := by
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_comm u x]
    ring
  unfold probe ker
  rw [mul_assoc (↑(g Real.pi u) : ℂ), ← mul_assoc (ph _), ← ph_add, h, ph_add]
  ring

lemma int_joint (e : E) {n : ℝ} (hn : 0 < n) :
    Integrable (Function.uncurry (fun u x : E => probe e n u * ker n (e + n⁻¹ • u) x)) ((volume : Measure E).prod volume) := by
  apply Integrable.mono' ((int_g Real.pi_pos).mul_prod (int_cut (show 0 < 2 * n ^ 2 by positivity)).norm)
  · have hh : Continuous (Function.uncurry (fun u x : E => probe e n u * ker n (e + n⁻¹ • u) x)) := by
      simp only [probe, ker]
      have hg := cont_g Real.pi
      have hp := cont_ph
      have ha := cont_amp (2 * n ^ 2)
      fun_prop
    exact hh.aestronglyMeasurable
  · filter_upwards [] with p
    simp only [Function.uncurry, ker, probe, norm_mul, Complex.norm_real, norm_ph, mul_one, one_mul, g, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (amp_le _ _) (Real.exp_pos _).le

lemma F_formula (e : E) {n : ℝ} (hn : 0 < n) : F e n = ∫ x : E, (g Real.pi (n⁻¹ • x - n • e) : ℂ) * ker n e x := by
  unfold F J
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (int_joint e hn)]
  simp_rw [ker_swap, integral_mul_const, gauss_probe]

lemma J_eq (n : ℝ) (v : E) : J n v = OMA.S_mo_419683.oscillatoryIntegral 1 cut v (Real.pi / n ^ 2) (2 * n ^ 2) := by
  unfold J OMA.S_mo_419683.oscillatoryIntegral
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ker, sub_eq_add_neg, ph_add, show Real.rpow (1 + ‖x‖ ^ 2) 1 = 1 + ‖x‖ ^ 2 from Real.rpow_one _]
  simp only [ph, amp, Complex.ofReal_div, mul_div_assoc]

lemma J_bound {n : ℝ} (hn : 0 < n) (v : E) : ‖J n v‖ ≤ (2 * n ^ 2) ^ 5 * ∫ x : E, ‖cut x‖ := by
  unfold J
  refine (norm_integral_le_of_norm_le (int_cut (show 0 < 2 * n ^ 2 by positivity)).norm ?_).trans_eq (norm_cut_int (by positivity))
  filter_upwards [] with x
  simpa only [ker, norm_mul, norm_ph, Complex.norm_real, one_mul] using amp_le (2 * n ^ 2) x

noncomputable def B (e : E) (t : ℝ) (y : E) : ℝ := cut ((1/2 : ℝ) • (e + t • y)) / (t ^ 4 + ‖e + t • y‖ ^ 2)
noncomputable def L (y : E) : ℂ := (g Real.pi y : ℂ) * ph (-Real.pi * ‖y‖ ^ 2)
noncomputable def Res (e : E) (n : ℝ) : ℂ := ∫ y : E, L y * (B e n⁻¹ y : ℂ)
lemma shift_phase (e y : E) (he : ‖e‖ = 1) {n : ℝ} (hn : 0 < n) :
    2 * Real.pi * inner ℝ e (n ^ 2 • e + n • y) - Real.pi / n ^ 2 * ‖n ^ 2 • e + n • y‖ ^ 2 = Real.pi * n ^ 2 + (-Real.pi * ‖y‖ ^ 2) := by
  rw [norm_add_sq_real]
  simp only [inner_add_right, real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos hn, abs_of_pos (pow_pos hn 2), he]
  field_simp
  ring
lemma shift_g (e y : E) {n : ℝ} (hn : 0 < n) : n⁻¹ • (n ^ 2 • e + n • y) - n • e = y := by
  rw [smul_add, smul_smul, smul_smul]
  have h₁ : n⁻¹ * n ^ 2 = n := by field_simp
  simp [h₁, hn.ne']
lemma amp_shift (e y : E) {n : ℝ} (hn : 0 < n) :
    amp (2 * n ^ 2) (n ^ 2 • e + n • y) = n⁻¹ ^ 4 * B e n⁻¹ y := by
  have hx : n ^ 2 • e + n • y = n ^ 2 • (e + n⁻¹ • y) := by
    rw [smul_add, smul_smul]
    congr 1
    have hh : n ^ 2 * n⁻¹ = n := by field_simp
    rw [hh]
  rw [hx, amp, B, smul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hn 2)]
  have hh : (2 * n ^ 2)⁻¹ * n ^ 2 = 1 / 2 := by field_simp
  rw [hh]
  have hd : 0 < n⁻¹ ^ 4 + ‖e + n⁻¹ • y‖ ^ 2 := by positivity
  field_simp

lemma scale_formula (e : E) (he : ‖e‖ = 1) {n : ℝ} (hn : 0 < n) :
    F e n = (n : ℂ) * (ph (Real.pi * n ^ 2) * Res e n) := by
  rw [F_formula e hn]
  let f : E → ℂ := fun x => (g Real.pi (n⁻¹ • x - n • e) : ℂ) * ker n e x
  change (∫ x, f x) = _
  have scale := (volume : Measure E).integral_comp_smul_of_nonneg (fun x => f (x + n ^ 2 • e)) n (hR := hn.le)
  rw [integral_add_right_eq_self f (n ^ 2 • e)] at scale
  have hscale : (∫ y : E, f (n • y + n ^ 2 • e)) = ((n : ℂ) ^ 5)⁻¹ * (∫ x, f x) := by
    simpa [E, EuclideanSpace, Complex.real_smul] using scale
  have hp (y : E) : f (n • y + n ^ 2 • e) =
      (((n : ℂ)⁻¹) ^ 4 * ph (Real.pi * n ^ 2)) * (L y * (B e n⁻¹ y : ℂ)) := by
    unfold f ker L
    rw [add_comm (n • y), shift_g e y hn, shift_phase e y he hn, ph_add, amp_shift e y hn]
    push_cast
    ring
  simp_rw [hp, integral_const_mul] at hscale
  change (((n : ℂ)⁻¹) ^ 4 * ph (Real.pi * n ^ 2)) * Res e n = _ at hscale
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  linear_combination (norm := field_simp <;> ring) -(n : ℂ)^5 * hscale

lemma B_bound (e y : E) (he : ‖e‖ = 1) {t : ℝ} (ht : 0 < t) : |B e t y| ≤ 4 + 16 * ‖y‖ ^ 4 := by
  have hd : 0 < t ^ 4 + ‖e + t • y‖ ^ 2 := by positivity
  rw [B, abs_div, abs_of_pos hd]
  refine (div_le_div_of_nonneg_right (cut_le _) hd.le).trans ?_
  by_cases h : 1 / 2 ≤ ‖e + t • y‖
  · apply (div_le_iff₀ hd).mpr
    have h₁ : (1/2 : ℝ) ^ 2 ≤ ‖e + t • y‖ ^ 2 := by gcongr <;> norm_num
    have h₂ : 1 ≤ 4 * (t ^ 4 + ‖e + t • y‖ ^ 2) := by nlinarith [pow_nonneg ht.le 4]
    exact h₂.trans (mul_le_mul_of_nonneg_right (by nlinarith [pow_nonneg (norm_nonneg y) 4]) hd.le)
  · have hh := norm_sub_le (e + t • y) (t • y)
    rw [add_sub_cancel_right, he, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hh
    have h₁ : (1/2 : ℝ) ^ 4 ≤ (t * ‖y‖) ^ 4 := by gcongr; linarith
    have h₂ : 1 ≤ 16 * ‖y‖ ^ 4 * t ^ 4 := by rw [mul_pow] at h₁; nlinarith
    apply (div_le_iff₀ hd).mpr
    refine h₂.trans ?_
    calc
      16 * ‖y‖ ^ 4 * t ^ 4 ≤ (4 + 16 * ‖y‖ ^ 4) * t ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)

lemma B_lim (e y : E) (he : ‖e‖ = 1) : Tendsto (fun n : ℝ => B e n⁻¹ y) atTop (𝓝 1) := by
  have hC : Continuous (⇑cut : E → ℝ) := cut.continuous
  have hc : ContinuousAt (fun t : ℝ => B e t y) 0 := by
    unfold B
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp [he]
  have h0 : B e 0 y = 1 := by
    have hball : (1/2 : ℝ) • e ∈ Metric.ball 0 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, he, Real.norm_eq_abs]
      norm_num
    simp only [B, zero_smul, add_zero, zero_pow (by omega : (4 : ℕ) ≠ 0), zero_add, he, one_pow, div_one]
    exact cut_one _ hball
  rw [ContinuousAt, h0] at hc
  exact hc.comp tendsto_inv_atTop_zero

lemma res_lim (e : E) (he : ‖e‖ = 1) : Tendsto (Res e) atTop (𝓝 (∫ y : E, L y)) := by
  let a : ℝ := Real.pi / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : Continuous (⇑cut : E → ℝ) := cut.continuous
  unfold Res
  apply tendsto_integral_filter_of_dominated_convergence (fun y : E => (4 + 16 * (2 / a ^ 2)) * g a y)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    have hp := cont_ph
    have hg := cont_g Real.pi
    have hB : Continuous (B e n⁻¹) := by
      unfold B
      exact (hc.comp (by fun_prop)).div (by fun_prop) (fun y => by positivity)
    exact (show Continuous (fun y : E => L y * (B e n⁻¹ y : ℂ)) by unfold L; fun_prop).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    filter_upwards [] with y
    simp only [L, norm_mul, Complex.norm_real, norm_ph, mul_one, Real.norm_eq_abs, abs_of_pos (g_pos _ _)]
    calc
      g Real.pi y * |B e n⁻¹ y| ≤ g Real.pi y * (4 + 16 * ‖y‖ ^ 4) :=
        mul_le_mul_of_nonneg_left (B_bound e y he (inv_pos.mpr hn)) (g_pos _ _).le
      _ = (4 * g a y + 16 * (‖y‖ ^ 4 * g a y)) * g a y := by rw [g_split]; change g a y * g a y * _ = _; ring
      _ ≤ _ := by
        have hp := g_pow ha 2 y
        norm_num at hp
        have h4 : 4 * g a y ≤ 4 := by linarith [g_le ha.le y]
        exact mul_le_mul_of_nonneg_right
          (add_le_add h4 (mul_le_mul_of_nonneg_left hp (by norm_num))) (g_pos _ _).le
  · exact (int_g ha).const_mul _
  · filter_upwards [] with y
    have hB : Tendsto (fun n : ℝ => (B e n⁻¹ y : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (B_lim e y he)
    simpa only [Complex.ofReal_one, mul_one] using (tendsto_const_nhds (x := L y)).mul hB

lemma int_L_ne : (∫ y : E, L y) ≠ 0 := by
  let b : ℂ := Real.pi + Real.pi * Complex.I
  have hb : 0 < b.re := by simpa [b, Complex.mul_re] using Real.pi_pos
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb 0 (0 : E)
  have hL (y : E) : L y = Complex.exp (-b * (‖y‖ : ℂ) ^ 2 + 0 * ↑(inner ℝ (0 : E) y)) := by
    simp only [L, g, ph, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, zero_mul, add_zero, ← Complex.exp_add, b]
    congr 1
    ring
  simp_rw [hL]
  rw [h]
  apply mul_ne_zero _ (Complex.exp_ne_zero _)
  apply Complex.cpow_ne_zero_iff.mpr
  left
  apply div_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  intro hzero
  simp [hzero] at hb

lemma F_bound (e : E) (he : ‖e‖ = 1) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ᶠ n : ℝ in atTop, ∀ v : E, 1 / 2 ≤ ‖v‖ → ‖v‖ ≤ 2 → ‖J n v‖ ≤ K) :
      ∃ M : ℝ, ∀ᶠ n : ℝ in atTop, ‖F e n‖ ≤ M := by
  let a : ℝ := Real.pi / 2
  let A : ℝ := ∫ x : E, ‖cut x‖
  let D : ℝ := 2 ^ 15 * A * (120 / a ^ 5)
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : 0 ≤ A := integral_nonneg fun x => norm_nonneg _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨(K + D) * ∫ u : E, g a u, ?_⟩
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with n hn hnpos
  unfold F
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((int_g ha).const_mul (K + D))
  filter_upwards [] with u
  simp only [probe, norm_mul, Complex.norm_real, norm_ph, mul_one, Real.norm_eq_abs, abs_of_pos (g_pos _ _)]
  by_cases hu : ‖u‖ ≤ n / 2
  · have hnorm : ‖n⁻¹ • u‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnpos), ← div_eq_inv_mul]
      exact (div_le_iff₀ hnpos).mpr (by linarith)
    have hv1 : 1 / 2 ≤ ‖e + n⁻¹ • u‖ := by
      have hh := norm_sub_le (e + n⁻¹ • u) (n⁻¹ • u)
      rw [add_sub_cancel_right, he] at hh
      linarith
    have hv2 : ‖e + n⁻¹ • u‖ ≤ 2 := by linarith [norm_add_le e (n⁻¹ • u)]
    rw [g_split]
    calc
      g a u * g a u * ‖J n (e + n⁻¹ • u)‖ ≤ g a u * g a u * K :=
        mul_le_mul_of_nonneg_left (hn _ hv1 hv2) (mul_nonneg (g_pos _ _).le (g_pos _ _).le)
      _ = (g a u * K) * g a u := by ring
      _ ≤ (K + D) * g a u := by
        apply mul_le_mul_of_nonneg_right _ (g_pos _ _).le
        linarith [mul_le_mul_of_nonneg_right (g_le ha.le u) hK]
  · have hpow : n ^ 10 ≤ (2 * ‖u‖) ^ 10 := by gcongr; linarith
    have hj : ‖J n (e + n⁻¹ • u)‖ ≤ 2 ^ 15 * A * ‖u‖ ^ 10 := by
      refine (J_bound hnpos _).trans ?_
      change (2 * n ^ 2) ^ 5 * A ≤ _
      rw [mul_pow] at hpow
      nlinarith [mul_le_mul_of_nonneg_left hpow hA]
    rw [g_split]
    calc
      g a u * g a u * ‖J n (e + n⁻¹ • u)‖ ≤ g a u * g a u * (2 ^ 15 * A * ‖u‖ ^ 10) :=
        mul_le_mul_of_nonneg_left hj (mul_nonneg (g_pos _ _).le (g_pos _ _).le)
      _ = (2 ^ 15 * A * (‖u‖ ^ 10 * g a u)) * g a u := by ring
      _ ≤ D * g a u := by
        have hh := g_pow ha 5 u
        norm_num at hh
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (g_pos _ _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (g_pos _ _).le
end Packet

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419683.main) := by
  open Packet in
  intro h
  let e : E := PiLp.single 2 (0 : Fin 5) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  obtain ⟨m, C, N₀, hC, hN₀, hb⟩ := h 5 (by norm_num) 1 (by norm_num) cut cut.contDiff cut_one cut_supp 2 (by norm_num)
  have hc : ContinuousOn (fun r : ℝ => C / Real.rpow r m) (Icc (1 / 2) 2) := by
    apply continuousOn_const.div
    · intro r hr
      exact (Real.continuousAt_rpow_const r m (Or.inl (show r ≠ 0 by linarith [hr.1]))).continuousWithinAt
    · intro r hr
      exact (Real.rpow_pos_of_pos (show 0 < r by linarith [hr.1]) _).ne'
  obtain ⟨r, hr, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨1, by norm_num⟩ hc
  let K := C / Real.rpow r m
  have hK : 0 ≤ K := div_nonneg hC.le (Real.rpow_nonneg (by linarith [hr.1]) _)
  have hJ : ∀ᶠ n : ℝ in atTop, ∀ v : E, 1 / 2 ≤ ‖v‖ → ‖v‖ ≤ 2 → ‖J n v‖ ≤ K := by
    filter_upwards [eventually_ge_atTop (max 1 (max Real.pi N₀))] with n hn
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    have hπ : Real.pi ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hN : N₀ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hn2 : n ≤ n ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ n by linarith) (show 0 ≤ n - 1 by linarith)]
    have hw : |Real.pi / n ^ 2| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    intro v hv1 hv2
    have hv : v ≠ 0 := by rintro rfl; norm_num at hv1
    rw [J_eq]
    exact (hb v _ _ hv hv2 hw (by linarith)).trans (hm (show ‖v‖ ∈ Icc (1 / 2) 2 from ⟨hv1, hv2⟩))
  obtain ⟨M, hM⟩ := F_bound e he K hK hJ
  let l : ℂ := ∫ y : E, L y
  have hll : 0 < ‖l‖ := norm_pos_iff.mpr int_L_ne
  have hlow := (res_lim e he).norm.eventually (eventually_gt_nhds (show ‖l‖ / 2 < ‖l‖ by linarith))
  have hh : ∀ᶠ n : ℝ in atTop, False := by
    filter_upwards [hM, hlow, eventually_gt_atTop (max 0 (M / (‖l‖ / 2)))] with n hn hres hnlarge
    have hnpos : 0 < n := (le_max_left _ _).trans_lt hnlarge
    have hlt : M < n * (‖l‖ / 2) := (div_lt_iff₀ (by positivity)).mp ((le_max_right _ _).trans_lt hnlarge)
    rw [scale_formula e he hnpos, norm_mul, norm_mul, norm_ph, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnpos] at hn
    exact (not_lt_of_ge hn) (hlt.trans (mul_lt_mul_of_pos_left hres hnpos))
  exact hh.exists.choose_spec
