import OMAStatements.S_mo_232186

open Complex MeasureTheory Set Filter
open scoped Topology ComplexConjugate Interval
namespace Hankel232

noncomputable def v (q : ℝ) : ℂ := 1 - (q : ℂ) * I
noncomputable def w (q r : ℝ) : ℂ := 1 - (r : ℂ) * v q
noncomputable def f (t : ℝ) (s z : ℂ) : ℂ := exp ((t : ℂ) * z) * z ^ (-s)
noncomputable def A (t : ℝ) (s : ℂ) (q r : ℝ) : ℂ := f t s (w q r) * v q
noncomputable def J (t : ℝ) (s : ℂ) (q : ℝ) : ℂ := ∫ r in Ioi (0 : ℝ), A t s q r
noncomputable def D (t : ℝ) (s : ℂ) (q r : ℝ) : ℂ := A t s q r * (- log (w q r))
noncomputable def H (t : ℝ) (s : ℂ) := (2 * (Real.pi : ℂ) * I) * exp (log (t : ℂ) * (s - 1)) * (Gamma s)⁻¹
noncomputable def E (t : ℝ) (n : ℕ) (r : ℝ) := Real.exp (t * (1-r)) * (1+2*r)^n
noncomputable def C (b : ℝ) (n : ℕ) : ℝ := Real.exp (Real.pi * b) * 2^n

@[simp] lemma re_w (q r : ℝ) : (w q r).re = 1-r := by simp [w, v, mul_re, mul_im]
@[simp] lemma im_w (q r : ℝ) : (w q r).im = r*q := by simp [w, v, mul_re, mul_im]
lemma w_slit {q r : ℝ} (hq : q ≠ 0) (hr : 0 ≤ r) : w q r ∈ slitPlane := by
  rw [mem_slitPlane_iff, re_w, im_w]
  rcases hr.eq_or_lt with h | h
  · left; linarith
  · exact Or.inr (mul_ne_zero h.ne' hq)
lemma norm_v {q : ℝ} (hq : |q| ≤ 1) : ‖v q‖ ≤ 2 := by
  calc
    ‖v q‖ ≤ ‖(1 : ℂ)‖ + ‖(q : ℂ) * I‖ := norm_sub_le _ _
    _ ≤ 2 := by simp; linarith
lemma norm_w {q r : ℝ} (hq : |q| ≤ 1) (hr : 0 ≤ r) : ‖w q r‖ ≤ 1+2*r := by
  calc
    ‖w q r‖ ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) * v q‖ := norm_sub_le _ _
    _ ≤ 1+2*r := by
      rw [norm_one, norm_mul, Complex.norm_of_nonneg hr, mul_comm 2 r]
      linarith [mul_le_mul_of_nonneg_left (norm_v hq) hr]
lemma norm_w_lower {q : ℝ} (hq : |q| = 1) (r : ℝ) : 1/2 ≤ ‖w q r‖ := by
  have h1 : |1-r| ≤ ‖w q r‖ := by simpa using abs_re_le_norm (w q r)
  have h2 : |r| ≤ ‖w q r‖ := by simpa [abs_mul, hq] using abs_im_le_norm (w q r)
  linarith [le_abs_self (1-r), le_abs_self r]
lemma E_lim {t : ℝ} (ht : 0 < t) (n : ℕ) : Tendsto (E t n) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) t ht
  have h' : Tendsto (fun r : ℝ => Real.exp t * 3^n * (r ^ (n : ℝ) * Real.exp (-t*r))) atTop (𝓝 0) := by
    simpa using h.const_mul (Real.exp t * 3^n)
  refine squeeze_zero' ?_ ?_ h'
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    unfold E; positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [Real.rpow_natCast, E, show t*(1-r) = t + -t*r by ring, Real.exp_add]
    calc
      Real.exp t * Real.exp (-t*r) * (1+2*r)^n ≤ Real.exp t * Real.exp (-t*r) * (3*r)^n := by
        gcongr <;> linarith
      _ = _ := by rw [mul_pow]; ring
lemma E_int {t : ℝ} (ht : 0 < t) (n : ℕ) : IntegrableOn (E t n) (Ioi 0) := by
  refine integrable_of_isBigO_exp_neg (show 0 < t/2 by positivity) (by unfold E; fun_prop) ?_
  refine Asymptotics.isBigO_iff.mpr ⟨Real.exp (t/2), ?_⟩
  have h := (E_lim (show 0 < t/2 by positivity) n).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with r h₁ hr
  have he : E t n r = Real.exp (t/2) * Real.exp (-(t/2)*r) * E (t/2) n r := by
    unfold E
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  rw [he, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_mul,
    abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)), abs_of_nonneg (show 0 ≤ E (t/2) n r by unfold E; positivity)]
  exact mul_le_of_le_one_right (by positivity) h₁.le
lemma pow_bound {a z : ℂ} {L : ℝ} {n : ℕ} (hL : 1 ≤ L)
    (hu : ‖z‖ ≤ L) (ha : |a.re| ≤ n) (hl : 1/2 ≤ ‖z‖ ∨ 0 < a.re) :
    ‖z ^ a‖ ≤ C |a.im| n * L^n := by
  by_cases hz : z = 0
  · subst z
    have ha0 : a ≠ 0 := by rintro rfl; norm_num at hl
    rw [zero_cpow ha0, norm_zero]; unfold C; positivity
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hb : Real.log ‖z‖ * a.re ≤ Real.log (2*L) * n := by
    by_cases hh : 1 ≤ ‖z‖
    · calc
        _ ≤ Real.log ‖z‖ * n := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ha) (Real.log_nonneg hh)
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.log_le_log hp (by linarith)) (by positivity)
    · have hd : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hp.le (le_of_not_ge hh)
      rcases hl with hl | hl
      · have he : -Real.log ‖z‖ ≤ Real.log (2*L) := by
          rw [← Real.log_inv]
          apply Real.log_le_log (by positivity)
          have hi : (‖z‖)⁻¹ ≤ 2 := (inv_le_comm₀ hp (by norm_num)).mpr (by norm_num; linarith)
          linarith
        calc
          _ = (-Real.log ‖z‖) * (-a.re) := by ring
          _ ≤ (-Real.log ‖z‖) * n := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ha) (by linarith)
          _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)
      · exact (mul_nonpos_of_nonpos_of_nonneg hd hl.le).trans (mul_nonneg (Real.log_nonneg (by linarith)) (by positivity))
  have harg : -(arg z * a.im) ≤ Real.pi * |a.im| := by
    calc
      _ ≤ |arg z * a.im| := neg_le_abs _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_arg_le_pi _) (abs_nonneg _)
  rw [cpow_def_of_ne_zero hz, norm_exp, mul_re, log_re, log_im]
  calc
    _ ≤ Real.exp (Real.pi * |a.im| + Real.log (2*L)*n) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by
      rw [C, Real.exp_add, mul_comm (Real.log _) _, Real.exp_nat_mul, Real.exp_log (by linarith : 0 < 2*L), mul_pow]
      ring
lemma log_bound {z : ℂ} {L : ℝ} (hL : 1 ≤ L) (hu : ‖z‖ ≤ L) (hl : 1/2 ≤ ‖z‖) :
    ‖log z‖ ≤ (2+Real.pi)*L := by
  have hp : 0 < ‖z‖ := by linarith
  have hi : -Real.log ‖z‖ ≤ 2 := by
    rw [← Real.log_inv]
    exact (Real.log_le_self (by positivity)).trans ((inv_le_comm₀ hp (by norm_num)).mpr (by norm_num; linarith))
  have h : |Real.log ‖z‖| ≤ 2*L := by
    apply abs_le.mpr
    constructor
    · linarith
    · linarith [Real.log_le_self (norm_nonneg z)]
  unfold Complex.log
  calc
    _ ≤ ‖(Real.log ‖z‖ : ℂ)‖ + ‖(arg z : ℂ) * I‖ := norm_add_le _ _
    _ ≤ _ := by
      simp only [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
      nlinarith [abs_arg_le_pi z, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hL)]
lemma f_bound {t q r b : ℝ} {s : ℂ} {n : ℕ} (hq : |q| ≤ 1) (hr : 0 ≤ r) (hn : |s.re| ≤ n)
    (hb : |s.im| ≤ b) (hl : 1/2 ≤ ‖w q r‖ ∨ s.re < 0) : ‖f t s (w q r)‖ ≤ C b n * E t n r := by
  have hp := pow_bound (z := w q r) (a := -s) (n := n) (by linarith : 1 ≤ 1+2*r)
    (norm_w hq hr) (by simpa using hn) (by simpa using hl)
  have hc : C |s.im| n ≤ C b n := by unfold C; gcongr
  simp only [neg_im, abs_neg] at hp
  rw [f, norm_mul, norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, re_w, E]
  calc
    _ ≤ Real.exp (t * (1-r)) * (C |s.im| n * (1+2*r)^n) := by gcongr
    _ ≤ _ := by rw [← mul_left_comm]; gcongr
lemma A_bound {t q r b : ℝ} {s : ℂ} {n : ℕ} (hq : |q| ≤ 1) (hr : 0 ≤ r) (hn : |s.re| ≤ n)
    (hb : |s.im| ≤ b) (hl : 1/2 ≤ ‖w q r‖ ∨ s.re < 0) : ‖A t s q r‖ ≤ (2*C b n) * E t n r := by
  rw [A, norm_mul, show 2*C b n * E t n r = (C b n * E t n r) * 2 by ring]
  exact mul_le_mul (f_bound hq hr hn hb hl) (norm_v hq) (norm_nonneg _) (by unfold C E; positivity)
lemma D_bound {t q r b : ℝ} {s : ℂ} {n : ℕ} (hq : |q| = 1) (hr : 0 ≤ r) (hn : |s.re| ≤ n)
    (hb : |s.im| ≤ b) : ‖D t s q r‖ ≤ (2*C b n*(2+Real.pi)) * E t (n+1) r := by
  have ha := A_bound (t := t) hq.le hr hn hb (Or.inl (norm_w_lower hq r))
  have hl := log_bound (by linarith : 1 ≤ 1+2*r) (norm_w hq.le hr) (norm_w_lower hq r)
  rw [D, norm_mul, norm_neg]
  calc
    _ ≤ ((2*C b n) * E t n r) * ((2+Real.pi)*(1+2*r)) := by
      apply mul_le_mul ha hl (norm_nonneg _)
      unfold C E; positivity
    _ = _ := by unfold E; rw [pow_succ]; ring
lemma f_cont {t : ℝ} {s z : ℂ} (hz : z ∈ slitPlane) : ContinuousAt (f t s) z := by
  exact (by fun_prop : ContinuousAt (fun z : ℂ => exp ((t : ℂ) * z)) z).mul (continuousAt_cpow_const hz)
lemma A_meas {t : ℝ} {s : ℂ} {q : ℝ} (hq : q ≠ 0) : AEStronglyMeasurable (A t s q) (volume.restrict (Ioi 0)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro r (hr : 0 < r)
  exact (((f_cont (w_slit hq hr.le)).comp (by unfold w; fun_prop : ContinuousAt (w q) r)).mul continuousAt_const).continuousWithinAt
lemma D_meas {t : ℝ} {s : ℂ} {q : ℝ} (hq : q ≠ 0) : AEStronglyMeasurable (D t s q) (volume.restrict (Ioi 0)) := by
  refine (A_meas hq).mul (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
  exact (ContinuousOn.clog (by unfold w; fun_prop) (fun r (hr : 0 < r) => w_slit hq hr.le)).neg
lemma A_int {t q : ℝ} {s : ℂ} (ht : 0 < t) (hq : |q| ≤ 1)
    (hm : AEStronglyMeasurable (A t s q) (volume.restrict (Ioi 0)))
    (hl : ∀ r ≥ 0, 1/2 ≤ ‖w q r‖ ∨ s.re < 0) : IntegrableOn (A t s q) (Ioi 0) := by
  obtain ⟨n, hn⟩ := exists_nat_ge |s.re|
  refine ((E_int ht n).const_mul (2*C |s.im| n)).mono' hm ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun r (hr : 0 < r) => A_bound hq hr.le hn le_rfl (hl r hr.le)
lemma D_deriv {t : ℝ} {s : ℂ} {q r : ℝ} (hz : w q r ≠ 0) :
    HasDerivAt (fun s => A t s q r) (D t s q r) s := by
  have hh := ((((hasDerivAt_id s).neg).const_mul (log (w q r))).cexp.const_mul (exp ((t : ℂ)*w q r))).mul_const (v q)
  unfold D A f
  simp only [cpow_def_of_ne_zero hz]
  convert! hh using 1 <;> simp [Pi.neg_apply] <;> ring
lemma J_deriv {t q : ℝ} (ht : 0 < t) (hq : |q| = 1) (s : ℂ) :
    IntegrableOn (D t s q) (Ioi 0) ∧ HasDerivAt (fun s => J t s q) (∫ r in Ioi 0, D t s q r) s := by
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq
  obtain ⟨n, hn⟩ := exists_nat_ge (|s.re| + 1)
  change _ ∧ HasDerivAt (fun s => ∫ r in Ioi 0, A t s q r) _ s
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun x => A t x q) (F' := fun x => D t x q)
    (Metric.ball_mem_nhds s zero_lt_one)
    (Eventually.of_forall fun x => A_meas hq0) (A_int ht hq.le (A_meas hq0) (fun r _ => Or.inl (norm_w_lower hq r)))
    (D_meas hq0) ?_ ((E_int ht (n+1)).const_mul (2*C (|s.im|+1) n*(2+Real.pi))) ?_
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun r (hr : 0 < r) x hx => ?_
    have hnorm : ‖x-s‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    apply D_bound hq hr.le
    · calc
        |x.re| ≤ |(x-s).re| + |s.re| := by simpa [sub_re] using abs_add_le (x.re - s.re) s.re
        _ ≤ n := by linarith [abs_re_le_norm (x-s)]
    · calc
        |x.im| ≤ |(x-s).im| + |s.im| := by simpa [sub_im] using abs_add_le (x.im - s.im) s.im
        _ ≤ _ := by linarith [abs_im_le_norm (x-s)]
  · rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun r (hr : 0 < r) _ _ => D_deriv (slitPlane_ne_zero (w_slit hq0 hr.le))

lemma west (t : ℝ) (s : ℂ) : ∃ P : ℂ → ℂ, ∀ z ∈ slitPlane, HasDerivAt P (f t s z) z := by
  let g := fun a : ℂ => exp ((t : ℂ) * exp a) * exp (a * (-s)) * exp a
  have hg : Differentiable ℂ g := by dsimp [g]; fun_prop
  obtain ⟨P, hP⟩ := hg.isExactOn_univ
  use P ∘ log
  intro z hz
  have h0 := slitPlane_ne_zero hz
  have hh := (hP (log z) (mem_univ _)).comp z (hasDerivAt_log hz)
  change HasDerivAt (P ∘ log) (g (log z) * z⁻¹) z at hh
  convert hh using 1
  simp only [g, exp_log h0, f, cpow_def_of_ne_zero h0]
  field_simp
lemma deriv_r (q r : ℝ) : HasDerivAt (w q) (-v q) r := by
  have hi := (ofRealCLM.hasFDerivAt : HasFDerivAt (fun x : ℝ => (x : ℂ)) ofRealCLM r).hasDerivAt
  change HasDerivAt (fun x : ℝ => 1 - (x : ℂ) * v q) (-v q) r
  simpa using (((hi.mul_const (v q)).const_sub (1 : ℂ)))
lemma deriv_q (q r : ℝ) : HasDerivAt (fun q => w q r) ((r : ℂ) * I) q := by
  have hi := (ofRealCLM.hasFDerivAt : HasFDerivAt (fun x : ℝ => (x : ℂ)) ofRealCLM q).hasDerivAt
  simpa [w, v] using ((((hi.mul_const I).const_sub (1 : ℂ)).const_mul (r : ℂ)).const_sub (1 : ℂ))
lemma prim_rule {P : ℂ → ℂ} {G W : ℝ → ℂ} {a b : ℝ} {c : ℂ} (hab : a ≤ b)
    (hW : ∀ x ∈ Icc a b, HasDerivAt W c x)
    (hP : ∀ x ∈ Icc a b, HasDerivAt P (G x) (W x))
    (hG : ContinuousOn G (Icc a b)) :
    (∫ x in a..b, G x * c) = P (W b) - P (W a) := by
  rw [← uIcc_of_le hab] at hG
  have hh : ∀ x ∈ Icc a b, HasDerivAt (P ∘ W) (G x * c) x := by
    intro x hx
    rw [mul_comm]
    exact (hP x hx).scomp x (hW x hx)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hab]) ((hG.mul continuousOn_const).intervalIntegrable)
lemma deform {t : ℝ} {s : ℂ} {q : ℝ} (ht : 0 < t) (hs : s.re < 0) (hq : 0 < q) (hq1 : q ≤ 1) :
    J t s q = J t s 1 := by
  obtain ⟨P, hP⟩ := west t s
  have hint (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) := A_int (s := s) ht ((abs_of_pos hp).symm ▸ hp1) (A_meas hp.ne') (fun _ _ => Or.inr hs)
  have hrule (p R : ℝ) (hp : 0 < p) (hR : 0 ≤ R) :
      (∫ r in 0..R, A t s p r) = P 1 - P (w p R) := by
    have he := prim_rule (G := fun x => f t s (w p x)) hR (fun x _ => deriv_r p x)
        (fun x (hx : x ∈ Icc 0 R) => hP (w p x) (w_slit hp.ne' hx.1))
        (fun x (hx : x ∈ Icc 0 R) => ((f_cont (w_slit hp.ne' hx.1)).comp (deriv_r p x).continuousAt).continuousWithinAt)
    simp_rw [mul_neg, intervalIntegral.integral_neg] at he
    change -(∫ r in 0..R, A t s p r) = _ at he
    rw [show w p 0 = 1 by simp [w] ] at he
    linear_combination -he
  have hlimit : Tendsto (fun R : ℝ => (∫ r in 0..R, A t s q r) - ∫ r in 0..R, A t s 1 r) atTop
      (𝓝 (J t s q - J t s 1)) :=
    (intervalIntegral_tendsto_integral_Ioi 0 (hint q hq hq1) tendsto_id).sub
      (intervalIntegral_tendsto_integral_Ioi 0 (hint 1 zero_lt_one le_rfl) tendsto_id)
  obtain ⟨n, hn⟩ := exists_nat_ge |s.re|
  have hB : Tendsto (fun R => (C |s.im| n * |1-q|) * E t (n+1) R) atTop (𝓝 0) := by
    simpa using (E_lim ht (n+1)).const_mul (C |s.im| n * |1-q|)
  refine sub_eq_zero.mp (tendsto_nhds_unique hlimit (tendsto_zero_iff_norm_tendsto_zero.mpr ?_))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hB
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [hrule q R hq hR, hrule 1 R zero_lt_one hR]
  have he : (P 1 - P (w q R)) - (P 1 - P (w 1 R)) = P (w 1 R) - P (w q R) := by ring
  have hv := prim_rule (W := fun x => w x R) (G := fun x => f t s (w x R)) hq1 (fun x _ => deriv_q x R)
      (fun x (hx : x ∈ Icc q 1) => hP (w x R) (w_slit (hq.trans_le hx.1).ne' hR))
      (fun x (hx : x ∈ Icc q 1) => (ContinuousAt.comp (f := fun u : ℝ => w u R)
        (f_cont (w_slit (hq.trans_le hx.1).ne' hR)) (deriv_q x R).continuousAt).continuousWithinAt)
  rw [he, ← hv, show C |s.im| n * |1-q| * E t (n+1) R = (C |s.im| n * E t (n+1) R) * |1-q| by ring]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le hq1]
  intro u hu
  have hu0 : 0 < u := hq.trans hu.1
  have hub : |u| ≤ 1 := by rw [abs_of_pos hu0]; exact hu.2
  rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_of_nonneg hR]
  calc
    _ ≤ (C |s.im| n * E t n R) * R := mul_le_mul_of_nonneg_right (f_bound hub hR hn le_rfl (Or.inr hs)) hR
    _ ≤ (C |s.im| n * E t n R) * (1+2*R) := by
      apply mul_le_mul_of_nonneg_left (by linarith)
      unfold C E; positivity
    _ = _ := by unfold E; rw [pow_succ]; ring

lemma f_upper_cont {t : ℝ} {s z : ℂ} (hs : s.re < 0) : ContinuousWithinAt (f t s) {z : ℂ | 0 ≤ z.im} z := by
  have hcp : ContinuousWithinAt (fun z : ℂ => z ^ (-s)) {z : ℂ | 0 ≤ z.im} z := by
    by_cases hh : z ∈ slitPlane
    · exact (continuousAt_cpow_const hh).continuousWithinAt
    by_cases h0 : z = 0
    · subst z
      have hh := continuousAt_cpow_zero_of_re_pos (by simpa using neg_pos.mpr hs : 0 < (-s).re)
      have hc : ContinuousAt (fun x : ℂ => (x,-s)) 0 := by fun_prop
      exact (ContinuousAt.comp (f := fun x : ℂ => (x,-s)) hh hc).continuousWithinAt
    have he : z.re ≤ 0 ∧ z.im = 0 := by simpa [mem_slitPlane_iff] using hh
    have hre : z.re < 0 := lt_of_le_of_ne he.1 (fun h => h0 (Complex.ext h (by simpa using he.2)))
    have hc := ((continuousWithinAt_log_of_re_neg_of_im_zero hre he.2).mul
      (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℂ => -s) {z : ℂ | 0 ≤ z.im} z)).cexp
    apply hc.congr_of_eventuallyEq
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds h0)] with x hx
      exact cpow_def_of_ne_zero hx _
    · exact cpow_def_of_ne_zero h0 _
  exact (by fun_prop : ContinuousWithinAt (fun z : ℂ => exp ((t : ℂ) * z)) _ z).mul hcp
lemma J_zero_int {t : ℝ} {s : ℂ} (ht : 0 < t) (hs : s.re < 0) : IntegrableOn (A t s 0) (Ioi 0) := by
  refine A_int ht (by norm_num) ?_ (fun _ _ => Or.inr hs)
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro r hr
  have hw : ContinuousWithinAt (w 0) (Ioi (0 : ℝ)) r := by unfold w; fun_prop
  have hm : MapsTo (w 0) (Ioi (0 : ℝ)) {z : ℂ | 0 ≤ z.im} := fun x _ => by simp
  exact ((f_upper_cont hs).comp hw hm).mul continuousWithinAt_const
lemma J_cut {t : ℝ} {s : ℂ} (ht : 0 < t) (hs : s.re < 0) : J t s 1 = J t s 0 := by
  let S := Ioc (0 : ℝ) 1
  obtain ⟨n, hn⟩ := exists_nat_ge |s.re|
  have hS : NeBot (𝓝[S] (0 : ℝ)) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    simp [S, closure_Ioc (zero_ne_one : (0 : ℝ) ≠ 1)]
  have hh : Tendsto (J t s) (𝓝[S] 0) (𝓝 (J t s 0)) := by
    unfold J
    apply tendsto_integral_filter_of_dominated_convergence (fun r => (2*C |s.im| n) * E t n r)
    · filter_upwards [self_mem_nhdsWithin] with q (hq : q ∈ S)
      exact A_meas hq.1.ne'
    · filter_upwards [self_mem_nhdsWithin] with q (hq : q ∈ S)
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun r (hr : 0 < r) => A_bound (by simpa [abs_of_pos hq.1] using hq.2) hr.le hn le_rfl (Or.inr hs)
    · exact (E_int ht n).const_mul _
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun r (hr : 0 < r) => ?_
      have hw : ContinuousWithinAt (fun q => w q r) S 0 := by unfold w v; fun_prop
      have hm : MapsTo (fun q => w q r) S {z : ℂ | 0 ≤ z.im} := fun q (hq : q ∈ S) => by simpa using mul_nonneg hr.le hq.1.le
      have h : ContinuousWithinAt (fun q => f t s (w q r)) S 0 := (f_upper_cont hs).comp hw hm
      have hv : Continuous v := by unfold v; fun_prop
      exact (h.mul hv.continuousAt.continuousWithinAt).tendsto
  have hc : Tendsto (J t s) (𝓝[S] 0) (𝓝 (J t s 1)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with q (hq : q ∈ S)
    exact (deform ht hs hq.1 hq.2).symm
  exact tendsto_nhds_unique hc hh
lemma J_conj (t : ℝ) (s : ℂ) : J t s (-1) = conj (J t (conj s) 1) := by
  rw [J, J, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have hv : conj (v 1) = v (-1) := by simp [v]
  have hw : conj (w 1 r) = w (-1) r := by simp [w, hv]
  have ha : arg (w 1 r) ≠ Real.pi := by
    intro h
    have := (arg_eq_pi_iff.mp h).2
    simp at this
    exact hr.ne' this
  have hpow := conj_cpow (w 1 r) (-s) ha
  rw [map_neg, hw] at hpow
  simp only [A, f, map_mul, ← exp_conj, conj_ofReal, hv, hw, ← hpow]

noncomputable def K (t : ℝ) (s : ℂ) : ℝ → ℂ := fun x => (x : ℂ) ^ (-s) * exp (-((t : ℂ) * x))
lemma neglog {x : ℝ} (hx : 0 < x) : log (-(x : ℂ)) = log (x : ℂ) + (Real.pi : ℂ) * I := by
  have hh : arg (-(x : ℂ)) = Real.pi := arg_eq_pi_iff.mpr (by simp [hx])
  rw [Complex.log, hh, norm_neg, ← ofReal_log hx.le]
  simp [norm_real, Real.norm_eq_abs, abs_of_pos hx]
lemma Kshift (t : ℝ) (s : ℂ) : (∫ r in Ioi (1 : ℝ), K t s (r-1)) = ∫ r in Ioi (0 : ℝ), K t s r := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.addRight (-1 : ℝ)
  have hmp := measurePreserving_add_right (volume : Measure ℝ) (-1)
  have hh := e.measurableEmbedding.setIntegral_map (μ := (volume : Measure ℝ)) (K t s) (Ioi (0 : ℝ))
  change (∫ r in Ioi (0 : ℝ), K t s r ∂Measure.map (fun x : ℝ => x + -1) volume) = ∫ x in (fun x : ℝ => x + -1) ⁻¹' Ioi (0 : ℝ), K t s (x + -1) at hh
  rw [hmp.map_eq] at hh
  rw [hh, show (fun x : ℝ => x + -1) ⁻¹' Ioi (0 : ℝ) = Ioi 1 by ext x; simp]
  simp [sub_eq_add_neg]
lemma Kval {t : ℝ} (ht : 0 < t) {s : ℂ} (hs : s.re < 0) :
    (∫ r in Ioi (0 : ℝ), K t s r) = exp (log (t : ℂ) * (s-1)) * Gamma (1-s) := by
  have hh := integral_cpow_mul_exp_neg_mul_Ioi (a := 1-s) (by simp; linarith) ht
  have harg : arg (t : ℂ) ≠ Real.pi := by simp [arg_ofReal_of_nonneg ht.le, Real.pi_ne_zero.symm]
  rw [show (1 : ℂ) - s - 1 = -s by ring, one_div, inv_cpow _ _ harg,
    ← cpow_neg, cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne'), neg_sub] at hh
  exact hh
lemma reflection {s : ℂ} (hs : s.im ≠ 0) (g : ℂ) :
    (exp (I * Real.pi * s) - exp (- (I * Real.pi * s))) * (g * Gamma (1-s)) =
      (2 * (Real.pi : ℂ) * I) * g * (Gamma s)⁻¹ := by
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsn : sin ((Real.pi : ℂ) * s) ≠ 0 := by
    intro he
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp he
    have h := congrArg Complex.im hn
    simp [mul_im] at h
    exact hs h
  have hG := Gamma_mul_Gamma_one_sub s
  have hg : Gamma s ≠ 0 := by
    intro h
    rw [h, zero_mul] at hG
    exact (div_ne_zero hp hsn) hG.symm
  have hh : sin ((Real.pi : ℂ) * s) * Gamma (1-s) = (Real.pi : ℂ) * (Gamma s)⁻¹ := by
    have hG' := (eq_div_iff hsn).mp hG
    rw [← div_eq_mul_inv, eq_div_iff hg]
    linear_combination hG'
  have he : exp (I * Real.pi * s) - exp (-(I * Real.pi * s)) = 2 * I * sin ((Real.pi : ℂ) * s) := by
    rw [Complex.sin]; ring_nf; field_simp [I_ne_zero]; ring_nf; simp [I_sq, sub_eq_add_neg]
  rw [he]
  linear_combination (2 * I * g) * hh
lemma f_neg {t x : ℝ} (s : ℂ) (hx : 0 < x) : f t s (-(x : ℂ)) = exp (- (I * Real.pi * s)) * K t s x := by
  have hn : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [f, K, cpow_def_of_ne_zero (neg_ne_zero.mpr hn), neglog hx, add_mul, exp_add, ← cpow_def_of_ne_zero hn]
  rw [show (Real.pi : ℂ) * I * (-s) = -(I * Real.pi * s) by ring, mul_neg]
  ring
lemma conj_pow_real {x : ℝ} (hx : 0 ≤ x) (s : ℂ) : conj ((x : ℂ) ^ (-conj s)) = (x : ℂ)^(-s) := by
  have ha : arg (x : ℂ) ≠ Real.pi := by rw [arg_ofReal_of_nonneg hx]; exact Real.pi_ne_zero.symm
  have he := cpow_conj (x : ℂ) (-s) ha
  rw [map_neg, conj_ofReal] at he
  rw [he, conj_conj]
lemma K_conj {t x : ℝ} (hx : 0 ≤ x) (s : ℂ) : conj (K t (conj s) x) = K t s x := by
  simp only [K, map_mul, ← exp_conj, map_neg, conj_ofReal, conj_pow_real hx]
lemma f_conj_pos {t x : ℝ} (hx : 0 ≤ x) (s : ℂ) : conj (f t (conj s) (x : ℂ)) = f t s (x : ℂ) := by
  simp only [f, map_mul, ← exp_conj, conj_ofReal, conj_pow_real hx]
lemma A_zero (t : ℝ) (s : ℂ) (r : ℝ) : A t s 0 r = f t s ((1-r : ℝ) : ℂ) := by
  simp [A, w, v, ofReal_sub]
lemma cut_val {t : ℝ} (ht : 0 < t) {s : ℂ} (hs : s.re < 0) (hi : s.im ≠ 0) :
    conj (J t (conj s) 0) - J t s 0 = H t s := by
  have hb := J_zero_int ht hs
  have ha' := J_zero_int ht (s := conj s) (by simpa using hs)
  have ha : IntegrableOn (fun r => conj (A t (conj s) 0 r)) (Ioi 0) := by
    refine Integrable.mono' ha'.norm (continuous_conj.comp_aestronglyMeasurable ha'.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun _ => by simp
  rw [J, J, ← integral_conj, ← integral_sub ha hb]
  let d := fun r : ℝ => conj (A t (conj s) 0 r) - A t s 0 r
  change (∫ r in Ioi (0 : ℝ), d r) = H t s
  have hspl : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by ext r; simp
  have hd : IntegrableOn d (Ioi 0) := ha.sub hb
  rw [hspl, setIntegral_union (f := d) (by rw [Set.disjoint_left]; exact fun r (h₁ : r ∈ Ioc (0 : ℝ) 1) (h₂ : 1 < r) => not_le_of_gt h₂ h₁.2) measurableSet_Ioi
    (hd.mono_set Ioc_subset_Ioi_self) (hd.mono_set (Ioi_subset_Ioi zero_le_one))]
  have hzero : (∫ r in Ioc (0 : ℝ) 1, d r) = 0 := by
    calc
      _ = ∫ _ in Ioc (0 : ℝ) 1, (0 : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
        unfold d
        rw [A_zero, A_zero, f_conj_pos (sub_nonneg.mpr hr.2), sub_self]
      _ = _ := by simp
  rw [hzero, zero_add]
  have hpt : ∀ r ∈ Ioi (1 : ℝ), d r = (exp (I * Real.pi * s) - exp (- (I * Real.pi * s))) * K t s (r-1) := by
    intro r hr
    have hx : 0 < r - 1 := sub_pos.mpr hr
    have hh : (((1-r : ℝ) : ℂ)) = -((r-1 : ℝ) : ℂ) := by push_cast; ring
    unfold d
    rw [A_zero, A_zero, hh, f_neg _ hx, f_neg _ hx, map_mul, ← exp_conj]
    have he : conj (- (I * (Real.pi : ℂ) * conj s)) = I * Real.pi * s := by simp
    rw [he, K_conj hx.le, sub_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, Kshift, Kval ht hs]
  exact reflection hi _

lemma deriv_exp_sub (t : ℝ) (s : ℂ) : HasDerivAt (fun s : ℂ => exp (log (t : ℂ) * (s - 1)))
    (exp (log (t : ℂ) * (s - 1)) * log (t : ℂ)) s := by
  simpa using (((hasDerivAt_id s).sub_const (1 : ℂ)).const_mul (log (t : ℂ))).cexp
lemma deriv_H_zero {t : ℝ} (ht : 0 < t) : HasDerivAt (H t) (2 * (Real.pi : ℂ) * I / (t : ℂ)) 0 := by
  have hi : HasDerivAt (fun s : ℂ => (Gamma s)⁻¹) 1 0 := by
    have h := (differentiable_one_div_Gamma.differentiableAt (x := (0 : ℂ) + 1)).hasDerivAt.comp 0 ((hasDerivAt_id (0 : ℂ)).add_const (1 : ℂ))
    have hh : HasDerivAt (fun s : ℂ => s * (Gamma (s+1))⁻¹) 1 0 := by
      convert! (hasDerivAt_id (0 : ℂ)).mul h using 1
      simp
    rw [show (fun s : ℂ => (Gamma s)⁻¹) = (fun s : ℂ => s * (Gamma (s+1))⁻¹) from funext one_div_Gamma_eq_self_mul_one_div_Gamma_add_one]
    exact hh
  have hh := ((deriv_exp_sub t 0).const_mul (2 * (Real.pi : ℂ) * I)).mul hi
  convert! hh using 1
  simp [exp_neg, exp_log (ofReal_ne_zero.mpr ht.ne'), div_eq_mul_inv]
lemma deriv_H_succ (t : ℝ) (ht : 0 < t) (m : ℕ) :
    HasDerivAt (H t) (2 * (Real.pi : ℂ) * I * (t : ℂ)^m *
       ((Real.log t : ℂ) - logDeriv Gamma ((m : ℂ) + 1)) / (m.factorial : ℂ)) ((m : ℂ) + 1) := by
  have ne : Gamma ((m : ℂ) + 1) ≠ 0 := by rw [Gamma_nat_eq_factorial]; exact_mod_cast Nat.factorial_ne_zero m
  have hd := differentiableAt_Gamma ((m : ℂ) + 1) (fun n h => by
    have hh := congrArg Complex.re h
    simp at hh
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n])
  have h := ((deriv_exp_sub t ((m : ℂ) + 1)).const_mul (2 * (Real.pi : ℂ) * I)).mul (hd.hasDerivAt.inv ne)
  convert! h using 1
  have he : exp (log (t : ℂ) * ((m : ℂ) + 1 - 1)) = (t : ℂ)^m := by
    rw [add_sub_cancel_right, ← cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne'), cpow_natCast]
  simp only [Pi.inv_apply]
  rw [he, logDeriv_apply, ← ofReal_log ht.le, Gamma_nat_eq_factorial]
  ring
lemma analytic {t : ℝ} (ht : 0 < t) : (fun s : ℂ => J t s (-1) - J t s 1) = H t := by
  have hd : Differentiable ℂ (fun s : ℂ => J t s (-1) - J t s 1) := fun x =>
    (((J_deriv ht (by norm_num : |(-1 : ℝ)| = 1) x).2).sub ((J_deriv ht (by norm_num : |(1 : ℝ)| = 1) x).2)).differentiableAt
  have hg : Differentiable ℂ (H t) := by
    exact (fun x => ((deriv_exp_sub t x).const_mul (2 * (Real.pi : ℂ) * I)).differentiableAt.mul (differentiable_one_div_Gamma x))
  have he' : (fun s : ℂ => J t s (-1) - J t s 1) =ᶠ[𝓝 ((-1 : ℂ) + I)] H t := by
    have ho : IsOpen {s : ℂ | s.re < 0 ∧ s.im ≠ 0} := (isOpen_lt continuous_re continuous_const).inter (isOpen_ne_fun continuous_im continuous_const)
    have hmem : {s : ℂ | s.re < 0 ∧ s.im ≠ 0} ∈ 𝓝 ((-1 : ℂ) + I) := ho.mem_nhds (by norm_num : (-1 : ℂ) + I ∈ {s : ℂ | s.re < 0 ∧ s.im ≠ 0})
    filter_upwards [hmem] with x hx
    rw [J_conj, J_cut ht hx.1, J_cut ht (by simpa using hx.1)]
    exact cut_val ht hx.1 hx.2
  funext s
  exact (hd.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ _) he' (mem_univ s)
lemma log_sqrt_aux {z : ℂ} (hz : z ≠ 0) : log (sqrt z) = log z * (1/2 : ℂ) := by
  rw [Complex.sqrt, cpow_def_of_ne_zero hz, ← one_div]
  have he : (log z * (1 / 2 : ℂ)).im = (log z).im / 2 := by norm_num [div_re, div_im, mul_re, mul_im]; ring
  apply log_exp <;> rw [he] <;> linarith [neg_pi_lt_log_im z, log_im_le_pi z, Real.pi_pos]
lemma ray_eq (m : ℕ) (t : ℝ) {q r : ℝ} (hq : q ≠ 0) (hr : 0 ≤ r) :
    OMA.S_mo_232186.rayIntegrand (v q) m t r = -(1/2 : ℂ) * D t (m : ℂ) q r := by
  have hz := slitPlane_ne_zero (w_slit hq hr)
  have he : -(-1 + (r : ℂ) * v q) = w q r := by unfold w; ring
  unfold OMA.S_mo_232186.rayIntegrand
  dsimp only
  rw [neg_mul, ← mul_neg, he]
  simp only [log_sqrt_aux hz, D, A, f, cpow_neg, cpow_natCast]
  ring
lemma ray_int (m : ℕ) {t q : ℝ} (ht : 0 < t) (hq : |q| = 1) :
    IntegrableOn (OMA.S_mo_232186.rayIntegrand (v q) m t) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), OMA.S_mo_232186.rayIntegrand (v q) m t r) = -(1/2 : ℂ) * ∫ r in Ioi (0 : ℝ), D t (m : ℂ) q r := by
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq
  have he : (fun r => -(1/2 : ℂ) * D t (m : ℂ) q r) =ᵐ[volume.restrict (Ioi 0)] OMA.S_mo_232186.rayIntegrand (v q) m t := by
    change ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), -(1/2 : ℂ) * D t (m : ℂ) q r = OMA.S_mo_232186.rayIntegrand (v q) m t r
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun r (hr : 0 < r) => (ray_eq m t hq0 hr.le).symm
  exact ⟨((J_deriv ht hq m).1.const_mul _).congr he, (integral_congr_ae he.symm).trans (integral_const_mul _ _)⟩
end Hankel232

open Hankel232 in
theorem OMA.solution : type_of% @OMA.S_mo_232186.main := by
  intro m t ht
  dsimp only
  have hp := ray_int m ht (by norm_num : |(-1 : ℝ)| = 1)
  have hn := ray_int m ht (by norm_num : |(1 : ℝ)| = 1)
  rw [show (1 + I : ℂ) = v (-1) by simp [v], show (1 - I : ℂ) = v 1 by simp [v] ]
  refine ⟨hp.1, hn.1, ?_⟩
  rw [hp.2, hn.2, ← mul_sub]
  have hh := (J_deriv ht (by norm_num : |(-1 : ℝ)| = 1) (m : ℂ)).2.sub (J_deriv ht (by norm_num : |(1 : ℝ)| = 1) (m : ℂ)).2
  change HasDerivAt (fun s : ℂ => J t s (-1) - J t s 1) _ (m : ℂ) at hh
  rw [analytic ht] at hh
  cases m with
  | zero =>
    simp only [Nat.cast_zero] at hh ⊢
    rw [← hh.deriv, (deriv_H_zero ht).deriv]
    change -(1/2 : ℂ) * (2 * (Real.pi : ℂ) * I / (t : ℂ)) = -(Real.pi : ℂ) * I / (t : ℂ)
    ring
  | succ n =>
    simp only [Nat.cast_succ, Nat.succ_ne_zero, if_false, Nat.succ_sub_one] at hh ⊢
    rw [← hh.deriv, (deriv_H_succ t ht n).deriv]
    ring
