import OMAStatements.S_mo_448870

open MeasureTheory Set Filter

namespace OMAZeta448870

lemma laplace (m : ℕ) (r : ℝ) (hr : 0 < r) :
    (∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-(r * t))) =
      (m.factorial : ℝ) / r ^ (m + 1) := by
  have h : (m : ℝ) + 1 - 1 = (m : ℝ) := by ring
  have H := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (by positivity) hr
  rw [h, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ] at H
  simp only [Real.rpow_natCast, Nat.succ_eq_add_one, div_pow, one_pow] at H
  rw [H]
  ring

lemma laplace_int (m : ℕ) (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-(r * t))) (Ioi 0) := by
  by_contra h
  have H := integral_undef h
  rw [laplace m r hr] at H
  exact (show 0 < (m.factorial : ℝ) / r ^ (m+1) by positivity).ne' H

lemma geom_exp {t : ℝ} (ht : 0 < t) :
    HasSum (fun j : ℕ => Real.exp (-((j + 1 : ℝ) * t))) (1 / (Real.exp t - 1)) := by
  have h : ‖Real.exp (-t)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have H := (hasSum_geometric_of_norm_lt_one h).mul_left (Real.exp (-t))
  have he : Real.exp (-t) * (1 - Real.exp (-t))⁻¹ = 1 / (Real.exp t - 1) := by
    rw [Real.exp_neg]
    have hx : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    have hy : 1 - (Real.exp t)⁻¹ ≠ 0 := sub_ne_zero.mpr (ne_of_gt (inv_lt_one_of_one_lt₀ hx))
    field_simp
  rw [he] at H
  refine H.congr_fun fun j => ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

lemma ae_pos : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 < t :=
  ae_restrict_mem measurableSet_Ioi

lemma exp_weight_int (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : a < 1) :
    IntegrableOn (fun t : ℝ => t ^ m / (Real.exp t - 1) * Real.exp (a * t)) (Ioi 0) := by
  apply ((laplace_int (m - 1) (1-a) (by linarith)).add
    (laplace_int m (1-a) (by linarith))).mono'
  · exact (by fun_prop : Measurable (fun t : ℝ => t ^ m / (Real.exp t - 1) * Real.exp (a * t))).aestronglyMeasurable
  · filter_upwards [ae_pos] with t ht
    simp only [Pi.add_apply]
    have hden : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
    rw [Real.norm_of_nonneg (show 0 ≤ t ^ m / (Real.exp t - 1) * Real.exp (a * t) by positivity),
      div_mul_eq_mul_div, div_le_iff₀ hden]
    have he : Real.exp (-( (1-a) * t)) * Real.exp t = Real.exp (a*t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hp : t ^ m = t ^ (m - 1) * t := by
      nth_rewrite 1 [show m = (m - 1) + 1 by omega]
      exact pow_succ ..
    rw [← he]
    simp only [hp]
    calc
      _ = (t ^ (m-1) * Real.exp (-((1-a)*t))) * (t * Real.exp t) := by ring
      _ ≤ (t ^ (m-1) * Real.exp (-((1-a)*t))) * ((1+t) * (Real.exp t - 1)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [Real.add_one_le_exp t]) (by positivity)
      _ = _ := by ring

lemma moment (n : ℕ) (hn : 0 < n) :
    (∫ t in Ioi (0 : ℝ), t ^ (2*n-1 : ℕ) / (Real.exp t - 1)) =
      (-1 : ℝ) ^ (n+1 : ℕ) * (2 * Real.pi) ^ (2*n : ℕ) * (bernoulli (2*n) : ℝ) /
        (2 * ((2*n : ℕ) : ℝ)) := by
  let m := 2*n-1
  have hm : 0 < m := by dsimp [m]; omega
  have hm' : m+1 = 2*n := by dsimp [m]; omega
  let w : ℝ → ℝ := fun t => t ^ m / (Real.exp t - 1)
  let F : ℕ → ℝ → ℝ := fun j t => t ^ m * Real.exp (-((j+1 : ℝ)*t))
  have hw : IntegrableOn w (Ioi 0) := by
    simpa [w] using exp_weight_int m hm 0 (by norm_num)
  have hl : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasSum (fun j => F j t) (w t) := by
    filter_upwards [ae_pos] with t ht
    simpa [F, w, div_eq_mul_inv] using (geom_exp ht).mul_left (t ^ m)
  have hi := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := F) (f := w) F
    (fun j => (by fun_prop : Continuous (F j)).aestronglyMeasurable) (by
      intro j
      filter_upwards [ae_pos] with t ht
      rw [Real.norm_of_nonneg (show 0 ≤ F j t by dsimp [F]; positivity)])
    (hl.mono fun t ht => ht.summable) (hw.congr (hl.mono fun t ht => ht.tsum_eq.symm)) hl
  have hj (j : ℕ) : (∫ t in Ioi (0 : ℝ), F j t) = (m.factorial : ℝ) * ((j+1 : ℝ) ^ (2*n : ℕ))⁻¹ := by
    rw [show (∫ t in Ioi (0 : ℝ), F j t) = (m.factorial : ℝ) / (j+1 : ℝ) ^ (m+1) from laplace m _ (by positivity), hm', div_eq_mul_inv]
  have hz := hasSum_zeta_nat (Nat.ne_of_gt hn)
  have hz' := (hasSum_nat_add_iff' (f := fun j : ℕ => 1 / (j : ℝ) ^ (2*n : ℕ)) 1).2 hz
  simp [zero_pow (show 2*n ≠ 0 by omega)] at hz'
  have hs := hz'.mul_left (m.factorial : ℝ)
  rw [show (fun j => ∫ t in Ioi (0 : ℝ), F j t) = _ from funext hj] at hi
  have he := hi.unique hs
  change (∫ t in Ioi (0 : ℝ), w t) = _ at he
  change (∫ t in Ioi (0 : ℝ), w t) = _
  rw [he]
  have hfac : ((2*n).factorial : ℝ) = ((2*n : ℕ) : ℝ) * (m.factorial : ℝ) := by
    simpa only [Nat.cast_mul, hm'] using congrArg (fun x : ℕ => (x : ℝ)) (Nat.factorial_succ m)
  rw [hfac, mul_pow]
  have hp : (2 : ℝ) ^ (2*n : ℕ) = 2 ^ m * 2 := by rw [← hm', pow_succ]
  rw [hp]
  have hn' : ((2*n : ℕ) : ℝ) ≠ 0 := by positivity
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  exact mul_comm _ _

lemma even_exp (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun k : ℕ => x ^ (2*k : ℕ) / ((2*k).factorial : ℝ)) ∧
    (∑' k : ℕ, x ^ (2*k : ℕ) / ((2*k).factorial : ℝ)) ≤ Real.exp x := by
  have H := NormedSpace.expSeries_div_hasSum_exp x
  rw [← Real.exp_eq_exp_ℝ] at H
  have hinj : Function.Injective (fun k : ℕ => 2*k) := by intro i j h; dsimp at h; omega
  refine ⟨H.summable.comp_injective hinj, ?_⟩
  rw [← H.tsum_eq]
  exact tsum_comp_le_tsum_of_inj H.summable (fun _ => by positivity) hinj

lemma cos_integrate (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    let w : ℝ → ℝ := fun t => t ^ m / (Real.exp t - 1)
    IntegrableOn (fun t => w t * Real.cos (a*t)) (Ioi 0) ∧
    HasSum (fun k : ℕ => (-1 : ℝ)^k * a ^ (2*k : ℕ) / ((2*k).factorial : ℝ) *
      (∫ t in Ioi (0 : ℝ), t ^ (m + 2*k : ℕ) / (Real.exp t - 1)))
      (∫ t in Ioi (0 : ℝ), w t * Real.cos (a*t)) := by
  dsimp only
  let w : ℝ → ℝ := fun t => t ^ m / (Real.exp t - 1)
  let g : ℝ → ℝ := fun t => w t * Real.cos (a*t)
  let E : ℕ → ℝ → ℝ := fun k t => (a*t) ^ (2*k : ℕ) / ((2*k).factorial : ℝ)
  let B : ℕ → ℝ → ℝ := fun k t => w t * E k t
  let F : ℕ → ℝ → ℝ := fun k t => (-1 : ℝ)^k * B k t
  have wp (t : ℝ) (ht : 0 < t) : 0 ≤ w t := by
    have := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
    dsimp [w]
    positivity
  have bp (k : ℕ) (t : ℝ) (ht : 0 < t) : 0 ≤ B k t := by
    exact mul_nonneg (wp t ht) (by dsimp [E]; positivity)
  have hw : IntegrableOn w (Ioi 0) := by
    simpa [w] using exp_weight_int m hm 0 (by norm_num)
  have hg : IntegrableOn g (Ioi 0) := by
    apply hw.mono'
    · exact (by fun_prop : Measurable g).aestronglyMeasurable
    · filter_upwards [ae_pos] with t ht
      change ‖w t * Real.cos (a*t)‖ ≤ w t
      rw [norm_mul, Real.norm_of_nonneg (wp t ht), Real.norm_eq_abs]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (a*t)) (wp t ht)
  refine ⟨hg, ?_⟩
  have hb : IntegrableOn (fun t => ∑' k, B k t) (Ioi 0) := by
    apply (exp_weight_int m hm a ha').mono'
    · exact (Measurable.tsum (fun k => (by fun_prop : Measurable (B k)))).aestronglyMeasurable
    · filter_upwards [ae_pos] with t ht
      rw [Real.norm_of_nonneg (tsum_nonneg (fun k => bp k t ht))]
      change (∑' k, w t * E k t) ≤ w t * Real.exp (a*t)
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (even_exp (a*t) (by positivity)).2 (wp t ht)
  have hi := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := F) (f := g) B
    (fun k => (by fun_prop : Measurable (F k)).aestronglyMeasurable) (by
      intro k
      filter_upwards [ae_pos] with t ht
      change ‖(-1 : ℝ)^k * B k t‖ ≤ B k t
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (bp k t ht)])
    (by
      filter_upwards [ae_pos] with t ht
      exact ((even_exp (a*t) (by positivity)).1).mul_left (w t)) hb
    (ae_of_all _ fun t => by
      refine ((Real.hasSum_cos (a*t)).mul_left (w t)).congr_fun fun k => ?_
      dsimp [F, B, E]
      ring)
  refine hi.congr_fun fun k => ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    dsimp [F, B, w, E]
    rw [mul_pow, pow_add]
    ring

lemma sign_coeff (a : ℝ) (n k : ℕ) :
    (-1 : ℝ)^k * a ^ (2*k : ℕ) / ((2*k).factorial : ℝ) *
      ((-1 : ℝ) ^ (n+k+1 : ℕ) * (2 * Real.pi) ^ (2*(n+k) : ℕ) * (bernoulli (2*(n+k)) : ℝ) /
        (2 * ((2*(n+k) : ℕ) : ℝ))) =
    ((-1 : ℝ) ^ (n+1 : ℕ) * (2 * Real.pi) ^ (2*n : ℕ) / 2) *
      ((bernoulli (2*n+2*k) : ℝ) * (2 * Real.pi * a) ^ (2*k : ℕ) /
        (((2*k).factorial : ℝ) * ((2*n+2*k : ℕ) : ℝ))) := by
  have hs : (-1 : ℝ)^k * (-1 : ℝ)^k = 1 := by rw [← mul_pow]; norm_num
  rw [show 2*(n+k) = 2*n+2*k by omega, show n+k+1 = (n+1)+k by omega,
    pow_add (-1 : ℝ) (n+1) k, pow_add (2 * Real.pi) (2*n) (2*k), mul_pow (2 * Real.pi) a]
  generalize (-1 : ℝ)^k = s at hs ⊢
  linear_combination ((-1 : ℝ) ^ (n+1 : ℕ) * (2 * Real.pi) ^ (2*n : ℕ) / 2 *
      ((bernoulli (2*n+2*k) : ℝ) * ((2 * Real.pi) ^ (2*k : ℕ) * a ^ (2*k : ℕ)) /
        (((2*k).factorial : ℝ) * ((2*n+2*k : ℕ) : ℝ)))) * hs

end OMAZeta448870

open OMAZeta448870

theorem OMA.solution : type_of% @OMA.S_mo_448870.main := by
  intro a ha ha' n hn
  dsimp only
  let m := 2*n-1
  let g : ℝ → ℝ := fun t => t ^ m * Real.cos (a*t) / (Real.exp t - 1)
  let b : ℕ → ℝ := fun k => (bernoulli (2*n+2*k) : ℝ) * (2 * Real.pi * a) ^ (2*k : ℕ) /
    (((2*k).factorial : ℝ) * ((2*n+2*k : ℕ) : ℝ))
  let C : ℝ := (-1 : ℝ) ^ (n+1 : ℕ) * (2 * Real.pi) ^ (2*n : ℕ) / 2
  have hg (t : ℝ) : t ^ m / (Real.exp t - 1) * Real.cos (a*t) = g t := by dsimp [g]; ring
  have H := cos_integrate m (by dsimp [m]; omega) a ha ha'
  simp only [hg] at H
  have H' : HasSum (fun k => C * b k) (∫ t in Ioi (0 : ℝ), g t) := by
    refine H.2.congr_fun fun k => ?_
    rw [show m + 2*k = 2*(n+k)-1 by dsimp [m]; omega, moment (n+k) (by omega)]
    exact (sign_coeff a n k).symm
  have hc : C ≠ 0 := by dsimp [C]; positivity
  have hb : Summable b := by
    have HH := H'.summable.mul_left C⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using HH
  refine ⟨H.1, hb, ?_⟩
  have he := (hb.hasSum.mul_left C).unique H'
  change (∫ t in Ioi (0 : ℝ), g t) / (m.factorial : ℝ) = _
  rw [← he]
  dsimp [C, m]
  ring