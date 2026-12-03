import OMAStatements.S_mo_275952

namespace OMA.S_mo_275952
open scoped BigOperators
open Filter

noncomputable abbrev p (x : ℂ) (j : ℕ) := (ascPochhammer ℂ j).eval x
noncomputable abbrev r (x : ℂ) := (Complex.Gamma x)⁻¹

lemma fw (x : ℂ) (j : ℕ) : r x = p x j * r (x + j) := by
  induction j with
  | zero => simp [p]
  | succ j ih =>
    simp only [p, ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, Nat.cast_succ]
    rw [← add_assoc, mul_assoc, ← Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one]
    exact ih

lemma bw (x : ℂ) (j : ℕ) : p (-x) j * r (x + 1) = (-1 : ℂ)^j * r (x - j + 1) := by
  induction j with
  | zero => simp [p]
  | succ j ih =>
    simp only [p, ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, Nat.cast_succ, pow_succ]
    calc
      _ = (-x + ↑j) * (p (-x) j * r (x + 1)) := by ring
      _ = _ := by
        rw [ih, show x - ((j : ℂ) + 1) + 1 = x - j by ring]
        unfold r
        rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (x - j)]
        ring

lemma coeff (μ s a b : ℂ) (k : ℕ) : productCoeff μ s a b k =
    ∑ j ∈ Finset.range (k + 1), iCoeff μ j * iCoeff s (k - j) *
      (a ^ (2 : ℕ) / 4) ^ j * (b ^ (2 : ℕ) / 4) ^ (k - j) := by
  classical
  unfold productCoeff
  split_ifs with h
  · rfl
  push Not at h
  obtain ⟨hm, _, hb⟩ := h
  simp only [ordinaryHypergeometric_eq_tsum]
  rw [tsum_eq_sum (s := Finset.range (k+1)) (fun j hj => by
    have hlt : k < j := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
    simp [hlt])]
  rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : ((k-j : ℕ) : ℂ) = (k : ℂ) - j := Nat.cast_sub hjk
  have hf : p (μ+1) j ≠ 0 := by
    intro hp
    have hz := fw (μ+1) j
    rw [hp, zero_mul] at hz
    exact hm (inv_eq_zero.mp hz)
  have hf' : (p (μ+1) j)⁻¹ * r (μ+1) = r (μ+j+1) := by
    calc
      _ = (p (μ+1) j)⁻¹ * (p (μ+1) j * r (μ+1+j)) := congrArg _ (fw (μ+1) j)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hf, one_mul, add_right_comm μ]
  have hbk := bw (k : ℂ) j
  unfold r at hbk
  rw [Complex.Gamma_nat_eq_factorial, ← hsub, Complex.Gamma_nat_eq_factorial] at hbk
  have hbs := bw (s + k) j
  rw [add_sub_assoc, ← hsub] at hbs
  rw [show -s - (k : ℂ) = -(s+k) by ring]
  have hpow : (b ^ (2 : ℕ) / 4)^k * (a ^ (2 : ℕ) / b ^ (2 : ℕ))^j =
      (a ^ (2 : ℕ) / 4)^j * (b ^ (2 : ℕ) / 4)^(k-j) := by
    have hb' : b ^ (2 : ℕ) / 4 ≠ 0 := div_ne_zero (pow_ne_zero _ hb) (by norm_num)
    have he : a ^ (2 : ℕ) / b ^ (2 : ℕ) = (a ^ (2 : ℕ) / 4) / (b ^ (2 : ℕ) / 4) := by
      field_simp
    rw [he, div_pow (a ^ (2 : ℕ) / 4) (b ^ (2 : ℕ) / 4), ← mul_div_assoc]
    apply (div_eq_iff (pow_ne_zero j hb')).2
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hjk]
    ring
  simp only [smul_eq_mul, iCoeff, mul_inv_rev]
  calc
    _ = ((b ^ (2 : ℕ) / 4)^k * (a ^ (2 : ℕ) / b ^ (2 : ℕ))^j) *
        ((j.factorial : ℂ)⁻¹ * ((p (μ+1) j)⁻¹ * r (μ+1))) *
        (p (-(k : ℂ)) j * (k.factorial : ℂ)⁻¹) * (p (-(s+k)) j * r (s+k+1)) := by ring
    _ = _ := by
      rw [hpow, hf', hbk, hbs]
      have hsign : (-1 : ℂ)^j * (-1 : ℂ)^j = 1 := by rw [← mul_pow]; norm_num
      linear_combination ((a ^ (2 : ℕ) / 4)^j * (b ^ (2 : ℕ) / 4)^(k-j) *
        (j.factorial : ℂ)⁻¹ * r (μ+j+1) * ((k-j).factorial : ℂ)⁻¹ * r (s+(k-j : ℕ)+1)) * hsign

noncomputable def ib (s w : ℂ) (j : ℕ) : ℂ :=
  Complex.cpow (w / 2) s * (iCoeff s j * (w ^ (2 : ℕ) / 4) ^ j)

lemma conv_term (μ a b z : ℂ) (k : ℕ) (s : ℂ) : productTerm μ a b z k s =
    ∑ j ∈ Finset.range (k+1), ib μ (a*z) j * ib s (b*z) (k-j) := by
  rw [productTerm, coeff, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h (x : ℂ) (l : ℕ) : ((x*z)^(2 : ℕ)/4)^l = (x^(2 : ℕ)/4)^l * (z^(2 : ℕ))^l := by
    rw [← mul_pow]
    congr 1
    ring
  have hk : (z^(2 : ℕ))^j * (z^(2 : ℕ))^(k-j) = z^(2*k) := by
    rw [← pow_add, Nat.add_sub_of_le hjk, ← pow_mul]
  simp only [ib, h]
  rw [← hk]
  ring

lemma diff_ib {w : ℂ} (hw : w ≠ 0) (j : ℕ) : Differentiable ℂ (fun s => ib s w j) := by
  have hw' : w / 2 ≠ 0 := div_ne_zero hw (by norm_num)
  simp only [ib, Complex.cpow_eq_pow, Complex.cpow_def_of_ne_zero hw', iCoeff, mul_inv_rev]
  have hd : Differentiable ℂ (fun s : ℂ => s + (j : ℂ) + 1) := by fun_prop
  have hg : Differentiable ℂ (fun s : ℂ => (Complex.Gamma (s + j + 1))⁻¹) :=
    Complex.differentiable_one_div_Gamma.comp hd
  have hc : Differentiable ℂ (fun s : ℂ => Complex.exp (Complex.log (w/2) * s)) := by fun_prop
  exact hc.mul ((hg.mul_const _).mul_const _)

lemma ib_rec (s w : ℂ) (j : ℕ) :
    ib s w (j+1) * (((j : ℂ)+1) * (s + j + 1)) = ib s w j * (w ^ (2 : ℕ) / 4) := by
  have hfac : ((j : ℂ)+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
  have hg := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s+j+1)
  simp only [ib, iCoeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv_rev, pow_succ]
  rw [show s + ((j : ℂ) + 1) + 1 = s + j + 1 + 1 by ring, hg]
  field_simp

lemma bound_ib {w : ℂ} (hw : w ≠ 0) (t : ℂ) :
    ∃ u : ℕ → ℝ, Summable u ∧ (∀ j, 0 ≤ u j) ∧
      ∀ j s, s ∈ Metric.closedBall t 1 → ‖ib s w j‖ ≤ u j := by
  let S := Metric.closedBall t 1
  let u (j : ℕ) := sSup ((fun s => ‖ib s w j‖) '' S)
  have ht : t ∈ S := Metric.mem_closedBall_self (by norm_num)
  have hc (j : ℕ) : BddAbove ((fun s => ‖ib s w j‖) '' S) :=
    ((isCompact_closedBall t 1).image (diff_ib hw j).continuous.norm).bddAbove
  have hu (j : ℕ) : ∀ s ∈ S, ‖ib s w j‖ ≤ u j := fun s hs => le_csSup (hc j) ⟨s, hs, rfl⟩
  have hu0 (j : ℕ) : 0 ≤ u j := (norm_nonneg _).trans (hu j t ht)
  refine ⟨u, ?_, hu0, hu⟩
  let q := ‖w ^ (2 : ℕ) / 4‖
  obtain ⟨N, hN⟩ := exists_nat_gt (‖t‖ + 1 + 2 * q)
  apply summable_of_ratio_norm_eventually_le (r := (1/2 : ℝ)) (by norm_num)
  filter_upwards [eventually_ge_atTop N] with j hj
  rw [Real.norm_of_nonneg (hu0 _), Real.norm_of_nonneg (hu0 _)]
  have hne : (((fun s => ‖ib s w (j+1)‖) '' S) : Set ℝ).Nonempty :=
    ⟨_, ⟨t, ht, rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨s, hs, rfl⟩
  have hsj : ‖s‖ ≤ ‖t‖ + 1 := by
    calc
      ‖s‖ = ‖(s - t) + t‖ := by rw [sub_add_cancel]
      _ ≤ ‖s - t‖ + ‖t‖ := norm_add_le _ _
      _ ≤ ‖t‖ + 1 := by
        have hh : ‖s-t‖ ≤ 1 := by simpa [S, Metric.mem_closedBall, dist_eq_norm] using hs
        linarith
  have hlarge : 2*q ≤ ‖s + j + 1‖ := by
    have hh := Complex.re_le_norm (-s)
    simp only [Complex.neg_re, norm_neg] at hh
    have hj' : (N : ℝ) ≤ j := by exact_mod_cast hj
    have hr := Complex.re_le_norm (s + j + 1)
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at hr
    linarith
  have hjnorm : 1 ≤ ‖(j : ℂ) + 1‖ := by
    have hr := Complex.re_le_norm ((j : ℂ) + 1)
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at hr
    have : 0 ≤ (j : ℝ) := by positivity
    linarith
  have hden : 2*q ≤ ‖(j : ℂ) + 1‖ * ‖s + j + 1‖ := by
    nlinarith [norm_nonneg (s + (j : ℂ) + 1)]
  have he := congrArg norm (ib_rec s w j)
  simp only [norm_mul] at he
  have hq : 0 < q := norm_pos_iff.mpr (div_ne_zero (pow_ne_zero _ hw) (by norm_num))
  have hh := mul_le_mul_of_nonneg_left hden (norm_nonneg (ib s w (j+1)))
  rw [he] at hh
  have hh' : ‖ib s w (j+1)‖ * 2 ≤ ‖ib s w j‖ := by
    apply le_of_mul_le_mul_right ?_ hq
    rw [mul_assoc]
    exact hh
  change ‖ib s w (j+1)‖ ≤ _
  linarith [hu j s hs]

lemma ib_sum (s w : ℂ) : (∑' j, ib s w j) = modifiedI s w := by
  simp only [ib, modifiedI, tsum_mul_left]

lemma abs_ib {w : ℂ} (hw : w ≠ 0) (s : ℂ) : Summable (fun j => ‖ib s w j‖) := by
  obtain ⟨u, hu, _, h⟩ := bound_ib hw s
  exact hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => h j s (Metric.mem_closedBall_self (by norm_num)))

lemma conv_sum {μ a b z : ℂ} (ha : a*z ≠ 0) (hb : b*z ≠ 0) (s : ℂ) :
    HasSum (fun k => productTerm μ a b z k s) (modifiedI μ (a*z) * modifiedI s (b*z)) := by
  simpa only [conv_term, ib_sum] using hasSum_sum_range_mul_of_summable_norm (abs_ib ha μ) (abs_ib hb s)

lemma diff_I {w : ℂ} (hw : w ≠ 0) (t : ℂ) : DifferentiableAt ℂ (fun s => modifiedI s w) t := by
  obtain ⟨u, hu, _, h⟩ := bound_ib hw t
  have hd := Complex.differentiableOn_tsum_of_summable_norm (F := fun j s => ib s w j) hu
    (fun j => (diff_ib hw j).differentiableOn) Metric.isOpen_ball
    (fun j s hs => h j s (Metric.ball_subset_closedBall hs))
  simpa only [ib_sum] using hd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))

lemma diff_finSum (k : ℕ) (f : ℕ → ℂ → ℂ) (hf : ∀ j, Differentiable ℂ (f j)) :
    Differentiable ℂ (fun s => ∑ j ∈ Finset.range (k+1), f j s) := by
  have hh : Differentiable ℂ (∑ j ∈ Finset.range (k+1), f j) := Differentiable.sum (fun j _ => hf j)
  have he : (∑ j ∈ Finset.range (k+1), f j) = (fun s => ∑ j ∈ Finset.range (k+1), f j s) := by
    funext s
    simp only [Finset.sum_apply]
  exact he ▸ hh

lemma conv_deriv {μ a b z : ℂ} (ha : a*z ≠ 0) (hb : b*z ≠ 0) (t : ℂ) :
    HasSum (fun k => deriv (productTerm μ a b z k) t)
      (modifiedI μ (a*z) * deriv (fun s => modifiedI s (b*z)) t) := by
  classical
  obtain ⟨v, hv, hv0, h⟩ := bound_ib hb t
  let u (k : ℕ) := ∑ j ∈ Finset.range (k+1), ‖ib μ (a*z) j‖ * v (k-j)
  have hnorm : Summable (fun j => ‖‖ib μ (a*z) j‖‖) := by simpa using abs_ib ha μ
  have hvnorm : Summable (fun j => ‖v j‖) := by simpa only [Real.norm_of_nonneg (hv0 _)] using hv
  have hu : Summable u := (hasSum_sum_range_mul_of_summable_norm hnorm hvnorm).summable
  have hd (k : ℕ) : Differentiable ℂ (productTerm μ a b z k) := by
    rw [funext (conv_term μ a b z k)]
    exact diff_finSum k (fun j s => ib μ (a*z) j * ib s (b*z) (k-j))
      (fun j => (diff_ib hb (k-j)).const_mul _)
  have hle (k : ℕ) (s : ℂ) (hs : s ∈ Metric.ball t 1) : ‖productTerm μ a b z k s‖ ≤ u k := by
    rw [conv_term]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h _ _ (Metric.ball_subset_closedBall hs)) (norm_nonneg _)
  have hs := Complex.hasSum_deriv_of_summable_norm hu (fun k => (hd k).differentiableOn)
    Metric.isOpen_ball hle (Metric.mem_ball_self (by norm_num))
  have he : (fun s => ∑' k, productTerm μ a b z k s) = fun s => modifiedI μ (a*z) * modifiedI s (b*z) :=
    funext fun s => (conv_sum ha hb s).tsum_eq
  rw [he, ((diff_I hb t).hasDerivAt.const_mul (modifiedI μ (a*z))).deriv] at hs
  exact hs

lemma cos_order (n : ℤ) : Complex.cos ((Real.pi : ℂ) * (n : ℂ)) = (-1 : ℂ)^n := by
  have h := congrArg Complex.ofReal (Real.cos_int_mul_pi n)
  simpa [mul_comm] using h

end OMA.S_mo_275952

open OMA.S_mo_275952

theorem OMA.solution : type_of% @OMA.S_mo_275952.main := by
  classical
  intro μ a b z ha hb
  have ha' : a*z ≠ 0 := Complex.slitPlane_ne_zero ha
  have hb' : b*z ≠ 0 := Complex.slitPlane_ne_zero hb
  constructor
  · intro ν hn
    have hn' : ¬ ∃ n : ℤ, ν = (n : ℂ) := fun ⟨n, h⟩ => hn n h
    rw [modifiedK, if_neg hn']
    have hh := ((conv_sum (μ := μ) ha' hb' (-ν)).sub (conv_sum (μ := μ) ha' hb' ν)).mul_left
      ((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν)))
    rw [← mul_sub] at hh
    simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hh
  · intro n
    rw [modifiedK, if_pos (show ∃ m : ℤ, (n : ℂ) = (m : ℂ) from ⟨n,rfl⟩), cos_order]
    have hh := ((conv_deriv (μ := μ) ha' hb' (-(n : ℂ))).add (conv_deriv (μ := μ) ha' hb' (n : ℂ))).mul_left
      ((-1 : ℂ) ^ (n+1 : ℤ) / 2)
    have he : (-1 : ℂ)^n * (-1 : ℂ)^n = 1 := by rw [← mul_zpow]; norm_num
    have hinv : ((-1 : ℂ)^n)⁻¹ = (-1 : ℂ)^n := inv_eq_of_mul_eq_one_right he
    have hfactor : (-1 : ℂ)^(n+1 : ℤ) / 2 = - (2 * (-1 : ℂ)^n)⁻¹ := by
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one, div_eq_mul_inv, mul_inv_rev, hinv]
      ring
    rw [← mul_add] at hh
    rw [hfactor] at hh ⊢
    simpa only [div_eq_mul_inv, mul_neg, neg_mul, mul_assoc, mul_left_comm, mul_comm] using hh
