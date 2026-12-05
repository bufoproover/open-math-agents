import OMAStatements.S_mo_498254

open Filter Set Finset MeasureTheory

namespace OMA.Counter498254

noncomputable def node (m j : ℕ) : ℝ := Real.sqrt (((m : ℝ) + 1)^2 + j) - (m + 1)

lemma node_sq (m j : ℕ) : (node m j + (m + 1))^2 = ((m : ℝ) + 1)^2 + j := by
  rw [node, sub_add_cancel, Real.sq_sqrt (by positivity)]

lemma node_mem {m j : ℕ} (hj : j ≤ m) : node m j ∈ Icc (0 : ℝ) 1 := by
  have hm : (0 : ℝ) ≤ m := by positivity
  have hnj : (j : ℝ) ≤ m := by exact_mod_cast hj
  have hp : 0 ≤ node m j + (m + 1) := by rw [node, sub_add_cancel]; positivity
  have hs := node_sq m j
  constructor
  · change 0 ≤ node m j
    by_contra! h
    have := sq_lt_sq' (show -((m : ℝ) + 1) < node m j + (m + 1) by linarith) (show node m j + (m + 1) < (m : ℝ) + 1 by linarith)
    linarith [Nat.cast_nonneg (α := ℝ) j]
  · change node m j ≤ 1
    by_contra! h
    have := sq_lt_sq' (show -(node m j + (m + 1)) < (m : ℝ) + 2 by linarith) (show (m : ℝ) + 2 < node m j + (m + 1) by linarith)
    nlinarith

lemma node_sep {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    |(i : ℝ) - j| ≤ 4 * ((m : ℝ) + 1) * |node m i - node m j| := by
  have he : (i : ℝ) - j = (node m i + node m j + 2 * ((m : ℝ) + 1)) * (node m i - node m j) := by
    nlinarith [node_sq m i, node_sq m j]
  have h0 := (node_mem hi).1
  have h1 := (node_mem hi).2
  have h2 := (node_mem hj).1
  have h3 := (node_mem hj).2
  rw [he, abs_mul, abs_of_nonneg (by positivity)]
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) m]

lemma node_inj (m : ℕ) : Function.Injective (node m) := by
  intro i j h
  have e := node_sq m i
  rw [h, node_sq] at e
  exact_mod_cast (add_left_cancel e).symm

lemma prod_abs_nat (m i : ℕ) (hi : i ≤ m) :
    ∏ j ∈ (range (m+1)).erase i, |(i : ℝ) - j| = (i.factorial : ℝ) * ((m-i).factorial : ℝ) := by
  induction m generalizing i with
  | zero => have : i = 0 := by omega
            simp [this]
  | succ m ih =>
    by_cases h : i = m+1
    · subst i
      rw [range_add_one, erase_insert notMem_range_self]
      simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
      rw [← prod_range_reflect (fun j : ℕ => |((m+1 : ℕ) : ℝ) - (j : ℝ)|)]
      simp only [Nat.add_sub_cancel]
      calc
        _ = ∏ j ∈ range (m+1), ((j : ℝ)+1) := by
          apply prod_congr rfl
          intro j hj
          have hj' : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          rw [Nat.cast_sub hj', Nat.cast_add, Nat.cast_one, show (m : ℝ) + 1 - ((m : ℝ) - j) = j+1 by ring, abs_of_nonneg (by positivity)]
        _ = _ := by exact_mod_cast Finset.prod_range_add_one_eq_factorial (m+1)
    · have hi' : i ≤ m := by omega
      rw [range_add_one, erase_insert_of_ne (Ne.symm h), prod_insert (by simp)]
      rw [ih i hi']
      have he : m+1-i = (m-i)+1 := by omega
      rw [he, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have hii : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi'
      rw [abs_of_nonpos (show (i : ℝ) - ((m : ℝ)+1) ≤ 0 by linarith), neg_sub]
      rw [Nat.cast_add, Nat.cast_sub hi', Nat.cast_one]
      ring

noncomputable def basis (m : ℕ) (v : ℕ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (Lagrange.basis (range (m+1)) v j).eval t

lemma basis_prod (m : ℕ) (v : ℕ → ℝ) (j : ℕ) (t : ℝ) :
    basis m v j t = ∏ i ∈ (range (m+1)).erase j, (t-v i)/(v j-v i) := by
  rw [basis, Lagrange.basis]
  change (Polynomial.evalRingHom t) _ = _
  rw [map_prod]
  simp [Lagrange.basisDivisor, div_eq_mul_inv, mul_comm]

lemma basis_exact (m : ℕ) (v : ℕ → ℝ) (hv : Function.Injective v) (k : ℕ) (hk : k ≤ m) (t : ℝ) :
    ∑ j ∈ range (m+1), basis m v j t * (v j)^k = t^k := by
  have hdeg : (Polynomial.X ^ k : Polynomial ℝ).degree < ↑(range (m+1)).card := by
    rw [Polynomial.degree_X_pow, card_range]
    exact_mod_cast (show k < m+1 by omega)
  have eq := congrArg (Polynomial.evalRingHom t) (Lagrange.eq_interpolate hv.injOn hdeg)
  rw [Lagrange.interpolate] at eq
  simpa [basis, mul_comm] using eq.symm

noncomputable def weights (m : ℕ) (v : ℕ → ℝ) (j : ℕ) : ℝ := ∫ t in (0:ℝ)..1, basis m v j t

lemma weight_moment (m : ℕ) (v : ℕ → ℝ) (hv : Function.Injective v) (k : ℕ) (hk : k ≤ m) :
    ∑ j ∈ range (m+1), (weights m v j : ℂ) * (v j : ℂ)^k = ∫ t : ℝ in (0:ℝ)..1, (t : ℂ)^k := by
  have he : (∑ j ∈ range (m+1), weights m v j * (v j)^k) = ∫ t : ℝ in (0:ℝ)..1, t^k := by
    simp only [weights, ← intervalIntegral.integral_mul_const]
    rw [← intervalIntegral.integral_finsetSum]
    · congr 1
      ext t
      exact basis_exact m v hv k hk t
    · intro i hi
      apply Continuous.intervalIntegrable
      exact (Polynomial.continuous _).mul continuous_const
  have hc := congrArg Complex.ofReal he
  push_cast at hc
  simpa only [← intervalIntegral.integral_ofReal, Complex.ofReal_pow] using hc

lemma exp_nat_real (x : ℝ) (n : ℕ) : Real.exp (x * (n : ℝ)) = Real.exp x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add, ih, pow_succ]

lemma exp_nat_complex (x : ℂ) (n : ℕ) : Complex.exp (x * (n : ℂ)) = Complex.exp x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, Complex.exp_add, ih, pow_succ]

noncomputable def cwt (m j : ℕ) : ℝ := weights m (node m) j

lemma weight_bound (m : ℕ) : ∑ j ∈ range (m+1), |cwt m j| ≤ (Real.exp 5)^(m+1) := by
  have hbound (i : ℕ) (hi : i ≤ m) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      |basis m (node m) i t| ≤ Real.exp (4*((m:ℝ)+1)) * (m.choose i : ℝ) := by
    let s := (range (m+1)).erase i
    have hc : s.card = m := by simp [s, card_erase_of_mem (Finset.mem_range.mpr (by omega : i < m+1))]
    have fact : (m.choose i : ℝ) * (i.factorial : ℝ) * ((m-i).factorial : ℝ) = m.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
    rw [basis_prod, Finset.abs_prod]
    change ∏ j ∈ s, |(t-node m j)/(node m i-node m j)| ≤ _
    calc
      _ ≤ ∏ j ∈ s, (4*((m:ℝ)+1))/|(i:ℝ)-j| := by
        apply prod_le_prod (fun j _ => abs_nonneg _) (fun j hj => ?_)
        have hje : j ≠ i := (mem_erase.mp hj).1
        have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp (mem_erase.mp hj).2)
        have hj' : (i:ℝ) ≠ (j:ℝ) := by exact_mod_cast hje.symm
        have hv' : node m i ≠ node m j := fun he => hje (node_inj m he).symm
        rw [abs_div, div_le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hv')) (abs_pos.mpr (sub_ne_zero.mpr hj'))]
        have hnum : |t - node m j| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, (node_mem hjm).2], by linarith [ht.2, (node_mem hjm).1]⟩
        exact (mul_le_of_le_one_left (abs_nonneg _) hnum).trans (node_sep hi hjm)
      _ = (4*((m:ℝ)+1))^m / ((i.factorial : ℝ) * ((m-i).factorial : ℝ)) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, hc, prod_abs_nat m i hi]
      _ = ((4*((m:ℝ)+1))^m / (m.factorial : ℝ)) * (m.choose i : ℝ) := by
        field_simp
        nlinarith only [fact]
      _ ≤ _ := by gcongr; exact Real.pow_div_factorial_le_exp _ (by positivity) _
  calc
    _ ≤ ∑ i ∈ range (m+1), Real.exp (4*((m:ℝ)+1)) * (m.choose i : ℝ) := by
      apply sum_le_sum
      intro i hi
      have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0:ℝ)) (b := 1) (f := basis m (node m) i) (C := Real.exp (4*((m:ℝ)+1)) * (m.choose i : ℝ))
        (fun t ht => by
          rw [Real.norm_eq_abs]
          exact hbound i hi' t (Ioc_subset_Icc_self (by simpa [uIoc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using ht)))
      simpa [cwt, weights, Real.norm_eq_abs] using hh
    _ = Real.exp (4*((m:ℝ)+1)) * 2^m := by
      rw [← mul_sum, show ∑ j ∈ range (m+1), (m.choose j : ℝ) = 2^m by exact_mod_cast Nat.sum_range_choose m]
    _ ≤ _ := by
      have he : (2:ℝ) ≤ Real.exp 1 := by
        have hh := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 by norm_num) 2
        norm_num [sum_range_succ] at hh ⊢
        exact hh
      calc
        _ ≤ Real.exp (4*((m:ℝ)+1)) * (Real.exp 1)^m := by gcongr
        _ = Real.exp (4*((m:ℝ)+1) + (m:ℝ)) := by rw [← exp_nat_real, one_mul, ← Real.exp_add]
        _ ≤ _ := by rw [← exp_nat_real]; push_cast; gcongr; linarith

lemma exp_series (x : ℝ) : HasSum (fun n : ℕ => x^n/(n.factorial : ℝ)) (Real.exp x) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  simpa [Real.exp_eq_exp_ℝ, div_eq_mul_inv, mul_comm] using h

lemma trunc_bound (B : ℝ) (hB : 1 ≤ B) (x : ℂ) (k : ℕ) :
    ‖Complex.exp x - ∑ j ∈ range k, x^j / (j.factorial : ℂ)‖ ≤ (1/B)^k * Real.exp (B*‖x‖) := by
  apply (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum x k).trans
  have h₁ := (exp_series ‖x‖).summable.sum_add_tsum_nat_add k
  have h₂ := (exp_series (B*‖x‖)).summable.sum_add_tsum_nat_add k
  rw [(exp_series ‖x‖).tsum_eq] at h₁
  rw [(exp_series (B*‖x‖)).tsum_eq] at h₂
  rw [← h₁]
  simp only [add_sub_cancel_left]
  have bp : 0 < B := by linarith
  calc
    _ ≤ ∑' j : ℕ, (1/B)^k * ((B*‖x‖)^(j+k)/((j+k).factorial : ℝ)) := by
      apply Summable.tsum_le_tsum
      · intro j
        rw [← mul_div_assoc, mul_pow, pow_add B j k]
        gcongr
        calc
          ‖x‖ ^ (j+k) = (1/B)^k * (B^k * ‖x‖^(j+k)) := by
            rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ bp.ne', one_pow, one_mul]
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hB)
      · exact (exp_series ‖x‖).summable.comp_injective (fun _ _ h => Nat.add_right_cancel h)
      · exact ((exp_series (B*‖x‖)).summable.comp_injective (fun _ _ h => Nat.add_right_cancel h)).mul_left _
    _ ≤ _ := by
      rw [tsum_mul_left, ← h₂]
      gcongr
      have ht : 0 ≤ ∑ j ∈ range k, (B*‖x‖)^j / (j.factorial : ℝ) := by positivity
      linarith

noncomputable def quadr (m : ℕ) (w : ℂ) : ℂ :=
  ∑ j ∈ range (m+1), (cwt m j : ℂ) * Complex.exp (w * (node m j : ℂ))
noncomputable def jint (w : ℂ) : ℂ := ∫ t : ℝ in (0:ℝ)..1, Complex.exp (w * (t : ℂ))
noncomputable def trunc (k : ℕ) (w : ℂ) (t : ℝ) : ℂ :=
  ∑ j ∈ range k, (w * (t : ℂ)) ^ j / (j.factorial : ℂ)

lemma quad_error (m : ℕ) (B R : ℝ) (hB : 1 ≤ B) (w : ℂ) (hw : ‖w‖ ≤ R) :
    ‖quadr m w - jint w‖ ≤ 2 * Real.exp (B*R) * (Real.exp 5 / B)^(m+1) := by
  let C := (1/B)^(m+1) * Real.exp (B*R)
  have hb : 0 ≤ B := by linarith
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  have ht (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖Complex.exp (w * (t : ℂ)) - trunc (m+1) w t‖ ≤ C := by
    refine (trunc_bound B hB _ _).trans ?_
    have hn : ‖w * (t : ℂ)‖ ≤ R := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_right (norm_nonneg _) ht.2).trans hw
    dsimp [C]
    gcongr
  have hp (t : ℝ) : trunc (m+1) w t = ∑ k ∈ range (m+1), (w^k / (k.factorial : ℂ)) * (t : ℂ)^k := by
    apply sum_congr rfl
    intro k hk
    rw [mul_pow, div_mul_eq_mul_div]
  have hmom (k : ℕ) (hk : k ≤ m) : ∑ j ∈ range (m+1), (cwt m j : ℂ) * (node m j : ℂ)^k = ∫ t : ℝ in (0:ℝ)..1, (t : ℂ)^k :=
    weight_moment m (node m) (node_inj m) k hk
  have hq : ∑ j ∈ range (m+1), (cwt m j : ℂ) * trunc (m+1) w (node m j) = ∫ t : ℝ in (0:ℝ)..1, trunc (m+1) w t := by
    simp_rw [hp, mul_sum]
    rw [sum_comm, intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro k hk
      simp_rw [mul_left_comm (cwt m _ : ℂ), ← mul_sum, hmom k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), intervalIntegral.integral_const_mul]
    · intro k hk
      exact (continuous_const.mul (Complex.continuous_ofReal.pow k)).intervalIntegrable _ _
  have hr : ‖quadr m w - (∑ j ∈ range (m+1), (cwt m j : ℂ) * trunc (m+1) w (node m j))‖ ≤ (Real.exp 5)^(m+1)*C := by
    rw [quadr, ← sum_sub_distrib]
    simp_rw [← mul_sub]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ range (m+1), |cwt m j| * C := by
        apply sum_le_sum
        intro j hj
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (ht _ (node_mem (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))) (abs_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (weight_bound m) C0
  have hi : ‖jint w - (∫ t : ℝ in (0:ℝ)..1, trunc (m+1) w t)‖ ≤ C := by
    rw [jint, ← intervalIntegral.integral_sub]
    · simpa only [sub_zero, abs_one, mul_one] using
        (intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t : ℝ => Complex.exp (w * (t : ℂ)) - trunc (m+1) w t)
          (a := 0) (b := 1) (C := C) (fun t ht' =>
            ht t (Ioc_subset_Icc_self (by simpa [uIoc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using ht'))))
    · exact ((continuous_const.mul Complex.continuous_ofReal).cexp).intervalIntegrable _ _
    · have hcont : Continuous (trunc (m+1) w) := by unfold trunc; fun_prop
      exact hcont.intervalIntegrable _ _
  have hE : 1 ≤ Real.exp 5 ^ (m+1) := one_le_pow₀ (Real.one_le_exp (by norm_num))
  rw [hq] at hr
  calc
    _ ≤ ‖quadr m w - (∫ t : ℝ in (0:ℝ)..1, trunc (m+1) w t)‖ +
        ‖jint w - (∫ t : ℝ in (0:ℝ)..1, trunc (m+1) w t)‖ := by
      simpa only [dist_eq_norm] using dist_triangle_right (quadr m w) (jint w) (∫ t : ℝ in (0:ℝ)..1, trunc (m+1) w t)
    _ ≤ Real.exp 5 ^ (m+1) * C + C := add_le_add hr hi
    _ ≤ Real.exp 5 ^ (m+1) * C + Real.exp 5 ^ (m+1) * C := by gcongr; exact le_mul_of_one_le_left C0 hE
    _ = _ := by dsimp [C]; rw [div_eq_mul_one_div, mul_pow]; ring

lemma jint_mul (w : ℂ) : w * jint w = Complex.exp w - 1 := by
  by_cases h : w = 0
  · simp [h]
  rw [jint, integral_exp_mul_complex h]
  simp [h, div_eq_mul_inv, mul_comm]

abbrev Idx := (m : ℕ) × Fin (m+1)
noncomputable def freq (i : Idx) : ℝ := (i.1 : ℝ) + 1 + node i.1 i.2
noncomputable def term (w : ℂ) (i : Idx) : ℂ := (cwt i.1 i.2 : ℂ) * Complex.exp (w * (freq i : ℂ))
noncomputable def block (m : ℕ) (w : ℂ) : ℂ := ∑ j : Fin (m+1), term w ⟨m,j⟩
noncomputable def err (m : ℕ) (w : ℂ) : ℂ :=
  w * block m w - (Complex.exp w - 1) * Complex.exp (w * ((m+1 : ℕ) : ℂ))
noncomputable def numer (w : ℂ) : ℂ := (∑' m, err m w) - Complex.exp w

lemma block_factor (m : ℕ) (w : ℂ) :
    block m w = Complex.exp (w * ((m+1 : ℕ) : ℂ)) * quadr m w := by
  rw [block, quadr, Finset.sum_range, mul_sum]
  congr 1
  ext j
  simp only [term, freq, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Nat.cast_add, Nat.cast_one, mul_add, Complex.exp_add]
  ring

lemma err_bound (R : ℝ) (hR : 0 ≤ R) : ∃ A : ℝ, ∀ (m : ℕ) (w : ℂ), ‖w‖ ≤ R → ‖err m w‖ ≤ A * (1/2)^(m+1) := by
  let B := 2 * Real.exp R * Real.exp 5
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [Real.one_le_exp hR, Real.one_le_exp (show (0:ℝ) ≤ 5 by norm_num)]
  refine ⟨R * (2 * Real.exp (B*R)), fun m w hw => ?_⟩
  have e : err m w = w * Complex.exp (w * ((m+1 : ℕ) : ℂ)) * (quadr m w - jint w) := by
    rw [err, block_factor, ← jint_mul]
    ring
  rw [e, norm_mul, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, exp_nat_real]
  have hre : w.re ≤ R := (Complex.re_le_norm w).trans hw
  calc
    _ ≤ R * Real.exp R ^ (m+1) * (2 * Real.exp (B*R) * (Real.exp 5 / B)^(m+1)) := by
      gcongr
      exact quad_error m B R hB w hw
    _ = _ := by
      have hh : Real.exp R * (Real.exp 5 / B) = 1/2 := by dsimp [B]; field_simp
      rw [← hh, mul_pow]
      ring

lemma numer_ana (w : ℂ) : AnalyticAt ℂ numer w := by
  obtain ⟨A,hA⟩ := err_bound (‖w‖+1) (by positivity)
  let U : Set ℂ := Metric.ball 0 (‖w‖+1)
  have sA : Summable (fun m : ℕ => A * (1/2:ℝ)^(m+1)) := by
    simpa only [pow_succ', mul_assoc] using (summable_geometric_of_norm_lt_one (show ‖(1/2:ℝ)‖ < 1 by norm_num)).mul_left (A*(1/2))
  have hd (m : ℕ) : Differentiable ℂ (err m) := by
    unfold err block term
    fun_prop
  have hdiff : DifferentiableOn ℂ (fun w => ∑' m, err m w) U :=
    Complex.differentiableOn_tsum_of_summable_norm sA (fun m => (hd m).differentiableOn) Metric.isOpen_ball
      (fun m z hz => hA m z (le_of_lt (by simpa [U, Metric.mem_ball, dist_zero_right] using hz)))
  have hw : w ∈ U := by simp [U, Metric.mem_ball, dist_zero_right]
  exact (hdiff.sub Complex.differentiable_exp.differentiableOn).analyticAt (Metric.isOpen_ball.mem_nhds hw)

lemma block_sum (w : ℂ) (hw : w.re ≤ -6) : HasSum (term w) (numer w / w) := by
  have H : Summable fun i : Idx => ‖term w i‖ := by
    apply (summable_sigma_of_nonneg (fun i : Idx => norm_nonneg (term w i))).mpr
    refine ⟨fun m => summable_of_hasFiniteSupport (Set.toFinite _), ?_⟩
    have hs : Summable (fun m : ℕ => Real.exp (-1)^(m+1)) := by
      simpa only [pow_succ] using (summable_geometric_of_norm_lt_one (show ‖Real.exp (-1)‖ < 1 by rw [Real.norm_eq_abs, Real.abs_exp]; exact Real.exp_lt_one_iff.mpr (by norm_num))).mul_right (Real.exp (-1))
    apply hs.of_nonneg_of_le (fun m => tsum_nonneg (fun j => norm_nonneg _))
    intro m
    rw [tsum_fintype]
    calc
      _ ≤ ∑ j : Fin (m+1), |cwt m j| * Real.exp (-6)^(m+1) := by
        apply sum_le_sum
        intro j hj
        have hn := (node_mem (Nat.le_of_lt_succ j.isLt)).1
        have hp : 0 ≤ (m:ℝ)+1+(node m j) := by positivity
        rw [term, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← exp_nat_real]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply Real.exp_le_exp.mpr
        change w.re * ((m:ℝ)+1+(node m j)) ≤ -6 * ((m+1 : ℕ) : ℝ)
        push_cast
        exact (mul_le_mul_of_nonneg_right hw hp).trans (by linarith)
      _ = ∑ j ∈ range (m+1), |cwt m j| * Real.exp (-6)^(m+1) :=
        (Finset.sum_range (fun j => |cwt m j| * Real.exp (-6)^(m+1))).symm
      _ ≤ Real.exp 5 ^ (m+1) * Real.exp (-6)^(m+1) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (weight_bound m) (by positivity)
      _ = _ := by rw [← mul_pow, ← Real.exp_add]; norm_num
  have hblocks := H.of_norm.hasSum.sigma (fun m => (hasSum_fintype (fun j : Fin (m+1) => term w ⟨m,j⟩)))
  have hgeom : HasSum (fun m : ℕ => (Complex.exp w - 1) * Complex.exp (w * ((m+1 : ℕ) : ℂ))) (-Complex.exp w) := by
    have he : ‖Complex.exp w‖ < 1 := by rw [Complex.norm_exp, Real.exp_lt_one_iff]; linarith
    have hne : 1 - Complex.exp w ≠ 0 := sub_ne_zero.mpr (by intro hh; rw [← hh, norm_one] at he; exact (lt_irrefl 1) he)
    have hs := ((hasSum_geometric_of_norm_lt_one he).mul_left ((Complex.exp w - 1) * Complex.exp w))
    have hh : ((Complex.exp w - 1) * Complex.exp w) * (1 - Complex.exp w)⁻¹ = -Complex.exp w := by field_simp; ring
    rw [hh] at hs
    simpa only [exp_nat_complex, pow_succ', ← mul_assoc] using hs
  have herr := (hblocks.mul_left w).sub hgeom
  have hx : numer w = w * (∑' i : Idx, term w i) := by
    unfold numer
    have hh := herr.tsum_eq
    change (∑' m, err m w) = _ at hh
    rw [hh]
    ring
  have hn : w ≠ 0 := by intro he; rw [he, Complex.zero_re] at hw; norm_num at hw
  rw [hx, mul_div_cancel_left₀ _ hn]
  exact H.of_norm.hasSum

def index (i : Idx) : ℕ := (i.1+1)^2 + i.2 - 1
lemma index_inj : Function.Injective index := by
  rintro ⟨m,i⟩ ⟨n,j⟩ h
  change (m+1)^2 + i.val - 1 = (n+1)^2 + j.val - 1 at h
  have im := i.isLt
  have jn := j.isLt
  have hm : m = n := by
    rcases lt_trichotomy m n with hlt | heq | hgt
    · exfalso
      have hb : (m+2)^2 ≤ (n+1)^2 := Nat.pow_le_pow_left (by omega) 2
      have ha : (m+1)^2 + i.val < (m+2)^2 := by nlinarith
      have hp : 0 < (m+1)^2 := by positivity
      omega
    · exact heq
    · exfalso
      have hb : (n+2)^2 ≤ (m+1)^2 := Nat.pow_le_pow_left (by omega) 2
      have ha : (n+1)^2 + j.val < (n+2)^2 := by nlinarith
      have hp : 0 < (n+1)^2 := by positivity
      omega
  subst n
  congr 1
  apply Fin.ext
  have hp : 0 < (m+1)^2 := by positivity
  omega

lemma index_freq (i : Idx) :
    Real.rpow ((index i + 1 : ℕ) : ℝ) (1 / (2 : ℝ)) = freq i := by
  have hp : 0 < (i.1+1)^2 := by positivity
  have h : index i + 1 = (i.1+1)^2 + i.2 := by unfold index; omega
  change ((index i + 1 : ℕ) : ℝ) ^ (1 / (2 : ℝ)) = _
  rw [h, ← Real.sqrt_eq_rpow]
  push_cast
  unfold freq node
  ring

noncomputable def pole : ℂ := 1 - 6 * Complex.I
noncomputable def param (z : ℂ) : ℂ := Complex.I * (z-pole)
noncomputable def coeff : ℕ → ℂ :=
  fun n => Function.extend index (term (-Complex.I * pole)) (fun _ => 0) (n-1)

lemma reindex {z q : ℂ} (h : HasSum (term (param z)) q) :
    HasSum (OMA.S_mo_498254.term 2 coeff z) q := by
  apply (index_inj.hasSum_iff (fun n hn => ?_)).mp
  · convert h using 1
    funext i
    simp only [Function.comp_apply, OMA.S_mo_498254.term, coeff, Nat.add_sub_cancel, index_inj.extend_apply]
    have hfreq : Real.rpow ((index i : ℝ) + 1) (1 / ((2 : ℕ) : ℝ)) = freq i := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using index_freq i
    rw [hfreq]
    simp only [term]
    rw [mul_assoc, ← Complex.exp_add]
    congr 1
    unfold param
    ring
  · simp [OMA.S_mo_498254.term, coeff, Function.extend_apply' _ _ _ hn]

lemma param_re (z : ℂ) : (param z).re = -z.im-6 := by
  simp [param, pole, Complex.mul_re, Complex.sub_im, Complex.mul_im]
  ring

lemma pole_off_axis : (pole^2).im ≠ 0 := by
  norm_num [pole, pow_two, Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im]

lemma order_counter : Meromorphic (fun z => numer (param z) / param z) ∧
    (∀ z, meromorphicOrderAt (fun z => numer (param z) / param z) z < 0 → z = pole) ∧
    meromorphicOrderAt (fun z => numer (param z) / param z) pole = (-1 : ℤ) := by
  let f := fun z => numer (param z) / param z
  have hpar (z : ℂ) : AnalyticAt ℂ param z := analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  have hn (z : ℂ) : AnalyticAt ℂ (fun w => numer (param w)) z := (numer_ana _).comp (hpar z)
  have hf : Meromorphic f := fun z => (hn z).meromorphicAt.div (hpar z).meromorphicAt
  have numer_zero : numer 0 = -1 := by simp [numer, err]
  refine ⟨hf, fun z hz => ?_, ?_⟩
  · by_contra hp
    exact (not_lt_of_ge ((hn z).div (hpar z) (mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hp))).meromorphicOrderAt_nonneg) hz
  · apply (meromorphicOrderAt_eq_int_iff (hf pole)).mpr
    refine ⟨fun z => numer (param z) / Complex.I, (hn pole).div analyticAt_const Complex.I_ne_zero, ?_, ?_⟩
    · simp [param, numer_zero, Complex.I_ne_zero]
    · exact Eventually.of_forall (fun z => by simp [f, param, div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc])

end OMA.Counter498254

open OMA.Counter498254

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498254.main) := by
  classical
  intro claim
  let f (z : ℂ) := numer (param z) / param z
  obtain ⟨hf, hloc, hord⟩ := order_counter
  have hp : pole ≠ 0 := by intro h; apply pole_off_axis; simp [h]
  have hs (z : ℂ) (hz : meromorphicOrderAt f z < 0) : meromorphicOrderAt f z = ((-1 : ℤ) : WithTop ℤ) := by
    rw [show z = pole from hloc z hz]; exact hord
  have hr : ∃ rays : Finset ℂ, ∀ z : ℂ, meromorphicOrderAt f z < 0 →
      ∃ ω ∈ rays, ω ≠ 0 ∧ ∃ t : ℝ, 0 ≤ t ∧ z = (t : ℂ) * ω := by
    refine ⟨{pole}, fun z hz => ⟨pole, by simp, hp, 1, by norm_num, ?_⟩⟩
    simpa using hloc z hz
  have hneg : meromorphicOrderAt f pole < 0 := by
    change meromorphicOrderAt (fun z => numer (param z) / param z) pole < 0
    rw [hord]
    exact WithTop.coe_lt_coe.mpr (by norm_num : (-1 : ℤ) < 0)
  have hsum (z : ℂ) (hz : 0 < z.im) : HasSum (OMA.S_mo_498254.term 2 coeff z) (f z) := by
    apply reindex (block_sum _ ?_)
    rw [param_re]
    linarith
  exact pole_off_axis (claim 2 coeff f (by norm_num) hsum hf hs hr pole hneg)
