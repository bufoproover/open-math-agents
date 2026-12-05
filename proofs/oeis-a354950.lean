import OMAStatements.S_oeis_a354950

open Filter OMA.S_oeis_a354950

lemma a354950_count_bound (n : ℕ) (hn : 0 < n) : a n ≤ 2 ^ n := by
  classical
  let p := Nat.nth Nat.Prime (n - 1)
  let s := (Finset.range (p + 1)).filter Nat.Prime
  have hi : Set.Infinite {q : ℕ | Nat.Prime q} := by
    first | exact Nat.infinite_setOfPred_prime | exact Nat.infinite_setOf_prime
  have hp : Nat.Prime p := Nat.nth_mem_of_infinite hi (n - 1)
  have hs : s.card = n := by
    change ((Finset.range (p + 1)).filter Nat.Prime).card = n
    rw [← Nat.count_eq_card_filter_range, Nat.count_succ, if_pos hp]
    change Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1)) + 1 = n
    rw [Nat.count_nth_of_infinite hi]
    omega
  calc
    a n ≤ ((s.powerset : Finset (Finset ℕ)) : Set (Finset ℕ)).ncard := by
      unfold a
      apply Set.ncard_le_ncard_of_injOn Nat.primeFactors _ _ (Finset.finite_toSet _)
      · intro m hm
        apply Finset.mem_coe.mpr
        apply Finset.mem_powerset.mpr
        intro q hq
        have hqp : q ≤ p := calc
          q ≤ gpf m := Finset.le_sup (f := id) hq
          _ = p := hm.2.1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hqp), (Nat.mem_primeFactors.mp hq).1⟩
      · intro x hx y hy hxy
        rw [← Nat.prod_primeFactors_of_squarefree hx.1,
          ← Nat.prod_primeFactors_of_squarefree hy.1, hxy]
    _ = 2 ^ n := by rw [Set.ncard_coe_finset, Finset.card_powerset, hs]

lemma a354950_limit_zero :
    Tendsto (fun n : ℕ => Real.log (a n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))
      atTop (nhds 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' _ _ (hlog.const_div_atTop (Real.log 2))
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hnonneg : 0 ≤ Real.log (a n : ℝ) := by
      by_cases h : a n = 0
      · simp [h]
      · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ a n by omega))
    exact div_nonneg hnonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos hn').le)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hnpos : (0 : ℝ) < n := lt_trans zero_lt_one hn'
    have hlpos : 0 < Real.log (n : ℝ) := Real.log_pos hn'
    have hbound : Real.log (a n : ℝ) ≤ (n : ℝ) * Real.log 2 := by
      by_cases ha : a n = 0
      · simp only [ha, Nat.cast_zero, Real.log_zero]
        exact mul_nonneg hnpos.le (Real.log_nonneg (by norm_num))
      · have hpos : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero ha)
        have hle : (a n : ℝ) ≤ (2 : ℝ) ^ n := by
          exact_mod_cast (a354950_count_bound n (by omega))
        simpa only [Real.log_pow] using Real.log_le_log hpos hle
    calc
      Real.log (a n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))
          ≤ ((n : ℝ) * Real.log 2) / ((n : ℝ) * Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_right hbound (mul_nonneg hnpos.le hlpos.le)
      _ = Real.log 2 / Real.log (n : ℝ) := by
        rw [mul_div_mul_left _ _ (ne_of_gt hnpos)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a354950.main) := by
  rintro ⟨c, ht, hc, _⟩
  have he : c = 0 := tendsto_nhds_unique ht a354950_limit_zero
  rw [he] at hc
  norm_num at hc