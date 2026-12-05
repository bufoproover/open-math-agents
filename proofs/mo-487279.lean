import OMAStatements.S_mo_487279

open OMA.S_mo_487279 MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace OMA.Mo487279

theorem gcd_sum (n k : ℕ) (hn : 0 < n) :
    (∑ j ∈ Finset.Icc 1 k, (Nat.gcd n j : ℝ)) =
      ∑ d ∈ n.divisors, (Nat.totient d : ℝ) * (k / d : ℕ) := by
  classical
  calc
    _ = ∑ j ∈ Finset.Icc 1 k, ∑ d ∈ n.divisors,
        (if d ∣ j then (Nat.totient d : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.sum_filter]
      have he : n.divisors.filter (· ∣ j) = (Nat.gcd n j).divisors := by
        ext d
        have h : Nat.gcd n j ≠ 0 := (Nat.gcd_pos_of_pos_left _ hn).ne'
        simp [Nat.mem_divisors, hn.ne', h, Nat.dvd_gcd_iff]
      rw [he, ← Nat.cast_sum, Nat.sum_totient]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 2
      have he : Finset.Icc 1 k = Finset.Ioc 0 k := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_Ioc]
        omega
      rw [he, Nat.Ioc_filter_dvd_card_eq_div]

theorem floor_limit (d : ℕ) :
    Tendsto (fun k : ℕ => ((k / d : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 (1 / (d : ℝ))) := by
  have h := (tendsto_nat_floor_mul_div_atTop (a := 1 / (d : ℝ)) (by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.congr (fun k => ?_)
  change (⌊(1 / (d : ℝ)) * (k : ℝ)⌋₊ : ℝ) / (k : ℝ) = _
  rw [one_div, inv_mul_eq_div, Nat.floor_div_natCast, Nat.floor_natCast]

theorem averages_eq (k i : ℕ) : averages k i =
    (∑ d ∈ (i+1).divisors, (d.totient : ℝ) * (k / d : ℕ)) / k := by
  unfold averages
  congr 1
  rw [← gcd_sum _ _ (Nat.succ_pos i)]
  apply Finset.sum_bij (fun j _ => j + 1)
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]
    omega
  · intro a _ b _ h
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rfl

theorem point_limit (i : ℕ) :
    Tendsto (fun k => averages k i) atTop (𝓝 (gcdMean i)) := by
  simp only [averages_eq, Finset.sum_div, mul_div_assoc, gcdMean]
  apply tendsto_finsetSum
  intro d hd
  simpa only [mul_one_div] using (floor_limit d).const_mul (Nat.totient d : ℝ)

theorem weight_real (i : ℕ) : (weight i).toReal = (1 / 2 : ℝ) ^ (i + 1) := by
  exact ENNReal.toReal_ofReal (by positivity)

theorem weight_finite (i : ℕ) : weight i ≠ ⊤ := by
  simp [weight]

theorem weight_sum : HasSum (fun i => (weight i).toReal) 1 := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).mul_right (1 / 2)
  simpa only [weight_real, pow_succ, show (1 - (1 / 2 : ℝ))⁻¹ * (1 / 2) = 1 by norm_num]
    using h

theorem prob : IsProbabilityMeasure law where
  measure_univ := by
    have he : ∀ i, weight i = ENNReal.ofReal ((weight i).toReal) := fun i =>
      (ENNReal.ofReal_toReal (weight_finite i)).symm
    simp only [law, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    conv_lhs => arg 1; ext i; rw [he i]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => ENNReal.toReal_nonneg (a := weight i))
      weight_sum.summable, weight_sum.tsum_eq, ENNReal.ofReal_one]

theorem map_law : Measure.map gcdMean law =
    Measure.sum (fun i => weight i • Measure.dirac (gcdMean i)) := by
  rw [law, Measure.map_sum (measurable_of_countable gcdMean).aemeasurable]
  congr 1
  funext i
  rw [Measure.map_smul, Measure.map_dirac]

theorem weighted_integral (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hs : Summable (fun i => (weight i).toReal * f i)) :
    Integrable f law ∧ (∫ i, f i ∂law) = ∑' i, (weight i).toReal * f i := by
  have hnorm : Summable (fun i => (weight i).toReal * ‖f i‖) := by
    simpa only [Real.norm_of_nonneg (hf _)] using hs
  refine ⟨(integrable_sum_dirac_iff weight_finite).2 hnorm, ?_⟩
  unfold law
  rw [integral_sum_dirac_eq_tsum weight_finite hnorm]
  simp only [smul_eq_mul]

theorem avg_nonneg (i : ℕ) : 0 ≤ gcdMean i := by
  unfold gcdMean
  positivity

theorem avg_le (i : ℕ) : gcdMean i ≤ ((i + 1 : ℕ) : ℝ) := by
  unfold gcdMean
  calc
    _ ≤ ∑ d ∈ (i+1).divisors, (Nat.totient d : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact div_le_self (by positivity) (by exact_mod_cast Nat.pos_of_mem_divisors hd)
    _ = _ := by rw [← Nat.cast_sum, Nat.sum_totient]

theorem weight_bound (k : ℕ) : Summable (fun i => (weight i).toReal * ((i + 1 : ℕ) : ℝ) ^ k) := by
  have h := (summable_pow_mul_geometric_of_norm_lt_one k (r := (1 / 2 : ℝ)) (by norm_num)).comp_injective
    (i := Nat.succ) Nat.succ_injective
  simpa only [Function.comp_def, weight_real, Nat.succ_eq_add_one, mul_comm] using h

theorem moment_summable (k : ℕ) : Summable (fun i => (weight i).toReal * gcdMean i ^ k) := by
  apply (weight_bound k).of_nonneg_of_le
  · intro i
    exact mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (avg_nonneg i) _)
  · intro i
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (avg_nonneg i) (avg_le i) _) ENNReal.toReal_nonneg

theorem centered_summable : Summable (fun i => (weight i).toReal * (gcdMean i - mean) ^ 2) := by
  apply (((moment_summable 2).mul_left 2).add (weight_sum.summable.mul_left (2 * mean ^ 2))).of_nonneg_of_le
  · intro i
    positivity
  · intro i
    have h : (gcdMean i - mean) ^ 2 ≤ 2 * gcdMean i ^ 2 + 2 * mean ^ 2 := by
      nlinarith [sq_nonneg (gcdMean i + mean)]
    change _ ≤ 2 * ((weight i).toReal * gcdMean i ^ 2) + (2 * mean ^ 2) * (weight i).toReal
    calc
      _ ≤ (weight i).toReal * (2 * gcdMean i ^ 2 + 2 * mean ^ 2) :=
        mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg
      _ = _ := by ring

end OMA.Mo487279

open OMA.Mo487279

theorem OMA.solution : type_of% @OMA.S_mo_487279.main := by
  let : IsProbabilityMeasure law := prob
  have hlim : TendstoInMeasure law averages atTop gcdMean :=
    tendstoInMeasure_of_tendsto_ae (fun k => (measurable_of_countable (averages k)).aestronglyMeasurable)
      (Eventually.of_forall point_limit)
  have hfirst := weighted_integral gcdMean avg_nonneg (by simpa only [pow_one] using moment_summable 1)
  have hsecond := weighted_integral (fun i => (gcdMean i - mean) ^ 2)
    (fun i => sq_nonneg _) centered_summable
  exact ⟨prob, hlim, map_law, hfirst.1, hfirst.2, hsecond.1, hsecond.2⟩
