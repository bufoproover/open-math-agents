import OMAStatements.S_mo_433512

open Filter
open scoped BigOperators

namespace OMA.Mo433512

lemma power_decay {x : ℝ} (hx : 1 < x) :
    Tendsto (fun s : ℝ => x ^ (-s)) atTop (nhds 0) := by
  simp only [Real.rpow_neg_eq_inv_rpow]
  have h : 0 < x⁻¹ := inv_pos.mpr (by linarith)
  exact tendsto_rpow_atTop_of_base_lt_one _ (by linarith) (inv_lt_one_of_one_lt₀ hx)

lemma zeta_limit : Tendsto (fun s : ℝ => (riemannZeta (s : ℂ)).re) atTop (nhds 1) := by
  have h₂ : Summable (fun k : ℕ => (k : ℝ) ^ (-2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hsum : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-2 : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h₂
  have hpoint (k : ℕ) : Tendsto (fun s : ℝ => ((k : ℝ) + 1) ^ (-s)) atTop
      (nhds (if k = 0 then (1 : ℝ) else 0)) := by
    by_cases hk : k = 0
    · subst k
      simp
    · rw [if_neg hk]
      apply power_decay
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      linarith
  have hbound : ∀ᶠ s : ℝ in atTop, ∀ k : ℕ,
      ‖((k : ℝ) + 1) ^ (-s)‖ ≤ ((k : ℝ) + 1) ^ (-2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs k
    have hk : 0 ≤ (k : ℝ) := by positivity
    have hk1 : 1 ≤ (k : ℝ) + 1 := by linarith
    have hnonneg : 0 ≤ ((k : ℝ) + 1) ^ (-s) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg hnonneg]
    exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
  have h := tendsto_tsum_of_dominated_convergence hsum hpoint hbound
  simp only [tsum_ite_eq] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
  have hs' : 1 < (s : ℂ).re := by simp; linarith
  have hcast : riemannZeta (s : ℂ) = ((∑' k : ℕ, ((k : ℝ) + 1) ^ (-s) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs', Complex.ofReal_tsum]
    apply tsum_congr
    intro k
    rw [Real.rpow_neg (by positivity), Complex.ofReal_inv, Complex.ofReal_cpow (by positivity)]
    simp only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, one_div]
  simp [hcast]

lemma factor_limit (i q : ℕ) (hi : 2 ≤ i) (hq : q ≤ i) :
    Tendsto (fun s : ℝ => (i : ℝ) ^ (-s) * (1 - (q : ℝ) ^ (s / 2)) ^ 2)
      atTop (nhds (if q = i then (1 : ℝ) else 0)) := by
  have hi' : (1 : ℝ) < (i : ℝ) := by exact_mod_cast (show 1 < i by omega)
  have hi₀ : (0 : ℝ) < (i : ℝ) := by linarith
  have hhalf : Tendsto (fun s : ℝ => s / 2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (2 * b)] with s hs
    linarith
  have hleft : Tendsto (fun s : ℝ => (i : ℝ) ^ (-(s / 2))) atTop (nhds 0) :=
    (power_decay hi').comp hhalf
  have hright : Tendsto (fun s : ℝ => ((q : ℝ) / (i : ℝ)) ^ (s / 2))
      atTop (nhds (if q = i then (1 : ℝ) else 0)) := by
    by_cases he : q = i
    · subst q
      simp [hi₀.ne']
    · rw [if_neg he]
      have hlt : (q : ℝ) < (i : ℝ) := by exact_mod_cast lt_of_le_of_ne hq he
      have hnonneg : 0 ≤ (q : ℝ) / (i : ℝ) := by positivity
      exact (tendsto_rpow_atTop_of_base_lt_one _ (by linarith)
        ((div_lt_one hi₀).2 hlt)).comp hhalf
  have hlim := (hleft.sub hright).pow 2
  have hval : (0 - (if q = i then (1 : ℝ) else 0)) ^ 2 = (if q = i then (1 : ℝ) else 0) := by
    split <;> norm_num
  rw [hval] at hlim
  apply hlim.congr
  intro s
  rw [show -s = -(s / 2) + -(s / 2) by ring, Real.rpow_add hi₀,
    Real.div_rpow (by positivity) hi₀.le, Real.rpow_neg hi₀.le, div_eq_mul_inv]
  ring

lemma numerator_limit (n : ℕ) :
    Tendsto (fun s : ℝ => ∑ i ∈ Finset.Icc 2 n,
          (i : ℝ) ^ (-s) *
            ((Nat.primeCounting (n / i) : ℝ) +
              ∑ q ∈ i.primeFactors, (1 - (q : ℝ) ^ (s / 2)) ^ 2))
      atTop (nhds (Nat.primeCounting n : ℝ)) := by
  have hterm (i : ℕ) (hi : 2 ≤ i) : Tendsto (fun s : ℝ =>
      (i : ℝ) ^ (-s) * ((Nat.primeCounting (n / i) : ℝ) +
        ∑ q ∈ i.primeFactors, (1 - (q : ℝ) ^ (s / 2)) ^ 2))
      atTop (nhds (if i.Prime then (1 : ℝ) else 0)) := by
    have hi0 : i ≠ 0 := by omega
    have h := tendsto_finsetSum i.primeFactors fun q hq =>
      factor_limit i q hi (Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hq).2.1)
    have hcount : (∑ q ∈ i.primeFactors, if q = i then (1 : ℝ) else 0) =
        (if i.Prime then (1 : ℝ) else 0) := by
      simp [Finset.sum_ite_eq', Nat.mem_primeFactors, hi0]
    rw [hcount] at h
    have hi' : (1 : ℝ) < (i : ℝ) := by exact_mod_cast (show 1 < i by omega)
    have hh := ((power_decay hi').mul_const (Nat.primeCounting (n / i) : ℝ)).add h
    simpa only [zero_mul, zero_add, mul_add, Finset.mul_sum] using hh
  have h := tendsto_finsetSum (Finset.Icc 2 n) fun i hi => hterm i (Finset.mem_Icc.mp hi).1
  have hcount : (∑ i ∈ Finset.Icc 2 n, if i.Prime then (1 : ℝ) else 0) = (Nat.primeCounting n : ℝ) := by
    rw [← Finset.sum_filter, ← Nat.primesLE_eq_filter_Icc_two]
    simp
  rwa [hcount] at h

end OMA.Mo433512

theorem OMA.solution : type_of% @OMA.S_mo_433512.main := by
  intro n hn
  have hd : Tendsto (fun s : ℝ => 2 * (riemannZeta (s : ℂ)).re - 1) atTop (nhds 1) := by
    convert (OMA.Mo433512.zeta_limit.const_mul (2 : ℝ)).sub_const 1 using 1
    norm_num
  have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have hinv : Tendsto (fun s : ℝ => 1 / (2 * (riemannZeta (s : ℂ)).re - 1)) atTop
      (nhds ((1 : ℝ) / 1)) := hconst.div hd one_ne_zero
  have hpow (i : ℕ) (s : ℝ) : 1 / (i : ℝ) ^ s = (i : ℝ) ^ (-s) := by
    rw [one_div, Real.rpow_neg (by positivity)]
  simpa only [div_one, one_mul, OMA.S_mo_433512.e, hpow] using
    hinv.mul (OMA.Mo433512.numerator_limit n)
