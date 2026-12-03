import OMAStatements.S_mo_211156

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace OMA.S_mo_211156

lemma oma_smooth : ContDiff ℝ ⊤ f := by
  have h₁ : ContDiff ℂ ⊤ (fun z : ℂ => (Complex.Gamma z)⁻¹) :=
    Complex.differentiable_one_div_Gamma.contDiff
  have h₂ := h₁.restrict_scalars ℝ
  have h₃ : ContDiff ℝ ⊤ (fun t : ℝ => ((Complex.Gamma (Complex.ofReal (-t)))⁻¹).re) :=
    Complex.reCLM.contDiff.comp (h₂.comp (Complex.ofRealCLM.contDiff.comp contDiff_neg))
  change ContDiff ℝ ⊤ (fun t : ℝ => -(1 / Real.Gamma (-t)))
  simpa only [one_div, Complex.Gamma_ofReal, ← Complex.ofReal_inv, Complex.ofReal_re] using h₃.neg

lemma oma_taylor (m : ℕ) : ∃ C : ℝ, ∀ x ∈ Icc (0 : ℝ) 1,
    ‖f x - ∑ k ∈ Finset.range (m + 1), (iteratedDeriv k f 0 / (k.factorial : ℝ)) * x ^ k‖ ≤
      C * x ^ (m + 1) := by
  have hd : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) f (Icc (0 : ℝ) 1) :=
    (oma_smooth.of_le le_top).contDiffOn
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound zero_le_one hd
  refine ⟨C, fun x hx => ?_⟩
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have he (k : ℕ) : iteratedDerivWithin k f (Icc (0 : ℝ) 1) 0 = iteratedDeriv k f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hu (oma_smooth.of_le le_top).contDiffAt hz
  simpa [taylor_within_apply, taylorCoeffWithin, he, smul_eq_mul, div_eq_mul_inv,
    mul_left_comm, mul_comm, mul_assoc] using hC x hx

lemma oma_moment (a : ℝ) (ha : 0 < a) (k : ℕ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * t ^ k) = (k.factorial : ℝ) / a ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) ha
  have hk : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by simp
  rw [add_sub_cancel_right, hk] at h
  simp only [Real.rpow_natCast] at h
  simp only [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial] at h
  simpa [neg_mul, mul_comm, div_eq_mul_inv, inv_pow] using h

lemma oma_moment_int (a : ℝ) (ha : 0 < a) (k : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t) * t ^ k) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [oma_moment a ha k]
  positivity

lemma oma_change (n : ℕ) (hn : 0 < n) :
    I n = ∫ t in Ioc (0 : ℝ) 1, Real.exp (-(Real.log (n : ℝ)) * t) * f t := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let g : ℝ → ℝ := fun t => Real.exp (-(Real.log (n : ℝ)) * t) * f t
  have hz : I n = ∫ x in (0 : ℝ)..1, g (1 - x) := by
    rw [I, ← intervalIntegral.integral_neg]
    congr 1
    funext x
    dsimp [g, f]
    rw [Real.rpow_def_of_pos hnR, show -(1 - x) = x - 1 by ring,
      show -Real.log (n : ℝ) * (1 - x) = Real.log (n : ℝ) * (x - 1) by ring]
    ring
  rw [hz, intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  exact intervalIntegral.integral_of_le zero_le_one

lemma oma_extended (m : ℕ) : ∃ C : ℝ, ∀ t ∈ Ioi (0 : ℝ),
    ‖(Ioc (0 : ℝ) 1).indicator f t - ∑ k ∈ Finset.range (m + 1),
      (iteratedDeriv k f 0 / (k.factorial : ℝ)) * t ^ k‖ ≤ C * t ^ (m + 1) := by
  obtain ⟨C, hC⟩ := oma_taylor m
  let c : ℕ → ℝ := fun k => iteratedDeriv k f 0 / (k.factorial : ℝ)
  let B : ℝ := ∑ k ∈ Finset.range (m + 1), ‖c k‖
  refine ⟨max C B, fun t ht => ?_⟩
  have ht₀ : 0 < t := ht
  by_cases h₁ : t ≤ 1
  · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht₀, h₁⟩)]
    exact (hC t ⟨ht₀.le, h₁⟩).trans (mul_le_mul_of_nonneg_right (le_max_left C B) (by positivity))
  · rw [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h => h₁ h.2), zero_sub, norm_neg]
    change ‖∑ k ∈ Finset.range (m + 1), c k * t ^ k‖ ≤ max C B * t ^ (m + 1)
    calc
      _ ≤ ∑ k ∈ Finset.range (m + 1), ‖c k * t ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (m + 1), ‖c k‖ * t ^ (m + 1) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_mul, Real.norm_of_nonneg (pow_nonneg ht₀.le _)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_of_not_ge h₁)
          (Finset.mem_range.mp hk).le) (norm_nonneg _)
      _ = B * t ^ (m + 1) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right C B) (by positivity)

lemma oma_laplace (m : ℕ) : ∃ K : ℝ, ∀ a > (0 : ℝ),
    ‖(∫ t in Ioc (0 : ℝ) 1, Real.exp (-a * t) * f t) -
        ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / a ^ (k + 1)‖ ≤ K * (1 / a ^ (m + 2)) := by
  obtain ⟨C, hC⟩ := oma_extended m
  refine ⟨C * ((m + 1).factorial : ℝ), fun a ha => ?_⟩
  let s : Set ℝ := Ioc 0 1
  let u : ℝ → ℝ := fun t => Real.exp (-a * t) * f t
  let c : ℕ → ℝ := fun k => iteratedDeriv k f 0 / (k.factorial : ℝ)
  let v : ℕ → ℝ → ℝ := fun k t => c k * (Real.exp (-a * t) * t ^ k)
  have hu : Continuous u := (by fun_prop : Continuous (fun t : ℝ => Real.exp (-a * t))).mul oma_smooth.continuous
  have hui : IntegrableOn (s.indicator u) (Ioi (0 : ℝ)) := by
    apply Integrable.integrableOn
    apply (integrable_indicator_iff (show MeasurableSet s from measurableSet_Ioc)).2
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hu.intervalIntegrable _ _)
  have hvi (k : ℕ) : IntegrableOn (v k) (Ioi (0 : ℝ)) :=
    (oma_moment_int a ha k).const_mul (c k)
  have hv (k : ℕ) : (∫ t in Ioi (0 : ℝ), v k t) = iteratedDeriv k f 0 / a ^ (k + 1) := by
    dsimp [v, c]
    rw [integral_const_mul, oma_moment a ha]
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hU : (∫ t in Ioi (0 : ℝ), s.indicator u t) = ∫ t in Ioc (0 : ℝ) 1, u t := by
    rw [setIntegral_indicator (show MeasurableSet s from measurableSet_Ioc),
      inter_eq_right.mpr (show s ⊆ Ioi (0 : ℝ) from fun _ h => h.1)]
  have hV : (∫ t in Ioi (0 : ℝ), ∑ k ∈ Finset.range (m + 1), v k t) =
      ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / a ^ (k + 1) := by
    rw [integral_finsetSum _ (fun k _ => hvi k)]
    simp only [hv]
  rw [← hU, ← hV, ← integral_sub hui (integrable_finsetSum _ (fun k _ => hvi k))]
  have hbound : ∀ t ∈ Ioi (0 : ℝ), ‖s.indicator u t - ∑ k ∈ Finset.range (m + 1), v k t‖ ≤
      C * (Real.exp (-a * t) * t ^ (m + 1)) := by
    intro t ht
    have hs : s.indicator u t = Real.exp (-a * t) * s.indicator f t := by
      by_cases h : t ∈ s <;> simp [h, u]
    have hv' : (∑ k ∈ Finset.range (m + 1), v k t) =
        Real.exp (-a * t) * ∑ k ∈ Finset.range (m + 1), c k * t ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      dsimp [v]
      ring
    rw [hs, hv', ← mul_sub, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ Real.exp (-a * t) * (C * t ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left (hC t ht) (Real.exp_pos _).le
      _ = _ := by ring
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), C * (Real.exp (-a * t) * t ^ (m + 1)) :=
      norm_integral_le_of_norm_le ((oma_moment_int a ha (m + 1)).const_mul C)
        ((ae_restrict_mem measurableSet_Ioi).mono hbound)
    _ = _ := by rw [integral_const_mul, oma_moment a ha]; ring

end OMA.S_mo_211156

open OMA.S_mo_211156 in
theorem OMA.solution : type_of% @OMA.S_mo_211156.main := by
  intro m
  obtain ⟨K, hK⟩ := oma_laplace m
  apply Asymptotics.IsBigO.of_bound K
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have ha : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hb : 0 ≤ 1 / (Real.log (n : ℝ)) ^ (m + 2) := by positivity
  rw [oma_change n (one_pos.trans hn), Real.norm_of_nonneg hb]
  exact hK _ ha
