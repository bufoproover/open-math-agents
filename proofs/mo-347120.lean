import OMAStatements.S_mo_347120

open MeasureTheory Filter
open scoped ENNReal Topology

namespace OMA.KernelProof

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

lemma row_bound (g : Lp ℝ 1 μ) (f : X → ℝ) {C : ℝ}
    (hf : ∀ᵐ y ∂μ, ‖f y‖ ≤ C) :
    ‖∫ y, g y * f y ∂μ‖ ≤ C * ‖g‖ := by
  rw [L1.norm_eq_integral_norm, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((L1.integrable_coeFn g).norm.const_mul C)
  filter_upwards [hf] with y hy
  rw [norm_mul, mul_comm ‖g y‖]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

lemma row_integrable (g : Lp ℝ 1 μ) (f : X → ℝ) {C : ℝ}
    (hm : AEStronglyMeasurable f μ) (hf : ∀ᵐ y ∂μ, ‖f y‖ ≤ C) :
    Integrable (fun y => g y * f y) μ := by
  have hg := L1.integrable_coeFn g
  apply (hg.norm.const_mul C).mono' (hg.aestronglyMeasurable.mul hm)
  filter_upwards [hf] with y hy
  change ‖g y * f y‖ ≤ C * ‖g y‖
  rw [norm_mul, mul_comm ‖g y‖]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

lemma row_lipschitz (f : X → ℝ) {C : ℝ}
    (hm : AEStronglyMeasurable f μ) (hf : ∀ᵐ y ∂μ, ‖f y‖ ≤ C) :
    LipschitzWith C.toNNReal (fun g : Lp ℝ 1 μ => ∫ y, g y * f y ∂μ) := by
  apply LipschitzWith.of_dist_le'
  intro g h
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (row_integrable g f hm hf) (row_integrable h f hm hf)]
  calc
    _ = ‖∫ y, (g - h) y * f y ∂μ‖ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub g h] with y hy
      rw [Pi.sub_apply] at hy
      rw [hy, sub_mul]
    _ ≤ C * ‖g - h‖ := row_bound (g - h) f hf

end OMA.KernelProof

open OMA.KernelProof

theorem OMA.solution : type_of% @OMA.S_mo_347120.main := by
  intro X _ _ μ K M hM f C hC hm hf
  let F (g : Lp ℝ 1 μ) := ∫ y, g y * f y ∂μ
  change (∀ x, ‖(F ∘ K) x‖ ≤ M * C) ∧ (Continuous K → Continuous (F ∘ K)) ∧
    (UniformContinuous K → UniformContinuous (F ∘ K)) ∧
    (Tendsto K (cocompact X) (𝓝 0) → Tendsto (F ∘ K) (cocompact X) (𝓝 0))
  have hF : LipschitzWith C.toNNReal F := row_lipschitz f hm hf
  refine ⟨?_, fun hk => hF.continuous.comp hk, fun hk => hF.uniformContinuous.comp hk, ?_⟩
  · intro x
    rw [mul_comm M]
    exact (row_bound (K x) f hf).trans (mul_le_mul_of_nonneg_left (hM x) hC)
  · intro hk
    have hzero : F 0 = 0 := by
      apply norm_eq_zero.mp
      simpa [F] using row_bound (0 : Lp ℝ 1 μ) f hf
    have ht := (hF.continuous.tendsto (0 : Lp ℝ 1 μ)).comp hk
    rwa [hzero] at ht
