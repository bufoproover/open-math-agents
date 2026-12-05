import OMAStatements.S_mo_397788

open MeasureTheory Filter
open scoped Topology ENNReal

namespace OMA

lemma lpNorm_bound_of_converges {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hX : ∀ k, MemLp (X k) p μ) (hY : MemLp Y p μ)
    (ht : Tendsto (fun k => eLpNorm (X k - Y) p μ) atTop (𝓝 0)) :
    ∃ R : NNReal, ∀ k, eLpNorm (X k) p μ ≤ (R : ℝ≥0∞) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  have hT : Tendsto (fun k => (hX k).toLp (X k)) atTop (𝓝 (hY.toLp Y)) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [Lp.edist_toLp_toLp] using ht
  obtain ⟨C, hC⟩ := hT.norm.bddAbove_range
  refine ⟨C.toNNReal, fun k => ?_⟩
  have hk := hC (Set.mem_range_self k)
  simp only [Lp.norm_toLp] at hk
  change eLpNorm (X k) p μ ≤ ENNReal.ofReal C
  simpa only [ENNReal.ofReal_toReal (hX k).2.ne] using ENNReal.ofReal_le_ofReal hk

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_397788.main := by
  intro Ω m μ hμ ℱ X p hp hpt hsub hX
  have hm := fun k => (hX k).aestronglyMeasurable
  constructor
  · rintro ⟨Y, hY, ht⟩
    exact ⟨hm, unifIntegrable_of_tendsto_Lp hp hpt hX hY ht,
      OMA.lpNorm_bound_of_converges hp hX hY ht⟩
  · intro hu
    obtain ⟨R, hR⟩ := hu.2.2
    have hR1 : ∀ k, eLpNorm (X k) 1 μ ≤ (R : ℝ≥0∞) := fun k =>
      (eLpNorm_le_eLpNorm_of_exponent_le hp (hm k)).trans (hR k)
    have ht := hsub.ae_tendsto_limitProcess hR1
    have hY := hsub.memLp_limitProcess hR
    exact ⟨_, hY, tendsto_Lp_finite_of_tendsto_ae hp hpt hm hY hu.unifIntegrable ht⟩