import OMAStatements.S_mo_296574

open Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_296574

lemma localHardy_slice_continuous (f : ℂ → ℂ) (hf : ContinuousOn f upperHalfPlane)
    (y : ℝ) (hy : 0 < y) : Continuous (fun x : ℝ => f (Complex.mk x y)) := by
  have hline : Continuous (fun x : ℝ => Complex.mk x y) := by
    have h : (fun x : ℝ => Complex.mk x y) = fun x : ℝ => (x : ℂ) + Complex.mk 0 y := by
      funext x
      apply Complex.ext <;> simp
    rw [h]
    exact Complex.continuous_ofReal.add continuous_const
  apply continuousOn_univ.mp
  exact hf.comp hline.continuousOn (fun x _ => ⟨⟨Complex.mk x y, hy⟩, rfl⟩)

lemma localHardy_compare (p q : ENNReal) (a b c d : ℝ) (f : ℂ → ℂ)
    (hf : ContinuousOn f upperHalfPlane) (hc : 0 < c) (hqp : q ≤ p) :
    localHardySeminorm q a b c d f ≤ localHardySeminorm p a b c d f *
      ((volume : Measure ℝ).restrict (Set.Icc a b)) Set.univ ^
        (1 / q.toReal - 1 / p.toReal) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  refine iSup_le fun y => ?_
  have hm := (localHardy_slice_continuous f hf (y : ℝ) (hc.trans_le y.property.1)).aestronglyMeasurable
    (μ := μ)
  have hsup : eLpNorm (fun x : ℝ => f (Complex.mk x (y : ℝ))) p μ ≤
      localHardySeminorm p a b c d f :=
    le_iSup (fun t : Set.Icc c d => eLpNorm (fun x : ℝ => f (Complex.mk x (t : ℝ))) p μ) y
  exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp hm).trans
    (mul_le_mul_of_nonneg_right hsup zero_le)

lemma localHardy_factor_finite (p q : ENNReal) (a b : ℝ) (hq : 0 < q) (hqp : q ≤ p) :
    ((volume : Measure ℝ).restrict (Set.Icc a b)) Set.univ ^
        (1 / q.toReal - 1 / p.toReal) ≠ ⊤ := by
  apply ne_of_lt
  apply ENNReal.rpow_lt_top_of_nonneg
  · by_cases hp : p = ⊤
    · simp [hp]
    · have hqt := ne_of_lt (hqp.trans_lt (lt_top_iff_ne_top.mpr hp))
      have hle := ENNReal.toReal_mono hp hqp
      have hqpos := ENNReal.toReal_pos hq.ne' hqt
      rw [sub_nonneg, one_div, one_div]
      exact (inv_le_inv₀ (hqpos.trans_le hle) hqpos).mpr hle
  · simp [Real.volume_Icc]

end OMA.S_mo_296574

open OMA.S_mo_296574

theorem OMA.solution : type_of% @OMA.S_mo_296574.main := by
  intro ι p q l f g hq hqp hf hg h a b c d hab hc hcd
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp := h a b c d hab hc hcd
  have hmul := ENNReal.Tendsto.mul_const hp (Or.inr (localHardy_factor_finite p q a b hq0 hqp))
  rw [zero_mul] at hmul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
    (fun _ => zero_le) (fun i => localHardy_compare p q a b c d _
      ((hf i).continuousOn.sub hg.continuousOn) hc hqp)
