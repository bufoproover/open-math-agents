import OMAStatements.S_mo_390226

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal

namespace OMA.S_mo_390226

lemma oma_eval {A : Set ℝ} {s t : ℝ} {E : Set ℝ} (hE : MeasurableSet E)
    (h : (gapPairs A s t).Finite ∧ (gapPairs A s t).Nonempty) :
    (gapLaw A s t : Measure ℝ) E =
      uniformOn (gapPairs A s t) ((fun p : ℝ × ℝ => p.2 - p.1) ⁻¹' E) := by
  unfold gapLaw
  erw [dif_pos h]
  exact Measure.map_apply (measurable_snd.sub measurable_fst) hE

lemma oma_empirical_le {A : Set ℝ} {s r t : ℝ} {E : Set ℝ}
    (hsr : s ≤ r) (hE : MeasurableSet E) (hEs : E ⊆ Iio s)
    (hs : (gapPairs A s t).Finite ∧ (gapPairs A s t).Nonempty)
    (hr : (gapPairs A r t).Finite ∧ (gapPairs A r t).Nonempty) :
    (gapLaw A r t : Measure ℝ) E ≤ (gapLaw A s t : Measure ℝ) E := by
  rw [oma_eval hE hr, oma_eval hE hs]
  let d : ℝ × ℝ → ℝ := fun p => p.2 - p.1
  have heq : gapPairs A r t ∩ d ⁻¹' Iio s = gapPairs A s t := by
    ext p
    constructor
    · rintro ⟨⟨h1, h2, _, h3, h4⟩, h5⟩
      exact ⟨h1, h2, h5, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨h1, h2, h3.trans_le hsr, h4, h5⟩, h3⟩
  have hi : d ⁻¹' Iio s ∩ d ⁻¹' E = d ⁻¹' E := inter_eq_right.mpr (preimage_mono hEs)
  have h := uniformOn_inter (t := d ⁻¹' Iio s) (u := d ⁻¹' E) hr.1
  rw [hi, heq] at h
  change uniformOn (gapPairs A r t) (d ⁻¹' E) ≤ uniformOn (gapPairs A s t) (d ⁻¹' E)
  rw [h]
  have := isProbabilityMeasure_uniformOn hr.1 hr.2
  exact mul_le_of_le_one_right' prob_le_one

lemma oma_empirical_in {A : Set ℝ} {s t : ℝ}
    (hs : (gapPairs A s t).Finite ∧ (gapPairs A s t).Nonempty) :
    (gapLaw A s t : Measure ℝ) (Ioo 0 s) = 1 := by
  rw [oma_eval measurableSet_Ioo hs]
  apply uniformOn_eq_one_of hs.1 hs.2
  rintro p ⟨_, _, h3, h4, _⟩
  exact ⟨sub_pos.mpr h4, h3⟩

lemma oma_empirical_out {A : Set ℝ} {s t : ℝ} {E : Set ℝ} (hE : MeasurableSet E)
    (hEs : E ⊆ Ioi s) (hs : (gapPairs A s t).Finite ∧ (gapPairs A s t).Nonempty) :
    (gapLaw A s t : Measure ℝ) E = 0 := by
  rw [oma_eval hE hs, uniformOn_eq_zero_iff hs.1]
  apply eq_empty_iff_forall_notMem.mpr
  rintro p ⟨⟨_, _, hlt, _, _⟩, hp⟩
  exact (not_lt_of_ge hlt.le) (hEs hp)

lemma oma_eventually {A : Set ℝ} (h : HasGapAvoidance A) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ t in atTop, (gapPairs A s t).Finite ∧ (gapPairs A s t).Nonempty := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), (h s hs).2.1] with t ht hn
  exact ⟨(h s hs).1 t ht, hn⟩

lemma oma_interval_limit {A : Set ℝ} {r a b : ℝ} {μ : ProbabilityMeasure ℝ}
    {f : ℝ → ℝ} (hμ : Tendsto (gapLaw A r) atTop (𝓝 μ))
    (hd : (μ : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hab : a < b) :
    Tendsto (fun t => (gapLaw A r t : Measure ℝ) (Ioo a b)) atTop
      (𝓝 ((μ : Measure ℝ) (Ioo a b))) := by
  apply ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ
  rw [hd, frontier_Ioo hab]
  exact (withDensity_absolutelyContinuous _ _) ((finite_singleton b).insert a |>.measure_zero volume)

lemma oma_density_point {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hgn : ∀ x, 0 ≤ g x) {U : Set ℝ} (hU : IsOpen U) {x : ℝ} (hx : x ∈ closure U)
    (h : ∀ a b : ℝ, a < b → Ioo a b ⊆ U →
      (volume.withDensity (fun y => ENNReal.ofReal (f y))) (Ioo a b) ≤
      (volume.withDensity (fun y => ENNReal.ofReal (g y))) (Ioo a b)) : f x ≤ g x := by
  by_contra! hfg
  let c := (2 * g x + f x) / 3
  let e := (g x + 2 * f x) / 3
  have hc : g x < c := by dsimp [c]; linarith
  have he : e < f x := by dsimp [e]; linarith
  have hce : c < e := by dsimp [c, e]; linarith
  have hcn : 0 ≤ c := (hgn x).trans hc.le
  let V : Set ℝ := {y | g y < c ∧ e < f y}
  have hV : IsOpen V := (isOpen_lt hg continuous_const).inter (isOpen_lt continuous_const hf)
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.1 hx V hV ⟨hc, he⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hV.inter hU) y ⟨hyV, hyU⟩
  let a := y - δ
  let b := y + δ
  have hab : a < b := by dsimp [a, b]; linarith
  have hsub : Ioo a b ⊆ V ∩ U := by
    intro z hz
    apply hball
    simpa [Real.ball_eq_Ioo, a, b] using hz
  have hle := h a b hab (fun _ hz => (hsub hz).2)
  rw [withDensity_apply _ measurableSet_Ioo, withDensity_apply _ measurableSet_Ioo] at hle
  have hlow : ENNReal.ofReal e * volume (Ioo a b) ≤
      ∫⁻ (z : ℝ) in Ioo a b, ENNReal.ofReal (f z) := by
    calc
      _ = ∫⁻ (_ : ℝ) in Ioo a b, ENNReal.ofReal e := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with z hz
        exact ENNReal.ofReal_le_ofReal (hsub hz).1.2.le
  have hupp : (∫⁻ (z : ℝ) in Ioo a b, ENNReal.ofReal (g z)) ≤
      ENNReal.ofReal c * volume (Ioo a b) := by
    calc
      _ ≤ ∫⁻ (_ : ℝ) in Ioo a b, ENNReal.ofReal c := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with z hz
        exact ENNReal.ofReal_le_ofReal (hsub hz).1.1.le
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
  have hvol0 : volume (Ioo a b) ≠ 0 := by simp [Real.volume_Ioo, hab]
  have hvoltop : volume (Ioo a b) ≠ ∞ := by simp [Real.volume_Ioo]
  exact (not_le_of_gt ((ENNReal.mul_lt_mul_iff_left hvol0 hvoltop).2
    ((ENNReal.ofReal_lt_ofReal_iff (hcn.trans_lt hce)).2 hce))) (hlow.trans (hle.trans hupp))

end OMA.S_mo_390226

open OMA.S_mo_390226

theorem OMA.solution : type_of% @OMA.S_mo_390226.main := by
  intro A _ _
  refine ⟨?_, False.elim⟩
  intro h
  obtain ⟨μ, f, hμ, hf, _, hd, _⟩ := (h 1 zero_lt_one).2.2
  have hlim := oma_interval_limit hμ hd (a := 0) (b := 1) zero_lt_one
  have hone : (μ : Measure ℝ) (Ioo 0 1) = 1 := by
    apply tendsto_nhds_unique hlim
    apply tendsto_const_nhds.congr'
    filter_upwards [oma_eventually h zero_lt_one] with t ht
    exact (oma_empirical_in ht).symm
  have hex : ∃ s ∈ Ioo (0 : ℝ) 1, 0 < f s := by
    by_contra! hn
    rw [hd, withDensity_apply _ measurableSet_Ioo] at hone
    have hz : (∫⁻ (x : ℝ) in Ioo (0 : ℝ) 1, ENNReal.ofReal (f x)) = 0 := by
      calc
        _ = ∫⁻ (_ : ℝ) in Ioo (0 : ℝ) 1, (0 : ℝ≥0∞) := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
          exact ENNReal.ofReal_eq_zero.mpr (hn x hx)
        _ = 0 := lintegral_zero
    rw [hz] at hone
    exact zero_ne_one hone
  obtain ⟨s, ⟨hs, hs1⟩, hfs⟩ := hex
  obtain ⟨ν, g, hν, hg, hgn, hdg, _⟩ := (h s hs).2.2
  have hgs : g s ≤ 0 := by
    apply oma_density_point hg continuous_const (fun _ => le_rfl) isOpen_Ioi
    · rw [closure_Ioi]
      exact mem_Ici.mpr le_rfl
    · intro a b hab hsub
      have hz : (ν : Measure ℝ) (Ioo a b) = 0 := by
        apply tendsto_nhds_unique (oma_interval_limit hν hdg hab)
        apply tendsto_const_nhds.congr'
        filter_upwards [oma_eventually h hs] with t ht
        exact (oma_empirical_out measurableSet_Ioo hsub ht).symm
      rw [← hdg, hz]
      exact zero_le
  have hfg : f s ≤ g s := by
    apply oma_density_point hf hg hgn isOpen_Iio
    · rw [closure_Iio]
      exact mem_Iic.mpr le_rfl
    · intro a b hab hsub
      rw [← hd, ← hdg]
      apply le_of_tendsto_of_tendsto (oma_interval_limit hμ hd hab) (oma_interval_limit hν hdg hab)
      filter_upwards [oma_eventually h hs, oma_eventually h zero_lt_one] with t ht ht'
      exact oma_empirical_le hs1.le measurableSet_Ioo hsub ht ht'
  exact (not_lt_of_ge (hfg.trans hgs)) hfs
