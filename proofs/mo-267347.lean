import OMAStatements.S_mo_267347

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Pointwise
namespace OMA.S_mo_267347

lemma oma_norm {n : ℕ} (x : UnitSphere n) : ‖(x : Ambient n)‖ = 1 := by simp

lemma oma_cover_lower {n m : ℕ} (y : UnitSphere n) (a : Fin m → UnitSphere n)
    (h : ∃ i, 0 < ⟪(y : Ambient n), (a i : Ambient n)⟫) :
    ∃ β ∈ Ioo 0 (Real.pi / 4), a ∈ coveringEvent m y β := by
  obtain ⟨i, hi⟩ := h
  have ho : IsOpen {z : UnitSphere n | 0 < ⟪(z : Ambient n), (a i : Ambient n)⟫} :=
    isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho y hi
  let β := min (ε / 2) (Real.pi / 8)
  have hβ : 0 < β := lt_min (by positivity) (by positivity)
  have hβε : β < ε := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨β, ⟨hβ, (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])⟩, ?_⟩
  intro z hz
  have hc : Real.cos β ≤ ⟪(z : Ambient n), (y : Ambient n)⟫ := hz
  have hd := norm_sub_sq_real (z : Ambient n) (y : Ambient n)
  rw [oma_norm z, oma_norm y] at hd
  have hdz : dist z y ≤ β := by
    change dist (z : Ambient n) (y : Ambient n) ≤ β
    rw [dist_eq_norm]
    have hh := Real.one_sub_sq_div_two_le_cos (x := β)
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < ‖(z : Ambient n) - (y : Ambient n)‖ + β by positivity)]
  have : 0 < ⟪(z : Ambient n), (a i : Ambient n)⟫ := hb (hdz.trans_lt hβε)
  exact mem_iUnion.mpr ⟨i, by simpa [cap, Real.cos_pi_div_two] using this.le⟩

lemma oma_cover_upper {n m : ℕ} (y : UnitSphere n) (a : Fin m → UnitSphere n)
    (h : ∃ β ∈ Ioo 0 (Real.pi / 4), a ∈ coveringEvent m y β) :
    ∃ i, 0 ≤ ⟪(y : Ambient n), (a i : Ambient n)⟫ := by
  obtain ⟨β, _, hβ⟩ := h
  have hy : y ∈ cap y β := by simpa [cap] using Real.cos_le_one β
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hβ hy)
  exact ⟨i, by simpa [cap, Real.cos_pi_div_two] using hi⟩

lemma oma_finish {n m : ℕ} (x y : UnitSphere n) (p : ℝ)
    (hp : 0 ≤ p) [IsProbabilityMeasure (hemisphereLaw x)]
    (h₁ : hemisphereLaw x {a | ⟪(y : Ambient n), (a : Ambient n)⟫ < 0} = ENNReal.ofReal p)
    (h₂ : hemisphereLaw x {a | ⟪(y : Ambient n), (a : Ambient n)⟫ ≤ 0} = ENNReal.ofReal p) :
    (Measure.pi (fun _ : Fin m => hemisphereLaw x))
      {a : Fin m → UnitSphere n | ∃ β ∈ Ioo 0 (Real.pi / 4), a ∈ coveringEvent m y β} =
        ENNReal.ofReal (1 - p ^ m) := by
  classical
  let μ := Measure.pi (fun _ : Fin m => hemisphereLaw x)
  let L : Set (UnitSphere n) := {a | ⟪(y : Ambient n), (a : Ambient n)⟫ < 0}
  let U : Set (UnitSphere n) := {a | ⟪(y : Ambient n), (a : Ambient n)⟫ ≤ 0}
  have hf : Continuous (fun a : UnitSphere n => ⟪(y : Ambient n), (a : Ambient n)⟫) :=
    continuous_const.inner continuous_subtype_val
  have hL : MeasurableSet L := measurableSet_lt hf.measurable measurable_const
  have hU : MeasurableSet U := measurableSet_le hf.measurable measurable_const
  have hprod (S : Set (UnitSphere n)) (hs : MeasurableSet S)
      (h : hemisphereLaw x S = ENNReal.ofReal p) :
      μ ((univ.pi fun _ : Fin m => S)ᶜ) = ENNReal.ofReal (1 - p ^ m) := by
    have hh : MeasurableSet (univ.pi fun _ : Fin m => S) :=
      MeasurableSet.pi countable_univ fun _ _ => hs
    rw [measure_compl hh (measure_ne_top _ _), measure_univ]
    change 1 - (Measure.pi (fun _ : Fin m => hemisphereLaw x)) (univ.pi fun _ : Fin m => S) = _
    rw [Measure.pi_pi]
    simp [h, ← ENNReal.ofReal_pow hp, ENNReal.ofReal_sub 1 (pow_nonneg hp m)]
  apply le_antisymm
  · rw [← hprod L hL h₁]
    apply measure_mono
    intro a ha hb
    obtain ⟨i, hi⟩ := oma_cover_upper y a ha
    exact (not_lt_of_ge hi) (hb i (mem_univ _))
  · rw [← hprod U hU h₂]
    apply measure_mono
    intro a ha
    apply oma_cover_lower y a
    simpa [U, Set.mem_pi, not_le] using ha

lemma oma_planar {n : ℕ} (x y : UnitSphere n) (α : ℝ)
    (hh : InnerProductGeometry.angle (x : Ambient n) (y : Ambient n) = α)
    (hα : 0 < α) (hα' : α < Real.pi) :
    ∃ f : ℂ →ₗᵢ[ℝ] Ambient n,
      (∀ z, ⟪f z, (x : Ambient n)⟫ = z.re) ∧
      (∀ z, ⟪f z, (y : Ambient n)⟫ = z.re * Real.cos α + z.im * Real.sin α) ∧
      (x : Ambient n) ∈ f.range ∧ (y : Ambient n) ∈ f.range := by
  let X : Ambient n := x
  let Y : Ambient n := y
  have hx : ⟪X, X⟫ = 1 := by simp [X]
  have hy : ⟪Y, Y⟫ = 1 := by simp [Y]
  have hxy : ⟪X, Y⟫ = Real.cos α := by
    rw [← hh, InnerProductGeometry.cos_angle]
    simp [X, Y]
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα hα'
  let e := (Real.sin α)⁻¹ • (Y - Real.cos α • X)
  have he : Y = Real.cos α • X + Real.sin α • e := by
    dsimp [e]
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
  have heX : ⟪X, e⟫ = 0 := by
    simp only [e, inner_sub_right, real_inner_smul_right, hxy, hx, mul_one, sub_self, mul_zero]
  have heX' : ⟪e, X⟫ = 0 := by rwa [real_inner_comm]
  have hee : ⟪e, e⟫ = 1 := by
    have h := hy
    rw [he, inner_add_left, inner_add_right, inner_add_right] at h
    simp only [real_inner_smul_left, real_inner_smul_right, hx, heX, heX', mul_zero, add_zero, zero_add] at h
    have hp := Real.sin_sq_add_cos_sq α
    have hm : Real.sin α ^ 2 * (⟪e, e⟫ - 1) = 0 := by linear_combination h - hp
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (pow_ne_zero 2 hs.ne'))
  let F : ℂ →ₗ[ℝ] Ambient n := Complex.reCLM.toLinearMap.smulRight X + Complex.imCLM.toLinearMap.smulRight e
  have hF (z : ℂ) : F z = z.re • X + z.im • e := rfl
  let f : ℂ →ₗᵢ[ℝ] Ambient n := ⟨F, fun z => by
    change ‖F z‖ = ‖z‖
    have h : ‖F z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hF, inner_add_left, inner_add_right, inner_add_right]
      simp only [real_inner_smul_left, real_inner_smul_right, hx, heX, heX', hee, mul_zero, add_zero, zero_add, mul_one]
      rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [norm_nonneg (F z), norm_nonneg z]⟩
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro z
    change ⟪F z, X⟫ = _
    simp only [hF, inner_add_left, real_inner_smul_left, hx, heX', mul_one, mul_zero, add_zero]
  · intro z
    change ⟪F z, Y⟫ = _
    rw [he, hF]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hx, heX, heX', hee, mul_one, mul_zero, add_zero, zero_add]
    ring
  · refine ⟨1, ?_⟩
    change F 1 = X
    simp [hF]
  · refine ⟨⟨Real.cos α, Real.sin α⟩, ?_⟩
    change F _ = Y
    rw [hF, he]

lemma oma_cone {n : ℕ} (P : Ambient n → Prop)
    (hP : ∀ (r : ℝ) (w : Ambient n), 0 < r → (P (r • w) ↔ P w)) :
    Ioo (0 : ℝ) 1 • ((↑) '' {z : UnitSphere n | P z.val}) =
    {w : Ambient n | 0 < ‖w‖ ∧ ‖w‖ < 1 ∧ P w} := by
  ext w
  constructor
  · rintro ⟨r, hr, z, ⟨v, hv, rfl⟩, rfl⟩
    change 0 < ‖r • (v : Ambient n)‖ ∧ ‖r • (v : Ambient n)‖ < 1 ∧ P (r • v.val)
    have hn : ‖r • (v : Ambient n)‖ = r := by simp [norm_smul, abs_of_pos hr.1]
    rw [hn]
    exact ⟨hr.1, hr.2, (hP r v hr.1).mpr hv⟩
  · rintro ⟨h₀, h₁, hw⟩
    let z : Ambient n := ‖w‖⁻¹ • w
    have hz : ‖z‖ = 1 := by simp [z, norm_smul, h₀.ne']
    let v : UnitSphere n := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
    refine ⟨‖w‖, ⟨h₀, h₁⟩, z, ⟨v, (hP _ _ (inv_pos.mpr h₀)).mpr hw, rfl⟩, ?_⟩
    simp [z, smul_smul, h₀.ne']

noncomputable abbrev oma_volume (n : ℕ) : @Measure (Ambient n) (WithLp.measurableSpace 2 (Fin n → ℝ)) := volume

lemma oma_decomp {n : ℕ} (f : ℂ →ₗᵢ[ℝ] Ambient n) :
    MeasurePreserving (fun p : ℂ × ↥f.rangeᗮ => f p.1 + p.2.val)
      ((volume : Measure ℂ).prod volume) (oma_volume n) := by
  let e := f.range.measurableEquivProd (0 : Ambient n)
  have he : MeasurePreserving e (oma_volume n)
      ((volume : Measure ↥f.range).prod (volume : Measure ↥f.rangeᗮ)) := by
    have h := f.range.measurePreserving_measurableEquivProd (0 : Ambient n)
    simpa [e, EuclideanSpace.euclideanHausdorffMeasure_eq_volume, Measure.volume_eq_prod] using h
  have hf : MeasurePreserving f.equivRange (volume : Measure ℂ) (volume : Measure ↥f.range) :=
    f.equivRange.measurePreserving
  have h := (he.symm e).comp (hf.prod (MeasurePreserving.id (volume : Measure ↥f.rangeᗮ)))
  have heq : (fun p : ℂ × ↥f.rangeᗮ => f p.1 + p.2.val) = ⇑e.symm ∘ Prod.map (⇑f.equivRange) id := by
    funext p
    simp [e, Submodule.measurableEquivProd_symm_apply]
  rw [heq]
  exact h

lemma oma_decomp_norm {n : ℕ} (f : ℂ →ₗᵢ[ℝ] Ambient n) (z : ℂ) (w : ↥f.rangeᗮ) :
    ‖f z + w.val‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  have h := (Submodule.mem_orthogonal _ _).mp w.property (f z) ⟨z, rfl⟩
  simpa only [pow_two, f.norm_map, Submodule.coe_norm] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (f z) w.val h

lemma oma_decomp_inner {n : ℕ} (f : ℂ →ₗᵢ[ℝ] Ambient n) (z : ℂ) (w : ↥f.rangeᗮ)
    (t : Ambient n) (ht : t ∈ f.range) : ⟪f z + w.val, t⟫ = ⟪f z, t⟫ := by
  have h := (Submodule.mem_orthogonal _ _).mp w.property t ht
  rw [inner_add_left, ← real_inner_comm w.val t, h, add_zero]

noncomputable def oma_radial (d : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in {r : ℝ | 0 < r ∧ r ^ 2 + d < 1}, ENNReal.ofReal r

lemma oma_radial_measurable : Measurable oma_radial := by
  let B : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 ^ 2 + p.2 < 1}
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt (((continuous_fst.pow 2).add continuous_snd).measurable) measurable_const)
  have hG : Measurable (B.indicator (fun p => ENNReal.ofReal p.1)) :=
    (ENNReal.continuous_ofReal.measurable.comp measurable_fst).indicator hB
  convert (hG.lintegral_prod_left' (μ := (volume : Measure ℝ))) using 1
  funext d
  unfold oma_radial
  rw [← lintegral_indicator]
  · apply lintegral_congr
    intro r
    rfl
  · exact measurableSet_Ioi.inter (measurableSet_lt ((continuous_id.pow 2).add continuous_const).measurable measurable_const)

lemma oma_polar (S : Set ℂ) (hS : MeasurableSet S) (d : ℝ) (hd : 0 ≤ d)
    (Tθ : Set ℝ) (hθ : MeasurableSet Tθ) (hsub : Tθ ⊆ Ioo (-Real.pi) Real.pi)
    (h : ∀ r θ : ℝ, 0 < r → θ ∈ Ioo (-Real.pi) Real.pi →
      (Complex.polarCoord.symm (r, θ) ∈ S ↔ θ ∈ Tθ)) :
    volume {z : ℂ | (0 < ‖z‖ ^ 2 + d ∧ ‖z‖ ^ 2 + d < 1) ∧ z ∈ S} =
      volume Tθ * oma_radial d := by
  classical
  let T : Set ℂ := {z | (0 < ‖z‖ ^ 2 + d ∧ ‖z‖ ^ 2 + d < 1) ∧ z ∈ S}
  let B : Set ℝ := {r | 0 < r ∧ r ^ 2 + d < 1}
  have hc : Continuous (fun z : ℂ => ‖z‖ ^ 2 + d) := (continuous_norm.pow 2).add continuous_const
  have hT : MeasurableSet T :=
    ((measurableSet_lt measurable_const hc.measurable).inter
      (measurableSet_lt hc.measurable measurable_const)).inter hS
  have hB : MeasurableSet B := measurableSet_Ioi.inter
    (measurableSet_lt ((continuous_id.pow 2).add continuous_const).measurable measurable_const)
  have heq : (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • T.indicator (1 : ℂ → ℝ≥0∞) (Complex.polarCoord.symm p)) =
      ∫⁻ p in (B ×ˢ Tθ), ENNReal.ofReal p.1 := by
    rw [← lintegral_indicator (hB.prod hθ), ← lintegral_indicator polarCoord.open_target.measurableSet]
    apply lintegral_congr
    rintro ⟨r, θ⟩
    by_cases ht : (r, θ) ∈ polarCoord.target
    · have hp : 0 < r ∧ θ ∈ Ioo (-Real.pi) Real.pi := by simpa using ht
      rw [indicator_of_mem ht]
      have he : Complex.polarCoord.symm (r, θ) ∈ T ↔ (r, θ) ∈ B ×ˢ Tθ := by
        change ((0 < ‖Complex.polarCoord.symm (r, θ)‖ ^ 2 + d ∧ ‖Complex.polarCoord.symm (r, θ)‖ ^ 2 + d < 1) ∧ _) ↔ _
        rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1, h r θ hp.1 hp.2]
        have hd' : 0 < r ^ 2 + d := add_pos_of_pos_of_nonneg (sq_pos_of_pos hp.1) hd
        simp [B, hp.1, hd']
      by_cases hz : (r, θ) ∈ B ×ˢ Tθ
      · rw [indicator_of_mem hz, indicator_of_mem (he.mpr hz)]
        simp [smul_eq_mul]
      · rw [indicator_of_notMem hz, indicator_of_notMem (he.not.mpr hz)]
        simp
    · have hn : (r, θ) ∉ B ×ˢ Tθ := by
        intro hp
        apply ht
        rw [polarCoord_target]
        exact ⟨hp.1.1, hsub hp.2⟩
      rw [indicator_of_notMem ht, indicator_of_notMem hn]
  change volume T = _
  rw [← lintegral_indicator_one hT, ← Complex.lintegral_comp_polarCoord_symm, heq]
  change (∫⁻ p, ENNReal.ofReal p.1 ∂((volume : Measure ℝ).prod volume).restrict (B ×ˢ Tθ)) = _
  rw [← Measure.prod_restrict, lintegral_prod]
  · simp only [lintegral_const, Measure.restrict_apply_univ, oma_radial]
    rw [← lintegral_const_mul _ ENNReal.continuous_ofReal.measurable]
    exact lintegral_congr (fun _ => mul_comm _ _)
  · exact (ENNReal.continuous_ofReal.measurable.comp measurable_fst).aemeasurable

noncomputable def oma_factor {n : ℕ} (f : ℂ →ₗᵢ[ℝ] Ambient n) : ℝ≥0∞ :=
  (Module.finrank ℝ (Ambient n) : ℝ≥0∞) * ∫⁻ w : ↥f.rangeᗮ, oma_radial (‖w‖ ^ 2)

lemma oma_sector {n : ℕ} (f : ℂ →ₗᵢ[ℝ] Ambient n)
    (P : Ambient n → Prop) (hP : @MeasurableSet (Ambient n) (WithLp.measurableSpace 2 (Fin n → ℝ)) {w | P w})
    (hscale : ∀ (r : ℝ) (w : Ambient n), 0 < r → (P (r • w) ↔ P w))
    (S : Set ℂ) (hS : MeasurableSet S)
    (hsum : ∀ (z : ℂ) (w : ↥f.rangeᗮ), P (f z + w.val) ↔ z ∈ S)
    (T : Set ℝ) (hT : MeasurableSet T) (hsub : T ⊆ Ioo (-Real.pi) Real.pi)
    (hang : ∀ r θ : ℝ, 0 < r → θ ∈ Ioo (-Real.pi) Real.pi →
      (Complex.polarCoord.symm (r, θ) ∈ S ↔ θ ∈ T)) :
    (oma_volume n).toSphere {z : UnitSphere n | P z.val} = oma_factor f * volume T := by
  let D : Set (Ambient n) := {w | 0 < ‖w‖ ∧ ‖w‖ < 1 ∧ P w}
  have hD : @MeasurableSet (Ambient n) (WithLp.measurableSpace 2 (Fin n → ℝ)) D :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      ((measurableSet_lt continuous_norm.measurable measurable_const).inter hP)
  have hPs : MeasurableSet {z : UnitSphere n | P z.val} := hP.preimage measurable_subtype_coe
  rw [Measure.toSphere_apply' (oma_volume n) hPs, oma_cone P hscale]
  change _ * oma_volume n D = _
  rw [← (oma_decomp f).measure_preimage hD.nullMeasurableSet, Measure.prod_apply_symm ((oma_decomp f).measurable hD)]
  have hs (w : ↥f.rangeᗮ) : (fun z : ℂ => (z, w)) ⁻¹' ((fun p : ℂ × ↥f.rangeᗮ => f p.1 + p.2.val) ⁻¹' D) =
      {z : ℂ | (0 < ‖z‖ ^ 2 + ‖w‖ ^ 2 ∧ ‖z‖ ^ 2 + ‖w‖ ^ 2 < 1) ∧ z ∈ S} := by
    ext z
    change (0 < ‖f z + w.val‖ ∧ ‖f z + w.val‖ < 1 ∧ P (f z + w.val)) ↔
      ((0 < ‖z‖ ^ 2 + ‖w‖ ^ 2 ∧ ‖z‖ ^ 2 + ‖w‖ ^ 2 < 1) ∧ z ∈ S)
    rw [hsum, ← oma_decomp_norm f z w]
    constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨⟨sq_pos_of_pos h1, by nlinarith [norm_nonneg (f z + w.val), h2.1, mul_pos (sub_pos.mpr h2.1) (show 0 < 1 + ‖f z + w.val‖ by positivity)]⟩, h2.2⟩
    · refine ⟨?_, ?_, h2⟩
      · by_contra! hh
        have hz : ‖f z + w.val‖ = 0 := le_antisymm hh (norm_nonneg _)
        simpa [hz] using h1.1
      · by_contra! hh
        nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ ‖f z + w.val‖ + 1 by positivity), h1.2]
  simp_rw [hs, fun w : ↥f.rangeᗮ => oma_polar S hS (‖w‖ ^ 2) (sq_nonneg _) T hT hsub hang]
  have hm : Measurable (fun w : ↥f.rangeᗮ => oma_radial (‖w‖ ^ 2)) :=
    oma_radial_measurable.comp (continuous_norm.pow 2).measurable
  rw [lintegral_const_mul _ hm]
  unfold oma_factor
  ac_rfl

lemma oma_sign {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (0 ≤ r * t ↔ 0 ≤ t) ∧ (r * t < 0 ↔ t < 0) ∧ (r * t ≤ 0 ↔ t ≤ 0) := by
  have h : 0 ≤ r * t ↔ 0 ≤ t := mul_nonneg_iff_of_pos_left hr
  refine ⟨h, by simpa only [not_le] using not_congr h, ?_⟩
  constructor
  · intro ht
    by_contra! hp
    exact (not_lt_of_ge ht) (mul_pos hr hp)
  · exact mul_nonpos_of_nonneg_of_nonpos hr.le

lemma oma_cos_interval (θ : ℝ) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    (0 ≤ Real.cos θ ↔ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  constructor
  · intro h
    constructor
    · by_contra! hn
      have hc := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -θ) (by linarith) (by linarith [hθ.1, Real.pi_pos])
      rw [Real.cos_neg] at hc
      linarith
    · by_contra! hn
      have hc := Real.cos_neg_of_pi_div_two_lt_of_lt hn (by linarith [hθ.2, Real.pi_pos])
      linarith
  · exact fun h => Real.cos_nonneg_of_neg_pi_div_two_le_of_le h.1 h.2

lemma oma_cos_signed (u : ℝ) (hu : 0 < u) (hu' : u < Real.pi + Real.pi / 2) :
    (Real.cos u < 0 ↔ Real.pi / 2 < u) ∧ (Real.cos u ≤ 0 ↔ Real.pi / 2 ≤ u) := by
  constructor
  · constructor
    · intro h
      by_contra! hn
      have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hn
      linarith
    · exact fun h => Real.cos_neg_of_pi_div_two_lt_of_lt h hu'
  · constructor
    · intro h
      by_contra! hn
      have := Real.cos_pos_of_mem_Ioo (x := u) ⟨by linarith [Real.pi_pos], hn⟩
      linarith
    · intro h
      rcases h.eq_or_lt with rfl | h'
      · simp
      · exact (Real.cos_neg_of_pi_div_two_lt_of_lt h' hu').le

lemma oma_intervals (r θ α : ℝ) (hr : 0 < r) (hθ : θ ∈ Ioo (-Real.pi) Real.pi)
    (hα : Real.pi / 2 < α) (hα' : α < 3 * Real.pi / 4) :
    (0 ≤ r * Real.cos θ ↔ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) ∧
    ((0 ≤ r * Real.cos θ ∧ r * Real.cos (α - θ) < 0) ↔ θ ∈ Ico (-(Real.pi / 2)) (α - Real.pi / 2)) ∧
    ((0 ≤ r * Real.cos θ ∧ r * Real.cos (α - θ) ≤ 0) ↔ θ ∈ Icc (-(Real.pi / 2)) (α - Real.pi / 2)) := by
  have h := (oma_sign hr (Real.cos θ)).1.trans (oma_cos_interval θ hθ)
  have hc (hθ' : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
    oma_cos_signed (α - θ) (by linarith [hθ'.2]) (by linarith [hθ'.1, Real.pi_pos])
  refine ⟨h, ?_, ?_⟩
  · rw [h, (oma_sign hr _).2.1]
    constructor
    · rintro ⟨ht, ha⟩
      exact ⟨ht.1, by linarith [(hc ht).1.mp ha]⟩
    · intro ht
      have ht' : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
      exact ⟨ht', (hc ht').1.mpr (by linarith [ht.2])⟩
  · rw [h, (oma_sign hr _).2.2]
    constructor
    · rintro ⟨ht, ha⟩
      exact ⟨ht.1, by linarith [(hc ht).2.mp ha]⟩
    · intro ht
      have ht' : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
      exact ⟨ht', (hc ht').2.mpr (by linarith [ht.2])⟩

lemma oma_polar_values (r θ α : ℝ) :
    (Complex.polarCoord.symm (r, θ)).re = r * Real.cos θ ∧
    (Complex.polarCoord.symm (r, θ)).re * Real.cos α +
      (Complex.polarCoord.symm (r, θ)).im * Real.sin α = r * Real.cos (α - θ) := by
  rw [Complex.polarCoord_symm_apply]
  dsimp only [Prod.fst, Prod.snd]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one, Real.cos_sub]
  exact ⟨trivial, by ring⟩

lemma oma_condition {n : ℕ} (x y : UnitSphere n) (α : ℝ) (K : ℝ≥0∞)
    (hH : (oma_volume n).toSphere (cap x (Real.pi / 2)) = K * ENNReal.ofReal Real.pi)
    (hL : (oma_volume n).toSphere (cap x (Real.pi / 2) ∩ {z : UnitSphere n | ⟪(z : Ambient n), (y : Ambient n)⟫ < 0}) = K * ENNReal.ofReal α)
    (hU : (oma_volume n).toSphere (cap x (Real.pi / 2) ∩ {z : UnitSphere n | ⟪(z : Ambient n), (y : Ambient n)⟫ ≤ 0}) = K * ENNReal.ofReal α) :
    IsProbabilityMeasure (hemisphereLaw x) ∧
    hemisphereLaw x {a | ⟪(y : Ambient n), (a : Ambient n)⟫ < 0} = ENNReal.ofReal (α / Real.pi) ∧
    hemisphereLaw x {a | ⟪(y : Ambient n), (a : Ambient n)⟫ ≤ 0} = ENNReal.ofReal (α / Real.pi) := by
  let μ := (oma_volume n).toSphere
  let H := cap x (Real.pi / 2)
  let G : Set (UnitSphere n) := {z | 0 < ⟪(z : Ambient n), (x : Ambient n)⟫}
  have hc : Continuous (fun z : UnitSphere n => ⟪(z : Ambient n), (x : Ambient n)⟫) :=
    continuous_subtype_val.inner continuous_const
  have hHm : MeasurableSet H := by
    simpa [H, cap, Real.cos_pi_div_two] using measurableSet_le (f := fun _ : UnitSphere n => (0 : ℝ)) measurable_const hc.measurable
  have hG : μ G ≠ 0 := by
    refine IsOpen.measure_ne_zero μ (isOpen_lt continuous_const hc) ⟨x, ?_⟩
    change 0 < ⟪(x : Ambient n), (x : Ambient n)⟫
    simp
  have hHZ : μ H ≠ 0 := by
    intro hh
    apply hG
    refine le_antisymm ((measure_mono ?_).trans_eq hh) bot_le
    intro z hz
    simpa [H, cap, Real.cos_pi_div_two] using (show 0 < ⟪(z : Ambient n), (x : Ambient n)⟫ from hz).le
  have hP := ProbabilityTheory.cond_isProbabilityMeasure hHZ
  have hR : K * ENNReal.ofReal α = μ H * ENNReal.ofReal (α / Real.pi) := by
    rw [show μ H = _ from hH, ENNReal.ofReal_div_of_pos Real.pi_pos]
    calc
      _ = K * (ENNReal.ofReal α / ENNReal.ofReal Real.pi * ENNReal.ofReal Real.pi) := by
        rw [ENNReal.div_mul_cancel (by positivity) ENNReal.ofReal_ne_top]
      _ = _ := by ac_rfl
  refine ⟨hP, ?_, ?_⟩
  · change ProbabilityTheory.cond μ H _ = _
    rw [ProbabilityTheory.cond_apply hHm, show {a : UnitSphere n | ⟪(y : Ambient n), (a : Ambient n)⟫ < 0} =
      {a : UnitSphere n | ⟪(a : Ambient n), (y : Ambient n)⟫ < 0} from by ext a; rw [mem_ofPred, mem_ofPred, real_inner_comm],
      show μ (H ∩ _) = _ from hL, hR, ← mul_assoc, ENNReal.inv_mul_cancel hHZ (measure_ne_top _ _), one_mul]
  · change ProbabilityTheory.cond μ H _ = _
    rw [ProbabilityTheory.cond_apply hHm, show {a : UnitSphere n | ⟪(y : Ambient n), (a : Ambient n)⟫ ≤ 0} =
      {a : UnitSphere n | ⟪(a : Ambient n), (y : Ambient n)⟫ ≤ 0} from by ext a; rw [mem_ofPred, mem_ofPred, real_inner_comm],
      show μ (H ∩ _) = _ from hU, hR, ← mul_assoc, ENNReal.inv_mul_cancel hHZ (measure_ne_top _ _), one_mul]

lemma oma_single {n : ℕ} (x y : UnitSphere n) (α : ℝ)
    (ha : InnerProductGeometry.angle (x : Ambient n) (y : Ambient n) = α)
    (hα : α ∈ Ioo (Real.pi / 2) (3 * Real.pi / 4)) :
    IsProbabilityMeasure (hemisphereLaw x) ∧
    hemisphereLaw x {a | ⟪(y : Ambient n), (a : Ambient n)⟫ < 0} = ENNReal.ofReal (α / Real.pi) ∧
    hemisphereLaw x {a | ⟪(y : Ambient n), (a : Ambient n)⟫ ≤ 0} = ENNReal.ofReal (α / Real.pi) := by
  obtain ⟨f, hx, hy, hxr, hyr⟩ := oma_planar x y α ha
    (by linarith [hα.1, Real.pi_pos]) (by linarith [hα.2, Real.pi_pos])
  let X : Ambient n → ℝ := fun w => ⟪w, (x : Ambient n)⟫
  let Y : Ambient n → ℝ := fun w => ⟪w, (y : Ambient n)⟫
  let Z : ℂ → ℝ := fun z => z.re * Real.cos α + z.im * Real.sin α
  have hXY : Continuous (fun w => (X w, Y w)) :=
    (continuous_id.inner continuous_const).prodMk (continuous_id.inner continuous_const)
  have hZZ : Continuous (fun z => (Complex.re z, Z z)) :=
    Complex.continuous_re.prodMk ((Complex.continuous_re.mul continuous_const).add (Complex.continuous_im.mul continuous_const))
  have hcalc (R : Set (ℝ × ℝ)) (hR : MeasurableSet R)
      (hs : ∀ r u v : ℝ, 0 < r → ((r * u, r * v) ∈ R ↔ (u, v) ∈ R))
      (T : Set ℝ) (hT : MeasurableSet T) (hsub : T ⊆ Ioo (-Real.pi) Real.pi)
      (hang : ∀ r θ : ℝ, 0 < r → θ ∈ Ioo (-Real.pi) Real.pi →
        ((r * Real.cos θ, r * Real.cos (α - θ)) ∈ R ↔ θ ∈ T)) :
      (oma_volume n).toSphere {z : UnitSphere n | (X z.val, Y z.val) ∈ R} = oma_factor f * volume T := by
    refine oma_sector f (fun w => (X w, Y w) ∈ R) (hR.preimage hXY.measurable) ?_
      {z | (z.re, Z z) ∈ R} (hR.preimage hZZ.measurable) ?_ T hT hsub ?_
    · intro r w hr
      dsimp [X, Y]
      simp only [real_inner_smul_left]
      exact hs r _ _ hr
    · intro z w
      simp only [X, Y, Z, mem_ofPred, oma_decomp_inner f z w _ hxr, oma_decomp_inner f z w _ hyr, hx, hy]
    · intro r θ hr ht
      change (((Complex.polarCoord.symm (r, θ)).re, Z (Complex.polarCoord.symm (r, θ))) ∈ R ↔ θ ∈ T)
      have hv := oma_polar_values r θ α
      dsimp [Z]
      rw [hv.2, hv.1]
      exact hang r θ hr ht
  let a := -(Real.pi / 2)
  let b := Real.pi / 2
  let c := α - Real.pi / 2
  have hSub : Icc a b ⊆ Ioo (-Real.pi) Real.pi := fun _ h =>
    ⟨by dsimp [a] at h; linarith [h.1, Real.pi_pos], by dsimp [b] at h; linarith [h.2, Real.pi_pos]⟩
  have hcb : c ≤ b := by dsimp [c, b]; linarith [hα.2, Real.pi_pos]
  have hm₀ : volume (Icc a b) = ENNReal.ofReal Real.pi := by
    rw [Real.volume_Icc, show b - a = Real.pi by dsimp [a, b]; ring]
  have hm₁ : volume (Ico a c) = ENNReal.ofReal α := by
    rw [Real.volume_Ico, show c - a = α by dsimp [a, c]; ring]
  have hm₂ : volume (Icc a c) = ENNReal.ofReal α := by
    rw [Real.volume_Icc, show c - a = α by dsimp [a, c]; ring]
  apply oma_condition x y α (oma_factor f)
  · simp only [cap, Real.cos_pi_div_two]
    rw [← hm₀]
    exact hcalc {p | 0 ≤ p.1} (measurableSet_le measurable_const measurable_fst)
      (fun _ u _ hr => (oma_sign hr u).1) _ measurableSet_Icc hSub
      (fun r θ hr ht => (oma_intervals r θ α hr ht hα.1 hα.2).1)
  · simp only [cap, Real.cos_pi_div_two]
    rw [← hm₁]
    exact hcalc {p | 0 ≤ p.1 ∧ p.2 < 0}
      ((measurableSet_le measurable_const measurable_fst).inter (measurableSet_lt measurable_snd measurable_const))
      (fun _ u v hr => and_congr (oma_sign hr u).1 (oma_sign hr v).2.1) _ measurableSet_Ico
      (fun _ h => hSub ⟨h.1, h.2.le.trans hcb⟩)
      (fun r θ hr ht => (oma_intervals r θ α hr ht hα.1 hα.2).2.1)
  · simp only [cap, Real.cos_pi_div_two]
    rw [← hm₂]
    exact hcalc {p | 0 ≤ p.1 ∧ p.2 ≤ 0}
      ((measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_snd measurable_const))
      (fun _ u v hr => and_congr (oma_sign hr u).1 (oma_sign hr v).2.2) _ measurableSet_Icc
      (fun _ h => hSub ⟨h.1, h.2.trans hcb⟩)
      (fun r θ hr ht => (oma_intervals r θ α hr ht hα.1 hα.2).2.2)

end OMA.S_mo_267347

open OMA.S_mo_267347 in
theorem OMA.solution : type_of% @OMA.S_mo_267347.main := by
  intro n m x y α ha hα
  obtain ⟨hp, h₁, h₂⟩ := oma_single x y α ha hα
  letI : IsProbabilityMeasure (hemisphereLaw x) := hp
  exact oma_finish x y (α / Real.pi) (div_nonneg (by linarith [hα.1, Real.pi_pos]) Real.pi_pos.le) h₁ h₂