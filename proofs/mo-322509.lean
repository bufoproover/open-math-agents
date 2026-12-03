import OMAStatements.S_mo_322509

namespace OMA.S_mo_322509

open Set MeasureTheory
open scoped ENNReal ContDiff

noncomputable def coords (v : Bool) : (ℝ × ℝ) ≃ᵐ ℂ :=
  if v then (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)).trans Complex.measurableEquivRealProd.symm
  else Complex.measurableEquivRealProd.symm

lemma coords_volume (v : Bool) : MeasurePreserving (coords v) volume volume := by
  cases v
  · exact Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  · exact (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd).comp
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))

lemma coords_dist (v : Bool) (x x' y : ℝ) :
    dist (coords v (x, y)) (coords v (x', y)) = |x - x'| := by
  rw [dist_eq_norm, Complex.norm_def]
  cases v
  · simp [coords, Complex.normSq_apply, ← sq, Real.sqrt_sq_eq_abs]
  · change √(Complex.normSq (Complex.measurableEquivRealProd.symm (y, x) -
      Complex.measurableEquivRealProd.symm (y, x'))) = _
    simp [Complex.normSq_apply, ← sq, Real.sqrt_sq_eq_abs]

lemma coords_line_cont (v : Bool) (a y : ℝ) :
    Continuous (fun t : ℝ => coords v (a * t, y)) := by
  have hf : Continuous (fun t : ℝ => (a * t, y)) :=
    (continuous_const.mul continuous_id).prodMk continuous_const
  cases v
  · exact Complex.equivRealProdCLM.symm.continuous.comp hf
  · exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_swap.comp hf)

abbrev interval : Set ℝ := Icc 0 1

noncomputable def line (v : Bool) (a y : ℝ) : Curve :=
  (interval, fun t => coords v (a * t, y))

noncomputable def lines (v : Bool) (a b : ℝ) : Set Curve :=
  line v a '' Icc 0 b

lemma lines_in (v : Bool) (a b : ℝ) : IsCurveFamilyIn univ (lines v a b) := by
  rintro c ⟨y, hy, rfl⟩
  exact ⟨⟨0, by change (0 : ℝ) ∈ Icc 0 1; norm_num⟩, ordConnected_Icc,
    (coords_line_cont v a y).continuousOn, fun _ _ => mem_univ _⟩

lemma line_variation (v : Bool) {a : ℝ} (ha : 0 < a) (y s t : ℝ) :
    eVariationOn (line v a y).2 (Icc s t) = ENNReal.ofReal (a * (t - s)) := by
  have he (x x' : ℝ) : edist ((line v a y).2 x) ((line v a y).2 x') =
      ENNReal.ofReal a * edist (id x) (id x') := by
    simp only [edist_dist, line, coords_dist, Real.dist_eq, id_eq]
    rw [← mul_sub, abs_mul, abs_of_pos ha, ENNReal.ofReal_mul ha.le]
  rw [ENNReal.ofReal_mul ha.le, ← eVariationOn_id_Icc]
  simp only [eVariationOn, he, ENNReal.mul_iSup, Finset.mul_sum]

lemma line_bv (v : Bool) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    LocallyBoundedVariationOn (line v a y).2 (line v a y).1 := by
  apply BoundedVariationOn.locallyBoundedVariationOn
  change eVariationOn (line v a y).2 (Icc 0 1) ≠ ⊤
  rw [line_variation v ha]
  exact ENNReal.ofReal_ne_top

lemma line_arc (v : Bool) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    IsArcLengthMeasure (line v a y) (ENNReal.ofReal a • (volume : Measure ℝ).restrict interval) := by
  constructor
  · change (ENNReal.ofReal a • (volume : Measure ℝ).restrict interval) intervalᶜ = 0
    simp [Measure.restrict_apply measurableSet_Icc.compl]
  · intro s hs t ht hst
    change s ∈ Icc 0 1 at hs
    change t ∈ Icc 0 1 at ht
    change (ENNReal.ofReal a • (volume : Measure ℝ).restrict interval) (Icc s t) = _
    rw [line_variation v ha, Measure.smul_apply, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc hs.1 ht.2), Real.volume_Icc, smul_eq_mul,
      ENNReal.ofReal_mul ha.le]

lemma push_arc {μ : Measure ℝ} {a : ℝ} (ha : 0 < a)
    (h0 : μ intervalᶜ = 0)
    (hI : ∀ u ∈ interval, μ (Icc 0 u) = ENNReal.ofReal (a * u)) :
    Measure.map (fun t => a * t) μ = (volume : Measure ℝ).restrict (Icc 0 a) := by
  have hm : Measurable (fun t => a * t) := measurable_const.mul measurable_id
  have hTr (s : Set ℝ) : μ s = μ (s ∩ interval) := by
    have h : μ (s \ interval) = 0 := measure_mono_null (sdiff_subset_compl s interval) h0
    have hh := measure_inter_add_sdiff (μ := μ) s (measurableSet_Icc : MeasurableSet interval)
    simpa only [h, add_zero] using hh.symm
  have : IsFiniteMeasure μ := ⟨by
    rw [hTr univ, univ_inter, hI 1 (by change (1 : ℝ) ∈ Icc 0 1; norm_num)]
    exact ENNReal.ofReal_lt_top⟩
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hm measurableSet_Iic, hTr, Measure.restrict_apply measurableSet_Iic]
  by_cases hx : x < 0
  · have h₁ : (fun t => a * t) ⁻¹' Iic x ∩ interval = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro t ⟨ht, ht'⟩
      exact (not_le_of_gt (hx.trans_le (mul_nonneg ha.le ht'.1))) ht
    have h₂ : Iic x ∩ Icc 0 a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro t ⟨ht, ht'⟩
      exact (not_le_of_gt (hx.trans_le ht'.1)) ht
    rw [h₁, h₂, measure_empty, measure_empty]
  · let u := min (x / a) 1
    have hu : u ∈ interval := ⟨le_min (div_nonneg (le_of_not_gt hx) ha.le) zero_le_one, min_le_right ..⟩
    have h₁ : (fun t => a * t) ⁻¹' Iic x ∩ interval = Icc 0 u := by
      ext t
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, u, le_min_iff, le_div_iff₀ ha]
      rw [mul_comm t a]
      tauto
    have h₂ : Iic x ∩ Icc 0 a = Icc 0 (min x a) := by
      ext t
      simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
      tauto
    rw [h₁, h₂, hI u hu, Real.volume_Icc, sub_zero]
    congr 1
    dsimp [u]
    rw [mul_min_of_nonneg _ _ ha.le, mul_one, mul_comm a (x / a), div_mul_cancel₀ _ ha.ne']

lemma line_integral (v : Bool) {a : ℝ} (ha : 0 < a) (y : ℝ) {μ : Measure ℝ}
    (hμ : IsArcLengthMeasure (line v a y) μ) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ t, g ((line v a y).2 t) ∂μ) = ∫⁻ x in Icc 0 a, g (coords v (x, y)) := by
  have hm : Measurable (fun t => a * t) := measurable_const.mul measurable_id
  have hp := push_arc ha hμ.1 (fun u hu => by
    rw [hμ.2 0 (by change (0 : ℝ) ∈ Icc 0 1; norm_num) u hu hu.1,
      line_variation v ha, sub_zero])
  have hg' : Measurable (fun x : ℝ => g (coords v (x, y))) :=
    hg.comp ((coords v).measurable.comp (measurable_id.prodMk measurable_const))
  rw [← hp, lintegral_map hg' hm]
  rfl

lemma slice_bound {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) (h : 1 ≤ ∫⁻ x in Icc 0 a, g x) :
    (ENNReal.ofReal a)⁻¹ ≤ ∫⁻ x in Icc 0 a, g x ^ (2 : ℕ) := by
  have hc : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hC := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Icc 0 a)) hc hg.aemeasurable
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero, one_mul] at hC
  have h' := h.trans hC
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 : ℝ) / 2),
    ← ENNReal.one_rpow (1 / 2 : ℝ), ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (1 : ℝ) / 2)] at h'
  rw [← one_div, ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr ha)) ENNReal.ofReal_ne_top]
  simpa using h'

noncomputable def rect (v : Bool) (a b : ℝ) : Set ℂ :=
  (coords v).symm ⁻¹' (Icc 0 a ×ˢ Icc 0 b)

lemma rect_ms (v : Bool) (a b : ℝ) : MeasurableSet (rect v a b) :=
  (coords v).symm.measurable (measurableSet_Icc.prod measurableSet_Icc)

@[simp] lemma rect_mem (v : Bool) (a b x y : ℝ) :
    coords v (x, y) ∈ rect v a b ↔ x ∈ Icc 0 a ∧ y ∈ Icc 0 b := by
  simp [rect]
  tauto

lemma rect_lintegral (v : Bool) {a b : ℝ} {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z in rect v a b, g z) = ∫⁻ y in Icc 0 b, ∫⁻ x in Icc 0 a, g (coords v (x, y)) := by
  have hp : coords v ⁻¹' rect v a b = Icc 0 a ×ˢ Icc 0 b := by
    ext p
    simp [rect]
  rw [← (coords_volume v).setLIntegral_comp_preimage (rect_ms v a b) hg, hp]
  change (∫⁻ p in Icc 0 a ×ˢ Icc 0 b, g (coords v p) ∂(volume.prod volume)) = _
  rw [← Measure.prod_restrict]
  exact lintegral_prod_symm _ (hg.comp (coords v).measurable).aemeasurable

noncomputable def density (v : Bool) (a b : ℝ) : ℂ → ℝ≥0∞ :=
  (rect v a b).indicator (fun _ => (ENNReal.ofReal a)⁻¹)

lemma density_meas (v : Bool) (a b : ℝ) : Measurable (density v a b) :=
  measurable_const.indicator (rect_ms v a b)

lemma density_energy (v : Bool) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫⁻ z, density v a b z ^ (2 : ℕ)) = (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal b := by
  have h (z : ℂ) : density v a b z ^ (2 : ℕ) =
      (rect v a b).indicator (fun _ => (ENNReal.ofReal a)⁻¹ ^ (2 : ℕ)) z := by
    by_cases hz : z ∈ rect v a b <;> simp [density, hz]
  simp_rw [h]
  rw [lintegral_indicator (rect_ms v a b), rect_lintegral v measurable_const]
  have hh : ENNReal.ofReal a ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr ha)
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
  rw [pow_two, mul_assoc (ENNReal.ofReal a)⁻¹ (ENNReal.ofReal a)⁻¹ (ENNReal.ofReal a),
    ENNReal.inv_mul_cancel hh ENNReal.ofReal_ne_top, mul_one]

lemma density_admissible (v : Bool) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Admissible (lines v a b) (density v a b) := by
  refine ⟨density_meas v a b, ?_⟩
  rintro c ⟨y, hy, rfl⟩ _
  have hm := line_arc v ha y
  refine ⟨_, hm, ?_⟩
  rw [line_integral v ha y hm (density_meas v a b)]
  have h : (∫⁻ x in Icc 0 a, density v a b (coords v (x, y))) =
      ∫⁻ x in Icc 0 a, (ENNReal.ofReal a)⁻¹ := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro x hx
    exact indicator_of_mem ((rect_mem v a b x y).2 ⟨hx, hy⟩) _
  rw [h, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr ha)) ENNReal.ofReal_ne_top]

lemma admissible_energy (v : Bool) {a b : ℝ} (ha : 0 < a) {g : ℂ → ℝ≥0∞}
    (hg : Admissible (lines v a b) g) :
    (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal b ≤ ∫⁻ z, g z ^ (2 : ℕ) := by
  calc
    _ = ∫⁻ y in Icc 0 b, (ENNReal.ofReal a)⁻¹ := by simp [Real.volume_Icc]
    _ ≤ ∫⁻ y in Icc 0 b, ∫⁻ x in Icc 0 a, g (coords v (x, y)) ^ (2 : ℕ) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro y hy
      obtain ⟨μ, hm, hμ⟩ := hg.2 _ ⟨y, hy, rfl⟩ (line_bv v ha y)
      rw [line_integral v ha y hm hg.1] at hμ
      exact slice_bound ha (hg.1.comp ((coords v).measurable.comp
        (measurable_id.prodMk measurable_const))) hμ
    _ = ∫⁻ z in rect v a b, g z ^ (2 : ℕ) := (rect_lintegral v (hg.1.pow_const 2)).symm
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

lemma lines_modulus (v : Bool) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    modulus univ (lines v a b) = (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal b := by
  unfold modulus
  simp only [Measure.restrict_univ]
  refine le_antisymm ?_ (le_iInf (fun g => admissible_energy v ha g.2))
  exact (iInf_le _ ⟨density v a b, density_admissible v ha b⟩).trans_eq (density_energy v ha b)

lemma density_extremal (v : Bool) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsExtremal univ (lines v a b) (density v a b) := by
  refine ⟨density_admissible v ha b, ?_⟩
  rw [Measure.restrict_univ, lines_modulus v ha, density_energy v ha]

lemma square_density : density false 1 1 = density true 1 1 := by
  have h : rect false 1 1 = rect true 1 1 := by
    ext z
    change (z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1) ↔
      (z.im ∈ Icc (0 : ℝ) 1 ∧ z.re ∈ Icc (0 : ℝ) 1)
    exact and_comm
  unfold density
  rw [h]

noncomputable def stretch (k : ℝ) (z : ℂ) : ℂ :=
  Complex.equivRealProdCLM.symm (k * z.re, z.im)

@[simp] lemma stretch_re (k : ℝ) (z : ℂ) : (stretch k z).re = k * z.re := by simp [stretch]
@[simp] lemma stretch_im (k : ℝ) (z : ℂ) : (stretch k z).im = z.im := by simp [stretch]

lemma stretch_smooth (k : ℝ) : ContDiff ℝ ∞ (stretch k) := by
  exact Complex.equivRealProdCLM.symm.toContinuousLinearMap.contDiff.comp
    ((contDiff_const.mul Complex.reCLM.contDiff).prodMk Complex.imCLM.contDiff)

noncomputable def stretching : ℂ ≃ₜ ℂ where
  toFun := stretch 2
  invFun := stretch (1 / 2)
  left_inv := by intro z; apply Complex.ext <;> simp
  right_inv := by intro z; apply Complex.ext <;> simp
  continuous_toFun := (stretch_smooth 2).continuous
  continuous_invFun := (stretch_smooth (1 / 2)).continuous

lemma stretch_line_false (y : ℝ) :
    ((line false 1 y).1, stretch 2 ∘ (line false 1 y).2) = line false 2 y := by
  apply Prod.ext
  · rfl
  funext t
  apply Complex.ext <;> simp [line, coords]

lemma stretch_line_true (y : ℝ) :
    ((line true 1 y).1, stretch 2 ∘ (line true 1 y).2) = line true 1 (2 * y) := by
  apply Prod.ext
  · rfl
  funext t
  apply Complex.ext <;> rfl

lemma stretch_lines_false : imageFamily (stretch 2) (lines false 1 1) = lines false 2 1 := by
  unfold imageFamily lines
  rw [image_image]
  exact image_congr (fun y _ => stretch_line_false y)

lemma stretch_lines_true : imageFamily (stretch 2) (lines true 1 1) = lines true 1 2 := by
  unfold imageFamily lines
  rw [image_image]
  calc
    _ = (fun y : ℝ => line true 1 (2 * y)) '' Icc 0 1 :=
      image_congr (fun y _ => stretch_line_true y)
    _ = _ := by
      rw [← image_image]
      congr 1
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · intro hx
        refine ⟨x / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by ring⟩

end OMA.S_mo_322509

open OMA.S_mo_322509 Set MeasureTheory
open scoped ENNReal ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_322509.main := by
  refine ⟨stretching.toOpenPartialHomeomorph, lines false 1 1, lines true 1 1,
    density false 1 1, density false 2 1, density true 1 2, isConnected_univ,
    (stretch_smooth 2).contDiffOn, (stretch_smooth (1 / 2)).contDiffOn,
    lines_in false 1 1, lines_in true 1 1, ?_, ?_, density_extremal false zero_lt_one 1,
    ?_, ?_, ?_, ?_⟩
  · change modulus univ (lines false 1 1) < ⊤
    rw [lines_modulus false zero_lt_one]
    simp
  · change modulus univ (lines true 1 1) < ⊤
    rw [lines_modulus true zero_lt_one]
    simp
  · rw [square_density]
    exact density_extremal true zero_lt_one 1
  · change IsExtremal univ (imageFamily (stretch 2) (lines false 1 1)) _
    rw [stretch_lines_false]
    exact density_extremal false (by norm_num) 1
  · change IsExtremal univ (imageFamily (stretch 2) (lines true 1 1)) _
    rw [stretch_lines_true]
    exact density_extremal true zero_lt_one 2
  · intro τ₁ τ₂ h₁ h₂ he
    change IsExtremal univ (imageFamily (stretch 2) (lines false 1 1)) τ₁ at h₁
    change IsExtremal univ (imageFamily (stretch 2) (lines true 1 1)) τ₂ at h₂
    rw [stretch_lines_false] at h₁
    rw [stretch_lines_true] at h₂
    have eq := lintegral_congr_ae (he.mono (fun z hz => congrArg (fun u : ℝ≥0∞ => u ^ (2 : ℕ)) hz))
    have hm := h₁.2.symm.trans (eq.trans h₂.2)
    rw [lines_modulus false (by norm_num), lines_modulus true zero_lt_one] at hm
    have hh := congrArg ENNReal.toReal hm
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv] at hh
