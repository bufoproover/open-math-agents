import OMAStatements.S_mo_283979

open MeasureTheory Set
open scoped BigOperators ENNReal
namespace OMA.S_mo_283979

noncomputable def det (a b z : Plane) : ℝ :=
  (b.1 - a.1) * (z.2 - a.2) - (b.2 - a.2) * (z.1 - a.1)

lemma continuous_det (a b : Plane) : Continuous (det a b) := by
  unfold det
  fun_prop

lemma mem_line_iff (a b z : Plane) (h : a ≠ b) :
    z ∈ (affineSpan ℝ ({a,b} : Set Plane) : Set Plane) ↔ det a b z = 0 := by
  change z ∈ affineSpan ℝ ({a,b} : Set Plane) ↔ _
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp [det, AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    ring
  · intro hz
    by_cases hx : b.1 - a.1 = 0
    · have hy : b.2 - a.2 ≠ 0 := by
        intro hy
        exact h (Prod.ext (by linarith) (by linarith))
      refine ⟨(z.2 - a.2) / (b.2 - a.2), Prod.ext ?_ ?_⟩
      · simp [det, hx] at hz
        simp [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_fst]
        rcases hz with hz | hz
        · exact (hy hz).elim
        · have : b.1 = a.1 := by linarith
          rw [this]
          linarith
      · simp [AffineMap.lineMap_apply_module, Prod.snd_add, Prod.smul_snd]
        field_simp
        ring
    · refine ⟨(z.1 - a.1) / (b.1 - a.1), Prod.ext ?_ ?_⟩
      · simp [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_fst]
        field_simp
        ring
      · simp [AffineMap.lineMap_apply_module, Prod.snd_add, Prod.smul_snd]
        field_simp
        unfold det at hz
        linear_combination -hz

lemma line_null (a b : Plane) (h : a ≠ b) :
    (volume : Measure Plane) {z | det a b z = 0} = 0 := by
  have htop : (affineSpan ℝ ({a,b} : Set Plane)) ≠ ⊤ := by
    intro e
    have H (z : Plane) : det a b z = 0 := (mem_line_iff a b z h).mp (by simp [e])
    have h₁ := H (a.1 + 1, a.2)
    have h₂ := H (a.1, a.2 + 1)
    simp [det] at h₁ h₂
    exact h (Prod.ext (by linarith) (by linarith))
  have e : {z | det a b z = 0} = (affineSpan ℝ ({a,b} : Set Plane) : Set Plane) := by
    ext z
    exact (mem_line_iff a b z h).symm
  rw [e]
  exact Measure.addHaar_affineSubspace volume _ htop

noncomputable def d {n : ℕ} (s : Fin n → SidePair) (u : Fin n → Plane)
    (i : Fin n) (z : Plane) : ℝ :=
  det (endpoints (s i) (u i)).1 (endpoints (s i) (u i)).2 z

noncomputable def strictCell {n : ℕ} (s : Fin n → SidePair) (u : Fin n → Plane)
    (signs : Fin n → Bool) : Set Plane :=
  {z | z ∈ square ∧ ∀ i, if signs i = true then 0 < d s u i z else (d s u i z < 0)}

lemma d_mix {n : ℕ} (s : Fin n → SidePair) (u : Fin n → Plane) (i : Fin n)
    (x y : Plane) (r t : ℝ) (h : r + t = 1) :
    d s u i (r • x + t • y) = r * d s u i x + t * d s u i y := by
  let a := (endpoints (s i) (u i)).1
  let b := (endpoints (s i) (u i)).2
  change det a b (r • x + t • y) = r * det a b x + t * det a b y
  simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination ((b.1 - a.1) * a.2 - (b.2 - a.2) * a.1) * h

lemma convex_strict {n : ℕ} (s : Fin n → SidePair) (u : Fin n → Plane) (signs : Fin n → Bool) :
    Convex ℝ (strictCell s u signs) := by
  have hs : Convex ℝ square := convex_Icc _ _
  intro x hx y hy r t hr ht hrt
  change x ∈ square ∧ _ at hx
  change y ∈ square ∧ _ at hy
  refine ⟨hs hx.1 hy.1 hr ht hrt, ?_⟩
  intro i
  have hx := hx.2 i
  have hy := hy.2 i
  have hpos : 0 < r ∨ 0 < t := by
    by_cases H : 0 < r
    · exact Or.inl H
    · exact Or.inr (by linarith)
  split_ifs at hx hy ⊢ <;> rw [d_mix s u i x y r t hrt]
  · rcases hpos with H | H
    · exact add_pos_of_pos_of_nonneg (mul_pos H hx) (mul_nonneg ht hy.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hr hx.le) (mul_pos H hy)
  · rcases hpos with H | H
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg H hx) (mul_nonpos_of_nonneg_of_nonpos ht hy.le)
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hr hx.le) (mul_neg_of_pos_of_neg H hy)

lemma mem_remaining {n : ℕ} (s : Fin n → SidePair) (u : Fin n → Plane)
    (h : ∀ i, (endpoints (s i) (u i)).1 ≠ (endpoints (s i) (u i)).2)
    (z : Plane) : z ∈ remaining s u ↔ z ∈ square ∧ ∀ i, d s u i z ≠ 0 := by
  simp only [remaining, mem_sdiff, mem_iUnion, not_exists, mem_line_iff _ _ _ (h _), d]

lemma strict_sub_remaining {n : ℕ} (s : Fin n → SidePair) (u : Fin n → Plane)
    (h : ∀ i, (endpoints (s i) (u i)).1 ≠ (endpoints (s i) (u i)).2)
    (signs : Fin n → Bool) : strictCell s u signs ⊆ remaining s u := by
  intro z hz
  refine (mem_remaining s u h z).mpr ⟨hz.1, ?_⟩
  intro i
  have hi := hz.2 i
  split_ifs at hi
  · exact ne_of_gt hi
  · exact ne_of_lt hi

lemma strict_measure {n : ℕ} (s : Fin n → SidePair) (u : Fin n → Plane)
    (h : ∀ i, (endpoints (s i) (u i)).1 ≠ (endpoints (s i) (u i)).2)
    (signs : Fin n → Bool) : (volume : Measure Plane) (strictCell s u signs) = volume (signedCell s u signs) := by
  have hae : ∀ᵐ z : Plane, ∀ i, d s u i z ≠ 0 := by
    rw [ae_all_iff]
    intro i
    simpa only [ae_iff, not_not, d] using line_null _ _ (h i)
  apply measure_congr
  filter_upwards [hae] with z hz
  apply propext
  change z ∈ strictCell s u signs ↔ z ∈ signedCell s u signs
  constructor
  · intro H
    refine ⟨H.1, ?_⟩
    intro i
    change if signs i = true then 0 ≤ d s u i z else (d s u i z ≤ 0)
    have hi := H.2 i
    split_ifs at hi ⊢ <;> exact le_of_lt hi
  · intro H
    refine ⟨H.1, ?_⟩
    intro i
    have hi := H.2 i
    change (if signs i = true then 0 ≤ d s u i z else (d s u i z ≤ 0)) at hi
    split_ifs at hi ⊢
    · exact lt_of_le_of_ne hi (Ne.symm (hz i))
    · exact lt_of_le_of_ne hi (hz i)

noncomputable def cellMax {n : ℕ} (s : Fin n → SidePair) (u : Fin n → Plane) : ℝ :=
  ((Finset.univ : Finset (Fin n → Bool)).sup
      (fun signs => (volume : Measure Plane) (signedCell s u signs))).toReal

lemma pointwise {n : ℕ} (s : Fin n → SidePair) (u : Fin n → Plane)
    (h : ∀ i, (endpoints (s i) (u i)).1 ≠ (endpoints (s i) (u i)).2) :
    largestArea s u = cellMax s u := by
  classical
  unfold largestArea cellMax
  congr 1
  simp only [Finset.sup_univ_eq_iSup]
  apply le_antisymm
  · apply iSup_le
    intro z
    let signs : Fin n → Bool := fun i => decide (0 < d s u i z.1)
    refine le_iSup_of_le signs ?_
    rw [← strict_measure s u h signs]
    rw [← connectedComponentIn_eq_image z.property]
    apply measure_mono
    intro x hx
    have H := (mem_remaining s u h x).mp (connectedComponentIn_subset _ _ hx)
    refine ⟨H.1, ?_⟩
    intro i
    have hc : Continuous (d s u i) := continuous_det _ _
    have hn : ∀ y ∈ connectedComponentIn (remaining s u) z.1, d s u i y ≠ 0 :=
      fun y hy => ((mem_remaining s u h y).mp (connectedComponentIn_subset _ _ hy)).2 i
    have hz := mem_connectedComponentIn z.property
    change if decide (0 < d s u i z.1) = true then 0 < d s u i x else (d s u i x < 0)
    simp only [decide_eq_true_eq]
    split_ifs with hp
    · exact isPreconnected_connectedComponentIn.lt_of_ne hc.continuousOn hn ⟨z.1, hz, hp⟩ hx
    · have hm : d s u i z.1 < 0 := lt_of_le_of_ne (le_of_not_gt hp) (hn _ hz)
      exact isPreconnected_connectedComponentIn.gt_of_ne hc.continuousOn hn ⟨z.1, hz, hm⟩ hx
  · apply iSup_le
    intro signs
    rw [← strict_measure s u h signs]
    rcases (strictCell s u signs).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · simp [he]
    · let z : ↥(remaining s u) := ⟨x, strict_sub_remaining s u h signs hx⟩
      refine le_iSup_of_le z ?_
      rw [← connectedComponentIn_eq_image z.property]
      exact measure_mono ((convex_strict s u signs).isPreconnected.subset_connectedComponentIn
        hx (strict_sub_remaining s u h signs))

lemma square_prod : square = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  ext ⟨x,y⟩
  change ((0 ≤ x ∧ 0 ≤ y) ∧ (x ≤ 1 ∧ y ≤ 1)) ↔ ((0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 1))
  tauto

lemma square_vol : (volume : Measure Plane) square = 1 := by
  rw [square_prod, Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Icc]

lemma square_prob : IsProbabilityMeasure ((volume : Measure Plane).restrict square) := by
  constructor
  rw [Measure.restrict_apply_univ, square_vol]

lemma near_endpoints (s : SidePair) (u : Plane)
    (h₁ : u.1 ∈ Ioo (0 : ℝ) 1) (h₂ : u.2 ∈ Ioo (0 : ℝ) 1) :
    (endpoints s u).1 ≠ (endpoints s u).2 := by
  rcases s with ⟨⟨i,j⟩, hij⟩
  change i ≠ j at hij
  rcases h₁ with ⟨h₁l,h₁r⟩
  rcases h₂ with ⟨h₂l,h₂r⟩
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | (simp [endpoints, sidePoint, Prod.mk.injEq] <;> intro h <;> linarith)

lemma interior_ae : ∀ᵐ u : Plane ∂((volume : Measure Plane).restrict square),
    u.1 ∈ Ioo (0 : ℝ) 1 ∧ u.2 ∈ Ioo (0 : ℝ) 1 := by
  have hvol : (volume : Measure Plane) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = 1 := by
    simp [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆ square := by
    rw [square_prod]
    exact Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  let := square_prob
  change Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∈ ae ((volume : Measure Plane).restrict square)
  apply (mem_ae_iff_prob_eq_one (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
  rw [Measure.restrict_apply (measurableSet_Ioo.prod measurableSet_Ioo), inter_eq_left.mpr hsub, hvol]

lemma all_interior {n : ℕ} :
    ∀ᵐ u ∂endpointLaw n, ∀ i, (u i).1 ∈ Ioo (0 : ℝ) 1 ∧ (u i).2 ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  let := square_prob
  have h := (measurePreserving_eval (fun _ : Fin n => (volume : Measure Plane).restrict square) i)
  exact h.quasiMeasurePreserving.tendsto_ae interior_ae

lemma continuous_side (i : Fin 4) : Continuous (sidePoint i) := by
  unfold sidePoint
  split_ifs <;> fun_prop

lemma continuous_end (s : SidePair) : Continuous (endpoints s) := by
  unfold endpoints
  exact ((continuous_side _).comp continuous_fst).prodMk ((continuous_side _).comp continuous_snd)

lemma continuous_joint {n : ℕ} (s : Fin n → SidePair) (i : Fin n) :
    Continuous (fun w : (Fin n → Plane) × Plane => d s w.1 i w.2) := by
  let e : (Fin n → Plane) × Plane → Plane × Plane := fun w => endpoints (s i) (w.1 i)
  have h : Continuous e := (continuous_end _).comp ((continuous_apply i).comp continuous_fst)
  change Continuous (fun w => det (e w).1 (e w).2 w.2)
  unfold det
  fun_prop

lemma measurable_cell_vol {n : ℕ} (s : Fin n → SidePair) (signs : Fin n → Bool) :
    Measurable (fun u => (volume : Measure Plane) (signedCell s u signs)) := by
  let A : Set ((Fin n → Plane) × Plane) := {w | w.2 ∈ signedCell s w.1 signs}
  have he : A = Prod.snd ⁻¹' square ∩ ⋂ i, {w : (Fin n → Plane) × Plane |
      if signs i = true then 0 ≤ d s w.1 i w.2 else (d s w.1 i w.2 ≤ 0)} := by
    ext w
    simp only [A, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, signedCell, d, det]
  have hA : MeasurableSet A := by
    rw [he]
    apply (measurable_snd (measurableSet_Icc : MeasurableSet square)).inter
    apply MeasurableSet.iInter
    intro i
    split_ifs
    · exact measurableSet_le measurable_const (continuous_joint s i).measurable
    · exact measurableSet_le (continuous_joint s i).measurable measurable_const
  exact measurable_measure_prodMk_left hA

lemma measurable_cellMax {n : ℕ} (s : Fin n → SidePair) : Measurable (cellMax s) := by
  unfold cellMax
  apply Measurable.ennreal_toReal
  simp only [Finset.sup_univ_eq_iSup]
  exact Measurable.iSup (measurable_cell_vol s)

lemma norm_cellMax {n : ℕ} (s : Fin n → SidePair) (u : Fin n → Plane) : ‖cellMax s u‖ ≤ 1 := by
  unfold cellMax
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have h : (Finset.univ : Finset (Fin n → Bool)).sup
      (fun signs => (volume : Measure Plane) (signedCell s u signs)) ≤ 1 := by
    apply Finset.sup_le
    intro signs _
    rw [← square_vol]
    exact measure_mono (fun z hz => hz.1)
  simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) h

lemma uniform_integral {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (f : A → ℝ) :
    (∫ a, f a ∂(PMF.uniformOfFintype A).toMeasure) = (∑ a, f a) / Fintype.card A := by
  classical
  have hi : Integrable f (PMF.uniformOfFintype A).toMeasure := by
    apply Integrable.mono' (integrable_const (Finset.univ.sup' Finset.univ_nonempty (fun a => ‖f a‖)))
    · exact (measurable_of_countable f).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun a => Finset.le_sup' (f := fun a => ‖f a‖) (Finset.mem_univ a)
  rw [integral_fintype hi, div_eq_inv_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

lemma card_fun (n : ℕ) : Fintype.card (Fin n → SidePair) = 12 ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card SidePair = 12 by decide]

lemma integrate_prod_bounded {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (ν : Measure B) [IsProbabilityMeasure ν] (f : A → B → ℝ)
    (hm : ∀ a, Measurable (f a)) (hb : ∀ a b, ‖f a b‖ ≤ 1) :
    (∫ w : A × B, f w.1 w.2 ∂((PMF.uniformOfFintype A).toMeasure.prod ν)) =
      (∑ a, ∫ b, f a b ∂ν) / Fintype.card A := by
  have hM : Measurable (fun w : A × B => f w.1 w.2) := measurable_from_prod_countable_right hm
  rw [integral_prod (fun w : A × B => f w.1 w.2)]
  · exact uniform_integral _
  · exact Integrable.mono' (integrable_const (1 : ℝ)) hM.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => hb w.1 w.2)

end OMA.S_mo_283979

open OMA.S_mo_283979

theorem OMA.solution : type_of% @OMA.S_mo_283979.main := by
  intro n
  let : MeasurableSpace (Fin n → SidePair) := ⊤
  let : Nonempty (Fin n → SidePair) := ⟨fun _ => ⟨(0, 1), by decide⟩⟩
  have : MeasurableSingletonClass (Fin n → SidePair) := ⟨fun _ => trivial⟩
  let := square_prob
  have : IsProbabilityMeasure (endpointLaw n) := by
    unfold endpointLaw
    infer_instance
  let μ : Measure (Fin n → SidePair) := (PMF.uniformOfFintype (Fin n → SidePair)).toMeasure
  change (∫ w, largestArea w.1 w.2 ∂(μ.prod (endpointLaw n))) =
    (∑ s : Fin n → SidePair, ∫ u, cellMax s u ∂(endpointLaw n)) / (12 : ℝ) ^ n
  have hae : ∀ᵐ w ∂μ.prod (endpointLaw n), largestArea w.1 w.2 = cellMax w.1 w.2 := by
    have H := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := endpointLaw n)).tendsto_ae all_interior
    filter_upwards [H] with w hw
    exact pointwise w.1 w.2 (fun i => near_endpoints (w.1 i) (w.2 i) (hw i).1 (hw i).2)
  rw [integral_congr_ae hae]
  simpa only [card_fun, Nat.cast_pow, Nat.cast_ofNat] using
    integrate_prod_bounded (endpointLaw n) cellMax measurable_cellMax norm_cellMax