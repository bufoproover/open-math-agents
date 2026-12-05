import OMAStatements.S_mo_499646
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace OMA.S_mo_499646

def liftSet {Ω : Type*} (s : Set Ω) : Set (Ultrafilter Ω) := {u | s ∈ u}
@[simp] lemma lift_pre {Ω : Type*} (s : Set Ω) : (pure : Ω → Ultrafilter Ω) ⁻¹' liftSet s = s := by
  ext x
  simp [liftSet]
@[simp] lemma lift_univ {Ω : Type*} : liftSet (univ : Set Ω) = univ := by
  ext u
  change (univ ∈ (u : Filter Ω)) ↔ _
  simp
lemma lift_mono {Ω : Type*} {s t : Set Ω} (h : s ⊆ t) : liftSet s ⊆ liftSet t :=
  fun _ hu => Filter.mem_of_superset hu h
lemma lift_inter {Ω : Type*} (s t : Set Ω) : liftSet (s ∩ t) = liftSet s ∩ liftSet t := by
  ext u
  exact Filter.inter_mem_iff
lemma lift_biInter {Ω ι : Type*} (S : Finset ι) (f : ι → Set Ω) :
    liftSet (⋂ i ∈ S, f i) = ⋂ i ∈ S, liftSet (f i) := by
  ext u
  change (⋂ i ∈ S, f i) ∈ (u : Filter Ω) ↔ _
  simp [Filter.biInter_finset_mem, liftSet]

def liftAlg {Ω : Type*} (A : Set (Set Ω)) := liftSet '' A
lemma liftAlg_is {Ω : Type*} {A : Set (Set Ω)} (hA : IsSetAlgebra A) : IsSetAlgebra (liftAlg A) := by
  constructor
  · refine ⟨∅, hA.empty_mem, ?_⟩
    ext u
    simp [liftSet]
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨sᶜ, hA.compl_mem hs, ?_⟩
    ext u
    simp [liftSet, Ultrafilter.compl_mem_iff_notMem]
  · rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    refine ⟨s ∪ t, hA.union_mem hs ht, ?_⟩
    ext u
    simp [liftSet, Ultrafilter.union_mem_iff]
lemma pre_mem {Ω : Type*} {A : Set (Set Ω)} {s : Set (Ultrafilter Ω)} (hs : s ∈ liftAlg A) :
    (pure : Ω → Ultrafilter Ω) ⁻¹' s ∈ A := by
  obtain ⟨t, ht, rfl⟩ := hs
  simpa using ht
noncomputable def liftContent {Ω : Type*} {A : Set (Set Ω)} (hA : IsSetAlgebra A)
    (P : AddContent ℝ≥0∞ A) : AddContent ℝ≥0∞ (liftAlg A) :=
  (liftAlg_is hA).isSetRing.addContent_of_union (fun s => P (pure ⁻¹' s))
    (by simp [addContent_empty]) (by
      intro s t hs ht hd
      rw [preimage_union]
      exact addContent_union (m := P) hA.isSetRing (pre_mem hs) (pre_mem ht) (hd.preimage _))
lemma lift_sigma {Ω : Type*} {A : Set (Set Ω)} (hA : IsSetAlgebra A)
    (P : AddContent ℝ≥0∞ A) : (liftContent hA P).IsSigmaSubadditive := by
  classical
  intro f hf hu
  have hc : ∀ s ∈ liftAlg A, IsClopen s := by
    rintro _ ⟨t, _, rfl⟩
    exact ⟨ultrafilter_isClosed_basic t, ultrafilter_isOpen_basic t⟩
  obtain ⟨I, hI⟩ := ((hc _ hu).1.isCompact).elim_finite_subcover f (fun i => (hc _ (hf i)).2) (Subset.rfl)
  have he : (⋃ i, f i) = ⋃ i ∈ I, f i := hI.antisymm (iUnion₂_subset fun i _ => subset_iUnion f i)
  rw [he]
  exact le_trans (addContent_biUnion_le (liftAlg_is hA).isSetRing (fun i _ => hf i)) (ENNReal.sum_le_tsum I)
abbrev liftSpace {Ω : Type*} (A : Set (Set Ω)) : MeasurableSpace (Ultrafilter Ω) :=
  MeasurableSpace.generateFrom (liftAlg A)
noncomputable def liftMeasure {Ω : Type*} {A : Set (Set Ω)} (hA : IsSetAlgebra A)
    (P : AddContent ℝ≥0∞ A) : @Measure (Ultrafilter Ω) (liftSpace A) :=
  @AddContent.measure _ _ (liftSpace A) (liftContent hA P) (liftAlg_is hA).isSetRing.isSetSemiring le_rfl (lift_sigma hA P)
lemma lift_measure {Ω : Type*} {A : Set (Set Ω)} (hA : IsSetAlgebra A)
    (P : AddContent ℝ≥0∞ A) {s : Set Ω} (hs : s ∈ A) : liftMeasure hA P (liftSet s) = P s := by
  letI := liftSpace A
  have hs' : liftSet s ∈ liftAlg A := ⟨s, hs, rfl⟩
  rw [liftMeasure, AddContent.measure_eq _ _ rfl _ hs']
  change P (pure ⁻¹' liftSet s) = P s
  rw [lift_pre]
lemma lift_measurableSet {Ω : Type*} {A : Set (Set Ω)} {s : Set Ω} (hs : s ∈ A) :
    @MeasurableSet _ (liftSpace A) (liftSet s) := MeasurableSpace.measurableSet_generateFrom ⟨s, hs, rfl⟩

noncomputable def liftER {Ω : Type*} (f : Ω → ℝ) : Ultrafilter Ω → EReal :=
  Ultrafilter.extend fun w => (f w : EReal)
lemma lift_tendsto {Ω : Type*} (f : Ω → ℝ) (u : Ultrafilter Ω) :
    Tendsto (fun w => (f w : EReal)) (u : Filter Ω) (nhds (liftER f u)) := ultrafilter_extend_eq_iff.mp rfl
noncomputable def liftReal {Ω : Type*} (f : Ω → ℝ) (u : Ultrafilter Ω) : ℝ := (liftER f u).toReal
lemma lift_real_tendsto {Ω : Type*} {f : Ω → ℝ} {u : Ultrafilter Ω} (ht : liftER f u ≠ ⊤) (hb : liftER f u ≠ ⊥) : Tendsto f (u : Filter Ω) (nhds (liftReal f u)) := by
  simpa [Function.comp_def, liftReal] using (EReal.tendsto_toReal ht hb).comp (lift_tendsto f u)
lemma ereal_rat_between {a b : EReal} (h : a < b) : ∃ q : ℚ, a < ((q : ℝ) : EReal) ∧ ((q : ℝ) : EReal) < b := by
  induction a using EReal.rec with
  | bot =>
    induction b using EReal.rec with
    | bot => exact (lt_irrefl _ h).elim
    | top => exact ⟨0, EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
    | coe b =>
      obtain ⟨q, _, hq⟩ := exists_rat_btwn (sub_lt_self b zero_lt_one)
      exact ⟨q, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr hq⟩
  | top => exact (not_lt_of_ge le_top h).elim
  | coe a =>
    induction b using EReal.rec with
    | bot => exact (not_lt_of_ge bot_le h).elim
    | top =>
      obtain ⟨q, hq, _⟩ := exists_rat_btwn (lt_add_of_pos_right a zero_lt_one)
      exact ⟨q, EReal.coe_lt_coe_iff.mpr hq, EReal.coe_lt_top _⟩
    | coe b =>
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp h)
      exact ⟨q, EReal.coe_lt_coe_iff.mpr hq, EReal.coe_lt_coe_iff.mpr hq'⟩
lemma lift_lower_ray {Ω : Type*} (f : Ω → ℝ) (b : EReal) :
    liftER f ⁻¹' Iio b = ⋃ q : {q : ℚ // ((q : ℝ) : EReal) < b}, liftSet (f ⁻¹' Iic (q.1 : ℝ)) := by
  ext u
  constructor
  · intro hu
    obtain ⟨q, hq, hb⟩ := ereal_rat_between (show liftER f u < b from hu)
    refine mem_iUnion.mpr ⟨⟨q, hb⟩, ?_⟩
    exact (lift_tendsto f u).eventually (eventually_lt_nhds hq) |>.mono fun _ hw => (EReal.coe_lt_coe_iff.mp hw).le
  · intro hu
    obtain ⟨q, hq⟩ := mem_iUnion.mp hu
    have hl : liftER f u ≤ ((q.1 : ℝ) : EReal) := le_of_tendsto (lift_tendsto f u) (show ∀ᶠ w in (u : Filter Ω), (f w : EReal) ≤ ((q.1 : ℝ) : EReal) from
      (show ∀ᶠ w in (u : Filter Ω), f w ≤ (q.1 : ℝ) from hq).mono fun _ hw => EReal.coe_le_coe_iff.mpr hw)
    exact hl.trans_lt q.2
lemma meas_from_rays {Ω : Type*} [MeasurableSpace (Ultrafilter Ω)] (f : Ω → ℝ)
    (hf : ∀ r : ℝ, MeasurableSet (liftSet (f ⁻¹' Iic r))) : Measurable (liftER f) := by
  refine measurable_of_Iio fun b => ?_
  rw [lift_lower_ray]
  exact MeasurableSet.iUnion fun q => hf (q.1 : ℝ)
lemma interval_iic (r : ℝ) : Iic r ∈ realIntervalAlgebra := self_subset_generateSetAlgebra (Or.inl ⟨r, rfl⟩)
lemma interval_iio (r : ℝ) : Iio r ∈ realIntervalAlgebra := self_subset_generateSetAlgebra (Or.inr ⟨r, rfl⟩)

section Integral
variable {Ω : Type*} {A : Set (Set Ω)}
lemma simple_choice (s : Ω → ℝ≥0∞) (t : Finset ℝ≥0∞) (ht : ∀ w, s w ∈ t) (u : Ultrafilter Ω) :
    ∃ a ∈ t, ∀ᶠ w in (u : Filter Ω), s w = a :=
  (Ultrafilter.eventually_exists_mem_iff t.finite_toSet).mp (Eventually.of_forall fun w => ⟨s w, ht w, rfl⟩)
lemma simple_fiber_all (hA : IsSetAlgebra A) (s : Ω → ℝ≥0∞) (t : Finset ℝ≥0∞) (ht : ∀ w, s w ∈ t)
    (hs : ∀ a ∈ t, s ⁻¹' {a} ∈ A) (a : ℝ≥0∞) : s ⁻¹' {a} ∈ A := by
  by_cases ha : a ∈ t
  · exact hs a ha
  have he : s ⁻¹' {a} = ∅ := by
    ext w
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    exact fun h => ha (h ▸ ht w)
  rw [he]
  exact hA.empty_mem
lemma choice_fiber (s : Ω → ℝ≥0∞) (t : Finset ℝ≥0∞) (ht : ∀ w, s w ∈ t) (a : ℝ≥0∞) :
    (fun u => (simple_choice s t ht u).choose) ⁻¹' {a} = liftSet (s ⁻¹' {a}) := by
  ext u
  change (simple_choice s t ht u).choose = a ↔ ∀ᶠ w in (u : Filter Ω), s w = a
  have h := (simple_choice s t ht u).choose_spec.2
  exact ⟨fun e => e ▸ h, fun e => ((h.and e).exists).elim fun _ hw => hw.1.symm.trans hw.2⟩
noncomputable def simpleLift (hA : IsSetAlgebra A) (s : Ω → ℝ≥0∞) (t : Finset ℝ≥0∞)
    (ht : ∀ w, s w ∈ t) (hs : ∀ a ∈ t, s ⁻¹' {a} ∈ A) : @SimpleFunc (Ultrafilter Ω) (liftSpace A) ℝ≥0∞ := by
  letI := liftSpace A
  refine ⟨fun u => (simple_choice s t ht u).choose, fun a => ?_, ?_⟩
  · rw [choice_fiber s t ht]
    exact lift_measurableSet (simple_fiber_all hA s t ht hs a)
  · exact t.finite_toSet.subset (by rintro _ ⟨u, rfl⟩; exact (simple_choice s t ht u).choose_spec.1)
lemma simpleLift_eventually (hA : IsSetAlgebra A) (s : Ω → ℝ≥0∞) (t : Finset ℝ≥0∞)
    (ht : ∀ w, s w ∈ t) (hs : ∀ a ∈ t, s ⁻¹' {a} ∈ A) (u : Ultrafilter Ω) :
    ∀ᶠ w in (u : Filter Ω), s w = simpleLift hA s t ht hs u := (simple_choice s t ht u).choose_spec.2
lemma simpleLift_lintegral (hA : IsSetAlgebra A) {P : AddContent ℝ≥0∞ A} (μ : @Measure (Ultrafilter Ω) (liftSpace A))
    (hμ : ∀ s ∈ A, μ (liftSet s) = P s) (s : Ω → ℝ≥0∞) (t : Finset ℝ≥0∞)
    (ht : ∀ w, s w ∈ t) (hs : ∀ a ∈ t, s ⁻¹' {a} ∈ A) :
    (simpleLift hA s t ht hs).lintegral μ = ∑ a ∈ t, a * P (s ⁻¹' {a}) := by
  rw [SimpleFunc.lintegral_eq_of_subset (s := t) _ (fun u _ _ => (simple_choice s t ht u).choose_spec.1)]
  refine Finset.sum_congr rfl fun a ha => ?_
  change a * μ ((fun u => (simple_choice s t ht u).choose) ⁻¹' {a}) = _
  rw [choice_fiber s t ht, hμ _ (hs a ha)]
noncomputable def ratNN (q : ℚ) : ℝ≥0∞ := ENNReal.ofReal q
noncomputable def stepApprox {Ω : Type*} (f : Ω → ℝ≥0∞) (I : Finset ℚ) (w : Ω) : ℝ≥0∞ :=
  I.sup fun q => if ratNN q < f w then ratNN q else 0
lemma stepApprox_le {f : Ω → ℝ≥0∞} (I : Finset ℚ) (w : Ω) : stepApprox f I w ≤ f w := by
  apply Finset.sup_le
  intro q hq
  split_ifs with h
  · exact h.le
  · exact bot_le
lemma stepApprox_range {f : Ω → ℝ≥0∞} (I : Finset ℚ) (w : Ω) :
    stepApprox f I w ∈ insert 0 (I.image ratNN) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [stepApprox]
  | insert q I hq ih =>
    rw [stepApprox, Finset.sup_insert]
    change ((if ratNN q < f w then ratNN q else 0) ⊔ stepApprox f I w) ∈ _
    rcases le_total (if ratNN q < f w then ratNN q else 0) (stepApprox f I w) with h | h
    · rw [sup_of_le_right h]
      exact Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert _ _)) ih
    · rw [sup_of_le_left h]
      split_ifs
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem ratNN (Finset.mem_insert_self _ _))
      · exact Finset.mem_insert_self _ _
lemma stepApprox_mem (hA : IsSetAlgebra A) {f : Ω → ℝ≥0∞}
    (hf : ∀ q : ℚ, {w | ratNN q < f w} ∈ A) (I : Finset ℚ) (B : Set ℝ≥0∞) : stepApprox f I ⁻¹' B ∈ A := by
  classical
  induction I using Finset.induction_on generalizing B with
  | empty =>
    by_cases h : (0 : ℝ≥0∞) ∈ B
    · rw [show stepApprox f ∅ ⁻¹' B = univ by ext w; simp [stepApprox, h]]
      exact hA.univ_mem
    · rw [show stepApprox f ∅ ⁻¹' B = ∅ by ext w; simp [stepApprox, h]]
      exact hA.empty_mem
  | insert q I hq ih =>
    rw [show stepApprox f (insert q I) ⁻¹' B =
      ({w | ratNN q < f w} ∩ stepApprox f I ⁻¹' ((fun a => ratNN q ⊔ a) ⁻¹' B)) ∪
      ({w | ratNN q < f w}ᶜ ∩ stepApprox f I ⁻¹' B) by
        ext w
        by_cases h : ratNN q < f w <;> simp [stepApprox, Finset.sup_insert, h]]
    exact hA.union_mem (hA.inter_mem (hf q) (ih _)) (hA.inter_mem (hA.compl_mem (hf q)) (ih _))
lemma lift_lintegral (hA : IsSetAlgebra A) {P : AddContent ℝ≥0∞ A} (μ : @Measure (Ultrafilter Ω) (liftSpace A))
    (hμ : ∀ s ∈ A, μ (liftSet s) = P s) (f : Ω → ℝ≥0∞) (F : Ultrafilter Ω → ℝ≥0∞)
    (hf : ∀ q : ℚ, {w | ratNN q < f w} ∈ A)
    (hF : ∀ᵐ u : Ultrafilter Ω ∂μ, Tendsto f (u : Filter Ω) (nhds (F u))) :
    (∫⁻ u, F u ∂μ) = chargeLowerIntegral P f := by
  classical
  letI := liftSpace A
  apply le_antisymm
  · let t (I : Finset ℚ) := insert 0 (I.image ratNN)
    let g (I : Finset ℚ) := simpleLift hA (stepApprox f I) (t I) (stepApprox_range I) (fun a _ => stepApprox_mem hA hf I {a})
    have ht (I : Finset ℚ) (a : ℝ≥0∞) (ha : a ∈ t I) : a ≠ ⊤ := by
      simp only [t, Finset.mem_insert, Finset.mem_image] at ha
      rcases ha with rfl | ⟨q, _, rfl⟩ <;> simp [ratNN]
    have hge (I : Finset ℚ) (u : Ultrafilter Ω) : ∀ᶠ w in (u : Filter Ω), stepApprox f I w = g I u :=
      simpleLift_eventually hA (stepApprox f I) (t I) (stepApprox_range I) (fun a _ => stepApprox_mem hA hf I {a}) u
    have himp (I J : Finset ℚ) (h : I ⊆ J) (u : Ultrafilter Ω) : g I u ≤ g J u := by
      obtain ⟨w, hw, hw'⟩ := ((hge I u).and (hge J u)).exists
      rw [← hw, ← hw']
      exact Finset.sup_mono h
    have hsup : ∀ᵐ u ∂μ, F u ≤ ⨆ I, g I u := by
      filter_upwards [hF] with u hu
      apply le_of_not_gt
      intro hh
      obtain ⟨q, _, hq, hq'⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hh
      change _ < ratNN q at hq
      change ratNN q < _ at hq'
      have hmem := hu.eventually (eventually_gt_nhds hq')
      have hh' : ratNN q ≤ g {q} u := by
        obtain ⟨w, hw, hw'⟩ := (hmem.and (hge {q} u)).exists
        change ratNN q < f w at hw
        rw [← hw']
        simp [stepApprox, hw]
      exact hq.not_ge (hh'.trans (le_iSup (fun I => g I u) {q}))
    apply (lintegral_mono_ae hsup).trans
    rw [lintegral_iSup_directed_of_measurable (fun I => (g I).measurable) (fun I J => ⟨I ∪ J, himp I _ Finset.subset_union_left, himp J _ Finset.subset_union_right⟩)]
    apply iSup_le
    intro I
    rw [SimpleFunc.lintegral_eq_lintegral]
    change (g I).lintegral μ ≤ _
    rw [simpleLift_lintegral hA μ hμ]
    exact le_sSup ⟨stepApprox f I, t I, stepApprox_range I, fun a ha => ⟨ht I a ha, stepApprox_mem hA hf I {a}⟩, stepApprox_le I, rfl⟩
  · apply sSup_le
    rintro v ⟨s, t, ht, hs, hsf, rfl⟩
    have he := simpleLift_lintegral hA μ hμ s t ht (fun a ha => (hs a ha).2)
    rw [← he, ← SimpleFunc.lintegral_eq_lintegral]
    apply lintegral_mono_ae
    filter_upwards [hF] with u hu
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hu ((simpleLift_eventually hA s t ht (fun a ha => (hs a ha).2) u).mono fun w hw => hw ▸ hsf w)
end Integral

lemma rat_pos_iff (q : ℚ) (x : ℝ) : ENNReal.ofReal (q : ℝ) < ENNReal.ofReal x ↔ max 0 (q : ℝ) < x := by
  rw [ENNReal.ofReal_lt_ofReal_iff']
  simp [and_comm]

set_option maxHeartbeats 1000000 in
lemma moments {Ω : Type*} {A : Set (Set Ω)} {P : AddContent ℝ≥0∞ A} [MeasurableSpace (Ultrafilter Ω)] (μ : Measure (Ultrafilter Ω))
    (hint : ∀ (f : Ω → ℝ≥0∞) (F : Ultrafilter Ω → ℝ≥0∞),
      (∀ q : ℚ, {w | ENNReal.ofReal (q : ℝ) < f w} ∈ A) →
      (∀ᵐ u : Ultrafilter Ω ∂μ, Tendsto f (u : Filter Ω) (nhds (F u))) →
      (∫⁻ u, F u ∂μ) = chargeLowerIntegral P f)
    (f : Ω → ℝ) (hf : ∀ B ∈ realIntervalAlgebra, f ⁻¹' B ∈ A)
    (hfm : Measurable (liftER f)) (h0 : HasChargeIntegral P f 0) (h1 : HasChargeIntegral P (fun w => (f w - 0)^2) 1) :
    (∀ᵐ u : Ultrafilter Ω ∂μ, liftER f u ≠ ⊤ ∧ liftER f u ≠ ⊥) ∧
      (∫ u, liftReal f u ∂μ) = 0 ∧ (∫ u, liftReal f u ^ 2 ∂μ) = 1 := by
  have hA' : IsSetAlgebra realIntervalAlgebra := isSetAlgebra_generateSetAlgebra
  let G (u : Ultrafilter Ω) := (liftER f u).toENNReal
  let H (u : Ultrafilter Ω) := (-liftER f u).toENNReal
  have hG : (∫⁻ u, G u ∂μ) = chargeLowerIntegral P (fun w => ENNReal.ofReal (f w)) := by
    apply hint
    · intro q
      convert hf (Iic (max 0 (q : ℝ)))ᶜ (hA'.compl_mem (interval_iic _)) using 1
      ext w
      simp [rat_pos_iff]
    · exact Eventually.of_forall fun u => by
        simpa [G, Function.comp_def] using EReal.continuous_toENNReal.continuousAt.tendsto.comp (lift_tendsto f u)
  have hH : (∫⁻ u, H u ∂μ) = chargeLowerIntegral P (fun w => ENNReal.ofReal (-f w)) := by
    apply hint
    · intro q
      have he : {w | ENNReal.ofReal (q : ℝ) < ENNReal.ofReal (-f w)} = f ⁻¹' Iio (-max 0 (q : ℝ)) := by
        ext w
        simp only [mem_ofPred_eq, rat_pos_iff, mem_preimage, mem_Iio]
        constructor <;> intro h <;> linarith
      rw [he]
      exact hf _ (interval_iio _)
    · exact Eventually.of_forall fun u => by
        simpa [H, Function.comp_def] using ((continuous_neg : Continuous fun x : EReal => -x).ereal_toENNReal.continuousAt.tendsto.comp (lift_tendsto f u))
  rcases h0 with ⟨hp, hn, hm⟩
  have hfin : ∀ᵐ u : Ultrafilter Ω ∂μ, liftER f u ≠ ⊤ ∧ liftER f u ≠ ⊥ := by
    filter_upwards [ae_lt_top hfm.ereal_toENNReal (hG ▸ hp), ae_lt_top ((continuous_neg : Continuous fun x : EReal => -x).measurable.comp hfm).ereal_toENNReal (hH ▸ hn)] with u hu hv
    constructor
    · intro he
      simp [he] at hu
    · intro he
      simp [he] at hv
  have hG' : (∫⁻ u, ENNReal.ofReal (liftReal f u) ∂μ) = _ := calc
    _ = ∫⁻ u, G u ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hfin] with u hu
      change ENNReal.ofReal (liftER f u).toReal = (liftER f u).toENNReal
      rw [← EReal.coe_toReal hu.1 hu.2]
      simp
    _ = _ := hG
  have hH' : (∫⁻ u, ENNReal.ofReal (-(liftReal f u)) ∂μ) = _ := calc
    _ = ∫⁻ u, H u ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hfin] with u hu
      change ENNReal.ofReal (-(liftER f u).toReal) = (-liftER f u).toENNReal
      rw [← EReal.coe_toReal hu.1 hu.2]
      simp
    _ = _ := hH
  have hfR : Measurable (liftReal f) := hfm.ereal_toReal
  refine ⟨hfin, ?_, ?_⟩
  · have hi : Integrable (liftReal f) μ := by
      refine ⟨hfR.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).2 ?_⟩
      simp only [Real.norm_eq_abs]
      calc
        (∫⁻ u, ENNReal.ofReal |liftReal f u| ∂μ) = ∫⁻ u, ENNReal.ofReal (liftReal f u) + ENNReal.ofReal (-liftReal f u) ∂μ := by
          congr 1
          ext u
          by_cases h : 0 ≤ liftReal f u
          · simp [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h)]
          · simp [abs_of_neg (lt_of_not_ge h), ENNReal.ofReal_of_nonpos (le_of_not_ge h)]
        _ = _ := by rw [lintegral_add_left hfR.ennreal_ofReal]
        _ < ⊤ := by rw [hG', hH']; exact ENNReal.add_lt_top.mpr ⟨hp.lt_top, hn.lt_top⟩
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, hG', hH']
    exact hm
  · have hs : (∫⁻ u, ENNReal.ofReal (liftReal f u ^ 2) ∂μ) = chargeLowerIntegral P (fun w => ENNReal.ofReal (f w ^ 2)) := by
      apply hint
      · intro q
        let c := Real.sqrt (max 0 (q : ℝ))
        have hc : 0 ≤ c := Real.sqrt_nonneg _
        have hs : c ^ 2 = max 0 (q : ℝ) := Real.sq_sqrt (le_max_left _ _)
        have he : {w | ENNReal.ofReal (q : ℝ) < ENNReal.ofReal (f w ^ 2)} = f ⁻¹' ((Iic c)ᶜ ∪ Iio (-c)) := by
          ext w
          simp only [mem_ofPred_eq, rat_pos_iff, mem_preimage, mem_union, mem_compl_iff, mem_Iic, not_le, mem_Iio, ← hs]
          rw [sq_lt_sq, abs_of_nonneg hc, lt_abs]
          constructor <;> rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (by linarith)
          · exact Or.inl h
          · exact Or.inr (by linarith)
        rw [he]
        exact hf _ (hA'.union_mem (hA'.compl_mem (interval_iic _)) (interval_iio _))
      · filter_upwards [hfin] with u hu
        exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((lift_real_tendsto hu.1 hu.2).pow 2))
    have h1' := h1.2.2
    have hz : (fun w => ENNReal.ofReal (-((f w - 0)^2))) = 0 := by
      ext w
      exact ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (sq_nonneg _))
    have hzero : chargeLowerIntegral P 0 = 0 := by
      have hEmpty : ∅ ∈ A := by simpa using hf ∅ hA'.empty_mem
      have hh := hint 0 0 (by intro q; simpa using hEmpty) (Eventually.of_forall fun _ => tendsto_const_nhds)
      simpa using hh.symm
    rw [hz, hzero, ENNReal.toReal_zero, sub_zero] at h1'
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun u => sq_nonneg (liftReal f u))) (hfR.pow_const 2).aestronglyMeasurable, hs]
    simpa using h1'

section Transfer
variable {Ω : Type*} [mU : MeasurableSpace (Ultrafilter Ω)]
set_option maxHeartbeats 1000000 in
lemma transfer_indep {A : Set (Set Ω)} (hA : IsSetAlgebra A) (P : AddContent ℝ≥0∞ A)
    (μ : Measure (Ultrafilter Ω))
    (hμ : ∀ s ∈ A, μ (liftSet s) = P s) (hm : ∀ s ∈ A, MeasurableSet (liftSet s))
    (X : ℕ+ → Ω → ℝ) (hx : ∀ i B, B ∈ realIntervalAlgebra → X i ⁻¹' B ∈ A)
    (hi : ∀ (s : Finset ℕ+) (B : ℕ+ → Set ℝ), (∀ i ∈ s, B i ∈ realIntervalAlgebra) →
      P (⋂ i ∈ s, X i ⁻¹' (B i)) = ∏ i ∈ s, P (X i ⁻¹' (B i))) :
    iIndepFun (fun i => liftReal (X i)) μ := by
  classical
  let C (i : ℕ+) := range fun r : ℝ => liftSet (X i ⁻¹' Iic r)
  have hC (i : ℕ+) : IsPiSystem (C i) := by
    rintro _ ⟨r, rfl⟩ _ ⟨t, rfl⟩ _
    refine ⟨min r t, ?_⟩
    rw [← lift_inter, ← preimage_inter, Iic_inter_Iic]
  have hCmeas : ∀ i, MeasurableSpace.generateFrom (C i) ≤ mU := by
    intro i
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨r, rfl⟩
    exact hm _ (hx _ _ (interval_iic r))
  have hii : iIndepSets C μ := by
    rw [iIndepSets_iff]
    intro s D hD
    have hr (i : ℕ+) : ∃ r : ℝ, i ∈ s → liftSet (X i ⁻¹' Iic r) = D i := by
      by_cases h : i ∈ s
      · obtain ⟨r, hr⟩ := hD i h
        exact ⟨r, fun _ => hr⟩
      · exact ⟨0, fun hh => (h hh).elim⟩
    choose r hr using hr
    have he : (⋂ i ∈ s, D i) = liftSet (⋂ i ∈ s, X i ⁻¹' Iic (r i)) := by
      rw [lift_biInter]
      ext u
      simp only [mem_iInter]
      exact forall_congr' fun i => forall_congr' fun h => by rw [hr i h]
    rw [he, hμ _ (hA.biInter_mem _ fun i _ => hx _ _ (interval_iic _)), hi s _ (fun i _ => interval_iic (r i))]
    exact Finset.prod_congr rfl fun i hh => by rw [← hr i hh, hμ _ (hx _ _ (interval_iic _))]
  have hind := iIndepSets.iIndep hCmeas C hC (fun _ => rfl) hii
  apply (iIndepFun_iff_iIndep _ _ _).2
  apply iIndep_of_iIndep_of_le hind
  intro i
  have he : @Measurable _ _ (MeasurableSpace.generateFrom (C i)) inferInstance (liftER (X i)) := by
    letI := MeasurableSpace.generateFrom (C i)
    exact meas_from_rays (X i) (fun r => MeasurableSpace.measurableSet_generateFrom ⟨r, rfl⟩)
  exact he.ereal_toReal.comap_le

set_option maxHeartbeats 1000000 in
lemma transfer_ident {A : Set (Set Ω)} (P : AddContent ℝ≥0∞ A)
    (μ : Measure (Ultrafilter Ω)) [IsProbabilityMeasure μ]
    (hμ : ∀ s ∈ A, μ (liftSet s) = P s) (hm : ∀ s ∈ A, MeasurableSet (liftSet s))
    (f g : Ω → ℝ) (hf : ∀ r, f ⁻¹' Iic r ∈ A) (hg : ∀ r, g ⁻¹' Iic r ∈ A)
    (he : ∀ r, P (f ⁻¹' Iic r) = P (g ⁻¹' Iic r))
    (hff : ∀ᵐ u ∂μ, liftER f u ≠ ⊤ ∧ liftER f u ≠ ⊥)
    (hgg : ∀ᵐ u ∂μ, liftER g u ≠ ⊤ ∧ liftER g u ≠ ⊥) : IdentDistrib (liftReal f) (liftReal g) μ μ := by
  have hfm : Measurable (liftReal f) := (meas_from_rays f fun r => hm _ (hf r)).ereal_toReal
  have hgm : Measurable (liftReal g) := (meas_from_rays g fun r => hm _ (hg r)).ereal_toReal
  refine ⟨hfm.aemeasurable, hgm.aemeasurable, ?_⟩
  letI : IsProbabilityMeasure (Measure.map (liftReal f) μ) := Measure.isProbabilityMeasure_map hfm.aemeasurable
  letI : IsProbabilityMeasure (Measure.map (liftReal g) μ) := Measure.isProbabilityMeasure_map hgm.aemeasurable
  have hgen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom (⋃ a : ℚ, {Iio (a : ℝ)}) := Real.borel_eq_generateFrom_Iio_rat
  apply ext_of_generate_finite _ hgen Real.isPiSystem_Iio_rat
  · intro s hs
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hs
    have ha' : s = Iio (a : ℝ) := ha
    subst s
    rw [Measure.map_apply hfm measurableSet_Iio, Measure.map_apply hgm measurableSet_Iio]
    have hr (h : Ω → ℝ) (ha : ∀ r, h ⁻¹' Iic r ∈ A)
        (hfin : ∀ᵐ u ∂μ, liftER h u ≠ ⊤ ∧ liftER h u ≠ ⊥) :
        μ (liftReal h ⁻¹' Iio (a : ℝ)) = ⨆ q : {q : ℚ // ((q : ℝ) : EReal) < ((a : ℝ) : EReal)}, P (h ⁻¹' Iic (q.1 : ℝ)) := by
      have hs : (liftReal h ⁻¹' Iio (a : ℝ)) =ᵐ[μ] (liftER h ⁻¹' Iio ((a : ℝ) : EReal)) := by
        filter_upwards [hfin] with u hu
        apply propext
        change liftReal h u < (a : ℝ) ↔ liftER h u < ((a : ℝ) : EReal)
        exact EReal.coe_lt_coe_iff.symm.trans (by rw [show (liftReal h u : EReal) = liftER h u from EReal.coe_toReal hu.1 hu.2])
      rw [measure_congr hs, lift_lower_ray, Directed.measure_iUnion]
      · exact iSup_congr fun q => hμ _ (ha _)
      · intro q p
        rcases le_total (q.1 : ℝ) (p.1 : ℝ) with hqp | hpq
        · exact ⟨p, lift_mono (preimage_mono (Iic_subset_Iic.mpr hqp)), Subset.rfl⟩
        · exact ⟨q, Subset.rfl, lift_mono (preimage_mono (Iic_subset_Iic.mpr hpq))⟩
    rw [hr f hf hff, hr g hg hgg]
    exact iSup_congr fun _ => he _
  · simp
end Transfer

set_option maxHeartbeats 1000000 in
lemma regular_clt {U : Type*} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    (Y : ℕ → U → ℝ) (hY : ∀ i, Measurable (Y i))
    (h0 : (∫ u, Y 0 u ∂μ) = 0) (h1 : (∫ u, Y 0 u ^ 2 ∂μ) = 1)
    (hi : iIndepFun Y μ) (hd : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (r : ℝ) :
    let S : ℕ → U → ℝ := fun n u => (∑ i ∈ Finset.range n, Y i u) / Real.sqrt n
    Tendsto (fun n => μ.real (S n ⁻¹' Iio r)) atTop (nhds (cdf (gaussianReal 0 1) r)) ∧
    Tendsto (fun n => μ.real (S n ⁻¹' Iic r)) atTop (nhds (cdf (gaussianReal 0 1) r)) := by
  dsimp only
  let G := gaussianReal 0 1
  have hg : HasLaw id G G := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have h := tendstoInDistribution_inv_sqrt_mul_sum hg h0 h1 hi hd
  let S : ℕ → U → ℝ := fun n u => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, Y i u
  have hs (n : ℕ) : Measurable (S n) := measurable_const.mul (Finset.measurable_sum _ (fun i _ => hY i))
  have hn : G {r} = 0 := gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton r)
  have hal (B : Set ℝ) (hB : MeasurableSet B) (hbd : frontier B = {r}) :
      Tendsto (fun n => μ.real (S n ⁻¹' B)) atTop (nhds (G.real B)) := by
    have hh' := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto (E := B) (by
      rw [hbd]
      change (Measure.map id G) {r} = 0
      rw [Measure.map_id, hn])
    have hne : (Measure.map id G) B ≠ ⊤ := by rw [Measure.map_id]; exact measure_ne_top G B
    have hh'' := (ENNReal.continuousAt_toReal hne).tendsto.comp hh'
    change Tendsto (fun n => ((Measure.map (S n) μ) B).toReal) atTop (nhds (((Measure.map id G) B).toReal)) at hh''
    simpa only [Measure.map_id, Measure.map_apply (hs _) hB, Measure.real] using hh''
  have he : G.real (Iio r) = G.real (Iic r) := by
    apply congrArg ENNReal.toReal
    apply measure_eq_measure_of_null_sdiff Iio_subset_Iic_self
    rw [show Iic r \ Iio r = {r} by ext x; simp [le_antisymm_iff, and_comm]]
    exact hn
  have hc : G.real (Iic r) = cdf (gaussianReal 0 1) r := (cdf_eq_real G r).symm
  constructor
  · have ht := hal (Iio r) measurableSet_Iio frontier_Iio
    rw [he, hc] at ht
    simpa only [S, div_eq_inv_mul] using ht
  · have ht := hal (Iic r) measurableSet_Iic frontier_Iic
    rw [hc] at ht
    simpa only [S, div_eq_inv_mul] using ht

noncomputable def indexPos (n : ℕ) : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
lemma idx_inj : Function.Injective indexPos := fun _ _ h => Nat.succ.inj (congrArg PNat.val h)
lemma idx_sum {α : Type*} [AddCommMonoid α] (f : ℕ+ → α) (n : ℕ+) :
    ∑ i ∈ Finset.range (n : ℕ), f (indexPos i) = ∑ i ∈ Finset.Icc 1 n, f i := by
  classical
  apply Finset.sum_bij (fun i _ => indexPos i)
  · intro i hi
    rw [Finset.mem_Icc]
    exact ⟨Nat.succ_le_succ (Nat.zero_le _), Finset.mem_range.mp hi⟩
  · exact fun _ _ _ _ h => idx_inj h
  · intro i hi
    refine ⟨(i : ℕ) - 1, ?_, ?_⟩
    · have h := (Finset.mem_Icc.mp hi).2
      change (i : ℕ) ≤ (n : ℕ) at h
      exact Finset.mem_range.mpr (by have := i.pos; omega)
    · apply Subtype.ext
      change (i : ℕ) - 1 + 1 = (i : ℕ)
      have := i.pos
      omega
  · intros; rfl
lemma idx_tendsto : Tendsto (fun n : ℕ+ => (n : ℕ)) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (indexPos n)] with i hi
  exact Nat.le_trans (Nat.le_succ _) hi
end OMA.S_mo_499646

open OMA.S_mo_499646
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_499646.main := by
  classical
  intro Ω A hA P hP X hx hd hi hm
  dsimp only
  intro hE r
  letI := liftSpace A
  let μ := liftMeasure hA P
  have hμ (s : Set Ω) (hs : s ∈ A) : μ (liftSet s) = P s := lift_measure hA P hs
  letI : IsProbabilityMeasure μ := ⟨by simpa using (hμ univ hA.univ_mem).trans hP⟩
  have hs (s : Set Ω) (hs : s ∈ A) : MeasurableSet (liftSet s) := lift_measurableSet hs
  have hmeas (i : ℕ+) : Measurable (liftER (X i)) := meas_from_rays _ (fun x => hs _ (hx i _ (interval_iic x)))
  have hmom (i : ℕ+) := moments μ (lift_lintegral hA μ hμ) (X i) (hx i) (hmeas i) (hm i).1 (hm i).2
  have hfin : ∀ᵐ u : Ultrafilter Ω ∂μ, ∀ i : ℕ+, Tendsto (X i) (u : Filter Ω) (nhds (liftReal (X i) u)) := by
    rw [ae_all_iff]
    intro i
    filter_upwards [(hmom i).1] with u hu
    exact lift_real_tendsto hu.1 hu.2
  have hind := transfer_indep hA P μ hμ hs X hx hi
  let Y (k : ℕ) := liftReal (X (indexPos k))
  have hId (k : ℕ) : IdentDistrib (Y k) (Y 0) μ μ :=
    transfer_ident P μ hμ hs _ _ (fun r => hx _ _ (interval_iic r)) (fun r => hx _ _ (interval_iic r))
      (fun r => hd _ _ _ (interval_iic r)) (hmom (indexPos k)).1 (hmom (indexPos 0)).1
  have hclt := regular_clt μ Y (fun k => (hmeas (indexPos k)).ereal_toReal)
    (hmom (indexPos 0)).2.1 (hmom (indexPos 0)).2.2 (hind.precomp idx_inj) hId r
  let T (n : ℕ+) (u : Ultrafilter Ω) := (∑ i ∈ Finset.Icc 1 n, liftReal (X i) u) / Real.sqrt ((n : ℕ) : ℝ)
  have hT (n : ℕ+) (B : Set ℝ) : ((fun u => (∑ i ∈ Finset.range (n : ℕ), Y i u) / Real.sqrt ((n : ℕ) : ℝ)) ⁻¹' B) = T n ⁻¹' B := by
    ext u
    exact Iff.of_eq (congrArg (fun x : ℝ => x / Real.sqrt ((n : ℕ) : ℝ) ∈ B) (idx_sum (fun i => liftReal (X i) u) n))
  have hl : Tendsto (fun n : ℕ+ => μ.real (T n ⁻¹' Iio r)) atTop (nhds (cdf (gaussianReal 0 1) r)) := by
    simpa only [Function.comp_def, hT] using hclt.1.comp idx_tendsto
  have hr : Tendsto (fun n : ℕ+ => μ.real (T n ⁻¹' Iic r)) atTop (nhds (cdf (gaussianReal 0 1) r)) := by
    simpa only [Function.comp_def, hT] using hclt.2.comp idx_tendsto
  have hlim (n : ℕ+) : ∀ᵐ u : Ultrafilter Ω ∂μ, Tendsto
      (fun w => (∑ i ∈ Finset.Icc 1 n, X i w) / Real.sqrt ((n : ℕ) : ℝ)) (u : Filter Ω) (nhds (T n u)) := by
    filter_upwards [hfin] with u hu
    exact (tendsto_finsetSum _ fun i _ => hu i).div_const _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hr
  all_goals
    intro n
    dsimp only
    rw [← hμ _ (hE n r)]
    apply ENNReal.toReal_mono (measure_ne_top μ _)
    apply measure_mono_ae
  · filter_upwards [hlim n] with u hu hlt
    exact (hu.eventually (eventually_lt_nhds hlt)).mono fun _ hw => hw.le
  · filter_upwards [hlim n] with u hu he
    exact le_of_tendsto hu he
