import OMAStatements.S_mo_290315

open MeasureTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal Pointwise

namespace OMA.HaarAux

abbrev tr (s : Set ℝ) (t : ℝ) : Set ℝ := (fun y : ℝ => y - t) ⁻¹' s

lemma tr_eq (s : Set ℝ) (t : ℝ) : (fun y => y + t) '' s = tr s t := by
  ext y
  simp only [mem_image, tr, mem_preimage]
  exact ⟨fun ⟨z,hz,e⟩ => by simpa [← e] using hz, fun h => ⟨y-t,h,sub_add_cancel _ _⟩⟩

def Covered (s : Set ℝ) : Prop :=
  ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n) ∧ volume (K n) = 0) ∧ s ⊆ ⋃ n, K n

lemma Covered.mono {s t : Set ℝ} (h : Covered t) (hsub : s ⊆ t) : Covered s := by
  obtain ⟨K, hK, ht⟩ := h
  exact ⟨K, hK, hsub.trans ht⟩

lemma covered_iUnion {ι : Type*} [Countable ι] {s : ι → Set ℝ} (hs : ∀ i, Covered (s i)) : Covered (⋃ i, s i) := by
  classical
  choose K hK hsub using hs
  obtain ⟨e,he⟩ := exists_injective_nat (ι × ℕ)
  let L : ℕ → Set ℝ := fun n => if h : n ∈ range e then K (Classical.choose h).1 (Classical.choose h).2 else ∅
  have hL (p : ι × ℕ) : L (e p) = K p.1 p.2 := by
    have h : e p ∈ range e := mem_range_self _
    rw [show L (e p) = K (Classical.choose h).1 (Classical.choose h).2 by simp only [L, dif_pos h]]
    rw [he (Classical.choose_spec h)]
  refine ⟨L, ?_, ?_⟩
  · intro n
    by_cases h : n ∈ range e
    · obtain ⟨p, rfl⟩ := h
      rw [hL]
      exact hK _ _
    · simp only [L,dif_neg h,isCompact_empty,measure_empty,and_self]
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hsub i hi)
    exact mem_iUnion.mpr ⟨e (i,n), by rwa [hL]⟩

lemma covered_of_closure_null {s : Set ℝ} (h : volume (closure s) = 0) : Covered s := by
  refine ⟨fun n => closure s ∩ closedBall 0 n, ?_, ?_⟩
  · intro n
    exact ⟨(isCompact_closedBall _ _).of_isClosed_subset (isClosed_closure.inter isClosed_closedBall) inter_subset_right,
      measure_mono_null inter_subset_left h⟩
  · intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x (0 : ℝ))
    exact mem_iUnion.mpr ⟨n, subset_closure hx, hn.le⟩

lemma pruned {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {f : X → ℝ} (hf : ¬ Covered (range f)) :
    ∃ S : Set X, IsClosed S ∧ S.Nonempty ∧
      ∀ U : Set S, IsOpen U → U.Nonempty → 0 < volume (closure ((fun x : S => f x) '' U)) := by
  let ι := {U : Set X // IsOpen U ∧ Covered (f '' U)}
  let V : ι → Set X := Subtype.val
  let Z := ⋃ i, V i
  have hZo : IsOpen Z := isOpen_iUnion (fun i => i.property.1)
  obtain ⟨t, ht, he⟩ := eq_open_union_countable V (fun i => i.property.1)
  have := ht.to_subtype
  have hZc : Covered (f '' Z) := by
    have he' : (⋃ i : t, V i) = Z := by simpa [Z, iUnion_subtype] using he
    rw [← he', image_iUnion]
    exact covered_iUnion (fun i => i.val.property.2)
  let S := Zᶜ
  refine ⟨S, hZo.isClosed_compl, ?_, ?_⟩
  · by_contra h
    apply hf
    apply hZc.mono
    rintro y ⟨x,rfl⟩
    exact ⟨x, Classical.byContradiction (fun hz => h ⟨x,hz⟩), rfl⟩
  · intro U hU hn
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hU
    by_contra! h
    have hWc : Covered (f '' W) := by
      have hc : Covered ((fun x : S => f x) '' (Subtype.val ⁻¹' W)) := covered_of_closure_null (nonpos_iff_eq_zero.mp h)
      have hpair : Covered (⋃ b : Bool, if b then f '' Z else (fun x : S => f x) '' (Subtype.val ⁻¹' W)) :=
        covered_iUnion (fun b => by cases b <;> simp [hc, hZc])
      refine hpair.mono ?_
      rintro _ ⟨x,hx,rfl⟩
      by_cases hz : x ∈ Z
      · exact mem_iUnion.mpr ⟨true, by simpa using mem_image_of_mem f hz⟩
      · exact mem_iUnion.mpr ⟨false, by simp only [Bool.false_eq_true, if_false]; exact ⟨⟨x,hz⟩,hx,rfl⟩⟩
    obtain ⟨x, hx⟩ := hn
    exact x.property (mem_iUnion.mpr ⟨⟨W,hWo,hWc⟩,hx⟩)

lemma open_mass {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {D : Set X} (hD : IsOpen D) (c : ℝ≥0∞) : IsOpen {μ : ProbabilityMeasure X | c < μ.toMeasure D} := by
  let := pseudoMetrizableSpacePseudoMetric X
  refine isOpen_iff_mem_nhds.mpr fun μ hm => ?_
  change c < μ.toMeasure D at hm
  obtain ⟨e, he, hlt⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hm
  filter_upwards [μ.toMeasure_add_pos_gt_mem_nhds hD (show (0 : ℝ≥0∞) < e by exact_mod_cast he)] with ν hn
  exact lt_of_not_ge fun hc => (not_lt_of_ge (add_le_add_left hc _)) (hlt.trans hn)

lemma embedding_factor {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : X → Z} {k : Z → Y} (hi : IsEmbedding f) (hg : Continuous g) (hk : Continuous k) (he : k ∘ g = f) : IsEmbedding g := by
  refine ⟨⟨le_antisymm hg.le_induced ?_⟩, fun x y h => hi.injective (by rw [← he]; exact congrArg k h)⟩
  rw [hi.isInducing.eq_induced, ← he, ← induced_compose]
  exact induced_mono hk.le_induced

lemma complete_of_gd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [PolishSpace Y]
    (f : X → Y) (hi : IsEmbedding f) (hr : IsGδ (range f)) : IsCompletelyMetrizableSpace X := by
  obtain ⟨V, hVo, hV⟩ := isGδ_iff_eq_iInter_nat.mp hr
  let g : X → ∀ n, V n := fun x n => ⟨f x, mem_iInter.mp (hV ▸ mem_range_self x) n⟩
  letI (n : ℕ) : PolishSpace (V n) := (hVo n).polishSpace
  have hg : Continuous g := continuous_pi fun n => hi.continuous.subtype_mk _
  have hproj (n : ℕ) : Continuous (fun v : ∀ n, V n => (v n : Y)) := continuous_subtype_val.comp (continuous_apply n)
  have hgi : IsEmbedding g := embedding_factor hi hg (hproj 0) rfl
  have hgr : range g = ⋂ n, {v : ∀ n, V n | (v n : Y) = (v 0 : Y)} := by
    ext v
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨x,rfl⟩ n
      rfl
    · intro hv
      obtain ⟨x, hx⟩ : ↑(v 0) ∈ range f := by
        rw [hV]
        exact mem_iInter.mpr fun n => hv n ▸ (v n).property
      exact ⟨x, funext fun n => Subtype.ext (hx.trans (hv n).symm)⟩
  have hgc : IsClosed (range g) := by
    rw [hgr]
    exact isClosed_iInter fun n => isClosed_eq (hproj n) (hproj 0)
  exact (IsClosedEmbedding.mk hgi hgc).polishSpace.toIsCompletelyMetrizableSpace

lemma complete_proba : IsCompletelyMetrizableSpace (ProbabilityMeasure ℝ) := by
  let f : ProbabilityMeasure ℝ → ProbabilityMeasure EReal := fun μ => μ.map measurable_coe_real_ereal.aemeasurable
  let R := Set.range Real.toEReal
  have ho : IsOpen R := EReal.isOpenEmbedding_coe.isOpen_range
  have hf : Continuous f := ProbabilityMeasure.continuous_map continuous_coe_real_ereal
  have he (ν : ProbabilityMeasure ℝ) {U : Set ℝ} (hU : MeasurableSet U) : (f ν).toMeasure (Real.toEReal '' U) = ν.toMeasure U := by
    change Measure.map Real.toEReal ν.toMeasure (Real.toEReal '' U) = _
    rw [Measure.map_apply measurable_coe_real_ereal (EReal.measurableEmbedding_coe.measurableSet_image.mpr hU), EReal.isEmbedding_coe.injective.preimage_image]
  have hg : range f = {μ | μ.toMeasure R = 1} := by
    ext μ
    constructor
    · rintro ⟨ν, rfl⟩
      simpa [R] using he ν MeasurableSet.univ
    · intro h
      change μ.toMeasure R = 1 at h
      have hae : ∀ᵐ x ∂μ.toMeasure, x ∈ R := by
        rw [ae_iff]
        change μ.toMeasure Rᶜ = 0
        rw [measure_compl ho.measurableSet (measure_ne_top _ _),h,measure_univ,tsub_self]
      let m := Measure.comap Real.toEReal μ.toMeasure
      have : IsProbabilityMeasure m := EReal.measurableEmbedding_coe.isProbabilityMeasure_comap hae
      refine ⟨⟨m, inferInstance⟩, ProbabilityMeasure.toMeasure_injective ?_⟩
      change Measure.map Real.toEReal (Measure.comap Real.toEReal μ.toMeasure) = μ.toMeasure
      rw [EReal.measurableEmbedding_coe.map_comap, Measure.restrict_eq_self_of_ae_mem hae]
  have hi : IsEmbedding f := by
    refine ⟨⟨le_antisymm hf.le_induced ?_⟩, ?_⟩
    · let t : TopologicalSpace (ProbabilityMeasure ℝ) := inferInstance
      let t' := induced f (inferInstance : TopologicalSpace (ProbabilityMeasure EReal))
      have hn (μ : ProbabilityMeasure ℝ) : (@nhds _ t' μ).IsCountablyGenerated := by rw [nhds_induced]; infer_instance
      have hL (μ : ProbabilityMeasure ℝ) : Tendsto (id : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ) (@nhds _ t' μ) (@nhds _ t μ) := by
        haveI := hn μ
        apply tendsto_of_forall_isOpen_le_liminf'
        intro U hU
        have hU' : IsOpen (Real.toEReal '' U) := EReal.isOpenEmbedding_coe.isOpenMap _ hU
        have ht : Tendsto f (@nhds _ t' μ) (𝓝 (f μ)) := by rw [nhds_induced]; exact tendsto_comap
        simpa only [he _ hU.measurableSet, id_eq] using ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hU'
      have hc : Continuous[t',t] (id : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ) := @continuous_iff_continuousAt _ _ t' t _ |>.mpr hL
      simpa only [induced_id] using hc.le_induced
    · intro ν₁ ν₂ eq
      apply ProbabilityMeasure.toMeasure_injective
      ext U hU
      rw [← he ν₁ hU, ← he ν₂ hU, eq]
  have hr : IsGδ (range f) := by
    rw [hg]
    let c : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 - 1 / (n+1 : ℝ))
    have hc (n : ℕ) : c n < 1 := by
      change ENNReal.ofReal _ < 1
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by positivity : (0:ℝ) < 1)]
      have : (0 : ℝ) < 1 / (n+1 : ℝ) := by positivity
      linarith
    have hct : Tendsto c atTop (𝓝 1) := by
      have hl : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n+1 : ℝ)) atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [c, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp hl
    have heq : {μ : ProbabilityMeasure EReal | μ.toMeasure R = 1} = ⋂ n, {μ | c n < μ.toMeasure R} := by
      ext μ
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h n => h ▸ hc n, fun h => le_antisymm (prob_le_one) (le_of_tendsto' hct fun n => (h n).le)⟩
    rw [heq]
    exact IsGδ.iInter fun n => (open_mass ho (c n)).isGδ
  letI := metrizableSpaceMetric (ProbabilityMeasure EReal)
  exact complete_of_gd f hi hr

lemma dense_opens {α : Type*} [TopologicalSpace α] {s : Set α} (h : IsMeagre sᶜ) :
    ∃ G : ℕ → Set α, (∀ n, IsOpen (G n)) ∧ (∀ n, Dense (G n)) ∧ (⋂ n, G n) ⊆ s := by
  classical
  obtain ⟨u,hu,huc,hs⟩ := isMeagre_iff_countable_union_isNowhereDense.mp h
  have := huc.to_subtype
  obtain ⟨f,hf⟩ := exists_injective_nat u
  let E (n : ℕ) := if hn : n ∈ range f then (Classical.choose hn : u).val else ∅
  have hE (v : u) : E (f v) = v.val := by
    have h : f v ∈ range f := mem_range_self _
    rw [show E (f v) = (Classical.choose h : u).val by simp only [E, dif_pos h]]
    rw [hf (Classical.choose_spec h)]
  have hnd (n : ℕ) : IsNowhereDense (E n) := by
    by_cases h : n ∈ range f
    · obtain ⟨v,rfl⟩ := h
      rw [hE]
      exact hu _ v.property
    · simp only [E,dif_neg h]
      exact isNowhereDense_empty
  let G (n : ℕ) := (closure (E n))ᶜ
  refine ⟨G, fun n => isClosed_closure.isOpen_compl, fun n => ?_, ?_⟩
  · exact (isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_closure, (hnd n).closure⟩).2
  · intro x hx
    by_contra hxs
    obtain ⟨v,hvu,hxv⟩ := mem_sUnion.mp (hs hxs)
    exact (mem_iInter.mp hx (f ⟨v,hvu⟩)) (subset_closure (by rwa [hE]))

lemma average_hit {C J D : Set ℝ} (hC : MeasurableSet C) (hJ : MeasurableSet J)
    {μ : ProbabilityMeasure ℝ} {c q : ℝ≥0∞} (hm : volume J ≠ 0) (hf : volume J ≠ ⊤)
    (hd : MeasurableSet D) (hμ : c < q * μ.toMeasure D)
    (h : ∀ y ∈ D, q * volume J ≤ volume (J ∩ {t | y - t ∈ C})) : ∃ t ∈ J, c < μ.toMeasure (tr C t) := by
  classical
  by_contra! hn
  let H : Set (ℝ × ℝ) := {p | p.1 - p.2 ∈ C}
  let g : ℝ × ℝ → ℝ≥0∞ := H.indicator (fun _ => 1)
  let v := volume.restrict J
  have hH : MeasurableSet H := hC.preimage (measurable_fst.sub measurable_snd)
  have hg : Measurable g := measurable_const.indicator hH
  have hleft (y : ℝ) : (∫⁻ t, g (y,t) ∂v) = volume (J ∩ {t | y - t ∈ C}) := by
    have hpre : MeasurableSet {t : ℝ | y - t ∈ C} := hC.preimage (measurable_const.sub measurable_id)
    change (∫⁻ t, ({t : ℝ | y - t ∈ C} : Set ℝ).indicator (fun _ => 1) t ∂v) = _
    rw [lintegral_indicator hpre, lintegral_const, one_mul, Measure.restrict_apply_univ, Measure.restrict_apply hpre, inter_comm]
  have hright (t : ℝ) : (∫⁻ y, g (y,t) ∂μ.toMeasure) = μ.toMeasure (tr C t) := by
    have hpre : MeasurableSet (tr C t) := hC.preimage (measurable_id.sub_const t)
    change (∫⁻ y, (tr C t).indicator (fun _ => 1) y ∂μ.toMeasure) = _
    rw [lintegral_indicator hpre, lintegral_const, one_mul, Measure.restrict_apply_univ]
  have hub : (∫⁻ t, μ.toMeasure (tr C t) ∂v) ≤ c * volume J := by
    rw [← Measure.restrict_apply_univ (s := J) (μ := volume), ← lintegral_const]
    apply lintegral_mono_ae
    exact (ae_restrict_mem hJ).mono fun y hy => hn y hy
  have hlb : q * volume J * μ.toMeasure D ≤ ∫⁻ y, (∫⁻ t, g (y,t) ∂v) ∂μ.toMeasure := by
    rw [← Measure.restrict_apply_univ (s := D) (μ := μ.toMeasure), ← lintegral_const, ← lintegral_indicator hd]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ D
    · simpa only [indicator_of_mem hy, hleft] using h y hy
    · simp [indicator_of_notMem hy]
  rw [lintegral_lintegral_swap (f := fun y t => g (y,t)) hg.aemeasurable] at hlb
  simp only [hright] at hlb
  have hh : q * μ.toMeasure D * volume J ≤ c * volume J := by
    simpa only [mul_assoc, mul_comm (volume J) (μ.toMeasure D)] using hlb.trans hub
  exact (not_lt_of_ge ((ENNReal.mul_le_mul_iff_left hm hf).mp hh)) hμ

lemma density_centers {C : Set ℝ} (hC : IsClosed C) (hpos : volume C ≠ 0) :
    ∃ u ∈ C, Tendsto (fun r : ℝ => volume (C ∩ closedBall u r) / volume (closedBall u r)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hae := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (volume : Measure ℝ) C 1
  have : NeBot (ae (volume.restrict C)) := ae_restrict_neBot.mpr hpos
  obtain ⟨u, hu, ht⟩ := ((ae_restrict_mem hC.measurableSet).and hae).exists
  refine ⟨u, hu, ht (fun _ => u) id tendsto_id ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  simpa using (mem_Ioi.mp hr).le

lemma vol_ball (x r : ℝ) : volume (closedBall x r) = ENNReal.ofReal (2*r) := by
  rw [Real.closedBall_eq_Icc, Real.volume_Icc]
  congr 1 <;> ring

lemma robust_window {ι : Type*} [Finite ι] {C : ι → Set ℝ} {K : Set ℝ} (hC : ∀ i, IsClosed (C i))
    (hK : ∀ i, C i ⊆ K) {u : ι → ℝ}
    (hu : ∀ i, Tendsto (fun r : ℝ => volume (C i ∩ closedBall (u i) r) / volume (closedBall (u i) r)) (𝓝[>] (0 : ℝ)) (𝓝 1))
    {t q : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (hq : 0 < q) (hq1 : q < 1) :
    ∃ r a : ℝ, 0 < r ∧ 0 < a ∧ closedBall t (r+a) ⊆ Ioo (-1 : ℝ) 1 ∧
      ∀ y ∈ ⋃ i, ball (u i + t) a, ENNReal.ofReal q * volume (closedBall t (r+a)) ≤
          volume (closedBall t (r+a) ∩ {s | y-s ∈ K}) := by
  let k := (1 - q) / 2
  have hk : 0 < k := by dsimp [k]; linarith
  have hqk : q * (1+k) < 1 := by
    have := mul_nonneg (sub_nonneg.mpr hq1.le) (sub_nonneg.mpr hq1.le)
    dsimp [k]; nlinarith
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i,
      ENNReal.ofReal (q * (1+k)) < volume (C i ∩ closedBall (u i) r) / volume (closedBall (u i) r) :=
    (eventually_all).mpr fun i => hu i (Ioi_mem_nhds (by simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2 hqk))
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, closedBall t (r+k*r) ⊆ Ioo (-1 : ℝ) 1 := by
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
    have hcont : Continuous (fun r : ℝ => r + k*r) := by fun_prop
    have he' := hcont.continuousAt.tendsto.eventually_lt_const (show (0 : ℝ) + k*0 < δ by simpa)
    filter_upwards [he'.filter_mono nhdsWithin_le_nhds] with r hr
    exact fun z hz => hball ((mem_closedBall.mp hz).trans_lt hr)
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  obtain ⟨r, hr, hrad, hd⟩ := (hp.and (hsmall.and he)).exists
  have hr' : 0 < r := hr
  refine ⟨r, k*r, hr', mul_pos hk hr', hrad, ?_⟩
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  have hd' : ENNReal.ofReal (q*(1+k)) * volume (closedBall (u i) r) ≤ volume (C i ∩ closedBall (u i) r) := by
    have hnz : volume (closedBall (u i) r) ≠ 0 := by rw [vol_ball]; positivity
    exact (ENNReal.le_div_iff_mul_le (Or.inl hnz) (Or.inl (by rw [vol_ball]; exact ENNReal.ofReal_ne_top))).mp (hd i).le
  have heq : ENNReal.ofReal q * volume (closedBall t (r+k*r)) = ENNReal.ofReal (q*(1+k)) * volume (closedBall (u i) r) := by
    rw [vol_ball, vol_ball, ← ENNReal.ofReal_mul hq.le, ← ENNReal.ofReal_mul (by positivity : 0 ≤ q*(1+k))]
    congr 1 <;> ring
  rw [heq]
  refine hd'.trans ?_
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) y
  rw [← hmp.measure_preimage ((hC i).inter isClosed_closedBall).measurableSet.nullMeasurableSet]
  apply measure_mono
  intro s hs
  obtain ⟨hsC, hsb⟩ := hs
  refine ⟨?_, hK i hsC⟩
  rw [mem_closedBall, Real.dist_eq] at hsb ⊢
  rw [mem_ball, Real.dist_eq] at hi
  have hh := abs_add_le (y - (u i+t)) (-(y-s-u i))
  rw [abs_neg, show y - (u i+t) + -(y-s-u i) = s-t by ring] at hh
  exact hh.trans (by linarith)

lemma approx_choices (μ : ProbabilityMeasure ℝ) {V : Set (ProbabilityMeasure ℝ)} (hV : IsOpen V) (hμ : μ ∈ V) :
    ∃ e : ℝ, 0 < e ∧ ∀ (g : ℝ → ℝ) (hg : Measurable g), (∀ x, dist (g x) x ≤ e) → μ.map hg.aemeasurable ∈ V := by
  let h := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)
  have ho : IsOpen (h '' V) := h.isOpenMap _ hV
  obtain ⟨a,ha,has⟩ := Metric.isOpen_iff.mp ho (h μ) (mem_image_of_mem _ hμ)
  refine ⟨a/2, by positivity, fun g hg hge => ?_⟩
  have hd : dist (h (μ.map hg.aemeasurable)) (h μ) ≤ a/2 := by
    change levyProkhorovDist (μ.map hg.aemeasurable).toMeasure μ.toMeasure ≤ a/2
    refine levyProkhorovDist_le_of_forall_le _ _ (by positivity) ?_
    intro δ s hδ hs
    rw [show (μ.map hg.aemeasurable).toMeasure s = μ.toMeasure (g ⁻¹' s) from Measure.map_apply hg hs]
    apply le_trans (measure_mono ?_) le_self_add
    intro x hx
    exact mem_thickening_iff.mpr ⟨g x, hx, (dist_comm x (g x)) ▸ (hge x).trans_lt hδ⟩
  obtain ⟨ν,hν,heq⟩ := has (show h (μ.map hg.aemeasurable) ∈ ball (h μ) a from hd.trans_lt (by linarith))
  exact h.injective heq ▸ hν

lemma exists_multiplier {c m : ℝ≥0∞} (hc : c < m) :
    ∃ d : ℝ≥0∞, d < m ∧ ∃ q : ℝ, 0 < q ∧ q < 1 ∧ c < ENNReal.ofReal q * d := by
  obtain ⟨d,hcd,hdm⟩ := exists_between hc
  have hd : d ≠ ⊤ := hdm.ne_top
  have hct : Continuous (fun q : ℝ => ENNReal.ofReal q * d) := by
    rw [← ENNReal.ofReal_toReal hd]
    simp_rw [← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
    exact ENNReal.continuous_ofReal.comp (continuous_id.mul continuous_const)
  have he : ∀ᶠ q : ℝ in 𝓝[<] 1, c < ENNReal.ofReal q * d :=
    nhdsWithin_le_nhds (hct.continuousAt (Ioi_mem_nhds (by simpa using hcd)))
  have hp : ∀ᶠ q : ℝ in 𝓝[<] 1, q ∈ Ioi (0:ℝ) := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  have hb : ∀ᶠ q : ℝ in 𝓝[<] 1, q ∈ Iio (1:ℝ) := self_mem_nhdsWithin
  obtain ⟨q,hq,hq1,hqmul⟩ := (hp.and (hb.and he)).exists
  exact ⟨d,hdm,q,hq,hq1,hqmul⟩

lemma exists_perturb (D : Set ℝ) {ι : Type*} [Finite ι] (p : ι → ℝ)
    {ε : ℝ} (he : 0 ≤ ε) (hcover : D ⊆ ⋃ i, ball (p i) ε) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ x, dist (g x) x ≤ ε) ∧ MapsTo g D (range p) := by
  classical
  have step (s : Finset ι) : ∃ g : ℝ → ℝ, Measurable g ∧ (∀ x, dist (g x) x ≤ ε) ∧ MapsTo g (⋃ i ∈ s, ball (p i) ε) (range p) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id, measurable_id, fun _ => by simpa using he, by simp [MapsTo]⟩
    | @insert i s hi ih =>
      obtain ⟨g,hg,hgd,hgm⟩ := ih
      refine ⟨(ball (p i) ε).piecewise (fun _ => p i) g, measurable_const.piecewise isOpen_ball.measurableSet hg, ?_, ?_⟩
      · intro x
        by_cases hx : x ∈ ball (p i) ε
        · rw [piecewise_eq_of_mem _ _ _ hx, dist_comm]
          exact (mem_ball.mp hx).le
        · simpa only [piecewise_eq_of_notMem _ _ _ hx] using hgd x
      · intro x hx
        simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union] at hx
        by_cases he : x ∈ ball (p i) ε
        · rw [piecewise_eq_of_mem _ _ _ he]
          exact mem_range_self i
        · simpa only [piecewise_eq_of_notMem _ _ _ he] using hgm (hx.resolve_left he)
  letI := Fintype.ofFinite ι
  obtain ⟨g,hg,hgd,hgm⟩ := step Finset.univ
  exact ⟨g,hg,hgd, hgm.mono_left (by simpa using hcover)⟩

def Hit (c : ℝ≥0∞) (K : Set ℝ) : Set (ProbabilityMeasure ℝ) :=
  {μ | ∃ t ∈ Ioo (-1 : ℝ) 1, c < μ.toMeasure (tr K t)}

lemma place_centers {X : Type*} [MetricSpace X] {f : X → ℝ} (hf : Continuous f)
    (hfat : ∀ U : Set X, IsOpen U → U.Nonempty → 0 < volume (closure (f '' U)))
    {U : Set X} (hU : IsOpen U) (hcomp : IsCompact (closure (f '' U)))
    {t eps δ : ℝ} (heps : 0 < eps) (hδ : 0 < δ) :
    ∃ (I : Finset (X × ℝ × ℝ)), (∀ i ∈ I, 0 < i.2.1 ∧ i.2.1 < δ ∧ closedBall i.1 i.2.1 ⊆ U ∧
        Tendsto (fun r : ℝ => volume (closure (f '' ball i.1 i.2.1) ∩ closedBall i.2.2 r) /
          volume (closedBall i.2.2 r)) (𝓝[>] (0 : ℝ)) (𝓝 1)) ∧
      tr (closure (f '' U)) t ⊆ ⋃ i ∈ I, ball (i.2.2+t) eps := by
  classical
  let Good (i : X × ℝ × ℝ) := 0 < i.2.1 ∧ i.2.1 < δ ∧ closedBall i.1 i.2.1 ⊆ U ∧
    Tendsto (fun r : ℝ => volume (closure (f '' ball i.1 i.2.1) ∩ closedBall i.2.2 r) /
      volume (closedBall i.2.2 r)) (𝓝[>] (0 : ℝ)) (𝓝 1)
  let P : Set ℝ := tr (closure (f '' U)) t
  have hP : IsCompact P := by
    rw [show P = (fun y : ℝ => y + t) '' closure (f '' U) from (tr_eq _ _).symm]
    exact hcomp.image (continuous_id.add_const t)
  let V : {i // Good i} → Set ℝ := fun i => ball (i.1.2.2+t) eps
  have hc : P ⊆ ⋃ i, V i := by
    intro y hy
    have hy' : y-t ∈ closure (f '' U) := hy
    obtain ⟨v, ⟨x,hx,rfl⟩, hv⟩ := Metric.mem_closure_iff.mp hy' (eps/3) (by positivity)
    have hc' : IsOpen (U ∩ f ⁻¹' ball (f x) (eps/3)) := hU.inter (isOpen_ball.preimage hf)
    have hcx : x ∈ U ∩ f ⁻¹' ball (f x) (eps/3) := ⟨hx,mem_ball_self (by positivity)⟩
    obtain ⟨a, ha, haU⟩ := Metric.isOpen_iff.mp hc' x hcx
    let r := min (a/2) (δ/2)
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    have hra : r < a := (min_le_left _ _).trans_lt (by linarith)
    have hrd : r < δ := (min_le_right _ _).trans_lt (by linarith)
    have hrsub : closedBall x r ⊆ U ∩ f ⁻¹' ball (f x) (eps/3) := fun z hz => haU ((mem_closedBall.mp hz).trans_lt hra)
    obtain ⟨u, hu, hd⟩ := density_centers isClosed_closure (hfat (ball x r) isOpen_ball ⟨x, mem_ball_self hr⟩).ne'
    have hfu : f '' ball x r ⊆ closedBall (f x) (eps/3) := by
      rintro _ ⟨z,hz,rfl⟩
      exact ball_subset_closedBall (hrsub (ball_subset_closedBall hz)).2
    have huf := mem_closedBall.mp (closure_minimal hfu isClosed_closedBall hu)
    refine mem_iUnion.mpr ⟨⟨(x,r,u), hr,hrd,hrsub.trans inter_subset_left, hd⟩, ?_⟩
    change dist y (u+t) < eps
    have heq : dist y (u+t) = dist (y-t) u := by rw [Real.dist_eq,Real.dist_eq]; congr 1; ring
    rw [heq]
    have htriangle := dist_triangle (y-t) (f x) u
    rw [dist_comm (f x) u] at htriangle
    linarith
  obtain ⟨s,hs⟩ := hP.elim_finite_subcover V (fun _ => isOpen_ball) hc
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact j.property
  · intro y hy
    obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp (hs hy)
    exact mem_iUnion₂.mpr ⟨i.val, Finset.mem_image_of_mem _ hi, hiy⟩

lemma refine_step {X : Type*} [MetricSpace X] {f : X → ℝ} (hf : Continuous f)
    (hfat : ∀ U : Set X, IsOpen U → U.Nonempty → 0 < volume (closure (f '' U))) {c : ℝ≥0∞}
    (U : Set X) (hUo : IsOpen U) (hU : IsCompact (closure (f '' U)))
    (W : Set (ProbabilityMeasure ℝ)) (hW : IsOpen W) (hWne : (W ∩ Hit c (closure (f '' U))).Nonempty)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (U' : Set X) (W' : Set (ProbabilityMeasure ℝ)), IsOpen U' ∧ IsCompact (closure (f '' U')) ∧ closure U' ⊆ U ∧
      (∃ F : Set X, F.Finite ∧ U' ⊆ ⋃ x ∈ F, ball x δ) ∧ IsOpen W' ∧ W'.Nonempty ∧ W' ⊆ W ∩ Hit c (closure (f '' U')) := by
  classical
  obtain ⟨μ, hμW, t, ht, hμ⟩ := hWne
  obtain ⟨d,hd,q,hq,hq1,hqd⟩ := exists_multiplier hμ
  obtain ⟨e,he,approx⟩ := approx_choices μ hW hμW
  obtain ⟨I,hI,hcov⟩ := place_centers hf hfat hUo hU (t := t) he hδ
  let C (i : I) := closure (f '' ball i.val.1 i.val.2.1)
  let u (i : I) := i.val.2.2
  let U' := ⋃ i : I, ball i.val.1 i.val.2.1
  let K := closure (f '' U')
  have hK (i : I) : C i ⊆ K := closure_mono (image_mono (subset_iUnion (fun i : I => ball i.val.1 i.val.2.1) i))
  obtain ⟨r,a,hr,ha,hrad,hw⟩ := robust_window (fun i : I => show IsClosed (C i) from isClosed_closure) hK
    (u := u) (fun i => (hI _ i.property).2.2.2) ht hq hq1
  let D := ⋃ i : I, ball (u i+t) a
  have hDo : IsOpen D := isOpen_iUnion fun _ => isOpen_ball
  let J := closedBall t (r+a)
  have hpcover : tr (closure (f '' U)) t ⊆ ⋃ i : I, ball (u i+t) e := by
    intro z hz
    obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp (hcov hz)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hz'⟩
  obtain ⟨g,hg,hge,hgm⟩ := exists_perturb _ (fun i : I => u i+t) he.le hpcover
  let ν := μ.map hg.aemeasurable
  have hν : ν ∈ W := approx g hg hge
  have hνd : d < ν.toMeasure D := by
    have heq : ν.toMeasure D = μ.toMeasure (g ⁻¹' D) := Measure.map_apply hg hDo.measurableSet
    rw [heq]
    refine hd.trans_le (measure_mono fun y hy => ?_)
    obtain ⟨i,hi⟩ := hgm hy
    exact mem_iUnion.mpr ⟨i,hi ▸ mem_ball_self ha⟩
  let W' := W ∩ {ν : ProbabilityMeasure ℝ | d < ν.toMeasure D}
  have hJ0 : volume J ≠ 0 := by change volume (closedBall t (r+a)) ≠ 0; rw [vol_ball]; positivity
  have hJtop : volume J ≠ ⊤ := by change volume (closedBall t (r+a)) ≠ ⊤; rw [vol_ball]; exact ENNReal.ofReal_ne_top
  have hclose : closure U' ⊆ U := by
    let H : Set X := ⋃ i : I, closedBall i.val.1 i.val.2.1
    have hH : IsClosed H := isClosed_iUnion_of_finite fun _ => isClosed_closedBall
    exact (closure_minimal (iUnion_mono fun _ => ball_subset_closedBall) hH).trans (iUnion_subset fun i => (hI _ i.property).2.2.1)
  refine ⟨U',W',isOpen_iUnion fun _ => isOpen_ball,
    hU.of_isClosed_subset isClosed_closure (closure_mono (image_mono (subset_closure.trans hclose))), hclose,
    ⟨range (fun i : I => i.val.1), finite_range _, ?_⟩, hW.inter (open_mass hDo d), ⟨ν,hν,hνd⟩, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨i.val.1, mem_range_self i, (mem_ball.mp hi).trans (hI _ i.property).2.1⟩
  · intro w hw'
    have hwd : d ≤ w.toMeasure D := hw'.2.le
    have hmul : c < ENNReal.ofReal q * w.toMeasure D := hqd.trans_le (by gcongr)
    obtain ⟨s,hs,hs'⟩ := average_hit (μ := w) (C := K) (J := J) (D := D) isClosed_closure.measurableSet
      isClosed_closedBall.measurableSet hJ0 hJtop hDo.measurableSet hmul hw
    exact ⟨hw'.1, s, hrad hs, hs'⟩

lemma image_iInter_of_small {X : Type*} [MetricSpace X] [CompleteSpace X] {f : X → ℝ} (hf : Continuous f)
    {U : ℕ → Set X} (hU : ∀ n, closure (U (n+1)) ⊆ U n)
    (hdiam : ∀ n, ∃ (F : Set X), F.Finite ∧ U n ⊆ ⋃ x ∈ F, ball x (1 / ((n : ℝ)+1))) :
    (⋂ n, closure (f '' U n)) ⊆ range f := by
  intro y hy
  have hn (n : ℕ) : ∃ x ∈ U n, dist (f x) y < 1 / ((n : ℝ)+1) := by
    obtain ⟨_, ⟨x,hx,rfl⟩, hd⟩ := Metric.mem_closure_iff.mp (mem_iInter.mp hy n) (1 / ((n : ℝ)+1)) (by positivity)
    exact ⟨x,hx,by simpa [dist_comm] using hd⟩
  choose x hx hxy using hn
  have ha : Antitone U := antitone_nat_of_succ_le fun n => subset_closure.trans (hU n)
  have ht : TotallyBounded (range x) := by
    apply Metric.totallyBounded_iff.mpr
    intro ε he
    obtain ⟨n,hn⟩ : ∃ n : ℕ, 1 / (n+1 : ℝ) < ε := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const he).exists
    obtain ⟨F,hF,hFU⟩ := hdiam n
    let G : Set X := x '' (Iio n)
    refine ⟨F ∪ G, hF.union ((finite_Iio n).image _), ?_⟩
    rintro _ ⟨m,rfl⟩
    by_cases hm : n ≤ m
    · obtain ⟨u,hu,hxu⟩ := mem_iUnion₂.mp (hFU (ha hm (hx m)))
      exact mem_iUnion₂.mpr ⟨u, Or.inl hu, (mem_ball.mp hxu).trans hn⟩
    · exact mem_iUnion₂.mpr ⟨x m, Or.inr ⟨m, lt_of_not_ge hm,rfl⟩, by simpa⟩
  obtain ⟨z,_,φ,hφ,hxz⟩ := (ht.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq (fun n => subset_closure (mem_range_self n))
  have hty : Tendsto (f ∘ x) atTop (𝓝 y) := by
    apply Metric.tendsto_atTop.mpr
    intro ε he
    obtain ⟨n, hne⟩ := eventually_atTop.mp (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const he)
    exact ⟨n, fun m hm => (hxy m).trans (hne m hm)⟩
  exact ⟨z, tendsto_nhds_unique (hf.continuousAt.tendsto.comp hxz) (hty.comp hφ.tendsto_atTop)⟩

lemma shifts_limit {K : ℕ → Set ℝ} (hK : ∀ n, IsClosed (K n)) (hm : Antitone K)
    (μ : ProbabilityMeasure ℝ) {c : ℝ≥0∞} (ha : ∀ n, ∃ t ∈ Ioo (-1 : ℝ) 1, c < μ.toMeasure (tr (K n) t)) :
    ∃ t : ℝ, c ≤ μ.toMeasure (tr (⋂ n, K n) t) := by
  choose t ht hμ using ha
  have hcpt : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
  obtain ⟨t₀,_,φ,hφ,ht₀⟩ := hcpt.tendsto_subseq (fun n => Ioo_subset_Icc_self (ht n))
  have hc (n : ℕ) : c ≤ μ.toMeasure (tr (K n) t₀) := by
    let V : ℕ → ProbabilityMeasure ℝ := fun k => μ.map (measurable_id.sub_const (t (φ k))).aemeasurable
    let V₀ : ProbabilityMeasure ℝ := μ.map (measurable_id.sub_const t₀).aemeasurable
    have hv : Tendsto V atTop (𝓝 V₀) := by
      apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      intro g
      have hgm (s : ℝ) : AEStronglyMeasurable (fun y : ℝ => g (y-s)) μ.toMeasure :=
        (g.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      simp only [V, V₀, ProbabilityMeasure.toMeasure_map, integral_map (measurable_id.sub_const _).aemeasurable g.continuous.aestronglyMeasurable]
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖) (fun k => hgm _) (integrable_const _) ?_ ?_
      · intro k
        exact ae_of_all _ fun x => g.norm_coe_le_norm _
      · exact ae_of_all _ fun x => g.continuous.continuousAt.tendsto.comp (tendsto_const_nhds.sub ht₀)
    have hsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hv (hK n)
    have hb : IsBoundedUnder (· ≤ ·) atTop (fun k => (V k).toMeasure (K n)) := by
      refine ⟨1, ?_⟩
      change ∀ᶠ k in atTop, (V k).toMeasure (K n) ≤ 1
      exact Eventually.of_forall fun _ => prob_le_one
    have hle : c ≤ limsup (fun k => (V k).toMeasure (K n)) atTop := by
      refine le_limsup_of_frequently_le ?_ hb
      apply Filter.Eventually.frequently
      filter_upwards [eventually_ge_atTop n] with k hk
      have hk' := hk.trans (hφ.id_le k)
      have he : (V k).toMeasure (K n) = μ.toMeasure (tr (K n) (t (φ k))) := Measure.map_apply (measurable_id.sub_const _) (hK n).measurableSet
      rw [he]
      exact (hμ (φ k)).le.trans (measure_mono (preimage_mono (hm hk')))
    have he : V₀.toMeasure (K n) = μ.toMeasure (tr (K n) t₀) := Measure.map_apply (measurable_id.sub_const _) (hK n).measurableSet
    exact hle.trans (by rwa [he] at hsup)
  refine ⟨t₀, ?_⟩
  rw [show tr (⋂ n, K n) t₀ = ⋂ n, tr (K n) t₀ by simp [tr, preimage_iInter]]
  have hant : Antitone (fun n => tr (K n) t₀) := fun a b hab => preimage_mono (hm hab)
  rw [hant.measure_iInter (fun i => ((hK i).measurableSet.preimage (measurable_id.sub_const _)).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  exact le_iInf hc

set_option maxHeartbeats 1000000 in
lemma avoid_small {X : Type*} [MetricSpace X] [CompleteSpace X] {f : X → ℝ} (hf : Continuous f)
    (hfat : ∀ U : Set X, IsOpen U → U.Nonempty → 0 < volume (closure (f '' U)))
    (hX : Nonempty X) {E : Set (ProbabilityMeasure ℝ)} (hE : IsMeagre Eᶜ) :
    ∃ μ ∈ E, ∃ t, μ.toMeasure (tr (range f) t) ≠ 0 := by
  classical
  have := complete_proba
  letI := upgradeIsCompletelyMetrizable (ProbabilityMeasure ℝ)
  obtain ⟨G,hGo,hGd,hGE⟩ := dense_opens hE
  let rad (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have hrpos (n : ℕ) : 0 < rad n := by dsimp [rad]; positivity
  let P (n : ℕ) (p : Set X × (ProbabilityMeasure ℝ × ℝ)) :=
    IsOpen p.1 ∧ IsCompact (closure (f '' p.1)) ∧
      (∃ (F : Set X), F.Finite ∧ p.1 ⊆ ⋃ x ∈ F, ball x (rad n)) ∧
      0 < p.2.2 ∧ p.2.2 ≤ rad n ∧ closedBall p.2.1 p.2.2 ⊆ Hit (1/2) (closure (f '' p.1))
  have shrink (V : Set (ProbabilityMeasure ℝ)) (ho : IsOpen V) (hn : V.Nonempty) (n : ℕ) :
      ∃ y r, 0 < r ∧ r ≤ rad n ∧ closedBall y r ⊆ V := by
    obtain ⟨y,hy⟩ := hn
    obtain ⟨a,ha,hav⟩ := Metric.isOpen_iff.mp ho y hy
    let r := min (a/2) (rad n)
    exact ⟨y,r,lt_min (by positivity) (hrpos n),min_le_right _ _,fun z hz => hav ((mem_closedBall.mp hz).trans_lt ((min_le_left _ _).trans_lt (by linarith)))⟩
  have hinit : ∃ p, P 0 p := by
    obtain ⟨x⟩ := hX
    let U := f ⁻¹' ball (f x) 1
    have ho : IsOpen U := isOpen_ball.preimage hf
    have hc : IsCompact (closure (f '' U)) := (isCompact_closedBall (f x) 1).of_isClosed_subset isClosed_closure
      (closure_minimal (image_subset_iff.mpr fun _ hz => ball_subset_closedBall hz) isClosed_closedBall)
    let μ : ProbabilityMeasure ℝ := ⟨Measure.dirac (f x), inferInstance⟩
    have hμ : μ ∈ Hit (1/2) (closure (f '' U)) := by
      refine ⟨0, by norm_num, ?_⟩
      change 1/2 < Measure.dirac (f x) (tr (closure (f '' U)) 0)
      rw [Measure.dirac_apply_of_mem (show f x ∈ tr (closure (f '' U)) 0 from by
        simpa [tr] using subset_closure (mem_image_of_mem f (show x ∈ U from mem_ball_self zero_lt_one)))]
      norm_num
    obtain ⟨U',W',hU',hcomp,_,hF,ho',hne',hW'⟩ := refine_step hf hfat U ho hc univ isOpen_univ ⟨μ,mem_univ _,hμ⟩ _ (hrpos 0)
    obtain ⟨y,r,hr,hr',hsub⟩ := shrink W' ho' hne' 0
    exact ⟨(U',y,r), hU',hcomp,hF,hr,hr',hsub.trans (hW'.trans inter_subset_right)⟩
  have hstep (n : ℕ) (p : {p // P n p}) : ∃ p' : {p // P (n+1) p},
      closure p'.val.1 ⊆ p.val.1 ∧ closedBall p'.val.2.1 p'.val.2.2 ⊆ closedBall p.val.2.1 p.val.2.2 ∩ G n := by
    obtain ⟨hU,hC,hF,hr,hr',hHit⟩ := p.property
    let W := ball p.val.2.1 p.val.2.2 ∩ G n
    have hne' : W.Nonempty := (hGd n).inter_open_nonempty _ isOpen_ball ⟨_, mem_ball_self hr⟩
    obtain ⟨U',W',hU',hC',hclose,hF',hW',hne'',hsub⟩ := refine_step hf hfat p.val.1 hU hC W
      (isOpen_ball.inter (hGo n)) (hne'.mono fun x hx => ⟨hx,hHit (ball_subset_closedBall hx.1)⟩) _ (hrpos (n+1))
    obtain ⟨y,r,hy,hy',hyW⟩ := shrink W' hW' hne'' (n+1)
    refine ⟨⟨(U',y,r),hU',hC',hF',hy,hy',hyW.trans (hsub.trans inter_subset_right)⟩,hclose, ?_⟩
    exact hyW.trans (hsub.trans (inter_subset_left.trans (inter_subset_inter ball_subset_closedBall subset_rfl)))
  let seq : (n : ℕ) → {p // P n p} := fun n => Nat.rec (motive := fun n => {p // P n p})
    ⟨hinit.choose,hinit.choose_spec⟩ (fun n p => (hstep n p).choose) n
  let U (n : ℕ) := (seq n).val.1
  let V (n : ℕ) := closedBall (seq n).val.2.1 (seq n).val.2.2
  have hp (n : ℕ) := (seq n).property
  have hnext (n : ℕ) : closure (U (n+1)) ⊆ U n ∧ V (n+1) ⊆ V n ∩ G n := (hstep n (seq n)).choose_spec
  have hVan : Antitone V := antitone_nat_of_succ_le fun n => (hnext n).2.trans inter_subset_left
  have hVne (n : ℕ) : (V n).Nonempty := ⟨_,mem_closedBall_self (hp n).2.2.2.1.le⟩
  have hdiam : Tendsto (fun n => diam (V n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => 2 * rad n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (2:ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
    exact squeeze_zero (fun n => diam_nonneg) (fun n =>
      (diam_closedBall (hp n).2.2.2.1.le : diam (V n) ≤ _).trans (mul_le_mul_of_nonneg_left (hp n).2.2.2.2.1 (by norm_num))) ht
  obtain ⟨μ,hμ⟩ := Metric.nonempty_iInter_of_nonempty_biInter (s := V) (fun _ => isClosed_closedBall)
    (fun _ => isBounded_closedBall) (fun n => (hVne n).mono (subset_iInter₂ fun i hi => hVan hi)) hdiam
  have hμall (n : ℕ) : μ ∈ V n := mem_iInter.mp hμ n
  have hμE : μ ∈ E := hGE (mem_iInter.mpr fun n => ((hnext n).2 (hμall (n+1))).2)
  let K (n : ℕ) := closure (f '' U n)
  have hKa : Antitone K := antitone_nat_of_succ_le fun n => closure_mono (image_mono (subset_closure.trans (hnext n).1))
  obtain ⟨t, ht⟩ := shifts_limit (K := K) (fun _ => isClosed_closure) hKa μ (c := 1/2) (fun n => (hp n).2.2.2.2.2 (hμall n))
  have hsub := image_iInter_of_small hf (fun n => (hnext n).1) (fun n => (hp n).2.2.1)
  exact ⟨μ,hμE,t,ne_of_gt ((by norm_num : (0:ℝ≥0∞) < 1/2).trans_le (ht.trans (measure_mono (preimage_mono hsub))))⟩

end OMA.HaarAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290315.main) := by
  classical
  intro h
  obtain ⟨⟨A, hA, hgen, hno⟩, _⟩ := h
  have hc : ¬ HaarAux.Covered A := hno
  obtain ⟨f,hf,hfA⟩ : ∃ f : (ℕ → ℕ) → ℝ, Continuous f ∧ range f = A := by
    have ha := hA.analyticSet
    rw [AnalyticSet] at ha
    rcases ha with he | hex
    · exfalso
      apply hc
      rw [he]
      exact ⟨fun _ => ∅, by simp, empty_subset _⟩
    · exact hex
  have hfno : ¬ HaarAux.Covered (range f) := by rwa [hfA]
  obtain ⟨S,hS,hSne,hfat⟩ := HaarAux.pruned hfno
  have : PolishSpace S := hS.polishSpace
  letI := upgradeIsCompletelyMetrizable S
  have hsub : range (fun x : S => f x) ⊆ A := by
    rintro _ ⟨x,rfl⟩
    exact hfA ▸ mem_range_self (x : ℕ → ℕ)
  have hm : IsMeagre (S_mo_290315.testMeasures A)ᶜ := by
    simpa [IsMeagre, S_mo_290315.GenHaarNull] using hgen
  obtain ⟨μ,hμ,t,ht⟩ := HaarAux.avoid_small (hf.comp continuous_subtype_val) hfat hSne.to_subtype hm
  have h0 : μ.toMeasure (HaarAux.tr A t) = 0 := by
    rw [← HaarAux.tr_eq]
    exact hμ t
  exact ht (measure_mono_null (preimage_mono hsub) h0)
