import OMAStatements.S_mo_373260

open Set Filter Topology TopologicalSpace MeasureTheory Function
open scoped BoundedContinuousFunction ENNReal NNReal

namespace OMA

abbrev RelSeq373260 {Y : Type*} [TopologicalSpace Y] (M : Set Y) :=
  ∀ u : ℕ → Y, (∀ n, u n ∈ M) → ∃ (a : Y) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 a)

noncomputable def push373260 {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} (hf : Continuous f) :
    ProbabilityMeasure X → ProbabilityMeasure Y := fun μ => μ.map hf.measurable.aemeasurable

lemma continuous_push373260 {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} (hf : Continuous f) :
    Continuous (push373260 hf) := ProbabilityMeasure.continuous_map hf

lemma push_comp373260 {X Y Z : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {f : X → Y} {g : Y → Z} (hf : Continuous f) (hg : Continuous g)
    (μ : ProbabilityMeasure X) : push373260 hg (push373260 hf μ) = push373260 (hg.comp hf) μ := by
  apply Subtype.ext
  exact Measure.map_map hg.measurable hf.measurable

lemma compact_push373260 {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [PseudoMetrizableSpace Y]
    [SeparableSpace Y] (M : Set (ProbabilityMeasure X)) (h : RelSeq373260 M)
    {f : X → Y} (hf : Continuous f) : IsCompact (closure (push373260 hf '' M)) := by
  let : PseudoMetricSpace (ProbabilityMeasure Y) := pseudoMetrizableSpacePseudoMetric _
  apply IsSeqCompact.isCompact
  intro u hu
  choose v hv hdist using fun n => Metric.mem_closure_iff.1 (hu n) (1 / ((n : ℝ) + 1)) (by positivity)
  have hm (n : ℕ) : ∃ w ∈ M, push373260 hf w = v n := hv n
  choose w hw he using hm
  obtain ⟨a, φ, hφ, ha⟩ := h w hw
  have hlim : Tendsto (v ∘ φ) atTop (𝓝 (push373260 hf a)) := by
    convert (continuous_push373260 hf).continuousAt.tendsto.comp ha using 1
    funext n
    exact (he (φ n)).symm
  refine ⟨_, mem_closure_of_tendsto hlim (Eventually.of_forall fun n => hv (φ n)), φ, hφ, ?_⟩
  apply tendsto_of_tendsto_of_dist hlim
  apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  simpa [Function.comp_def, dist_comm] using (hdist (φ n)).le

lemma projection_null373260 {X K Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MetrizableSpace Y]
    [SecondCountableTopology Y] (M : Set (ProbabilityMeasure X)) (h : RelSeq373260 M)
    {e : X → K} (he : Continuous e) {p : K → Y} (hp : Continuous p)
    (ν : ProbabilityMeasure K) (hν : ν ∈ closure (push373260 he '' M))
    {s : Set Y} (hs : MeasurableSet s) (hnull : (p ∘ e) ⁻¹' s = ∅) :
    (ν : Measure K) (p ⁻¹' s) = 0 := by
  let r := range (p ∘ e)
  let g : X → r := fun x => ⟨p (e x), mem_range_self x⟩
  let : MeasurableSpace r := borel r
  let : BorelSpace r := ⟨rfl⟩
  have hg : Continuous g := (hp.comp he).subtype_mk _
  let q := (continuous_subtype_val : Continuous ((↑) : r → Y))
  let C := push373260 q '' closure (push373260 hg '' M)
  have hc : IsClosed C := ((compact_push373260 M h hg).image (continuous_push373260 q)).isClosed
  have hmap : MapsTo (push373260 hp) (push373260 he '' M) C := by
    rintro _ ⟨μ, hm, rfl⟩
    refine ⟨push373260 hg μ, subset_closure ⟨μ, hm, rfl⟩, ?_⟩
    rw [push_comp373260 hg q, push_comp373260 he hp]
  have hh : push373260 hp ν ∈ C := hc.closure_eq ▸ hmap.closure (continuous_push373260 hp) hν
  obtain ⟨ρ, _, hh⟩ := hh
  have hz : ((↑) : r → Y) ⁻¹' s = ∅ := by
    ext y
    obtain ⟨x, hx⟩ := y.2
    change y.val ∈ s ↔ y ∈ (∅ : Set r)
    rw [← hx]
    have hh' : x ∉ (p ∘ e) ⁻¹' s := by simp [hnull]
    simpa using hh'
  have heq := congrArg (fun ξ : ProbabilityMeasure Y => (ξ : Measure Y) s) hh
  change Measure.map (fun y : r => (y : Y)) (ρ : Measure r) s = Measure.map p (ν : Measure K) s at heq
  rw [Measure.map_apply q.measurable hs, Measure.map_apply hp.measurable hs, hz, measure_empty] at heq
  exact heq.symm

lemma cylinders373260 {ι : Type*} {Y : ι → Type*} [inst : ∀ i, MeasurableSpace (Y i)]
    {s : Set (∀ i, Y i)} (hs : MeasurableSet s) :
    ∃ J : Set ι, J.Countable ∧ ∃ t : Set (∀ j : J, Y j), MeasurableSet t ∧
      (fun x : (∀ i, Y i) => fun j : J => x j) ⁻¹' t = s := by
  classical
  let d (J : Set ι) (x : ∀ i, Y i) (j : J) : Y j := x j
  let m : MeasurableSpace (∀ i, Y i) := {
    MeasurableSet' := fun s => ∃ J : Set ι, J.Countable ∧ ∃ t, MeasurableSet t ∧ d J ⁻¹' t = s
    measurableSet_empty := ⟨∅, countable_empty, ∅, MeasurableSet.empty, rfl⟩
    measurableSet_compl := by
      rintro s ⟨J, hJ, t, ht, rfl⟩
      exact ⟨J, hJ, tᶜ, ht.compl, rfl⟩
    measurableSet_iUnion := by
      intro s hs
      choose J hJ t ht eq using hs
      let J' := ⋃ n, J n
      let incl (n : ℕ) (j : J n) : J' := ⟨j, mem_iUnion_of_mem n j.2⟩
      let r (n : ℕ) (y : ∀ j : J', Y j) (j : J n) : Y j := y (incl n j)
      have hr : ∀ n, Measurable (r n) := fun n => measurable_pi_lambda _ (fun j => measurable_pi_apply (incl n j))
      refine ⟨J', countable_iUnion hJ, ⋃ n, r n ⁻¹' t n, MeasurableSet.iUnion (fun n => hr n (ht n)), ?_⟩
      rw [preimage_iUnion]
      congr with n
      rw [← eq n]
      rfl }
  have hm : (MeasurableSpace.pi : MeasurableSpace (∀ i, Y i)) ≤ m := by
    change (⨆ i, MeasurableSpace.comap (fun x : (∀ i, Y i) => x i) (inst i)) ≤ m
    refine iSup_le (fun i _ h => ?_)
    rcases h with ⟨t, ht, rfl⟩
    exact ⟨{i}, countable_singleton i, (fun x => x ⟨i, mem_singleton i⟩) ⁻¹' t,
      measurable_pi_apply _ ht, rfl⟩
  exact hm _ hs

abbrev Cube373260 (X : Type*) [TopologicalSpace X] := (f : X →ᵇ ℝ) → Icc (-‖f‖) ‖f‖

def eval373260 {X : Type*} [TopologicalSpace X] (x : X) : Cube373260 X := fun f =>
  ⟨f x, ⟨neg_le_of_abs_le (f.norm_coe_le_norm x), le_of_abs_le (f.norm_coe_le_norm x)⟩⟩

lemma continuous_eval373260 {X : Type*} [TopologicalSpace X] : Continuous (eval373260 (X := X)) :=
  continuous_pi fun f => f.continuous.subtype_mk _

lemma comap_eval373260 {X : Type*} [MetricSpace X] [m : MeasurableSpace X] [BorelSpace X] :
    m = (MeasurableSpace.pi : MeasurableSpace (Cube373260 X)).comap eval373260 := by
  apply le_antisymm
  · rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed]
    refine MeasurableSpace.generateFrom_le (fun s hs => ?_)
    change IsClosed s at hs
    obtain rfl | hn := s.eq_empty_or_nonempty
    · exact ⟨∅, MeasurableSet.empty, rfl⟩
    let f : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun x => min (Metric.infDist x s) 1, (Metric.continuous_infDist_pt s).min continuous_const⟩
      1 (by intro x y; rw [Real.dist_eq, abs_le]; constructor <;> simp only [ContinuousMap.coe_mk] <;>
        have hx := Metric.infDist_nonneg (x := x) (s := s) <;>
        have hy := Metric.infDist_nonneg (x := y) (s := s) <;> grind)
    refine ⟨{z : Cube373260 X | (z f : ℝ) = 0}, ?_, ?_⟩
    · exact (measurable_subtype_coe.comp (measurable_pi_apply f)) (measurableSet_singleton (0 : ℝ))
    · ext x
      change min (Metric.infDist x s) 1 = 0 ↔ x ∈ s
      rw [hs.mem_iff_infDist_zero hn]
      grind
  · intro s hs
    rcases hs with ⟨t, ht, rfl⟩
    exact (measurable_pi_lambda _ fun f => ((continuous_apply f).comp continuous_eval373260).measurable) ht

lemma pull373260 {X Y : Type*} [m : MeasurableSpace X] [b : MeasurableSpace Y]
    {e : X → Y} (hme : m = MeasurableSpace.comap e b)
    (ν : ProbabilityMeasure Y)
    (hν : ∀ s, MeasurableSet s → e ⁻¹' s = ∅ → (ν : Measure Y) s = 0) :
    ∃ μ : ProbabilityMeasure X, Measure.map e (μ : Measure X) = (ν : Measure Y) := by
  have he' : Measurable e := by
    intro s hs
    rw [hme]
    exact ⟨s, hs, rfl⟩
  let o := OuterMeasure.comap e (ν : Measure Y).toOuterMeasure
  have ho : m ≤ o.caratheodory := by
    intro s hs
    rw [hme] at hs
    rcases hs with ⟨t, ht, rfl⟩
    apply (OuterMeasure.isCaratheodory_iff _).2
    intro u
    change (ν : Measure Y) (e '' u) = (ν : Measure Y) (e '' (u ∩ e ⁻¹' t)) +
      (ν : Measure Y) (e '' (u \ e ⁻¹' t))
    rw [image_inter_preimage, image_sdiff_preimage]
    exact (measure_inter_add_sdiff _ ht).symm
  have hval (s : Set Y) (hs : MeasurableSet s) : o (e ⁻¹' s) = (ν : Measure Y) s := by
    change (ν : Measure Y) (e '' (e ⁻¹' s)) = _
    rw [image_preimage_eq_inter_range]
    apply le_antisymm (measure_mono inter_subset_left)
    obtain ⟨t, hst, ht, hte⟩ := exists_measurable_superset (ν : Measure Y) (s ∩ range e)
    rw [← hte]
    have hz : (ν : Measure Y) (s \ t) = 0 := by
      apply hν _ (hs.diff ht)
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      exact hx.2 (hst ⟨hx.1, mem_range_self x⟩)
    calc
      (ν : Measure Y) s ≤ (ν : Measure Y) (t ∪ (s \ t)) := measure_mono (by intro x hx; by_cases hh : x ∈ t <;> simp [hx, hh])
      _ ≤ _ := (measure_union_le _ _).trans (by simp [hz])
  let μ := o.toMeasure ho
  have hv (s : Set Y) (hs : MeasurableSet s) : μ (e ⁻¹' s) = (ν : Measure Y) s := by
    rw [toMeasure_apply _ _ (he' hs), hval s hs]
  have hμ : IsProbabilityMeasure μ := ⟨by simpa using hv univ MeasurableSet.univ⟩
  refine ⟨⟨μ, hμ⟩, Measure.ext (fun s hs => ?_)⟩
  rw [Measure.map_apply he' hs]
  exact hv s hs

noncomputable def moment373260 {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (f : X →ᵇ ℝ) : ℝ := ∫ x, f x ∂(μ : Measure X)

lemma inducing_moment373260 {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] :
    IsInducing (moment373260 (X := X)) := by
  apply isInducing_iff_nhds.2
  intro μ
  apply le_antisymm
  · apply Filter.map_le_iff_le_comap.1
    apply tendsto_pi_nhds.2
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id
  · have h : Tendsto (moment373260 (X := X)) (comap moment373260 (𝓝 (moment373260 μ))) (𝓝 (moment373260 μ)) :=
      Filter.map_comap_le
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 (tendsto_pi_nhds.1 h)

lemma reverse373260 {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (M : Set (ProbabilityMeasure X)) (h : RelSeq373260 M) : IsCompact (closure M) := by
  let K := Cube373260 X
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let e : X → K := eval373260
  have he : Continuous e := continuous_eval373260
  have hπ : MeasurableSpace.pi ≤ borel K := pi_le_borel_pi
  let G := push373260 he
  let C := closure (G '' M)
  have hC : IsCompact C := isClosed_closure.isCompact
  let P (f : X →ᵇ ℝ) : K → ℝ := fun z => z f
  have hP (f : X →ᵇ ℝ) : Continuous (P f) := continuous_subtype_val.comp (continuous_apply f)
  have hPm (f : X →ᵇ ℝ) : @Measurable K ℝ MeasurableSpace.pi inferInstance (P f) := measurable_subtype_coe.comp (measurable_pi_apply f)
  let B (ν : ProbabilityMeasure K) (f : X →ᵇ ℝ) : ℝ := ∫ z, P f z ∂(ν : Measure K)
  have hB : Continuous B := by
    apply continuous_pi
    intro f
    exact ProbabilityMeasure.continuous_integral_continuousMap (⟨P f, hP f⟩ : C(K, ℝ))
  have hG (μ : ProbabilityMeasure X) : B (G μ) = moment373260 μ := by
    funext f
    exact integral_map he.measurable.aemeasurable (hP f).measurable.aestronglyMeasurable
  have hrep (ν : ProbabilityMeasure K) (hv : ν ∈ C) : ∃ μ, B ν = moment373260 μ := by
    let vt : @ProbabilityMeasure K MeasurableSpace.pi := ⟨(ν : Measure K).trim hπ, ⟨by rw [trim_measurableSet_eq hπ MeasurableSet.univ, measure_univ]⟩⟩
    have hnull (s : Set K) (hs : @MeasurableSet K MeasurableSpace.pi s) (hz : e ⁻¹' s = ∅) :
        vt.val s = 0 := by
      obtain ⟨J, hJ, t, ht, rfl⟩ := cylinders373260 hs
      let : Countable J := hJ
      let p : K → (∀ j : J, Icc (-‖(j : X →ᵇ ℝ)‖) ‖(j : X →ᵇ ℝ)‖) := fun z j => z j
      have hp : Continuous p := continuous_pi fun j => continuous_apply j.val
      change (ν : Measure K).trim hπ (p ⁻¹' t) = 0
      rw [trim_measurableSet_eq hπ hs]
      exact projection_null373260 M h he hp ν hv ht hz
    obtain ⟨μ, hμ⟩ := @pull373260 X K _ MeasurableSpace.pi e comap_eval373260 vt hnull
    refine ⟨μ, funext fun f => ?_⟩
    have hm : @Measurable X K _ MeasurableSpace.pi e := measurable_pi_lambda _ fun i => ((continuous_apply i).comp he).measurable
    change (∫ z, P f z ∂(ν : Measure K)) = ∫ x, P f (e x) ∂(μ : Measure X)
    have ha : @StronglyMeasurable K ℝ _ MeasurableSpace.pi (P f) := (hPm f).stronglyMeasurable
    calc
      _ = ∫ z, P f z ∂vt.val := integral_trim hπ ha
      _ = ∫ z, P f z ∂(@Measure.map X K _ MeasurableSpace.pi e (μ : Measure X)) :=
        congrArg (fun ξ : @Measure K MeasurableSpace.pi => ∫ z, P f z ∂ξ) hμ.symm
      _ = _ := by
        let : MeasurableSpace K := MeasurableSpace.pi
        exact integral_map hm.aemeasurable ha.aestronglyMeasurable
  have hI := inducing_moment373260 (X := X)
  have hsub : B '' C ⊆ range (moment373260 (X := X)) := by
    rintro _ ⟨ν, hv, rfl⟩
    obtain ⟨μ, hμ⟩ := hrep ν hv
    exact ⟨μ, hμ.symm⟩
  have hc := hI.isCompact_preimage' (hC.image hB) hsub
  apply hc.of_isClosed_subset isClosed_closure
  intro μ hμ
  have hclose : IsClosed (moment373260 ⁻¹' (B '' C)) := (hC.image hB).isClosed.preimage hI.continuous
  apply closure_minimal (fun ξ hξ => ?_) hclose hμ
  exact ⟨G ξ, subset_closure ⟨ξ, hξ, rfl⟩, hG ξ⟩

structure Disc373260 (X : Type*) where
  val : X
instance {X : Type*} : MeasurableSpace (Disc373260 X) := ⊤
lemma discSet373260 {X : Type*} (s : Set (Disc373260 X)) : MeasurableSet s := trivial
lemma discFun373260 {X Y : Type*} [MeasurableSpace Y] (f : Disc373260 X → Y) : Measurable f :=
  fun s _ => discSet373260 (f ⁻¹' s)

lemma partcont373260 {X : Type*} [TopologicalSpace X] (p : PartitionOfUnity X X univ)
    (f : X → ℝ≥0) (C : ℝ≥0) (hf : ∀ x, f x ≤ C) :
    ∃ F : X →ᵇ ℝ≥0, ∀ x, (F x : ℝ≥0∞) = ∑' i, ENNReal.ofReal (p i x) * f i := by
  classical
  let G : X → ℝ := fun x => ∑ᶠ i, p i x * (f i : ℝ)
  have hC : Continuous G := p.continuous_finsum_smul (g := fun i _ => (f i : ℝ)) (fun _ _ _ => continuousAt_const)
  have h₀ (x : X) : 0 ≤ G x := finsum_nonneg fun i => mul_nonneg (p.nonneg i x) (f i).2
  have hsum (x : X) : G x = ∑ i ∈ p.finsupport x, p i x * (f i : ℝ) := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    simpa [PartitionOfUnity.mem_finsupport] using left_ne_zero_of_mul (show p i x * (f i : ℝ) ≠ 0 from hi)
  have hp (x : X) : ∑ i ∈ p.finsupport x, p i x = 1 := p.sum_finsupport (mem_univ x)
  have hb (x : X) : G x ≤ C := by
    rw [hsum]
    calc
      ∑ i ∈ p.finsupport x, p i x * (f i : ℝ) ≤ ∑ i ∈ p.finsupport x, p i x * (C : ℝ) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (p.nonneg i x)
      _ = (C : ℝ) := by rw [← Finset.sum_mul, hp, one_mul]
  let F : X →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfBound ⟨fun x => ⟨G x, h₀ x⟩, hC.subtype_mk _⟩ (C : ℝ) (fun x y => by
    change |G x - G y| ≤ C
    exact abs_le.2 ⟨by linarith [h₀ x, hb y], by linarith [h₀ y, hb x]⟩)
  refine ⟨F, fun x => ?_⟩
  have e : (F x : ℝ≥0∞) = ENNReal.ofReal (G x) := (ENNReal.ofReal_coe_nnreal (p := F x)).symm
  rw [e, hsum, tsum_eq_sum (s := p.finsupport x) (fun i hi => ?_)]
  · calc
      _ = ∑ i ∈ p.finsupport x, ENNReal.ofReal (p i x * (f i : ℝ)) :=
        ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (p.nonneg i x) (f i).2)
      _ = _ := Finset.sum_congr rfl (fun i _ => by rw [ENNReal.ofReal_mul (p.nonneg i x), ENNReal.ofReal_coe_nnreal])
  · have h : p i x = 0 := by simpa [PartitionOfUnity.mem_finsupport] using hi
    simp [h]

noncomputable def kernel373260 {X : Type*} [TopologicalSpace X] (p : PartitionOfUnity X X univ)
    (x : X) : Measure (Disc373260 X) := Measure.sum fun i : X => ENNReal.ofReal (p i x) • Measure.dirac ⟨i⟩

lemma kint373260 {X : Type*} [TopologicalSpace X] (p : PartitionOfUnity X X univ) (x : X) (f : Disc373260 X → ℝ≥0∞) :
    ∫⁻ i, f i ∂kernel373260 p x = ∑' i : X, ENNReal.ofReal (p i x) * f ⟨i⟩ := by
  rw [kernel373260, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac' _ (discFun373260 f), smul_eq_mul]

lemma measurable_kernel373260 {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (p : PartitionOfUnity X X univ) : Measurable (kernel373260 p) := by
  classical
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let f : X → ℝ≥0 := fun i => s.indicator (fun _ => 1) ⟨i⟩
  obtain ⟨F, hF⟩ := partcont373260 p f 1 (by intro x; by_cases h : (⟨x⟩ : Disc373260 X) ∈ s <;> simp [f, h])
  have he : ∀ x, kernel373260 p x s = (F x : ℝ≥0∞) := by
    intro x
    rw [hF x, kernel373260, Measure.sum_apply _ hs]
    congr with i
    by_cases hi : (⟨i⟩ : Disc373260 X) ∈ s <;> simp [Measure.dirac_apply' _ hs, hi, f, smul_eq_mul]
  simp_rw [he]
  exact ENNReal.continuous_coe.measurable.comp F.continuous.measurable

lemma massKernel373260 {X : Type*} [TopologicalSpace X] (p : PartitionOfUnity X X univ)
    (x : X) : IsProbabilityMeasure (kernel373260 p x) := by
  classical
  constructor
  rw [← lintegral_one, kint373260]
  simp only [mul_one]
  rw [tsum_eq_sum (s := p.finsupport x) (fun i hi => ?_), ← ENNReal.ofReal_sum_of_nonneg (fun i _ => p.nonneg i x), p.sum_finsupport (mem_univ x)]
  · simp
  · have h : p i x = 0 := by simpa [PartitionOfUnity.mem_finsupport] using hi
    simp [h]

noncomputable def discPush373260 {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (p : PartitionOfUnity X X univ) (μ : ProbabilityMeasure X) : ProbabilityMeasure (Disc373260 X) :=
  ⟨(μ : Measure X).bind (kernel373260 p), isProbabilityMeasure_bind (measurable_kernel373260 p).aemeasurable
    (Eventually.of_forall (massKernel373260 p))⟩

lemma discInt373260 {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (p : PartitionOfUnity X X univ) (f : Disc373260 X → ℝ≥0) (C : ℝ≥0) (hf : ∀ x, f x ≤ C) :
    Continuous (fun μ : ProbabilityMeasure X => ∫⁻ i, (f i : ℝ≥0∞) ∂(discPush373260 p μ : Measure (Disc373260 X))) := by
  obtain ⟨F, hF⟩ := partcont373260 p (fun x => f ⟨x⟩) C (fun x => hf ⟨x⟩)
  have he (μ : ProbabilityMeasure X) : (∫⁻ i, (f i : ℝ≥0∞) ∂(discPush373260 p μ : Measure (Disc373260 X))) =
      ∫⁻ i, (F i : ℝ≥0∞) ∂(μ : Measure X) := by
    change (∫⁻ i, (f i : ℝ≥0∞) ∂(μ : Measure X).bind (kernel373260 p)) = _
    rw [Measure.lintegral_bind (measurable_kernel373260 p).aemeasurable (discFun373260 _).aemeasurable]
    exact lintegral_congr (fun x => (kint373260 p x _).trans (hF x).symm)
  simp_rw [he]
  exact continuous_iff_continuousAt.2 fun μ => ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 tendsto_id F

lemma rn_factor373260 {D : Type*} [MeasurableSpace D] (u : ℕ → ProbabilityMeasure D) :
    ∃ H : D → (ℕ → ℝ≥0∞), Measurable H ∧
      ∀ s : Set D, MeasurableSet s → ∃ G : (ℕ → ℝ≥0∞) → ℝ≥0, Measurable G ∧
        (∀ y, G y ≤ 1) ∧ ∀ n,
          (u n : Measure D) s = ∫⁻ x, (G (H x) : ℝ≥0∞) ∂(u n : Measure D) := by
  let c : ℕ → ℝ≥0∞ := fun n => (2 : ℝ≥0∞)⁻¹ ^ n
  let ν : Measure D := Measure.sum fun n => c n • (u n : Measure D)
  have hfinite : IsFiniteMeasure ν := by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp [c, ENNReal.tsum_geometric]
  have hac (n : ℕ) : (u n : Measure D) ≪ ν := by
    intro s hs
    have h := (Measure.le_sum (fun n => c n • (u n : Measure D)) n) s
    rw [hs, Measure.smul_apply, smul_eq_mul, nonpos_iff_eq_zero, mul_eq_zero] at h
    exact h.resolve_left (pow_ne_zero _ (by simp : (2 : ℝ≥0∞)⁻¹ ≠ 0))
  let H (x : D) (n : ℕ) := (u n : Measure D).rnDeriv ν x
  have hH : Measurable H := measurable_pi_lambda _ fun n => Measure.measurable_rnDeriv _ _
  refine ⟨H, hH, fun s hs => ?_⟩
  let η := Measure.map H ν
  let τ := Measure.map H (ν.restrict s)
  let θ := Measure.map H (ν.restrict sᶜ)
  have hτη : τ ≤ η := Measure.map_mono Measure.restrict_le_self hH
  let G : (ℕ → ℝ≥0∞) → ℝ≥0∞ := fun y => min (τ.rnDeriv η y) 1
  have hG : Measurable G := (Measure.measurable_rnDeriv _ _).min measurable_const
  have hG₁ (y) : G y ≤ 1 := min_le_right _ _
  have heq : η.withDensity G = τ := by
    have hsum : τ + θ = η := by
      dsimp [τ, θ, η]
      rw [← Measure.map_add _ _ hH, Measure.restrict_add_restrict_compl hs]
    have hh := Measure.rnDeriv_add' τ θ η
    rw [hsum] at hh
    apply (withDensity_congr_ae (g := τ.rnDeriv η) ?_).trans (Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hτη))
    filter_upwards [hh, Measure.rnDeriv_self η] with y hy hy'
    exact min_eq_left ((le_self_add (a := τ.rnDeriv η y) (b := θ.rnDeriv η y)).trans_eq (hy.symm.trans hy'))
  let G' : (ℕ → ℝ≥0∞) → ℝ≥0 := fun y => (G y).toNNReal
  have he (y) : (G' y : ℝ≥0∞) = G y := ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hG₁ y))
  refine ⟨G', ENNReal.measurable_toNNReal.comp hG, fun y => ENNReal.coe_le_coe.1 (by rw [he]; exact hG₁ y), fun n => ?_⟩
  have hu : ν.withDensity (fun x => H x n) = (u n : Measure D) := Measure.withDensity_rnDeriv_eq _ _ (hac n)
  have hm : Measurable fun x => H x n := (measurable_pi_apply n).comp hH
  have hm' : Measurable fun x => G (H x) := hG.comp hH
  rw [← hu, withDensity_apply _ hs]
  simp_rw [he]
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hm']
  change (∫⁻ x in s, H x n ∂ν) = ∫⁻ x, H x n * G (H x) ∂ν
  calc
    _ = ∫⁻ y, y n ∂τ := (lintegral_map (measurable_pi_apply n) hH).symm
    _ = ∫⁻ y, G y * y n ∂η := by rw [← heq, lintegral_withDensity_eq_lintegral_mul _ hG (measurable_pi_apply n)]; rfl
    _ = _ := by
      rw [show (∫⁻ y, G y * y n ∂η) = ∫⁻ x, G (H x) * H x n ∂ν from lintegral_map (hG.mul (measurable_pi_apply n)) hH]
      simp only [mul_comm]

lemma lintegral_ind373260 {X : Type*} [MeasurableSpace X] (μ : Measure X) {s : Set X} (hs : MeasurableSet s) :
    ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ = μ s := by
  simp [lintegral_indicator hs, Measure.restrict_apply]

lemma disc_eval373260 {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (p : PartitionOfUnity X X univ) (s : Set (Disc373260 X)) :
    Continuous fun μ : ProbabilityMeasure X => (discPush373260 p μ : Measure (Disc373260 X)) s := by
  classical
  let f : Disc373260 X → ℝ≥0 := s.indicator (fun _ => 1)
  have hf : ∀ x, f x ≤ 1 := fun x => by by_cases h : x ∈ s <;> simp [f, h]
  have he (x : Disc373260 X) : (f x : ℝ≥0∞) = s.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    by_cases h : x ∈ s <;> simp [f, h]
  have h := discInt373260 p f 1 hf
  simp_rw [he, lintegral_ind373260 _ (discSet373260 s)] at h
  exact h

lemma disc_factor373260 {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (p : PartitionOfUnity X X univ) (u : ℕ → ProbabilityMeasure X) :
    ∃ P : ProbabilityMeasure X → ProbabilityMeasure (ℕ → ℝ≥0∞), Continuous P ∧
      ∀ μ ν, μ ∈ closure (range u) → ν ∈ closure (range u) → P μ = P ν →
        discPush373260 p μ = discPush373260 p ν := by
  obtain ⟨H, hH, hfac⟩ := rn_factor373260 (discPush373260 p ∘ u)
  let P (μ : ProbabilityMeasure X) := (discPush373260 p μ).map hH.aemeasurable
  have hmap (f : (ℕ → ℝ≥0∞) → ℝ≥0) (hf : Measurable f) (μ : ProbabilityMeasure X) :
      (∫⁻ y, (f y : ℝ≥0∞) ∂(P μ : Measure (ℕ → ℝ≥0∞))) =
        ∫⁻ x, (f (H x) : ℝ≥0∞) ∂(discPush373260 p μ : Measure (Disc373260 X)) :=
    lintegral_map (ENNReal.continuous_coe.measurable.comp hf) hH
  refine ⟨P, ?_, ?_⟩
  · apply continuous_iff_continuousAt.2
    intro μ
    apply ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.2
    intro f
    simp_rw [hmap f f.continuous.measurable]
    exact (discInt373260 p (f ∘ H) (nndist 0 f) (fun x => f.apply_le_nndist_zero (H x))).continuousAt
  · intro μ ν hμ hν heq
    apply Subtype.ext
    apply Measure.ext
    intro s hs
    obtain ⟨f, hf, hb, h⟩ := hfac s hs
    have hc := isClosed_eq (disc_eval373260 p s) (discInt373260 p (f ∘ H) 1 (fun x => hb (H x)))
    have hm := closure_minimal (range_subset_iff.2 h) hc
    exact (hm hμ).trans ((hmap f hf μ).symm.trans ((congrArg (fun ξ : ProbabilityMeasure (ℕ → ℝ≥0∞) => ∫⁻ y, (f y : ℝ≥0∞) ∂(ξ : Measure (ℕ → ℝ≥0∞))) heq).trans ((hmap f hf ν).trans (hm hν).symm)))

open Metric in
lemma sandwich373260 {X : Type*} [MetricSpace X] {r : ℝ}
    (p : PartitionOfUnity X X univ) (hp : p.IsSubordinate (fun x => ball x r)) (s : Set X) :
    let A := (Disc373260.val : Disc373260 X → X) ⁻¹' thickening r s
    ∀ x : X, s.indicator (fun _ => (1 : ℝ≥0∞)) x ≤ kernel373260 p x A ∧
      kernel373260 p x A ≤ (thickening (r+r) s).indicator (fun _ => (1 : ℝ≥0∞)) x := by
  classical
  dsimp only
  intro x
  let A := (Disc373260.val : Disc373260 X → X) ⁻¹' thickening r s
  have hk : kernel373260 p x A = ∑' i : X, ENNReal.ofReal (p i x) * A.indicator (fun _ => (1 : ℝ≥0∞)) ⟨i⟩ := by
    rw [← kint373260, lintegral_ind373260 _ (discSet373260 _)]
  have supp (i : X) (hi : p i x ≠ 0) : dist x i < r :=
    hp i (subset_closure (show x ∈ support (p i) from hi))
  constructor
  · by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      have he : kernel373260 p x A = kernel373260 p x univ := by
        rw [hk, ← lintegral_one, kint373260]
        refine tsum_congr fun i => ?_
        by_cases hi : p i x = 0
        · simp [hi]
        · have hiA : (⟨i⟩ : Disc373260 X) ∈ A := mem_thickening_iff.2 ⟨x, hx, by rw [dist_comm]; exact supp i hi⟩
          rw [Set.indicator_of_mem hiA]
      rw [he, (massKernel373260 p x).measure_univ]
    · simp [hx]
  · by_cases hx : x ∈ thickening (r+r) s
    · rw [Set.indicator_of_mem hx, ← (massKernel373260 p x).measure_univ]
      exact measure_mono (subset_univ _)
    · rw [Set.indicator_of_notMem hx, hk]
      apply le_of_eq
      have h0 (i : X) : ENNReal.ofReal (p i x) * A.indicator (fun _ => (1 : ℝ≥0∞)) ⟨i⟩ = 0 := by
        by_cases hi : p i x = 0
        · simp [hi]
        · have hA : (⟨i⟩ : Disc373260 X) ∉ A := by
            intro hiA
            exact hx (thickening_thickening_subset r r s (mem_thickening_iff.2 ⟨i, hiA, supp i hi⟩))
          simp [Set.indicator_of_notMem hA]
      simp [h0]

open Metric in
lemma compare373260 {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {r : ℝ}
    (p : PartitionOfUnity X X univ) (hp : p.IsSubordinate (fun x => ball x r))
    (μ ν : ProbabilityMeasure X) (h : discPush373260 p μ = discPush373260 p ν)
    (s : Set X) (hs : MeasurableSet s) : (μ : Measure X) s ≤ (ν : Measure X) (thickening (r+r) s) := by
  classical
  let A := (Disc373260.val : Disc373260 X → X) ⁻¹' thickening r s
  have hA (ξ : ProbabilityMeasure X) : (discPush373260 p ξ : Measure (Disc373260 X)) A =
      ∫⁻ x, kernel373260 p x A ∂(ξ : Measure X) :=
    Measure.bind_apply (discSet373260 A) (measurable_kernel373260 p).aemeasurable
  calc
    _ = ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) x ∂(μ : Measure X) := (lintegral_ind373260 _ hs).symm
    _ ≤ (discPush373260 p μ : Measure (Disc373260 X)) A := by
      rw [hA]
      exact lintegral_mono fun x => (sandwich373260 p hp s x).1
    _ = (discPush373260 p ν : Measure (Disc373260 X)) A := by rw [h]
    _ ≤ ∫⁻ x, (thickening (r+r) s).indicator (fun _ => (1 : ℝ≥0∞)) x ∂(ν : Measure X) := by
      rw [hA]
      exact lintegral_mono fun x => (sandwich373260 p hp s x).2
    _ = _ := lintegral_ind373260 _ isOpen_thickening.measurableSet

lemma compact_seq373260 {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    [FirstCountableTopology Z] {s : Set Y} (hs : IsCompact s)
    {f : Y → Z} (hf : Continuous f) (hi : InjOn f s) : IsSeqCompact s := by
  let : CompactSpace s := isCompact_iff_compactSpace.1 hs
  let g : s → Z := f ∘ Subtype.val
  have hg : Continuous g := hf.comp continuous_subtype_val
  have hig : Injective g := fun x y eq => Subtype.ext (hi x.2 y.2 eq)
  have he := (hg.isClosedEmbedding hig).isEmbedding
  intro u hu
  let v : ℕ → s := fun n => ⟨u n, hu n⟩
  obtain ⟨_, ⟨a, _, rfl⟩, φ, hφ, ht⟩ := (isCompact_range hg).tendsto_subseq (fun n => mem_range_self (v n))
  exact ⟨a.1, a.2, φ, hφ, continuous_subtype_val.continuousAt.tendsto.comp (he.tendsto_nhds_iff.2 ht)⟩

open Metric in
lemma forward373260 {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (M : Set (ProbabilityMeasure X)) (h : IsCompact (closure M)) : RelSeq373260 M := by
  intro u hu
  let r (n : ℕ) := (1 : ℝ) / (n + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hex (n : ℕ) : ∃ p : PartitionOfUnity X X univ, p.IsSubordinate (fun x => ball x (r n)) := by
    apply PartitionOfUnity.exists_isSubordinate isClosed_univ _ (fun _ => isOpen_ball)
    intro x _
    exact mem_iUnion_of_mem x (mem_ball_self (hr n))
  choose p hp using hex
  choose P hP hPc using fun n => disc_factor373260 (p n) u
  let f (μ : ProbabilityMeasure X) (n : ℕ) := P n μ
  have hc : IsCompact (closure (range u)) := h.of_isClosed_subset isClosed_closure
    (closure_mono (range_subset_iff.2 hu))
  have hf : Continuous f := continuous_pi hP
  have hinj : InjOn f (closure (range u)) := by
    intro μ hμ ν hν he
    have hscale (n : ℕ) := hPc n μ ν hμ hν (congrFun he n)
    suffices hd : levyProkhorovEDist (μ : Measure X) (ν : Measure X) = 0 by
      have hh : edist (LevyProkhorov.ofMeasure μ) (LevyProkhorov.ofMeasure ν) = 0 := hd
      exact congrArg LevyProkhorov.toMeasure (edist_eq_zero.1 hh)
    apply le_antisymm _ bot_le
    apply levyProkhorovEDist_le_of_forall
    intro ε S hε ht hS
    have epos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' ht.ne
    have h0 : Tendsto r atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun n => r n + r n) atTop (𝓝 (0 : ℝ)) := by simpa only [add_zero] using h0.add h0
    obtain ⟨n, hn⟩ := (hlim.eventually_lt_const epos).exists
    have hsub := thickening_mono hn.le S
    exact ⟨(compare373260 (p n) (hp n) μ ν (hscale n) S hS).trans ((measure_mono hsub).trans le_self_add),
      (compare373260 (p n) (hp n) ν μ (hscale n).symm S hS).trans ((measure_mono hsub).trans le_self_add)⟩
  obtain ⟨a, _, φ, hφ, hlim⟩ := compact_seq373260 hc hf hinj (fun n => subset_closure (mem_range_self n))
  exact ⟨a, φ, hφ, hlim⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_373260.main := by
  intro X _ _ _ M
  exact ⟨OMA.forward373260 M, OMA.reverse373260 M⟩
