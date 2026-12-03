import OMAStatements.S_mo_333475

open Set MeasureTheory Filter Topology
open OMA.S_mo_333475

namespace OMA

lemma ratCountable {m : ℕ} (L : Submodule ℤ (Fin m → ℂ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    Countable {W : Submodule ℝ (Fin m → ℂ) // LatticeRational L W} := by
  classical
  let F : Finset L → Submodule ℝ (Fin m → ℂ) := fun s => Submodule.span ℝ (Subtype.val '' (s : Set L))
  have h : {W | LatticeRational L W} ⊆ range F := by
    intro W hW
    let P : Submodule ℤ L := (W.restrictScalars ℤ).comap L.subtype
    have hfg : P.FG := IsNoetherian.noetherian P
    obtain ⟨s, hs⟩ := hfg
    refine ⟨s, ?_⟩
    change Submodule.span ℝ (Subtype.val '' (s : Set L)) = W
    rw [← Submodule.span_span_of_tower ℤ]
    change Submodule.span ℝ (↑(Submodule.span ℤ (L.subtype '' (s : Set L)))) = W
    rw [← Submodule.map_span, hs, ← hW]
    congr 1
    ext x
    simp [P, and_comm]
  exact (countable_range F).mono h

lemma discSub {m : ℕ} {P L : Submodule ℤ (Fin m → ℂ)} [DiscreteTopology L] (h : P ≤ L) : DiscreteTopology P := by
  exact (IsEmbedding.inclusion h).discreteTopology

lemma rankRealInt {m : ℕ} {P L : Submodule ℤ (Fin m → ℂ)} [DiscreteTopology L] (h : P ≤ L) :
    Module.finrank ℝ (Submodule.span ℝ (P : Set (Fin m → ℂ))) = Module.finrank ℤ P := by
  have hd : DiscreteTopology (Submodule.span ℤ (P : Set (Fin m → ℂ))) := by
    rw [Submodule.span_eq]
    exact discSub h
  have he := Real.finrank_eq_int_finrank_of_discrete hd
  unfold Set.finrank at he
  rwa [Submodule.span_eq] at he

lemma ratInf {m : ℕ} (L : Submodule ℤ (Fin m → ℂ)) [DiscreteTopology L]
    (W Z : Submodule ℝ (Fin m → ℂ)) (hW : LatticeRational L W) (hZ : LatticeRational L Z) :
    LatticeRational L (W ⊓ Z) := by
  let P := W.restrictScalars ℤ ⊓ L
  let Q := Z.restrictScalars ℤ ⊓ L
  have hp : P ≤ L := inf_le_right
  have hq : Q ≤ L := inf_le_right
  have hw : Submodule.span ℝ (P : Set (Fin m → ℂ)) = W := hW
  have hz : Submodule.span ℝ (Q : Set (Fin m → ℂ)) = Z := hZ
  have hs : Submodule.span ℝ ((P ⊔ Q : Submodule ℤ _) : Set (Fin m → ℂ)) = W ⊔ Z := by
    calc
      _ = Submodule.span ℝ (↑(Submodule.span ℤ ((P : Set (Fin m → ℂ)) ∪ (Q : Set (Fin m → ℂ))))) := by
        rw [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]
      _ = _ := by rw [Submodule.span_span_of_tower ℤ, Submodule.span_union, hw, hz]
  have hi : Submodule.span ℝ ((P ⊓ Q : Submodule ℤ _) : Set (Fin m → ℂ)) ≤ W ⊓ Z := by
    apply Submodule.span_le.mpr
    exact fun x hx => ⟨hx.1.1, hx.2.1⟩
  have hd : ∀ R : Submodule ℤ (Fin m → ℂ), R ≤ L → Module.rank ℤ R < Cardinal.aleph0 := by
    intro R hR
    have := discSub hR
    exact Module.rank_lt_aleph0 ℤ R
  have h₁ := congrArg Cardinal.toNat (Submodule.rank_sup_add_rank_inf_eq P Q)
  rw [Cardinal.toNat_add (hd _ (sup_le hp hq)) (hd _ (inf_le_left.trans hp)), Cardinal.toNat_add (hd _ hp) (hd _ hq)] at h₁
  change Module.finrank ℤ (P ⊔ Q : Submodule ℤ _) + Module.finrank ℤ (P ⊓ Q : Submodule ℤ _) = Module.finrank ℤ P + Module.finrank ℤ Q at h₁
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq W Z
  have h₃ := rankRealInt (inf_le_left.trans hp : P ⊓ Q ≤ L)
  rw [← rankRealInt hp, ← rankRealInt hq, ← rankRealInt (sup_le hp hq), hw, hz, hs] at h₁
  have he := Submodule.eq_of_le_of_finrank_le hi (by omega)
  change Submodule.span ℝ _ = _
  convert he using 2
  ext x
  change (x ∈ W ∧ x ∈ Z) ∧ x ∈ L ↔ (x ∈ W ∧ x ∈ L) ∧ (x ∈ Z ∧ x ∈ L)
  tauto

lemma hullFacts {m : ℕ} (L : Submodule ℤ (Fin m → ℂ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (S : Set (Fin m → ℂ)) : LatticeRational L (rationalHull L S) ∧ S ⊆ ↑(rationalHull L S) := by
  classical
  let good := fun W : Submodule ℝ (Fin m → ℂ) => LatticeRational L W ∧ S ⊆ (W : Set (Fin m → ℂ))
  have ht : good ⊤ := ⟨by simpa [LatticeRational] using (IsZLattice.span_top (K := ℝ) (L := L)), by simp⟩
  have hex : ∃ d : ℕ, ∃ W, good W ∧ Module.finrank ℝ W = d := ⟨_, ⊤, ht, rfl⟩
  obtain ⟨W, hW, hd⟩ := Nat.find_spec hex
  have hmin : ∀ Z, good Z → W ≤ Z := by
    intro Z hZ
    have h : good (W ⊓ Z) := ⟨ratInf L W Z hW.1 hZ.1, fun x hx => ⟨hW.2 hx, hZ.2 hx⟩⟩
    have hm := Nat.find_min' hex ⟨W ⊓ Z, h, rfl⟩
    rw [← hd] at hm
    have he := Submodule.eq_of_le_of_finrank_le (inf_le_left : W ⊓ Z ≤ W) hm
    exact he ▸ inf_le_right
  have he : rationalHull L S = W := le_antisymm (sInf_le hW) (le_sInf hmin)
  rw [he]
  exact hW

lemma lineAnalytic {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {C : Set E} (ho : IsOpen C) {f : E → F}
    (hf : DifferentiableOn ℂ f C) (ℓ : F →L[ℝ] G) (p v : E) :
    AnalyticOnNhd ℝ (fun t : ℝ => ℓ (f (p + t • v))) ((fun t : ℝ => p + t • v) ⁻¹' C) := by
  let L : ℂ → E := fun t => p + t • v
  have hL : Differentiable ℂ L := by
    intro z
    exact (((hasDerivAt_id z).smul_const v).const_add p).differentiableAt
  have ha : AnalyticOnNhd ℂ (f ∘ L) (L ⁻¹' C) :=
    (hf.comp hL.differentiableOn (mapsTo_preimage _ _)).analyticOnNhd (ho.preimage hL.continuous)
  have hsm (t : ℝ) : (t : ℂ) • v = t • v := algebraMap_smul ℂ t v
  intro t ht
  have hmem : (t : ℂ) ∈ L ⁻¹' C := by
    change p + (t : ℂ) • v ∈ C
    rwa [hsm]
  have h : AnalyticAt ℝ (f ∘ L) (t : ℂ) := (ha _ hmem).restrictScalars
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, L, hsm] using
    (ℓ.analyticAt _).comp (h.comp (Complex.ofRealCLM.analyticAt t))

lemma lineConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set E} (hb : Convex ℝ B) (p v : E) : Convex ℝ ((fun t : ℝ => p + t • v) ⁻¹' B) := by
  intro x hx y hy a b ha hb' hab
  change p + (a • x + b • y) • v ∈ B
  have h := hb hx hy ha hb' hab
  change a • (p + x • v) + b • (p + y • v) ∈ B at h
  convert h using 1
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, add_smul, smul_smul, smul_smul]
  rfl

lemma analyticRealCount {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {D : Set ℝ}
    (hc : IsPreconnected D) {g : ℝ → G}
    (hg : AnalyticOnNhd ℝ g D) {p : ℝ} (hp : p ∈ D) (hne : g p ≠ 0) :
    {x ∈ D | g x = 0}.Countable := by
  let s := {x ∈ D | g x = 0}
  have hs : ∀ x ∈ s, ({x} : Set ℝ) ∈ nhdsWithin x s := by
    intro x hx
    rcases (hg x hx.1).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact (hne (hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hx.1 h hp)).elim
    · change {z | g z ≠ 0} ∈ nhdsWithin x ({x} : Set ℝ)ᶜ at h
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at h ⊢
      obtain ⟨u, hu, hsub⟩ := h
      refine ⟨u, hu, fun y hy => ?_⟩
      by_contra hh
      exact (hsub ⟨hy.1, hh⟩) hy.2.2
  obtain ⟨t, -, ht, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin hs
  exact (ht.biUnion (fun x _ => countable_singleton x)).mono hcover

lemma radialNull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} (hs : MeasurableSet s) (p : E)
    (h : ∀ v : E, (volume : Measure ℝ) ((fun t : ℝ => p + t • v) ⁻¹' s) = 0) : μ s = 0 := by
  let K : Set (E × ℝ) := (fun z : E × ℝ => p + z.2 • z.1) ⁻¹' s
  have hK : MeasurableSet K :=
    (continuous_const.add (continuous_snd.smul continuous_fst)).measurable hs
  have hn : (μ.prod volume) K = 0 :=
    (Measure.measure_prod_null hK).mpr (Eventually.of_forall h)
  have hn' : (volume.prod μ) (Prod.swap ⁻¹' K) = 0 := by
    rw [(Measure.measurePreserving_swap (μ := volume) (ν := μ)).measure_preimage hK.nullMeasurableSet]
    exact hn
  have ha := Measure.measure_ae_null_of_prod_null hn'
  have ht : ∀ᵐ t : ℝ, t ≠ 0 := by
    rw [ae_iff]
    simp
  obtain ⟨t, hz, ht⟩ := (ha.and ht).exists
  change μ ((fun v : E => t • v) ⁻¹' ((fun x : E => p + x) ⁻¹' s)) = 0 at hz
  rw [μ.addHaar_preimage_smul ht, (measurePreserving_add_left μ p).measure_preimage hs.nullMeasurableSet] at hz
  have hpos : ENNReal.ofReal |(t ^ Module.finrank ℝ E)⁻¹| ≠ 0 := by simp [ht]
  exact (mul_eq_zero.mp hz).resolve_left hpos

lemma zeroInConvexNull {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure E) [μ.IsAddHaarMeasure] {B : Set E} (ho : IsOpen B) (hc : Convex ℝ B)
    {g : E → G} (hg : ContinuousOn g B)
    (ha : ∀ p v : E, AnalyticOnNhd ℝ (fun t : ℝ => g (p + t • v)) ((fun t : ℝ => p + t • v) ⁻¹' B))
    {p : E} (hp : p ∈ B) (hne : g p ≠ 0) : μ {x ∈ B | g x = 0} = 0 := by
  have hclosed : IsClosed {x : B | g x = 0} :=
    isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hg)
  have hm : MeasurableSet {x ∈ B | g x = 0} := by
    have hh := (MeasurableEmbedding.subtype_coe ho.measurableSet).measurableSet_image.mpr hclosed.measurableSet
    convert hh using 1
    ext x
    simp [and_comm]
  apply radialNull μ hm p
  intro v
  have h₀ : (0 : ℝ) ∈ (fun t : ℝ => p + t • v) ⁻¹' B := by simpa using hp
  have h₁ : g (p + (0 : ℝ) • v) ≠ 0 := by simpa using hne
  exact (analyticRealCount (lineConvex hc p v).isPreconnected (ha p v) h₀ h₁).measure_zero _

lemma nullOnConnected {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure E) [μ.IsAddHaarMeasure] {C : Set E} (ho : IsOpen C) (hc : IsPreconnected C)
    {g : E → G} {p : E} (hp : p ∈ C) (hne : g p ≠ 0)
    (loc : ∀ x r, Metric.ball x r ⊆ C → (∃ y ∈ Metric.ball x r, g y ≠ 0) →
      μ {y ∈ Metric.ball x r | g y = 0} = 0) : μ {x ∈ C | g x = 0} = 0 := by
  classical
  let Z := {x ∈ C | g x = 0}
  let I := interior Z
  have hI : I ⊆ Z := interior_subset
  have hcl : C ∩ closure I ⊆ I := by
    rintro x ⟨hx, hxcl⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho x hx
    let B := Metric.ball x r
    have hBx : x ∈ B := Metric.mem_ball_self hr
    have hex : (B ∩ I).Nonempty := mem_closure_iff.mp hxcl B Metric.isOpen_ball hBx
    have hpos := (Metric.isOpen_ball.inter (isOpen_interior : IsOpen I)).measure_ne_zero μ hex
    have hz : B ⊆ Z := by
      intro y hy
      refine ⟨hsub hy, ?_⟩
      by_contra hy'
      have hsub' : B ∩ I ⊆ {a ∈ B | g a = 0} := fun _ ha => ⟨ha.1, (hI ha.2).2⟩
      exact hpos (measure_mono_null hsub' (loc x r hsub ⟨y, hy, hy'⟩))
    exact interior_maximal hz Metric.isOpen_ball hBx
  have hIp : p ∉ closure I := fun h => hne (hI (hcl ⟨hp, h⟩)).2
  have hempty : I = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hi
    have hcover : C ⊆ I ∪ (closure I)ᶜ := by
      intro x hx
      by_cases h : x ∈ closure I
      · exact Or.inl (hcl ⟨hx,h⟩)
      · exact Or.inr h
    obtain ⟨x, _, hx, hx'⟩ := hc I (closure I)ᶜ isOpen_interior isClosed_closure.isOpen_compl hcover
      (hi.mono fun x hx => ⟨(hI hx).1, hx⟩) ⟨p, hp, hIp⟩
    exact hx' (subset_closure hx)
  have H : ∀ x : Z, ∃ r : ℝ, 0 < r ∧ μ (Z ∩ Metric.ball (x : E) r) = 0 := by
    intro x
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho x x.property.1
    refine ⟨r, hr, ?_⟩
    have hn : ∃ y ∈ Metric.ball (x : E) r, g y ≠ 0 := by
      by_contra! h
      have hb : Metric.ball (x : E) r ⊆ Z := fun y hy => ⟨hsub hy, h y hy⟩
      have hr' : (x : E) ∈ I := interior_maximal hb Metric.isOpen_ball (Metric.mem_ball_self hr)
      rw [hempty] at hr'
      exact hr'
    have hsub' : Z ∩ Metric.ball (x : E) r ⊆ {y ∈ Metric.ball (x : E) r | g y = 0} :=
      fun y hy => ⟨hy.2, hy.1.2⟩
    exact measure_mono_null hsub' (loc x r hsub hn)
  choose r hr hn using H
  let B : Z → Set E := fun x => Metric.ball (x : E) (r x)
  obtain ⟨t, ht, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable B (fun _ => Metric.isOpen_ball)
  apply measure_mono_null (t := ⋃ x ∈ t, Z ∩ B x) _ ((measure_biUnion_null_iff ht).mpr fun x _ => hn x)
  intro y hy
  have hh : y ∈ ⋃ x ∈ t, B x := by
    rw [hcov]
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr ⟨y, hy⟩)⟩
  obtain ⟨x, hxt, hxy⟩ := mem_iUnion₂.mp hh
  exact mem_iUnion₂.mpr ⟨x, hxt, hy, hxy⟩

lemma hitsNull {k m n : ℕ} {U C : Set (Fin k → ℂ)} (hCU : C ⊆ U) (ho : IsOpen C) (hc : IsPreconnected C)
    {f : Fin n → (Fin k → ℂ) → (Fin m → ℂ)} (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    {p : Fin k → ℂ} (hp : p ∈ C) (W : Submodule ℝ (Fin m → ℂ)) (h : ∃ i, f i p ∉ W) :
    volume (C ∩ {x | x ∈ U ∧ ∀ i, f i x ∈ W}) = 0 := by
  obtain ⟨i, hi⟩ := h
  have hW : IsClosed (W : Set (Fin m → ℂ)) := W.closed_of_finiteDimensional
  let ℓ : (Fin m → ℂ) →L[ℝ] ((Fin m → ℂ) ⧸ W) := W.mkQL
  let g := fun x => ℓ (f i x)
  have he (x : Fin k → ℂ) : g x = 0 ↔ f i x ∈ W := Submodule.Quotient.mk_eq_zero W
  have hn : g p ≠ 0 := fun hh => hi ((he p).mp hh)
  have hzero : volume {x ∈ C | g x = 0} = 0 := by
    apply nullOnConnected volume ho hc hp hn
    intro x r hsub ⟨y, hy, hny⟩
    have hdf := (hf i).mono (hsub.trans hCU)
    exact zeroInConvexNull volume Metric.isOpen_ball (convex_ball _ _)
      (ℓ.continuous.comp_continuousOn hdf.continuousOn)
      (lineAnalytic Metric.isOpen_ball hdf ℓ) hy hny
  have hsub : C ∩ {x | x ∈ U ∧ ∀ i, f i x ∈ W} ⊆ {x ∈ C | g x = 0} :=
    fun x hx => ⟨hx.1, (he x).mpr (hx.2.2 i)⟩
  exact measure_mono_null hsub hzero

lemma largeAvoid {k : ℕ} {C : Set (Fin k → ℂ)} (ho : IsOpen C)
    {ι : Type*} [Countable ι] (B : ι → Set (Fin k → ℂ))
    (hc : ∀ i, IsClosed (Subtype.val (p := (· ∈ C)) ⁻¹' B i))
    (hn : ∀ i, volume (C ∩ B i) = 0)
    {P : Set (Fin k → ℂ)} (he : ∀ x ∈ C, x ∈ P ↔ x ∉ ⋃ i, B i) :
    Dense (Subtype.val (p := (· ∈ C)) ⁻¹' P) ∧ IsGδ (Subtype.val (p := (· ∈ C)) ⁻¹' P) ∧ volume (C \ P) = 0 := by
  have hz : volume (C \ P) = 0 := by
    apply measure_mono_null (t := ⋃ i, C ∩ B i) _ (measure_iUnion_null hn)
    intro x hx
    have hh : x ∈ ⋃ i, B i := not_not.mp fun h => hx.2 ((he x hx.1).mpr h)
    obtain ⟨i, hi⟩ := mem_iUnion.mp hh
    exact mem_iUnion.mpr ⟨i, hx.1, hi⟩
  refine ⟨?_, ?_, hz⟩
  · rw [dense_iff_inter_open]
    intro O hO hne
    by_contra! h
    have himg : (Subtype.val '' O : Set (Fin k → ℂ)) ⊆ C \ P := by
      rintro x ⟨y, hy, rfl⟩
      refine ⟨y.property, fun hp => ?_⟩
      have hy' : y ∈ O ∩ Subtype.val ⁻¹' P := ⟨hy, hp⟩
      rw [h] at hy'
      exact hy'
    exact (ho.isOpenMap_subtype_val O hO).measure_ne_zero volume (hne.image _) (measure_mono_null himg hz)
  · have hP : Subtype.val (p := (· ∈ C)) ⁻¹' P = ⋂ i, (Subtype.val ⁻¹' B i)ᶜ := by
      ext x
      simpa only [mem_preimage, mem_iInter, mem_compl_iff, mem_iUnion, not_exists] using he x x.property
    rw [hP]
    exact IsGδ.iInter fun i => (hc i).isOpen_compl.isGδ

lemma hitsClosed {k m n : ℕ} {U C : Set (Fin k → ℂ)} (hCU : C ⊆ U)
    {f : Fin n → (Fin k → ℂ) → (Fin m → ℂ)} (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (W : Submodule ℝ (Fin m → ℂ)) :
    IsClosed (Subtype.val (p := (· ∈ C)) ⁻¹' {p | p ∈ U ∧ ∀ i, f i p ∈ W}) := by
  have he : (Subtype.val (p := (· ∈ C)) ⁻¹' {p | p ∈ U ∧ ∀ i, f i p ∈ W}) =
      ⋂ i, (C.domRestrict (f i)) ⁻¹' (W : Set (Fin m → ℂ)) := by
    ext x
    simp [hCU x.property]
  rw [he]
  exact isClosed_iInter fun i => W.closed_of_finiteDimensional.preimage
    (continuousOn_iff_continuous_domRestrict.mp ((hf i).continuousOn.mono hCU))

end OMA

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_333475.main := by
  classical
  intro m k n L hdisc hlat U hU f hf p₀ hp₀ V d hm A S T C large
  have hV (x) : LatticeRational L (V x) := (OMA.hullFacts L _).1
  have hi (x) (i : Fin n) : f i x ∈ V x := (OMA.hullFacts L _).2 (mem_range_self i)
  have hle {x W} (hr : LatticeRational L W) (ha : x ∈ A W) : V x ≤ W :=
    sInf_le ⟨hr, by rintro _ ⟨i, rfl⟩; exact ha.2 i⟩
  have hord {x W} (hx : x ∈ U) (hh : V x ≤ W) : x ∈ A W := ⟨hx, fun i => hh (hi x i)⟩
  have hS : S = A (V p₀) \ (⋃ W : {W : Submodule ℝ (Fin m → ℂ) // LatticeRational L W ∧ W < V p₀}, A W.1) := by
    ext x
    constructor
    · rintro ⟨hx, he⟩
      refine ⟨hord hx he.le, ?_⟩
      intro hh
      obtain ⟨W, hW⟩ := mem_iUnion.mp hh
      have hl := hle W.property.1 hW
      rw [he] at hl
      exact W.property.2.not_ge hl
    · rintro ⟨ha, hn⟩
      refine ⟨ha.1, le_antisymm (hle (hV p₀) ha) ?_⟩
      by_contra hh
      exact hn (mem_iUnion.mpr ⟨⟨V x, hV x, lt_of_le_not_ge (hle (hV p₀) ha) hh⟩, hord ha.1 le_rfl⟩)
  let J := {W : Submodule ℝ (Fin m → ℂ) // LatticeRational L W ∧ Module.finrank ℝ W < d p₀}
  have hT : T = U \ (⋃ W : J, A W.1) := by
    ext x
    constructor
    · rintro ⟨hx, he⟩
      refine ⟨hx, ?_⟩
      intro hh
      obtain ⟨W, hW⟩ := mem_iUnion.mp hh
      have hl : d x ≤ Module.finrank ℝ W.1 := Submodule.finrank_mono (hle W.property.1 hW)
      rw [he] at hl
      exact W.property.2.not_ge hl
    · rintro ⟨hx, hn⟩
      refine ⟨hx, le_antisymm (hm x hx) ?_⟩
      by_contra! hh
      exact hn (mem_iUnion.mpr ⟨⟨V x, hV x, hh⟩, hord hx le_rfl⟩)
  let I := {W : Submodule ℝ (Fin m → ℂ) // LatticeRational L W ∧ p₀ ∉ A W}
  let R := {W : Submodule ℝ (Fin m → ℂ) // LatticeRational L W}
  have hR : Countable R := OMA.ratCountable L
  have hIc : Countable I := Function.Injective.countable
    (f := fun W : I => (⟨W.1, W.property.1⟩ : R))
    (fun _ _ h => Subtype.ext (congrArg (fun z : R => z.val) h))
  have hJc : Countable J := Function.Injective.countable
    (f := fun W : J => (⟨W.1, W.property.1⟩ : R))
    (fun _ _ h => Subtype.ext (congrArg (fun z : R => z.val) h))
  have hCU : C ⊆ U := connectedComponentIn_subset _ _
  have hCo : IsOpen C := hU.connectedComponentIn
  have hpC : p₀ ∈ C := mem_connectedComponentIn hp₀
  have hCc : IsPreconnected C := isPreconnected_connectedComponentIn
  have hcl (W) : IsClosed (Subtype.val (p := (· ∈ C)) ⁻¹' A W) := OMA.hitsClosed hCU hf W
  have hz (W) (h : p₀ ∉ A W) : volume (C ∩ A W) = 0 := by
    apply OMA.hitsNull hCU hCo hCc hf hpC
    by_contra! hh
    exact h ⟨hp₀, hh⟩
  refine ⟨hS, hT, ?_, ?_⟩
  · apply OMA.largeAvoid hCo (fun W : I => A W.1) (fun W => hcl W.1) (fun W => hz W.1 W.property.2)
    intro x hx
    constructor
    · rintro ⟨_, he⟩ hu
      obtain ⟨W, hW⟩ := mem_iUnion.mp hu
      have hl := hle W.property.1 hW
      rw [he] at hl
      exact W.property.2 (hord hp₀ hl)
    · intro hn
      have ha : p₀ ∈ A (V x) := by
        by_contra hh
        exact hn (mem_iUnion.mpr ⟨⟨V x, hV x, hh⟩, hord (hCU hx) le_rfl⟩)
      exact ⟨hCU hx, (Submodule.eq_of_le_of_finrank_le (hle (hV x) ha) (hm x (hCU hx))).symm⟩
  · apply OMA.largeAvoid hCo (fun W : J => A W.1) (fun W => hcl W.1) (fun W => hz W.1 ?_)
    · intro x hx
      rw [hT]
      exact and_iff_right (hCU hx)
    · intro ha
      exact W.property.2.not_ge (Submodule.finrank_mono (hle W.property.1 ha))
