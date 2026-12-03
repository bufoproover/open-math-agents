import OMAStatements.S_mo_302412

open Set Filter Topology MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace

lemma OMA.mo302412_clopen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {W : Set G}
    (hW : IsOpen W) (hc : connectedComponent (1 : G) ⊆ W) :
    ∃ U : OpenSubgroup G, U.toSubgroup.Normal ∧ (U : Set G) ⊆ W := by
  classical
  let I := {s : Set G // IsClopen s ∧ (1 : G) ∈ s}
  let V : I → Set G := fun i => (i : Set G)ᶜ
  have hcov : Wᶜ ⊆ ⋃ i, V i := by
    intro g hg
    have hgc : g ∉ connectedComponent (1 : G) := fun h => hg (hc h)
    rw [connectedComponent_eq_iInter_isClopen] at hgc
    simpa only [mem_iInter, not_forall, mem_iUnion, V, mem_compl_iff] using hgc
  obtain ⟨t, ht⟩ := hW.isClosed_compl.isCompact.elim_finite_subcover V
    (fun i => i.prop.1.isClosed.isOpen_compl) hcov
  have hopen : IsClopen (⋂ i ∈ t, (i : I).val) := isClopen_biInter_finset fun i _ => i.prop.1
  have hone : (1 : G) ∈ ⋂ i ∈ t, (i : I).val := by simp [fun i : I => i.prop.2]
  obtain ⟨U, hU⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one hopen hone
  refine ⟨U.toOpenSubgroup, inferInstance, hU.trans ?_⟩
  intro g hg
  by_contra hh
  have := ht hh
  simp only [mem_iUnion, V, mem_compl_iff] at this
  obtain ⟨i, hi, hgi⟩ := this
  exact hgi (mem_iInter₂.mp hg i hi)

lemma OMA.mo302412_fd {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (R : G → E →ₗ[ℝ] E) (Rone : ∀ w, R 1 w = w)
    (Rmul : ∀ a b w, R (a * b) w = R a (R b w))
    (w : E) (L : E →ₗ[ℝ] ℝ) {W : Set G} (ho : IsOpen W) (h1 : 1 ∈ W)
    (h : ∀ g ∈ W, L (R g w) = 0) {a : G} (ha : a ∈ connectedComponent (1 : G)) :
    L (R a w) = 0 := by
  classical
  let P : Set G → Submodule ℝ E := fun V => Submodule.span ℝ ((fun g => R g w) '' V)
  let p : ℕ → Prop := fun n => ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧ V ⊆ W ∧ Module.finrank ℝ (P V) = n
  have hp : ∃ n, p n := ⟨_, W, ho, h1, Subset.rfl, rfl⟩
  obtain ⟨V, hVo, hV1, hVW, hfin⟩ := Nat.find_spec hp
  have heq : ∀ {S : Set G}, IsOpen S → 1 ∈ S → S ⊆ V → P S = P V := by
    intro S hSo hS1 hSV
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (image_mono hSV))
    rw [hfin]
    exact Nat.find_min' hp ⟨S, hSo, hS1, hSV.trans hVW, rfl⟩
  have hpres : ∀ g ∈ V, ∀ z ∈ P V, R g z ∈ P V := by
    intro g hg
    let S := V ∩ (fun b => g * b) ⁻¹' V
    have hS : P S = P V := heq (hVo.inter (hVo.preimage (continuous_const.mul continuous_id)))
      ⟨hV1, by simpa using hg⟩ inter_subset_left
    have hs : P S ≤ (P V).comap (R g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b, hb, rfl⟩
      change R g (R b w) ∈ P V
      rw [← Rmul]
      exact Submodule.subset_span ⟨g * b, hb.2, rfl⟩
    rw [hS] at hs
    exact fun z hz => hs hz
  let U : Subgroup G :=
    { carrier := {g | (∀ z ∈ P V, R g z ∈ P V) ∧ (∀ z ∈ P V, R g⁻¹ z ∈ P V)}
      one_mem' := by simp [Rone]
      mul_mem' := by
        rintro b c ⟨hb, hbi⟩ ⟨hc, hci⟩
        exact ⟨fun z hz => by rw [Rmul]; exact hb _ (hc _ hz),
          fun z hz => by rw [mul_inv_rev, Rmul]; exact hci _ (hbi _ hz)⟩
      inv_mem' := by rintro g ⟨hg, hgi⟩; exact ⟨hgi, by simpa using hg⟩ }
  have hUo : IsOpen (U : Set G) := U.isOpen_of_mem_nhds (Filter.mem_of_superset
    ((hVo.inter (hVo.preimage continuous_inv)).mem_nhds ⟨hV1, by simpa using hV1⟩)
    (fun g hg => ⟨hpres _ hg.1, hpres _ hg.2⟩))
  let UU : OpenSubgroup G := ⟨U, hUo⟩
  have haU : a ∈ U := IsClopen.connectedComponent_subset ⟨UU.isClosed, hUo⟩ U.one_mem ha
  have hw : w ∈ P V := Submodule.subset_span ⟨1, hV1, Rone w⟩
  have hker : P V ≤ LinearMap.ker L := Submodule.span_le.mpr (by
    rintro _ ⟨g, hg, rfl⟩
    exact h g (hVW hg))
  exact hker (haU.1 w hw)

lemma OMA.mo302412_cov {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (R : G → E →ₗᵢ[ℝ] E) (hm : ∀ a b z, R (a * b) z = R a (R b z))
    (v : E) (hv : Continuous fun g => R g v) :
    ∃ T : E →L[ℝ] E, IsCompactOperator T ∧ T.toLinearMap.IsSymmetric ∧
      (∀ g z, T (R g z) = R g (T z)) ∧
      (∀ z, T z = 0 → ∀ g, ⟪R g v, z⟫_ℝ = 0) := by
  classical
  let μ : Measure G := Measure.haar
  let F : G → E →L[ℝ] E := fun g => rankOne ℝ (R g v) (R g v)
  let T : E →L[ℝ] E := ∫ g, F g ∂μ
  have hF : Continuous F := ((rankOne ℝ).continuous.comp hv).clm_apply hv
  have hFi : Integrable F μ := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI (z : E) : Integrable (fun g => F g z) μ :=
    (hF.clm_apply continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hT : ∀ z, T z = ∫ g, F g z ∂μ := fun z =>
    ((ContinuousLinearMap.apply ℝ E z).integral_comp_comm hFi).symm
  have hFa (g : G) (z : E) : F g z = ⟪R g v, z⟫_ℝ • R g v := rfl
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · let P := compactOperator (RingHom.id ℝ) E E
    have hc : IsClosed (P : Set (E →L[ℝ] E)) := isClosed_setOfPred_isCompactOperator
    have hj (g : G) : F g ∈ P := by
      change IsCompactOperator (rankOne ℝ (R g v) (R g v))
      rw [rankOne_def']
      exact (isCompactOperator_of_locallyCompactSpace_rng
        (ContinuousLinearMap.toSpanSingleton ℝ (R g v))).comp_clm (innerSL ℝ (R g v))
    have h : (⨍ g, F g ∂μ) ∈ P := P.convex.average_mem hc (Filter.Eventually.of_forall hj) hFi
    change (∫ g, F g ∂μ) ∈ P
    rw [← measure_smul_average μ F]
    exact P.smul_mem _ h
  · intro z w
    change ⟪T z, w⟫_ℝ = ⟪z, T w⟫_ℝ
    rw [real_inner_comm w (T z), hT, hT]
    change (innerSL ℝ w) (∫ g, F g z ∂μ) = (innerSL ℝ z) (∫ g, F g w ∂μ)
    rw [← (innerSL ℝ w).integral_comp_comm (hI z), ← (innerSL ℝ z).integral_comp_comm (hI w)]
    congr 1
    funext g
    simp only [innerSL_apply_apply, hFa, real_inner_smul_right]
    rw [real_inner_comm (R g v) w, real_inner_comm (R g v) z, mul_comm]
  · intro g z
    rw [hT, hT]
    change (∫ b, F b (R g z) ∂μ) = (R g).toContinuousLinearMap (∫ b, F b z ∂μ)
    rw [← (R g).toContinuousLinearMap.integral_comp_comm (hI z)]
    calc
      _ = ∫ b, F (g * b) (R g z) ∂μ := (integral_mul_left_eq_self (fun b => F b (R g z)) g).symm
      _ = _ := by
        congr 1
        funext b
        simp only [hFa, hm, (R g).inner_map_map, LinearIsometry.coe_toContinuousLinearMap, map_smul]
  · intro z hz g
    have heq : (∫ b, (⟪R b v, z⟫_ℝ)^2 ∂μ) = 0 := calc
      _ = (innerSL ℝ z) (T z) := by
        rw [hT, ← (innerSL ℝ z).integral_comp_comm (hI z)]
        congr 1
        funext b
        simp only [innerSL_apply_apply, hFa, real_inner_smul_right, pow_two]
        rw [real_inner_comm (R b v) z]
      _ = 0 := by simp [hz]
    have hcont : Continuous fun b => (⟪R b v, z⟫_ℝ)^2 := (hv.inner continuous_const).pow 2
    have hAE := (integral_eq_zero_iff_of_nonneg (fun b => sq_nonneg _)
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp heq
    have hzero := (hcont.ae_eq_iff_eq μ continuous_const).mp hAE
    have hh : (⟪R g v, z⟫_ℝ)^2 = 0 := congrFun hzero g
    exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hh

lemma OMA.mo302412_hilbert {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (R : G → E →ₗᵢ[ℝ] E) (h1 : ∀ z, R 1 z = z)
    (hm : ∀ a b z, R (a * b) z = R a (R b z))
    (v : E) (hv : Continuous fun g => R g v) (k : G)
    {W : Set G} (ho : IsOpen W) (hW : 1 ∈ W)
    (h : ∀ g ∈ W, R k (R g v) = R g v)
    {a : G} (ha : a ∈ connectedComponent (1 : G)) : R k (R a v) = R a v := by
  classical
  obtain ⟨T, hc, hs, hcomm, hker⟩ := OMA.mo302412_cov R hm v hv
  let P (r : ℝ) := Module.End.eigenspace T.toLinearMap r
  let d := R k (R a v) - R a v
  have hadj (g : G) (y z : E) : ⟪R g y, z⟫_ℝ = ⟪y, R g⁻¹ z⟫_ℝ := by
    rw [← (R g).inner_map_map y (R g⁻¹ z), ← hm, mul_inv_cancel, h1]
  have horth (r : ℝ) (hr : r ≠ 0) (z : E) (hz : z ∈ P r) : ⟪d, z⟫_ℝ = 0 := by
    let : FiniteDimensional ℝ (P r) := T.finite_dimensional_eigenspace hc r hr
    have hinv (g : G) (y : E) (hy : y ∈ P r) : R g y ∈ P r := by
      rw [Module.End.mem_eigenspace_iff] at hy ⊢
      change T (R g y) = r • R g y
      rw [hcomm, show T y = r • y from hy, map_smul]
    let S (g : G) : P r →ₗ[ℝ] P r := (R g).toLinearMap.restrict (fun y hy => hinv g y hy)
    have hS1 (y : P r) : S 1 y = y := Subtype.ext (h1 y)
    have hSm (g b : G) (y : P r) : S (g * b) y = S g (S b y) := Subtype.ext (hm g b y)
    let w : P r := ⟨R k⁻¹ z - z, (P r).sub_mem (hinv k⁻¹ z hz) hz⟩
    let L : P r →ₗ[ℝ] ℝ := (innerSL ℝ v).toLinearMap.comp (P r).subtype
    have heq (g : G) : L (S g⁻¹ w) = ⟪R k (R g v) - R g v, z⟫_ℝ := by
      change ⟪v, R g⁻¹ (R k⁻¹ z - z)⟫_ℝ = _
      rw [← hadj, inner_sub_left, hadj k, inner_sub_right]
    have hloc (g : G) (hg : g ∈ (fun b : G => b⁻¹) ⁻¹' W) : L (S g w) = 0 := by
      simpa only [inv_inv, h g⁻¹ hg, sub_self, inner_zero_left] using heq g⁻¹
    have hr0 := OMA.mo302412_fd S hS1 hSm w L (ho.preimage continuous_inv)
      (by simpa using hW) hloc (inv_mem_connectedComponent_one ha)
    exact (heq a).symm.trans hr0
  have hTd : T d = 0 := by
    have hperp (r : ℝ) (z : E) (hz : z ∈ P r) : ⟪T d, z⟫_ℝ = 0 := by
      have hz' : T z = r • z := Module.End.mem_eigenspace_iff.mp hz
      change ⟪T.toLinearMap d, z⟫_ℝ = 0
      rw [hs d z]
      change ⟪d, T z⟫_ℝ = 0
      rw [hz', real_inner_smul_right]
      by_cases hr : r = 0
      · simp [hr]
      · simp [horth r hr z hz]
    have hmem : T d ∈ (⨆ r, P r)ᗮ := by
      apply (Submodule.mem_orthogonal' _ _).mpr
      have hle : (⨆ r, P r) ≤ LinearMap.ker ((innerSL ℝ (T d)).toLinearMap) :=
        iSup_le fun r z hz => hperp r z hz
      exact fun z hz => hle hz
    rw [T.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs] at hmem
    simpa using hmem
  have hh : ⟪d, d⟫_ℝ = 0 := by
    change ⟪R k (R a v) - R a v, d⟫_ℝ = 0
    rw [inner_sub_left, ← hm, hker d hTd (k * a), hker d hTd a, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)

lemma OMA.mo302412_Lp {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [TopologicalSpace X] [T2Space X] [NormalSpace X] [MulAction G X] [ContinuousSMul G X]
    (x y : X) (hxy : x ≠ y) :
    ∃ (R : G → Lp ℝ 2 (Measure.haar : Measure G) →ₗᵢ[ℝ] Lp ℝ 2 (Measure.haar : Measure G))
      (F : X → Lp ℝ 2 (Measure.haar : Measure G)),
      (∀ z, R 1 z = z) ∧ (∀ a b z, R (a * b) z = R a (R b z)) ∧
      Continuous F ∧ (∀ g z, R g (F z) = F (g • z)) ∧ F x ≠ F y := by
  classical
  let μ : Measure G := Measure.haar
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  let E := Lp ℝ 2 μ
  obtain ⟨f, hfx, hfy, _⟩ := exists_continuous_zero_one_of_isClosed (X := X)
    (s := {x}) (t := {y}) isClosed_singleton isClosed_singleton (disjoint_singleton.mpr hxy)
  let φ (z : X) : C(G, ℝ) := ⟨fun g => f (g⁻¹ • z), f.continuous.comp (continuous_inv.smul continuous_const)⟩
  let F : X → E := fun z => ContinuousMap.toLp (𝕜 := ℝ) 2 μ (φ z)
  let mp (g : G) : MeasurePreserving (fun a => g⁻¹ * a) μ μ := measurePreserving_mul_left μ _
  let R (g : G) : E →ₗᵢ[ℝ] E := Lp.compMeasurePreservingₗᵢ ℝ _ (mp g)
  refine ⟨R, F, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    change Lp.compMeasurePreserving _ _ z = z
    have h : (fun a : G => (1 : G)⁻¹ * a) = id := by ext a; simp
    convert Lp.compMeasurePreserving_id_apply z using 2
    congr 1
  · intro a b z
    change Lp.compMeasurePreserving _ _ z = Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ z)
    rw [← Lp.compMeasurePreserving_comp_apply]
    have h : (fun c : G => (a * b)⁻¹ * c) = (fun c => b⁻¹ * c) ∘ (fun c => a⁻¹ * c) := by
      funext c
      simp [mul_assoc]
    congr 2
  · have hφ : Continuous φ := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact f.continuous.comp ((continuous_snd.inv).smul continuous_fst)
    exact (ContinuousMap.toLp (𝕜 := ℝ) 2 μ).continuous.comp hφ
  · intro g z
    have hmem (b : X) : MemLp (⇑(φ b)) 2 μ := ContinuousMap.memLp μ ℝ (φ b)
    change Lp.compMeasurePreserving _ _ ((hmem z).toLp _) = (hmem (g • z)).toLp _
    rw [Lp.toLp_compMeasurePreserving]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun a => ?_)
    change f ((g⁻¹ * a)⁻¹ • z) = f (a⁻¹ • g • z)
    simp [mul_smul]
  · intro heq
    have h := congrArg (fun (c : C(G, ℝ)) => c 1) ((ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μ) heq)
    simp [φ, hfx (mem_singleton x), hfy (mem_singleton y)] at h

lemma OMA.mo302412_extend {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [TopologicalSpace X] [T2Space X] [NormalSpace X] [MulAction G X] [ContinuousSMul G X]
    (x : X) (k : G) {W : Set G} (ho : IsOpen W) (h1 : 1 ∈ W)
    (h : ∀ g ∈ W, k • (g • x) = g • x)
    {a : G} (ha : a ∈ connectedComponent (1 : G)) : k • (a • x) = a • x := by
  classical
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  by_contra hn
  obtain ⟨R, F, hR1, hRm, hFc, hF, hne⟩ := OMA.mo302412_Lp (G := G) _ _ hn
  have hf : Continuous fun g : G => R g (F x) := by
    simp only [hF]
    exact hFc.comp ((continuous_id : Continuous (fun g : G => g)).smul continuous_const)
  have hfix (g : G) (hg : g ∈ W) : R k (R g (F x)) = R g (F x) := by
    simp only [hF, h g hg]
  apply hne
  simpa only [hF] using OMA.mo302412_hilbert R hR1 hRm (F x) hf k ho h1 hfix ha

theorem OMA.solution : type_of% @OMA.S_mo_302412.main := by
  intro G _ _ _ _ _ _ H hH _ K _ _
  constructor
  · rintro ⟨x, hx⟩
    have : IsClosed (H : Set G) := hH
    let A := MulAction.fixedPoints (↥K) (G ⧸ H)
    let I := interior A
    have hstable (y : G ⧸ H) (hy : y ∈ I) (a : G) (ha : a ∈ connectedComponent (1 : G)) :
        a • y ∈ A := by
      intro k
      let W := (fun g : G => g • y) ⁻¹' I
      have hW : IsOpen W := isOpen_interior.preimage (continuous_id.smul continuous_const)
      have hone : (1 : G) ∈ W := by simpa [W] using hy
      change (k : G) • (a • y) = a • y
      exact OMA.mo302412_extend y (k : G) hW hone
        (fun g hg => (interior_subset (s := A) hg : g • y ∈ A) k) ha
    let W := (fun g : G => g • x) ⁻¹' I
    have ho : IsOpen W := isOpen_interior.preimage (continuous_id.smul continuous_const)
    have hsub : connectedComponent (1 : G) ⊆ W := by
      intro a ha
      change a • x ∈ interior A
      apply mem_interior_iff_mem_nhds.mpr
      refine Filter.mem_of_superset (((Homeomorph.smul (α := G ⧸ H) a).isOpenMap I isOpen_interior).mem_nhds ?_) ?_
      · exact ⟨x, hx, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact hstable y hy a ha
    obtain ⟨U, hU, hUS⟩ := OMA.mo302412_clopen ho hsub
    refine ⟨U, x, hU, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact interior_subset (hUS g.property)
  · rintro ⟨U, x, _, h⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    let f : G → G ⧸ H := fun a => ((a * g : G) : G ⧸ H)
    have ho : IsOpenMap f := QuotientGroup.isOpenMap_coe.comp (Homeomorph.mulRight g).isOpenMap
    refine ⟨(g : G ⧸ H), mem_interior_iff_mem_nhds.mpr ?_⟩
    apply Filter.mem_of_superset ((ho _ U.isOpen).mem_nhds ?_) ?_
    · exact ⟨1, U.one_mem, by simp [f]⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact h ⟨⟨a, ha⟩, rfl⟩
