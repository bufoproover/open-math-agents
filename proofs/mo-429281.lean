import OMAStatements.S_mo_429281

open Manifold Set Topology Function OMA.S_mo_429281
open scoped ContDiff

namespace OMA.LevelProof
universe u v
abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)
noncomputable def center (k : ℕ) : UnitBall k := ⟨0, Metric.mem_ball_self zero_lt_one⟩
lemma ballConn (k : ℕ) : ConnectedSpace (UnitBall k) :=
  isConnected_iff_connectedSpace.mp ((convex_ball (0 : E k) 1).isConnected ⟨0, Metric.mem_ball_self zero_lt_one⟩)

section Local
variable {k n : ℕ} {P N M : Type*}
  [TopologicalSpace P] [ChartedSpace (E k) P] [IsManifold (𝓡 k) ∞ P]
  [TopologicalSpace N] [ChartedSpace (E k) N]
  [TopologicalSpace M] [ChartedSpace (E n) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : N → M} {g : P → M} {x : N}

lemma written (h : IsImmersionAtOfComplement F (𝓡 k) (𝓡 n) ∞ f x) :
    ∀ y ∈ h.domChart.source, h.codChart (f y) = h.equiv (h.domChart y, 0) := by
  intro y hy
  have hh := h.writtenInCharts (show h.domChart y ∈ (h.domChart.extend (𝓡 k)).target by
    simpa using h.domChart.map_source hy)
  change h.codChart (f (h.domChart.symm (h.domChart y))) = _ at hh
  rwa [h.domChart.left_inv hy] at hh

lemma transfer (e : OpenPartialHomeomorph P N) {p : P} (hp : p ∈ e.source)
    (he : ContMDiffOn (𝓡 k) (𝓡 k) ∞ e e.source)
    (hes : ContMDiffOn (𝓡 k) (𝓡 k) ∞ e.symm e.target)
    (hg : EqOn g (f ∘ e) e.source)
    (h : IsImmersionAtOfComplement F (𝓡 k) (𝓡 n) ∞ f (e p)) :
    IsImmersionAtOfComplement F (𝓡 k) (𝓡 n) ∞ g p := by
  let d := e.trans h.domChart
  have hd : p ∈ d.source := ⟨hp, h.mem_domChart_source⟩
  have hdsm : d ∈ IsManifold.maximalAtlas (𝓡 k) ∞ P := by
    apply d.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).comp
        (he.mono fun _ hy => hy.1) (fun _ hy => hy.2)
    · exact hes.comp ((contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mono
        fun _ hy => hy.1) (fun _ hy => hy.2)
  have hmaps : d.source ⊆ g ⁻¹' h.codChart.source := by
    intro y hy
    change g y ∈ h.codChart.source
    rw [hg hy.1]
    exact h.source_subset_preimage_source hy.2
  refine IsImmersionAtOfComplement.mk_of_charts h.equiv d h.codChart hd
    (hmaps hd) hdsm h.codChart_mem_maximalAtlas hmaps ?_
  intro y hy
  have hy' : y ∈ d.target := by simpa using hy
  have hz : h.domChart.symm y ∈ e.target := hy'.2
  have hn := h.writtenInCharts (show y ∈ (h.domChart.extend (𝓡 k)).target by simpa using hy'.1)
  change h.codChart (g (e.symm (h.domChart.symm y))) = _
  change h.codChart (f (h.domChart.symm y)) = _ at hn
  rw [hg (e.map_target hz), comp_apply, e.right_inv hz]
  exact hn

lemma preDiff (e : Diffeomorph (𝓡 k) (𝓡 k) P N ∞)
    (hf : IsImmersion (𝓡 k) (𝓡 n) ∞ f) : IsImmersion (𝓡 k) (𝓡 n) ∞ (f ∘ e) := by
  obtain ⟨F, iF, iFS, h⟩ := hf
  exact ⟨F, iF, iFS, fun p => transfer e.toHomeomorph.toOpenPartialHomeomorph (by simp)
    e.contMDiff.contMDiffOn e.symm.contMDiff.contMDiffOn (fun _ _ => rfl) (h (e p))⟩

lemma patch (h : IsImmersionAtOfComplement F (𝓡 k) (𝓡 n) ∞ f x) :
    ∃ b : UnitBall k → N, IsOpenEmbedding b ∧ x ∈ range b ∧
      IsSmoothEmbedding (𝓡 k) (𝓡 n) ∞ (f ∘ b) := by
  classical
  have : Nonempty (UnitBall k) := ⟨center k⟩
  let d := h.domChart
  have hx : d x ∈ d.target := d.map_source h.mem_domChart_source
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp d.open_target _ hx
  let A : E k ≃ₜ E k := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addRight (d x))
  have ha (y : E k) : A y = r • y + d x := rfl
  have has (y : E k) : A.symm y = r⁻¹ • (y - d x) := rfl
  let a : UnitBall k → E k := A ∘ Subtype.val
  have hae : IsOpenEmbedding a := A.isOpenEmbedding.comp (UnitBall k).isOpenEmbedding'
  let c := hae.toOpenPartialHomeomorph a
  have hcs : c.source = univ := hae.toOpenPartialHomeomorph_source a
  have hasub (z : UnitBall k) : a z ∈ d.target := by
    apply hrsub
    change dist (A z.val) (d x) < r
    rw [ha, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    apply mul_lt_of_lt_one_right hr
    have hz : dist z.val 0 < 1 := z.property
    rwa [dist_zero_right] at hz
  let b : UnitBall k → N := d.symm ∘ a
  have thea : IsOpenEmbedding (Set.codRestrict a d.target hasub) := by
    refine ⟨hae.isEmbedding.codRestrict _ _, ?_⟩
    rw [Set.range_codRestrict]
    exact hae.isOpen_range.preimage continuous_subtype_val
  have hbe : IsOpenEmbedding b := d.symm.isOpenEmbedding_restrict.comp thea
  have hb (z : UnitBall k) : b z ∈ d.source := d.map_target (hasub z)
  have hda (z : UnitBall k) : d (b z) = a z := d.right_inv (hasub z)
  have hcam : c ∈ IsManifold.maximalAtlas (𝓡 k) ∞ (UnitBall k) := by
    apply c.mem_maximalAtlas_of_contMDiffOn
    · apply ContMDiff.contMDiffOn
      have hs : ContDiff ℝ ∞ (fun y : E k => r • y + d x) := by fun_prop
      exact hs.contMDiff.comp contMDiff_subtype_val
    · intro z hz
      apply (ContMDiffWithinAt.subtypeVal_comp_iff (UnitBall k) c.symm c.target z).mp
      have hs : ContDiff ℝ ∞ (fun y : E k => r⁻¹ • (y - d x)) := by fun_prop
      apply (hs.contMDiff.contMDiffOn.congr ?_) z hz
      intro y hy
      change (c.symm y).val = _
      rw [← has, ← A.symm_apply_apply (c.symm y).val]
      exact congrArg A.symm (show A (c.symm y).val = y from c.right_inv hy)
  have himm : IsImmersionOfComplement F (𝓡 k) (𝓡 n) ∞ (f ∘ b) := by
    intro z
    have hz : z ∈ c.source := by simp [hcs]
    refine IsImmersionAtOfComplement.mk_of_charts h.equiv c h.codChart hz
      (h.source_subset_preimage_source (hb z)) hcam h.codChart_mem_maximalAtlas
      (fun w _ => h.source_subset_preimage_source (hb w)) ?_
    intro y hy
    have hy' : y ∈ c.target := by simpa using hy
    change h.codChart (f (b (c.symm y))) = h.equiv (y, 0)
    rw [written h _ (hb _), hda]
    exact congrArg (fun t => h.equiv (t, 0)) (c.right_inv hy')
  refine ⟨b, hbe, ⟨center k, ?_⟩, ⟨himm.isImmersion, ?_⟩⟩
  · change d.symm (A 0) = x
    simpa [ha] using d.left_inv h.mem_domChart_source
  · have hEq (z : UnitBall k) : h.codChart (f (b z)) = h.equiv (a z, 0) := by rw [written h _ (hb _), hda]
    have hap : IsEmbedding (fun z : UnitBall k => (a z, (0 : F))) :=
      IsEmbedding.of_comp (hae.continuous.prodMk continuous_const) continuous_fst hae.isEmbedding
    have he : IsEmbedding (fun z : UnitBall k => h.equiv (a z, 0)) := h.equiv.toHomeomorph.isEmbedding.comp hap
    let cod := h.codChart.source.domRestrict h.codChart
    let g : UnitBall k → h.codChart.source := fun z => ⟨f (b z), h.source_subset_preimage_source (hb z)⟩
    have hg : Continuous g := (himm.isImmersion.contMDiff.continuous).subtype_mk _
    have hcg : IsEmbedding (cod ∘ g) := by convert he using 1; exact funext hEq
    exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp hg h.codChart.isOpenEmbedding_restrict.continuous hcg)

lemma thin (hkn : k < n) (h : IsImmersionAtOfComplement F (𝓡 k) (𝓡 n) ∞ f x) :
    IsNowhereDense (f '' h.domChart.source) := by
  let L : E k →ₗ[ℝ] E n := h.equiv.toLinearMap.comp (LinearMap.inl ℝ (E k) F)
  let p := LinearMap.range L
  have hL : Injective L := h.equiv.injective.comp (LinearMap.inl_injective ..)
  have hdim : Module.finrank ℝ p = k := by
    rw [LinearMap.finrank_range_of_inj hL]
    simp [E]
  have hnot : p ≠ ⊤ := by
    intro hp
    rw [hp, finrank_top] at hdim
    simp [E] at hdim
    omega
  have hp : IsClosed (p : Set (E n)) := p.closed_of_finiteDimensional
  have hpe : interior (p : Set (E n)) = ∅ := by
    by_contra hf
    exact hnot (p.eq_top_of_nonempty_interior' (nonempty_iff_ne_empty.mpr hf))
  let T := f '' h.domChart.source
  let c := h.codChart
  have hTc : T ⊆ c.source := fun z ⟨y, hy, hz⟩ => hz ▸ h.source_subset_preimage_source hy
  have hTp : MapsTo c T p := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨h.domChart y, (written h y hy).symm⟩
  change interior (closure T) = ∅
  by_contra hh
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hh
  obtain ⟨z, hzO, hzT⟩ := mem_closure_iff.mp (interior_subset hy) _ isOpen_interior hy
  let U := interior (closure T) ∩ c.source
  have hU : IsOpen U := isOpen_interior.inter c.open_source
  have hUz : z ∈ U := ⟨hzO, hTc hzT⟩
  have himg : c '' U ⊆ p := by
    rintro _ ⟨w, hwU, rfl⟩
    have H : ContinuousWithinAt c T w := (c.continuousOn w hwU.2).mono hTc
    have hz := H.mem_closure (interior_subset hwU.1) hTp
    rwa [hp.closure_eq] at hz
  have hi : c '' U ⊆ interior (p : Set (E n)) := interior_maximal himg
    (c.isOpen_image_of_subset_source hU inter_subset_right)
  have hbad := hi (mem_image_of_mem c hUz)
  simp [hpe] at hbad
end Local

lemma countCover {N : Type*} [TopologicalSpace N] {U : N → Set N} [Nonempty N] [SecondCountableTopology N]
    (ho : ∀ x, IsOpen (U x)) (hm : ∀ x, x ∈ U x) : ∃ a : ℕ → N, (⋃ i, U (a i)) = univ := by
  classical
  obtain ⟨t, ht, h⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  have hun : (⋃ i, U i) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x, hm x⟩
  have htne : Nonempty t := by
    have hx : Classical.arbitrary N ∈ ⋃ i ∈ t, U i := by rw [h, hun]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨⟨i, (mem_iUnion.mp hi).1⟩⟩
  have : Countable t := ht
  obtain ⟨a, ha⟩ := exists_surjective_nat t
  refine ⟨fun i => (a i).val, eq_univ_of_forall fun x => ?_⟩
  have hx : x ∈ ⋃ i ∈ t, U i := by rw [h, hun]; trivial
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨hit, hxi⟩ := mem_iUnion.mp hi
  obtain ⟨j, hj⟩ := ha ⟨i, hit⟩
  exact mem_iUnion.mpr ⟨j, by simpa only [hj] using hxi⟩

lemma rangeUnion {ι N M : Type*} (f : N → M) (U : ι → Set N) (h : (⋃ i, U i) = univ) :
    (⋃ i, f '' U i) = range f := by rw [← image_iUnion, h, image_univ]

lemma baireEmpty {M : Type*} [TopologicalSpace M] [BaireSpace M] (s : ℕ → Set M)
    (hn : ∀ i, IsNowhereDense (s i)) : interior (⋃ i, s i) = ∅ := by
  have hd (i : ℕ) : Dense (closure (s i))ᶜ := interior_eq_empty_iff_dense_compl.mp (hn i)
  have h := BaireSpace.baire_property (fun i => (closure (s i))ᶜ) (fun _ => isClosed_closure.isOpen_compl) hd
  rw [← compl_iUnion] at h
  rw [← interior_eq_empty_iff_dense_compl] at h
  exact eq_empty_of_subset_empty ((interior_mono (iUnion_mono fun i => subset_closure)).trans h.le)

section M
variable {n k : ℕ} {M : Type v} [TopologicalSpace M] [ChartedSpace (E n) M] {S : Set M}

lemma cover (hne : S.Nonempty) (h : HasSource.{u,v} n k S) : CountableDiskCover n k S := by
  classical
  obtain ⟨N, t, a, h2, hsc, hm, f, hf, hr⟩ := h
  let _ : TopologicalSpace N := t
  let _ : ChartedSpace (E k) N := a
  have : Nonempty N := by obtain ⟨_, ⟨y, rfl⟩⟩ := hr ▸ hne; exact ⟨y⟩
  choose b hbo hbx hb using fun x => patch (hf.isImmersionAt x).isImmersionAtOfComplement_complement
  obtain ⟨a', ha⟩ := countCover (fun x => (hbo x).isOpen_range) hbx
  refine ⟨fun i => f ∘ b (a' i), fun i => hb (a' i), ?_⟩
  simpa only [range_comp, hr] using rangeUnion f (fun i => range (b (a' i))) ha

lemma emptyInterior [T2Space M] (hne : S.Nonempty) (hkn : k < n) (h : HasSource.{u,v} n k S) : interior S = ∅ := by
  classical
  obtain ⟨N, t, a, h2, hsc, hm, f, hf, hr⟩ := h
  let _ : TopologicalSpace N := t
  let _ : ChartedSpace (E k) N := a
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E n) M
  have : Nonempty N := by obtain ⟨_, ⟨y, rfl⟩⟩ := hr ▸ hne; exact ⟨y⟩
  let b := fun x => (hf.isImmersionAt x).isImmersionAtOfComplement_complement
  obtain ⟨a', ha⟩ := countCover (fun x => (b x).domChart.open_source) (fun x => (b x).mem_domChart_source)
  rw [← hr, ← rangeUnion f _ ha]
  exact baireEmpty _ (fun i => thin hkn (b (a' i)))
end M

section Same
variable {k : ℕ} {A B C : Type*} [TopologicalSpace A] [ChartedSpace (E k) A]
  [TopologicalSpace B] [ChartedSpace (E k) B] [TopologicalSpace C] [ChartedSpace (E k) C]

lemma smoothPartial {j : A → B} (ho : IsOpenEmbedding j) [Nonempty A]
    (hj : IsImmersion (𝓡 k) (𝓡 k) ∞ j) :
    ContMDiffOn (𝓡 k) (𝓡 k) ∞ (ho.toOpenPartialHomeomorph j).symm (range j) := by
  let e := ho.toOpenPartialHomeomorph j
  have ht : e.target = range j := ho.toOpenPartialHomeomorph_target j
  rw [← ht]
  intro y hy
  have hh : IsImmersionAt (𝓡 k) (𝓡 k) ∞ j (e.symm y) := hj.isImmersionAt _
  apply ContMDiffAt.contMDiffWithinAt
  apply (ContMDiffAt.iff_comp_isImmersionAt hh).mpr
  refine ⟨(e.continuousOn_symm y hy).continuousAt (e.open_target.mem_nhds hy), ?_⟩
  apply contMDiffAt_id.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hy] with z hz
  exact e.right_inv hz

lemma localSmooth {j : A → B} (ho : IsOpenEmbedding j) (hj : IsImmersion (𝓡 k) (𝓡 k) ∞ j)
    {g : B → C} {x : A} (hg : ContMDiffAt (𝓡 k) (𝓡 k) ∞ (g ∘ j) x) :
    ContMDiffAt (𝓡 k) (𝓡 k) ∞ g (j x) := by
  have : Nonempty A := ⟨x⟩
  let e := ho.toOpenPartialHomeomorph j
  have ht : e.target = range j := ho.toOpenPartialHomeomorph_target j
  have hy : j x ∈ e.target := ht ▸ mem_range_self x
  have hx : e.symm (j x) = x := ho.toOpenPartialHomeomorph_left_inv j
  have hs := smoothPartial ho hj (j x) (mem_range_self x)
  have hs' := hs.contMDiffAt (ho.isOpen_range.mem_nhds (mem_range_self x))
  have hc := (show ContMDiffAt (𝓡 k) (𝓡 k) ∞ (g ∘ j) (e.symm (j x)) from hx.symm ▸ hg).comp _ hs'
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hy] with z hz
  exact congrArg g (e.right_inv hz).symm

lemma matchDiff {B' : Type*} [TopologicalSpace B'] [ChartedSpace (E k) B']
    {j : A → B'} {i : C → B} (d : Diffeomorph (𝓡 k) (𝓡 k) B' B ∞)
    (ho : IsOpenEmbedding j) (hi : IsOpenEmbedding i)
    (hj : IsImmersion (𝓡 k) (𝓡 k) ∞ j) (him : IsImmersion (𝓡 k) (𝓡 k) ∞ i)
    (hr : range (d ∘ j) = range i) : Nonempty (Diffeomorph (𝓡 k) (𝓡 k) A C ∞) := by
  let ej := (d.toHomeomorph.isEmbedding.comp ho.isEmbedding).toHomeomorph
  let ei := hi.isEmbedding.toHomeomorph
  let e : A ≃ₜ C := ej.trans ((Homeomorph.setCongr hr).trans ei.symm)
  have he (x : A) : i (e x) = d (j x) := by
    have h := ei.apply_symm_apply (Homeomorph.setCongr hr (ej x))
    exact congrArg Subtype.val h
  have hes (x : C) : j (e.symm x) = d.symm (i x) := by
    rw [← e.apply_symm_apply x, he, d.symm_apply_apply]
    rw [e.apply_symm_apply]
  refine ⟨{ toEquiv := e.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }⟩
  · change ContMDiff (𝓡 k) (𝓡 k) ∞ e
    apply (ContMDiff.iff_comp_isImmersion him).mpr
    exact ⟨e.continuous, by simpa only [Function.comp_def, he] using d.contMDiff.comp hj.contMDiff⟩
  · change ContMDiff (𝓡 k) (𝓡 k) ∞ e.symm
    apply (ContMDiff.iff_comp_isImmersion hj).mpr
    exact ⟨e.symm.continuous, by simpa only [Function.comp_def, hes] using d.symm.contMDiff.comp him.contMDiff⟩
end Same

lemma localImm {k n : ℕ} {A B M : Type*} [TopologicalSpace A] [ChartedSpace (E k) A]
    [TopologicalSpace B] [ChartedSpace (E k) B] [IsManifold (𝓡 k) ∞ B]
    [TopologicalSpace M] [ChartedSpace (E n) M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : A → B} (ho : IsOpenEmbedding j) (him : IsImmersion (𝓡 k) (𝓡 k) ∞ j)
    {g : B → M} {x : A} (hg : IsImmersionAtOfComplement F (𝓡 k) (𝓡 n) ∞ (g ∘ j) x) :
    IsImmersionAtOfComplement F (𝓡 k) (𝓡 n) ∞ g (j x) := by
  have : Nonempty A := ⟨x⟩
  let e := ho.toOpenPartialHomeomorph j
  have ht : e.target = range j := ho.toOpenPartialHomeomorph_target j
  have hy : j x ∈ e.target := ht ▸ mem_range_self x
  have hx : e.symm (j x) = x := ho.toOpenPartialHomeomorph_left_inv j
  have hs : ContMDiffOn (𝓡 k) (𝓡 k) ∞ e.symm e.target := by
    rw [ht]
    exact smoothPartial ho him
  refine transfer (f := g ∘ j) e.symm hy hs him.contMDiff.contMDiffOn ?_ ?_
  · intro y hy
    exact congrArg g (e.right_inv hy).symm
  · simpa only [hx] using hg

lemma preOpen {k n : ℕ} {N M : Type*} [TopologicalSpace N] [ChartedSpace (E k) N] [IsManifold (𝓡 k) ∞ N]
    [TopologicalSpace M] [ChartedSpace (E n) M] (U : TopologicalSpace.Opens N) {f : N → M}
    (hf : IsImmersion (𝓡 k) (𝓡 n) ∞ f) : IsImmersion (𝓡 k) (𝓡 n) ∞ (f ∘ (Subtype.val : U → N)) := by
  obtain ⟨F, iF, iFS, h⟩ := hf
  refine ⟨F, iF, iFS, fun x => ?_⟩
  have : Nonempty U := ⟨x⟩
  let o := U.isOpenEmbedding'
  let j : U → N := Subtype.val
  let e := o.toOpenPartialHomeomorph j
  have hm : IsImmersion (𝓡 k) (𝓡 k) ∞ j := IsImmersion.of_opens U
  refine transfer e (by simp [e, IsOpenEmbedding.toOpenPartialHomeomorph_source])
    hm.contMDiff.contMDiffOn ?_ (fun _ _ => rfl) (h x.val)
  rw [show e.target = range j from o.toOpenPartialHomeomorph_target j]
  exact smoothPartial o hm

lemma common {k n : ℕ} {A B M : Type*} [TopologicalSpace A] [ChartedSpace (E k) A]
    [TopologicalSpace B] [ChartedSpace (E k) B] [TopologicalSpace M] [ChartedSpace (E n) M]
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : A → M} {g : B → M} {x : A} {y : B}
    (h : IsImmersionAtOfComplement F (𝓡 k) (𝓡 n) ∞ f x)
    (j : IsImmersionAtOfComplement G (𝓡 k) (𝓡 n) ∞ g y) : Nonempty (F ≃L[ℝ] G) := by
  have finF : FiniteDimensional ℝ F := FiniteDimensional.of_injective
    (h.equiv.toLinearMap.comp (LinearMap.inr ℝ (E k) F)) (h.equiv.injective.comp (LinearMap.inr_injective ..))
  have finG : FiniteDimensional ℝ G := FiniteDimensional.of_injective
    (j.equiv.toLinearMap.comp (LinearMap.inr ℝ (E k) G)) (j.equiv.injective.comp (LinearMap.inr_injective ..))
  have hF := h.equiv.toLinearEquiv.finrank_eq
  have hG := j.equiv.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at hF hG
  have hh : Module.finrank ℝ F = Module.finrank ℝ G := by omega
  exact ⟨(LinearEquiv.ofFinrankEq _ _ hh).toContinuousLinearEquiv⟩

lemma sumImm {k n : ℕ} {A B M : Type*} [TopologicalSpace A] [ChartedSpace (E k) A] [IsManifold (𝓡 k) ∞ A]
    [TopologicalSpace B] [ChartedSpace (E k) B] [IsManifold (𝓡 k) ∞ B] [Nonempty B]
    [TopologicalSpace M] [ChartedSpace (E n) M] {f : A → M} {g : B → M}
    (hf : IsImmersion (𝓡 k) (𝓡 n) ∞ f) (hg : IsImmersion (𝓡 k) (𝓡 n) ∞ g) :
    IsImmersion (𝓡 k) (𝓡 n) ∞ (Sum.elim f g) := by
  obtain ⟨F, iF, iFS, h⟩ := hg
  refine ⟨F, iF, iFS, fun x => ?_⟩
  cases x with
  | inl x =>
    have j := (hf.isImmersionAt x).isImmersionAtOfComplement_complement
    obtain ⟨e⟩ := common j (h (Classical.arbitrary B))
    exact localImm IsOpenEmbedding.inl IsImmersionOfComplement.sumInl.isImmersion (j.trans_F e)
  | inr y => exact localImm IsOpenEmbedding.inr IsImmersionOfComplement.sumInr.isImmersion (h y)

noncomputable abbrev sigChart {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)]
    {k : ℕ} [∀ i, ChartedSpace (E k) (A i)] : ChartedSpace (E k) (Sigma A) where
  atlas := {e | ∃ i, ∃ c ∈ atlas (E k) (A i), e = c.lift_openEmbedding (IsOpenEmbedding.sigmaMk (i := i))}
  chartAt x := (chartAt (E k) x.2).lift_openEmbedding (IsOpenEmbedding.sigmaMk (i := x.1))
  mem_chart_source x := by
    rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨x.2, mem_chart_source _ _, by cases x; rfl⟩
  chart_mem_atlas x := ⟨x.1, _, chart_mem_atlas _ _, rfl⟩

lemma sigMax {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)] {k : ℕ}
    [∀ i, ChartedSpace (E k) (A i)] {i : ι} {c : OpenPartialHomeomorph (A i) (E k)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 k) ∞ (A i)) :
    letI := sigChart (A := A) (k := k)
    c.lift_openEmbedding (IsOpenEmbedding.sigmaMk (i := i)) ∈ IsManifold.maximalAtlas (𝓡 k) ∞ (Sigma A) := by
  classical
  let := sigChart (A := A) (k := k)
  intro e he
  change ∃ j, ∃ d ∈ atlas (E k) (A j), e = d.lift_openEmbedding (IsOpenEmbedding.sigmaMk (i := j)) at he
  obtain ⟨j, d, hd, rfl⟩ := he
  by_cases h : i = j
  · subst j
    simpa only [OpenPartialHomeomorph.lift_openEmbedding_trans] using hc d hd
  · constructor <;> apply StructureGroupoid.locality <;> intro z hz <;>
      exfalso <;> rw [OpenPartialHomeomorph.trans_source] at hz <;>
      simp only [OpenPartialHomeomorph.lift_openEmbedding_source, mem_inter_iff, mem_preimage, mem_image] at hz
    · obtain ⟨_, a, _, he⟩ := hz
      have hh : ((c.lift_openEmbedding (IsOpenEmbedding.sigmaMk (i := i))).symm z).1 = i := rfl
      exact h (hh.symm.trans (congrArg Sigma.fst he).symm)
    · obtain ⟨_, a, _, he⟩ := hz
      have hh : ((d.lift_openEmbedding (IsOpenEmbedding.sigmaMk (i := j))).symm z).1 = j := rfl
      exact h ((congrArg Sigma.fst he).trans hh)

lemma sigManifold {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)] {k : ℕ}
    [∀ i, ChartedSpace (E k) (A i)] [∀ i, IsManifold (𝓡 k) ∞ (A i)] :
    letI := sigChart (A := A) (k := k)
    IsManifold (𝓡 k) ∞ (Sigma A) := by
  let := sigChart (A := A) (k := k)
  have : HasGroupoid (Sigma A) (contDiffGroupoid ∞ (𝓡 k)) := by
    constructor
    intro e d he hd
    change ∃ i, ∃ c ∈ atlas (E k) (A i), e = c.lift_openEmbedding (IsOpenEmbedding.sigmaMk (i := i)) at he
    obtain ⟨i, c, hc, rfl⟩ := he
    exact (sigMax (IsManifold.subset_maximalAtlas hc) d hd).1
  exact IsManifold.mk' _ _ _

lemma sigInc {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)] {k : ℕ}
    [∀ i, ChartedSpace (E k) (A i)] [∀ i, IsManifold (𝓡 k) ∞ (A i)] (i : ι) :
    letI := sigChart (A := A) (k := k)
    IsImmersion (𝓡 k) (𝓡 k) ∞ (Sigma.mk i : A i → Sigma A) := by
  let := sigChart (A := A) (k := k)
  suffices h : IsImmersionOfComplement Unit (𝓡 k) (𝓡 k) ∞ (Sigma.mk i : A i → Sigma A) from h.isImmersion
  intro x
  let c := chartAt (E k) x
  let d := c.lift_openEmbedding (IsOpenEmbedding.sigmaMk (i := i))
  have hm : x ∈ c.source := mem_chart_source _ _
  have hmax : c ∈ IsManifold.maximalAtlas (𝓡 k) ∞ (A i) := IsManifold.chart_mem_maximalAtlas x
  have hmap : MapsTo (Sigma.mk i) c.source d.source := by
    intro y hy
    rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨y, hy, rfl⟩
  refine IsImmersionAtOfComplement.mk_of_charts (ContinuousLinearEquiv.prodUnique ..)
    c d hm (hmap hm) hmax (sigMax hmax) hmap ?_
  intro z hz
  have hz' : z ∈ c.target := by simpa using hz
  change d (Sigma.mk i (c.symm z)) = z
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply, c.right_inv hz']

abbrev Disks (k : ℕ) (ι : Type*) := Sigma (fun _ : ι => UnitBall k)
noncomputable abbrev diskChart (k : ℕ) (ι : Type*) : ChartedSpace (E k) (Disks k ι) := sigChart
abbrev diskMk {ι : Type*} {k : ℕ} (i : ι) : UnitBall k → Disks k ι := @Sigma.mk ι (fun _ => UnitBall k) i
lemma diskOpen {ι : Type*} {k : ℕ} (i : ι) : IsOpenEmbedding (diskMk (k := k) i) := IsOpenEmbedding.sigmaMk
lemma diskInc {ι : Type*} {k : ℕ} (i : ι) :
    letI := diskChart k ι
    IsImmersion (𝓡 k) (𝓡 k) ∞ (diskMk (k := k) i) := sigInc (A := fun _ => UnitBall k) i

section M
variable {n k : ℕ} {M : Type v} [TopologicalSpace M] [ChartedSpace (E n) M] {S : Set M}

lemma disksSource {ι : Type*} [Countable ι] (e : ι → UnitBall k → M)
    (he : ∀ i, IsImmersion (𝓡 k) (𝓡 n) ∞ (e i)) (hS : (⋃ i, range (e i)) = S) :
    letI := diskChart k ι
    IsSource n k S (Disks k ι) := by
  let := diskChart k ι
  have : IsManifold (𝓡 k) ∞ (Disks k ι) := sigManifold
  let g : Disks k ι → M := fun x => e x.1 x.2
  refine ⟨inferInstance, inferInstance, inferInstance, g, ?_, ?_⟩
  · by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      obtain ⟨F, iF, iFS, h⟩ := he i₀
      refine ⟨F, iF, iFS, ?_⟩
      rintro ⟨i,x⟩
      have j := ((he i).isImmersionAt x).isImmersionAtOfComplement_complement
      obtain ⟨d⟩ := common j (h (center k))
      exact localImm (diskOpen i) (diskInc i) (j.trans_F d)
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      exact (show IsImmersionOfComplement Unit (𝓡 k) (𝓡 n) ∞ g from fun x => isEmptyElim x.1).isImmersion
  · rw [← hS]
    ext y
    constructor
    · rintro ⟨⟨i,x⟩, rfl⟩
      exact mem_iUnion.mpr ⟨i,x,rfl⟩
    · intro hy
      obtain ⟨i,x,rfl⟩ := mem_iUnion.mp hy
      exact ⟨⟨i,x⟩,rfl⟩

lemma liftSource {ι : Type} [Countable ι] (e : ι → UnitBall k → M)
    (he : ∀ i, IsImmersion (𝓡 k) (𝓡 n) ∞ (e i)) (hS : (⋃ i, range (e i)) = S) :
    letI := diskChart k (ULift.{u} ι)
    IsSource n k S (Disks k (ULift.{u} ι)) := by
  apply disksSource (fun i : ULift.{u} ι => e i.down) (fun i => he i.down)
  rw [← hS]
  ext y
  simp only [mem_iUnion]
  exact ⟨fun ⟨i,h⟩ => ⟨i.down,h⟩, fun ⟨i,h⟩ => ⟨⟨i⟩,h⟩⟩

lemma covered (h : CountableDiskCover n k S) : HasSource.{u,v} n k S := by
  obtain ⟨e, he, hs⟩ := h
  exact ⟨Disks k (ULift.{u} ℕ), inferInstance, diskChart _ _, liftSource e (fun i => (he i).isImmersion) hs⟩
end M

lemma dim {k l : ℕ} {A B : Type*} [TopologicalSpace A] [ChartedSpace (E k) A]
    [TopologicalSpace B] [ChartedSpace (E l) B] [Nonempty A]
    [IsManifold (𝓡 k) ∞ A] [IsManifold (𝓡 l) ∞ B]
    (e : Diffeomorph (𝓡 k) (𝓡 l) A B ∞) : l = k := by
  have x : A := Classical.choice inferInstance
  have h := (e.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.finrank_eq.symm
  change Module.finrank ℝ (E l) = Module.finrank ℝ (E k) at h
  simpa [E] using h

lemma rangeComponent {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [ConnectedSpace A]
    {f : A → B} (h : Continuous f) (hc : IsClopen (range f)) (x : A) :
    range f = connectedComponent (f x) := by
  refine (isConnected_range h).subset_connectedComponent (mem_range_self x) |>.antisymm ?_
  apply isPreconnected_connectedComponent.subset_left_of_subset_union hc.2 hc.1.isOpen_compl
  · exact disjoint_compl_right
  · rw [union_compl_self]
    exact subset_univ _
  · exact ⟨f x, mem_connectedComponent, mem_range_self x⟩

lemma homeoImage {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (x : A) : e '' connectedComponent x = connectedComponent (e x) := by
  refine (e.continuous.image_connectedComponent_subset x).antisymm ?_
  intro y hy
  refine ⟨e.symm y, ?_, e.apply_symm_apply _⟩
  simpa using e.symm.continuous.mapsTo_connectedComponent (e x) hy

lemma noFinHomeo {k r : ℕ} (e : Disks k (ULift.{u} (Fin r)) ≃ₜ Disks k (ULift.{u} ℕ)) : False := by
  have := ballConn k
  let g : Disks k (ULift.{u} (Fin r)) → ULift.{u} ℕ := Sigma.fst ∘ e
  have hg : Continuous g := (continuous_sigma_iff.mpr fun _ => continuous_const).comp e.continuous
  let b : ULift.{u} (Fin r) → ULift.{u} ℕ := fun i => g ⟨i, center k⟩
  have hb : Surjective b := by
    intro j
    obtain ⟨⟨i,x⟩, he⟩ := e.surjective ⟨j, center k⟩
    have hh : IsPreconnected (range (g ∘ diskMk (k := k) i)) :=
      isPreconnected_range (hg.comp (diskOpen i).continuous)
    exact ⟨i, (hh.subsingleton (mem_range_self (center k)) (mem_range_self x)).trans (congrArg Sigma.fst he)⟩
  have : Finite (ULift.{u} ℕ) := Finite.of_surjective b hb
  exact not_finite (ULift.{u} ℕ)

lemma forwardUnique {n : ℕ} {M : Type v} [TopologicalSpace M] [ChartedSpace (E n) M] {S : Set M}
    (hs : S.Nonempty) (hu : UniqueSource.{u,v} n S) :
    ∃ k : ℕ, k < n ∧ CountableDiskCover n k S ∧
      (∀ l : ℕ, l < n → CountableDiskCover n l S → l = k) ∧
      ConnectedSourcesAreDisks.{u,v} n k S ∧ ¬ FiniteImmersedDiskCover n k S := by
  obtain ⟨⟨k, hk, h⟩, hu⟩ := hu
  obtain ⟨e, he, hSe⟩ := cover hs h
  let D := Disks k (ULift.{u} ℕ)
  let _ : ChartedSpace (E k) D := diskChart _ _
  have H : IsSource n k S D := liftSource e (fun i => (he i).isImmersion) hSe
  have : IsManifold (𝓡 k) ∞ D := H.2.2.1
  have : Nonempty D := ⟨⟨⟨0⟩,center k⟩⟩
  refine ⟨k,hk,⟨e,he,hSe⟩,?_,?_,?_⟩
  · intro l hl hlc
    obtain ⟨P, t, a, hp⟩ := covered.{u,v} hlc
    let _ : TopologicalSpace P := t
    let _ : ChartedSpace (E l) P := a
    have : IsManifold (𝓡 l) ∞ P := hp.2.2.1
    obtain ⟨d⟩ := hu k l hk hl D P H hp
    exact dim d
  · intro A _ _ _ _ _ _ f hf hsub
    obtain ⟨g,hg,hr⟩ := H.2.2.2
    have HT : IsSource n k S (A ⊕ D) := by
      refine ⟨inferInstance,inferInstance,inferInstance,Sum.elim f g,sumImm hf hg,?_⟩
      apply Subset.antisymm
      · rintro _ ⟨x,rfl⟩
        cases x with
        | inl a => exact hsub (mem_range_self a)
        | inr b => exact hr ▸ mem_range_self b
      · rw [← hr]
        rintro _ ⟨x,rfl⟩
        exact ⟨Sum.inr x,rfl⟩
    obtain ⟨d⟩ := hu k k hk hk (A ⊕ D) D HT H
    have := ballConn k
    let x : A := Classical.arbitrary A
    let z : D := d (Sum.inl x)
    let b : UnitBall k → D := diskMk (k := k) z.1
    have hj : IsImmersion (𝓡 k) (𝓡 k) ∞ (@Sum.inl A D) := IsImmersionOfComplement.sumInl.isImmersion
    have h1 : range (@Sum.inl A D) = connectedComponent (Sum.inl x) :=
      rangeComponent IsOpenEmbedding.inl.continuous isClopen_range_inl x
    have h2 : range b = connectedComponent z :=
      rangeComponent (diskOpen z.1).continuous isClopen_range_sigmaMk z.2
    apply matchDiff d IsOpenEmbedding.inl (diskOpen z.1) hj (diskInc z.1)
    change range (d ∘ Sum.inl : A → D) = range b
    rw [range_comp, h1, h2]
    exact homeoImage d.toHomeomorph (Sum.inl x)
  · rintro ⟨r,b,hb,hSb⟩
    let P := Disks k (ULift.{u} (Fin r))
    let _ : ChartedSpace (E k) P := diskChart _ _
    have HP : IsSource n k S P := liftSource b hb hSb
    obtain ⟨d⟩ := hu k k hk hk P D HP H
    exact noFinHomeo d.toHomeomorph

lemma assemble {k : ℕ} {ι A B : Type*} {D : ι → Type*} [∀ i, TopologicalSpace (D i)]
    [∀ i, ChartedSpace (E k) (D i)] [TopologicalSpace A] [ChartedSpace (E k) A]
    [TopologicalSpace B] [ChartedSpace (E k) B]
    (a : ∀ i, D i → A) (b : ∀ i, D i → B)
    (hao : ∀ i, IsOpenEmbedding (a i)) (hbo : ∀ i, IsOpenEmbedding (b i))
    (ham : ∀ i, IsImmersion (𝓡 k) (𝓡 k) ∞ (a i)) (hbm : ∀ i, IsImmersion (𝓡 k) (𝓡 k) ∞ (b i))
    (ha : Bijective (fun z : Sigma D => a z.1 z.2)) (hb : Bijective (fun z : Sigma D => b z.1 z.2)) :
    Nonempty (Diffeomorph (𝓡 k) (𝓡 k) A B ∞) := by
  let ea := (IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_sigma_iff.mpr fun i => (hao i).continuous) ha.1
    (isOpenMap_sigma.mpr fun i => (hao i).isOpenMap)).toHomeomorphOfSurjective ha.2
  let eb := (IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_sigma_iff.mpr fun i => (hbo i).continuous) hb.1
    (isOpenMap_sigma.mpr fun i => (hbo i).isOpenMap)).toHomeomorphOfSurjective hb.2
  let e := ea.symm.trans eb
  have he (i : ι) (x : D i) : e (a i x) = b i x := by
    change eb (ea.symm (ea ⟨i,x⟩)) = _
    rw [ea.symm_apply_apply]
    rfl
  have hes (i : ι) (x : D i) : e.symm (b i x) = a i x := by rw [← he, e.symm_apply_apply]
  refine ⟨{ toEquiv := e.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }⟩
  · change ContMDiff (𝓡 k) (𝓡 k) ∞ e
    intro y
    obtain ⟨⟨i,x⟩, rfl⟩ := ha.2 y
    apply localSmooth (hao i) (ham i)
    simpa only [Function.comp_def, he] using (hbm i).contMDiff x
  · change ContMDiff (𝓡 k) (𝓡 k) ∞ e.symm
    intro y
    obtain ⟨⟨i,x⟩, rfl⟩ := hb.2 y
    apply localSmooth (hbo i) (hbm i)
    simpa only [Function.comp_def, hes] using (ham i).contMDiff x

lemma cnt {A : Type*} [TopologicalSpace A] [LocallyConnectedSpace A] [SecondCountableTopology A] :
    Countable (ConnectedComponents A) := by
  have hc : LindelofSpace (ConnectedComponents A) :=
    LindelofSpace.of_continuous_surjective ConnectedComponents.continuous_coe ConnectedComponents.surjective_coe
  exact countable_of_Lindelof_of_discrete

noncomputable abbrev compOpen {A : Type*} [TopologicalSpace A] [LocallyConnectedSpace A]
    (i : ConnectedComponents A) : TopologicalSpace.Opens A :=
  ⟨ConnectedComponents.mk ⁻¹' {i}, (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩

lemma compConn {A : Type*} [TopologicalSpace A] [LocallyConnectedSpace A]
    (i : ConnectedComponents A) : ConnectedSpace (compOpen i) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
  apply isConnected_iff_connectedSpace.mp
  change IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
  rw [connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

lemma parametr {n k : ℕ} {M : Type v} [TopologicalSpace M] [ChartedSpace (E n) M] {S : Set M}
    {A : Type u} [TopologicalSpace A] [ChartedSpace (E k) A]
    (ha : IsSource n k S A) (hd : ConnectedSourcesAreDisks.{u,v} n k S) (hn : ¬ FiniteImmersedDiskCover n k S) :
    ∃ a : ℕ → UnitBall k → A, (∀ i, IsOpenEmbedding (a i)) ∧
      (∀ i, IsImmersion (𝓡 k) (𝓡 k) ∞ (a i)) ∧ Bijective (fun z : Disks k ℕ => a z.1 z.2) := by
  classical
  obtain ⟨h2, hsc, hm, f, hf, hS⟩ := ha
  have : LocallyConnectedSpace A := ChartedSpace.locallyConnectedSpace (E k) A
  let C := ConnectedComponents A
  have : Countable C := cnt
  have hD (i : C) : Nonempty (Diffeomorph (𝓡 k) (𝓡 k) (compOpen i) (UnitBall k) ∞) := by
    have := compConn i
    exact hd (compOpen i) (f ∘ Subtype.val) (preOpen (compOpen i) hf)
      (fun _ ⟨x,hx⟩ => hS ▸ ⟨x.val,hx⟩)
  let d (i : C) := (hD i).some
  let a (i : C) : UnitBall k → A := Subtype.val ∘ (d i).symm
  have hao (i : C) : IsOpenEmbedding (a i) := (compOpen i).isOpenEmbedding'.comp (d i).symm.toHomeomorph.isOpenEmbedding
  have hai (i : C) : IsImmersion (𝓡 k) (𝓡 k) ∞ (a i) := preDiff (d i).symm (IsImmersion.of_opens (compOpen i))
  have tag (i : C) (x : UnitBall k) : ConnectedComponents.mk (a i x) = i := ((d i).symm x).property
  have fill (x : A) : ∃ y : UnitBall k, a (ConnectedComponents.mk x) y = x := by
    let i := ConnectedComponents.mk x
    let z : compOpen i := ⟨x,rfl⟩
    exact ⟨d i z, congrArg Subtype.val ((d i).symm_apply_apply z)⟩
  have hc : Infinite C := by
    apply not_finite_iff_infinite.mp
    intro hfin
    let _ := Fintype.ofFinite C
    let q := (Fintype.equivFin C).symm
    refine hn ⟨_, (fun i => f ∘ a (q i)), ?_, ?_⟩
    · intro i
      exact preDiff (d (q i)).symm (preOpen (compOpen (q i)) hf)
    · rw [← hS]
      ext y
      constructor
      · intro hy
        obtain ⟨i,x,rfl⟩ := mem_iUnion.mp hy
        exact ⟨_,rfl⟩
      · rintro ⟨x,rfl⟩
        obtain ⟨z,hz⟩ := fill x
        obtain ⟨i,hi⟩ := q.surjective (ConnectedComponents.mk x)
        exact mem_iUnion.mpr ⟨i,z, by simp only [comp_apply,hi,hz]⟩
  have hq : Nonempty (ℕ ≃ C) := nonempty_equiv_of_countable
  obtain ⟨q⟩ := hq
  refine ⟨a ∘ q, fun i => hao (q i), fun i => hai (q i), ?_, ?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    change a (q i) x = a (q j) y at h
    have hij : i = j := q.injective ((tag (q i) x).symm.trans ((congrArg ConnectedComponents.mk h).trans (tag (q j) y)))
    subst j
    have hh := (hao (q i)).injective h
    cases hh
    rfl
  · intro x
    obtain ⟨z,hz⟩ := fill x
    obtain ⟨i,hi⟩ := q.surjective (ConnectedComponents.mk x)
    exact ⟨⟨i,z⟩, by simpa only [comp_apply,hi] using hz⟩

lemma reverseUnique {n k : ℕ} {M : Type v} [TopologicalSpace M] [ChartedSpace (E n) M] {S : Set M}
    (hs : S.Nonempty) (hk : k < n) (h : CountableDiskCover n k S)
    (hu : ∀ l : ℕ, l < n → CountableDiskCover n l S → l = k)
    (hd : ConnectedSourcesAreDisks.{u,v} n k S) (hn : ¬ FiniteImmersedDiskCover n k S) :
    UniqueSource.{u,v} n S := by
  refine ⟨⟨k,hk,covered h⟩,?_⟩
  intro a b ha hb A _ _ B _ _ hA hB
  have ea := hu a ha (cover hs ⟨A, inferInstance, inferInstance,hA⟩)
  have eb := hu b hb (cover hs ⟨B, inferInstance, inferInstance,hB⟩)
  subst a
  subst b
  obtain ⟨f,hfo,hfi,hfb⟩ := parametr hA hd hn
  obtain ⟨g,hgo,hgi,hgb⟩ := parametr hB hd hn
  exact assemble f g hfo hgo hfi hgi hfb hgb

end OMA.LevelProof

open OMA.LevelProof

theorem OMA.solution : type_of% @OMA.S_mo_429281.main := by
  intro n M _ _ _ _ _ f hf c hc
  let S := f ⁻¹' ({c} : Set ℝ)
  have hS : S.Nonempty := by obtain ⟨x,hx⟩ := hc; exact ⟨x,hx⟩
  refine ⟨⟨?_,?_⟩,?_,⟨forwardUnique hS,?_⟩⟩
  · rintro ⟨k,hk,h⟩
    exact ⟨k,hk,cover hS h⟩
  · rintro ⟨k,hk,h⟩
    exact ⟨k,hk,covered h⟩
  · rintro ⟨k,hk,h⟩
    exact emptyInterior hS hk h
  · rintro ⟨k,hk,h,hu,hd,hn⟩
    exact reverseUnique hS hk h hu hd hn
