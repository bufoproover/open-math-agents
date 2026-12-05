import OMAStatements.S_mo_279930

namespace OMA.S_mo_279930
open Set Topology TopologicalSpace MeasureTheory Filter
open scoped ENNReal

section
variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
lemma tv_ext {f g : testSpace Y} (h : ∀ y, testValue f y = testValue g y) : f = g :=
  Subtype.ext (LocallyConstant.ext h)
lemma lc_tv (f : testSpace Y) : IsLocallyConstant (testValue f) := f.val.isLocallyConstant
@[simp] lemma tv_add (f g : testSpace Y) (y : Y) : testValue (f + g) y = testValue f y + testValue g y := rfl
@[simp] lemma tv_smul (c : ℂ) (f : testSpace Y) (y : Y) : testValue (c • f) y = c * testValue f y := rfl
@[simp] lemma tv_zero (y : Y) : testValue (0 : testSpace Y) y = 0 := rfl
lemma closed_support_lc {f : Y → ℂ} (hf : IsLocallyConstant f) : IsClosed (Function.support f) :=
  (hf.isOpen_fiber 0).isClosed_compl
lemma support_tv (f : testSpace Y) : tsupport (testValue f) = Function.support (testValue f) :=
  (closed_support_lc (lc_tv f)).closure_eq

def mkTest (f : Y → ℂ) (hf : IsLocallyConstant f) {K : Set Y} (hK : IsCompact K)
    (hs : Function.support f ⊆ K) : testSpace Y := ⟨⟨f, hf⟩, by
  change IsCompact (closure (Function.support f))
  rw [(closed_support_lc hf).closure_eq]
  exact hK.of_isClosed_subset (closed_support_lc hf) hs⟩

noncomputable def pull (e : Y ↪ Z) (he : IsEmbedding e)
    (f : testSpace Z) (hf : tsupport (testValue f) ⊆ range e) : testSpace Y :=
  ⟨⟨testValue f ∘ e, (lc_tv f).comp_continuous he.continuous⟩, by
    change IsCompact (closure (e ⁻¹' Function.support (testValue f)))
    have hs : IsClosed (e ⁻¹' Function.support (testValue f)) :=
      (closed_support_lc (lc_tv f)).preimage he.continuous
    rw [hs.closure_eq, ← support_tv]
    apply he.isCompact_iff.mpr
    rw [image_preimage_eq_of_subset hf]
    exact f.prop⟩

noncomputable def pullH (e : Y ≃ₜ Z) : testSpace Z →ₗ[ℂ] testSpace Y where
  toFun f := pull e.toEquiv.toEmbedding e.isEmbedding f (by simp)
  map_add' _ _ := tv_ext (fun _ => rfl)
  map_smul' _ _ := tv_ext (fun _ => rfl)

@[simp] lemma pullH_val (e : Y ≃ₜ Z) (f : testSpace Z) (y : Y) :
    testValue (pullH e f) y = testValue f (e y) := rfl

lemma pullH_support (e : Y ≃ₜ Z) (f : testSpace Z) :
    tsupport (testValue (pullH e f)) = e ⁻¹' tsupport (testValue f) := by
  rw [support_tv, support_tv]
  ext y; simp [Function.mem_support]

noncomputable def zeroFun (e : Y ↪ Z) (f : testSpace Y) (z : Z) : ℂ := by
  classical exact if h : ∃ y, e y = z then testValue f h.choose else 0

@[simp] lemma zeroFun_on (e : Y ↪ Z) (f : testSpace Y) (y : Y) :
    zeroFun e f (e y) = testValue f y := by
  classical
  have h : ∃ x, e x = e y := ⟨y, rfl⟩
  simpa only [zeroFun, dif_pos h] using congrArg (testValue f) (e.injective h.choose_spec)

lemma zeroFun_off (e : Y ↪ Z) (f : testSpace Y) {z : Z} (hz : z ∉ range e) :
    zeroFun e f z = 0 := by classical exact dif_neg hz

lemma support_zeroFun (e : Y ↪ Z) (f : testSpace Y) :
    Function.support (zeroFun e f) = e '' Function.support (testValue f) := by
  ext z
  by_cases hz : z ∈ range e
  · obtain ⟨y, rfl⟩ := hz
    simp [Function.mem_support, e.injective.eq_iff]
  · simp only [Function.mem_support, zeroFun_off e f hz, ne_eq, not_true_eq_false, false_iff]
    exact fun h => hz (image_subset_range _ _ h)

noncomputable def pushZero (e : Y ↪ Z) [T2Space Z] (he : IsOpenEmbedding e) :
    testSpace Y →ₗ[ℂ] testSpace Z := by
  classical
  let zf (f : testSpace Y) : testSpace Z := by
    have hc : IsCompact (e '' Function.support (testValue f)) := by
      rw [← support_tv]; exact f.prop.image he.continuous
    refine mkTest (zeroFun e f) ((IsLocallyConstant.iff_exists_open _).mpr ?_) hc (by rw [support_zeroFun])
    intro z
    by_cases hz : z ∈ range e
    · obtain ⟨y, rfl⟩ := hz
      obtain ⟨V, hV, hy, h⟩ := (lc_tv f).exists_open y
      refine ⟨e '' V, he.isOpenMap _ hV, mem_image_of_mem _ hy, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      simpa using h w hw
    · refine ⟨(e '' Function.support (testValue f))ᶜ, hc.isClosed.isOpen_compl,
        fun h => hz (image_subset_range _ _ h), ?_⟩
      intro w hw
      rw [zeroFun_off e f hz]
      by_contra h
      exact hw (support_zeroFun e f ▸ h)
  refine { toFun := zf, map_add' := ?_, map_smul' := ?_ }
  · intro f g
    apply tv_ext
    intro z
    change zeroFun e (f + g) z = zeroFun e f z + zeroFun e g z
    by_cases hz : z ∈ range e
    · obtain ⟨y, rfl⟩ := hz; simp
    · simp [zeroFun_off _ _ hz]
  · intro c f
    apply tv_ext
    intro z
    change zeroFun e (c • f) z = c * zeroFun e f z
    by_cases hz : z ∈ range e
    · obtain ⟨y, rfl⟩ := hz; simp
    · simp [zeroFun_off _ _ hz]

@[simp] lemma push_on (e : Y ↪ Z) [T2Space Z] (he : IsOpenEmbedding e) (f : testSpace Y) (y : Y) :
    testValue (pushZero e he f) (e y) = testValue f y := zeroFun_on e f y

lemma push_off (e : Y ↪ Z) [T2Space Z] (he : IsOpenEmbedding e) (f : testSpace Y) {z : Z}
    (hz : z ∉ range e) : testValue (pushZero e he f) z = 0 := zeroFun_off e f hz

noncomputable def indTest (S : Set Y) (hS : IsClopen S) (hK : IsCompact S) : testSpace Y := by
  classical
  let f := (LocallyConstant.const Y (1 : ℂ)).indicator hS
  refine mkTest f f.isLocallyConstant hK ?_
  intro y hy
  by_contra hn
  exact hy (by change (if y ∈ S then (1 : ℂ) else 0) = 0; simp [hn])

@[simp] lemma ind_val (S : Set Y) (hS : IsClopen S) (hK : IsCompact S) (y : Y) :
    testValue (indTest S hS hK) y = S.indicator (fun _ => (1 : ℂ)) y := by classical rfl

noncomputable def mask (S : Set Y) (hS : IsClopen S) (f : testSpace Y) : testSpace Y := by
  classical
  let B := f.val.indicator hS
  refine mkTest B B.isLocallyConstant f.prop ?_
  intro y hy
  apply subset_closure
  change testValue f y ≠ 0
  intro hn
  exact hy (by change (if y ∈ S then testValue f y else 0) = 0; simp [hn])

lemma mask_val (S : Set Y) (hS : IsClopen S) (f : testSpace Y) (y : Y) :
    testValue (mask S hS f) y = S.indicator (testValue f) y := by classical rfl

lemma local_compact_clopen [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    {V : Set Y} {y : Y} (ho : IsOpen V) (hy : y ∈ V) : ∃ S : Set Y, IsCompact S ∧ IsClopen S ∧ y ∈ S ∧ S ⊆ V := by
  obtain ⟨K, hK, hyK, hKV⟩ := exists_compact_subset ho hy
  obtain ⟨S, hS, hyS, hSK⟩ := loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.mp
    (isOpen_interior.mem_nhds hyK)
  exact ⟨S, hK.of_isClosed_subset hS.1 (hSK.trans interior_subset), hS, hyS,
    hSK.trans (interior_subset.trans hKV)⟩

lemma supp_closed (D : Distribution Y) : IsClosed (distributionSupport D) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hy' : ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
      ∀ f : testSpace Y, tsupport (testValue f) ⊆ V → D f = 0 := by
    simpa only [distributionSupport, mem_compl_iff, mem_ofPred_eq, not_not] using hy
  obtain ⟨V, hV, hy, h⟩ := hy'
  exact mem_of_superset (hV.mem_nhds hy) (fun z hz hz' => hz' ⟨V,hV,hz,h⟩)

lemma vanishes_union (D : Distribution Y) (S V : Set Y) (hS : IsClopen S)
    (DS : ∀ f : testSpace Y, tsupport (testValue f) ⊆ S → D f = 0)
    (DV : ∀ f : testSpace Y, tsupport (testValue f) ⊆ V → D f = 0)
    (f : testSpace Y) (hf : tsupport (testValue f) ⊆ S ∪ V) : D f = 0 := by
  classical
  have hsum : mask S hS f + mask Sᶜ hS.compl f = f := by
    apply tv_ext
    intro y
    by_cases hy : y ∈ S <;> simp [mask_val, hy]
  have hs : tsupport (testValue (mask S hS f)) ⊆ S := by
    rw [support_tv]
    intro y hy
    by_contra hn
    exact hy (by simp [mask_val, hn])
  have hv : tsupport (testValue (mask Sᶜ hS.compl f)) ⊆ V := by
    rw [support_tv]
    intro y hy
    have h' : y ∈ tsupport (testValue f) := subset_closure (fun h => hy (by simp [mask_val, h, indicator_apply]))
    exact (hf h').resolve_left (fun h => hy (by simp [mask_val, h]))
  rw [← hsum, map_add, DS _ hs, DV _ hv, add_zero]

lemma supp_nonempty [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    (D : Distribution Y) (hD : D ≠ 0) : (distributionSupport D).Nonempty := by
  classical
  by_contra hn
  have H (y : Y) : ∃ V : Set Y, IsClopen V ∧ y ∈ V ∧
      ∀ f : testSpace Y, tsupport (testValue f) ⊆ V → D f = 0 := by
    have hy : y ∉ distributionSupport D := fun h => hn ⟨y,h⟩
    change ¬¬ ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
      ∀ f : testSpace Y, tsupport (testValue f) ⊆ V → D f = 0 at hy
    obtain ⟨V, hV, hy, h⟩ := not_not.mp hy
    obtain ⟨W, _, hW, hw, hWV⟩ := local_compact_clopen hV hy
    exact ⟨W, hW, hw, fun f hf => h f (hf.trans hWV)⟩
  choose V Vc Vy Vd using H
  apply hD
  ext f
  change D f = 0
  obtain ⟨I, -, hI⟩ := f.prop.elim_nhds_subcover V (fun y _ => (Vc y).2.mem_nhds (Vy y))
  have IH (J : Finset Y) (g : testSpace Y) (hg : tsupport (testValue g) ⊆ ⋃ y ∈ J, V y) : D g = 0 := by
    induction J using Finset.induction_on generalizing g with
    | empty =>
      have hg0 : g = 0 := tv_ext fun y => by
        by_contra h
        simpa using hg (subset_closure (show y ∈ Function.support (testValue g) from h))
      rw [hg0, map_zero]
    | insert a J ha ih =>
      rw [Finset.set_biUnion_insert] at hg
      exact vanishes_union D (V a) _ (Vc a) (Vd a) ih g hg
  exact IH I f hI

lemma lc_eq_open {f g : Y → ℂ} (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) :
    IsOpen {y | f y = g y} := by
  simpa [sub_eq_zero] using (hf.sub hg).isOpen_fiber 0

lemma support_proj (f : testSpace (Y × Z)) : IsCompact (Prod.snd '' Function.support (testValue f)) := by
  rw [← support_tv]; exact f.prop.image continuous_snd

noncomputable def slice (f : testSpace (Y × Z)) (y : Y) : testSpace Z :=
  mkTest (fun z => testValue f (y,z)) ((lc_tv f).comp_continuous (by fun_prop))
    (support_proj f) (fun z hz => ⟨(y,z), hz, rfl⟩)

@[simp] lemma slice_val (f : testSpace (Y × Z)) (y : Y) (z : Z) :
    testValue (slice f y) z = testValue f (y,z) := rfl

lemma slice_lc (f : testSpace (Y × Z)) : IsLocallyConstant (slice f) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro y
  let K := Prod.snd '' Function.support (testValue f)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (support_proj f)
  let Bad : Set (K × Y) := {p | testValue f (p.2,p.1.val) ≠ testValue f (y,p.1.val)}
  have hBad : IsClosed Bad := (lc_eq_open ((lc_tv f).comp_continuous (by fun_prop :
    Continuous (fun p : K × Y => (p.2,p.1.val)))) ((lc_tv f).comp_continuous (by fun_prop :
    Continuous (fun p : K × Y => (y,p.1.val))))).isClosed_compl
  have hc : IsClosed (Prod.snd '' Bad) := isClosedMap_snd_of_compactSpace _ hBad
  refine ⟨(Prod.snd '' Bad)ᶜ, hc.isOpen_compl, ?_, ?_⟩
  · rintro ⟨⟨z,w⟩, hw, rfl⟩; exact hw rfl
  · intro w hw
    apply tv_ext
    intro z
    by_cases hz : z ∈ K
    · by_contra h
      exact hw ⟨(⟨z,hz⟩,w), h, rfl⟩
    · have h0 (u : Y) : testValue f (u,z) = 0 := by
        by_contra h
        exact hz ⟨(u,z), h, rfl⟩
      simp [h0]

lemma clopen_fiber_slice (f : testSpace (Y × Z)) (s : testSpace Z) :
    IsClopen {y | slice f y = s} := ⟨(slice_lc f).isClosed_fiber s, (slice_lc f).isOpen_fiber s⟩

lemma slice_active_compact (f : testSpace (Y × Z)) (s : testSpace Z) (hs : s ≠ 0) :
    IsCompact {y | slice f y = s} := by
  apply (f.prop.image continuous_fst).of_isClosed_subset (clopen_fiber_slice f s).1
  intro y hy
  have hn : ∃ z, testValue s z ≠ 0 := by
    by_contra! hn
    exact hs (tv_ext (by simpa using hn))
  obtain ⟨z, hz⟩ := hn
  refine ⟨(y,z), subset_closure ?_, rfl⟩
  change testValue f (y,z) ≠ 0
  simpa only [← slice_val f y z, show slice f y = s from hy] using hz

lemma slice_finite (f : testSpace (Y × Z)) : (range (slice f) \ {0}).Finite := by
  let K : Set Y := Prod.fst '' tsupport (testValue f)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (f.prop.image continuous_fst)
  refine ((slice_lc f).comp_continuous (continuous_subtype_val : Continuous (Subtype.val : K → Y))).range_finite.subset ?_
  rintro s ⟨⟨y,rfl⟩,hs⟩
  have hy : y ∈ K := by
    by_contra hn
    apply hs
    change slice f y = 0
    apply tv_ext
    intro z
    by_contra h
    exact hn ⟨(y,z), subset_closure (by simpa only [Function.mem_support, slice_val, tv_zero] using h), rfl⟩
  exact ⟨⟨y,hy⟩, rfl⟩

variable [MeasurableSpace Y] [BorelSpace Y] (m : Measure Y) [IsFiniteMeasureOnCompacts m]

noncomputable def avg (f : testSpace (Y × Z)) : testSpace Z :=
  ∑ s ∈ (slice_finite f).toFinset, (m.real {y | slice f y = s} : ℂ) • s

lemma avg_comm (f : testSpace (Y × Z)) (L : Distribution Z) :
    L (avg m f) = ∫ y, L (slice f y) ∂m := by
  classical
  let S := (slice_finite f).toFinset
  let V (s : testSpace Z) : Set Y := {y | slice f y = s}
  have h (i : testSpace Z) (hi : i ∈ S) : Integrable ((V i).indicator (fun _ => L i)) m := by
    apply IntegrableOn.integrable_indicator _ (clopen_fiber_slice f i).2.measurableSet
    exact integrableOn_const (slice_active_compact f i (((slice_finite f).mem_toFinset.mp hi).2 : i ≠ 0)).measure_lt_top.ne
  have eqn (y : Y) : L (slice f y) = ∑ s ∈ S, (V s).indicator (fun _ => L s) y := by
    by_cases hy : slice f y = 0
    · rw [hy, map_zero]
      symm
      apply Finset.sum_eq_zero
      intro s hs
      apply indicator_of_notMem
      change slice f y ≠ s
      rw [hy]
      exact Ne.symm (((slice_finite f).mem_toFinset.mp hs).2 : s ≠ 0)
    · have hs : slice f y ∈ S := (slice_finite f).mem_toFinset.mpr ⟨mem_range_self _, hy⟩
      rw [Finset.sum_eq_single_of_mem _ hs]
      · exact (indicator_of_mem (rfl : y ∈ V (slice f y)) _).symm
      · intro s _ hn
        exact indicator_of_notMem (Ne.symm hn : y ∉ V s) _
  simp only [avg, map_sum, map_smul, smul_eq_mul]
  simp_rw [eqn]
  rw [integral_finsetSum S h]
  apply Finset.sum_congr rfl
  intro s hs
  rw [integral_indicator (clopen_fiber_slice f s).2.measurableSet, setIntegral_const]
  exact Complex.real_smul.symm

lemma avg_val (f : testSpace (Y × Z)) (z : Z) :
    testValue (avg m f) z = ∫ y, testValue f (y,z) ∂m := by
  let L : Distribution Z := ⟨⟨fun g => testValue g z, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact avg_comm m f L
end

section
variable {G R : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace R]
def trH (a : G) : G × R ≃ₜ G × R :=
  (Homeomorph.mulLeft a).prodCongr (Homeomorph.refl R)
@[simp] lemma trH_val (a : G) (w : G × R) : trH a w = (a * w.1,w.2) := rfl
@[simp] lemma trH_symm_val (a : G) (w : G × R) : (trH a).symm w = (a⁻¹ * w.1,w.2) := rfl
noncomputable def shear : G × (G × R) ≃ₜ G × (G × R) where
  toFun w := (w.1, w.1*w.2.1, w.2.2)
  invFun w := (w.1, w.1⁻¹*w.2.1, w.2.2)
  left_inv w := by rcases w with ⟨a,x,z⟩; simp
  right_inv w := by rcases w with ⟨a,x,z⟩; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

noncomputable def averagedAux (χ : testSpace G) (f : testSpace (G × R)) :
    testSpace (G × (G × R)) := by
  let K : Set (G × R) := tsupport (testValue f)
  let L : Set G := (fun p : (G × R) × G => p.1.1 * p.2) '' (K ×ˢ tsupport (testValue χ))
  have hL : IsCompact L := (f.prop.prod χ.prop).image (by fun_prop)
  refine mkTest (fun w => testValue χ (w.2.1⁻¹ * w.1) * testValue f w.2)
    (((lc_tv χ).comp_continuous (by fun_prop)).mul ((lc_tv f).comp_continuous continuous_snd))
    (hL.prod f.prop) ?_
  rintro ⟨a,x,z⟩ h
  change testValue χ (x⁻¹ * a) * testValue f (x,z) ≠ 0 at h
  have hχ : x⁻¹ * a ∈ tsupport (testValue χ) := subset_closure (fun H => h (by rw [H, zero_mul]))
  have hf : (x,z) ∈ K := subset_closure (fun H => h (by rw [H, mul_zero]))
  exact ⟨⟨((x,z), x⁻¹*a), ⟨hf,hχ⟩, by simp⟩, hf⟩

lemma averagedAux_val (χ : testSpace G) (f : testSpace (G × R)) (a x : G) (z : R) :
    testValue (averagedAux χ f) (a,x,z) = testValue χ (x⁻¹ * a) * testValue f (x,z) := rfl

variable [MeasurableSpace G] [BorelSpace G]
lemma inv_kills (m : Measure G) [m.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts m]
    (D : Distribution (G × R))
    (hD : ∀ (a : G) (f : testSpace (G × R)), D (pullH (trH a) f) = D f)
    (χ : testSpace G) (hχ : (∫ x, testValue χ x ∂m) = 1)
    (f : testSpace (G × R)) (hf : ∀ z, (∫ x, testValue f (x,z) ∂m) = 0) : D f = 0 := by
  let H := averagedAux χ f
  let H' := pullH (shear (G := G) (R := R)) H
  have h1 : avg m H = f := by
    apply tv_ext
    rintro ⟨x,z⟩
    rw [avg_val]
    simp only [H, averagedAux_val, integral_mul_const, integral_mul_left_eq_self, hχ, one_mul]
  have h2 : avg m H' = 0 := by
    apply tv_ext
    rintro ⟨x,z⟩
    rw [avg_val]
    change (∫ a, testValue H (a, a*x,z) ∂m) = 0
    simp only [H, averagedAux_val, mul_inv_rev, inv_mul_cancel_right, integral_const_mul]
    rw [show (fun a => testValue f (a*x,z)) = (fun a => testValue f (x*a,z)) from
      funext (fun a => by rw [mul_comm a x]),
      integral_mul_left_eq_self (μ := m) (fun a => testValue f (a,z)) x, hf, mul_zero]
  have h3 (a : G) : slice H' a = pullH (trH a) (slice H a) := by
    apply tv_ext
    rintro ⟨x,z⟩
    rfl
  calc
    D f = D (avg m H) := congrArg D h1.symm
    _ = ∫ a, D (slice H a) ∂m := avg_comm m H D
    _ = ∫ a, D (slice H' a) ∂m := by simp only [h3, hD]
    _ = D (avg m H') := (avg_comm m H' D).symm
    _ = 0 := by rw [h2, map_zero]
end

section
variable {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [Nonempty Y]
  [MeasurableSpace Y] [BorelSpace Y]
lemma finite_full_measure : ∃ m : Measure Y, IsFiniteMeasure m ∧ m.IsOpenPosMeasure := by
  classical
  obtain ⟨d, hd⟩ := exists_dense_seq Y
  let w (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ n
  let m : Measure Y := Measure.sum fun n => w n • Measure.dirac (d n)
  refine ⟨m, ⟨?_⟩, ⟨?_⟩⟩
  · rw [show m univ = ∑' n, w n by simp [m, Measure.sum_apply, MeasurableSet.univ]]
    simp [w]
  · intro V hV hne
    obtain ⟨n, hn⟩ := hd.exists_mem_open hV hne
    have hm : m V = ∑' n, (w n • Measure.dirac (d n)) V := Measure.sum_apply _ hV.measurableSet
    rw [hm]
    have hle := ENNReal.le_tsum n (f := fun n => (w n • Measure.dirac (d n)) V)
    have hn' : (w n • Measure.dirac (d n)) V = w n := by
      simp [Measure.smul_apply, Measure.dirac_apply' _ hV.measurableSet, hn]
    rw [hn'] at hle
    have hp : 0 < w n := bot_lt_iff_ne_bot.mpr (pow_ne_zero _ (by simp))
    exact ne_of_gt (hp.trans_le hle)
end

section
variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
  [MeasurableSpace Y] [OpensMeasurableSpace Y] (m : Measure Y) [IsFiniteMeasureOnCompacts m]
  (e : Y → Z) (w : Y → ℂ)
lemma intAux (he : IsClosedEmbedding e) (hw : Continuous w) (f : testSpace Z) :
    Integrable (fun y => w y * testValue f (e y)) m := by
  apply (hw.mul ((lc_tv f).continuous.comp he.continuous)).integrable_of_hasCompactSupport
  apply (he.isCompact_preimage f.prop).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (isClosed_closure.preimage he.continuous)
  intro y hy
  apply subset_closure
  intro h
  change testValue f (e y) = 0 at h
  exact hy (by change w y * testValue f (e y) = 0; rw [h, mul_zero])

noncomputable def weightedDist (he : IsClosedEmbedding e) (hw : Continuous w) : Distribution Z where
  toFun f := ∫ y, w y * testValue f (e y) ∂m
  map_add' f g := by
    change (∫ y, w y * (testValue f (e y) + testValue g (e y)) ∂m) = _
    simp only [mul_add, integral_add (intAux m e w he hw f) (intAux m e w he hw g)]
  map_smul' c f := by
    change (∫ y, w y * (c * testValue f (e y)) ∂m) = c * ∫ y, w y * testValue f (e y) ∂m
    simp only [mul_left_comm (w _) c, integral_const_mul]
lemma weighted_val (he : IsClosedEmbedding e) (hw : Continuous w) (f : testSpace Z) :
    weightedDist m e w he hw f = ∫ y, w y * testValue f (e y) ∂m := rfl

lemma supp_weighted [T2Space Z] [LocallyCompactSpace Z] [TotallyDisconnectedSpace Z]
    (he : IsClosedEmbedding e) [m.IsOpenPosMeasure] :
    distributionSupport (weightedDist m e (fun _ => 1) he continuous_const) = range e := by
  classical
  ext z
  constructor
  · intro hz
    by_contra h
    exact hz ⟨(range e)ᶜ, he.isClosed_range.isOpen_compl, h, fun f hf => by
      rw [weighted_val]
      have h0 (y : Y) : testValue f (e y) = 0 := by
        by_contra hn
        exact (hf (subset_closure hn)) (mem_range_self y)
      simp [h0]⟩
  · rintro ⟨y, rfl⟩ ⟨V, hV, hyV, hzero⟩
    obtain ⟨S, hSc, hS, hyS, hSV⟩ := local_compact_clopen hV hyV
    let f := indTest S hS hSc
    have hf : tsupport (testValue f) ⊆ V := by
      rw [support_tv]
      intro z hz
      apply hSV
      by_contra hn
      exact hz (by simp [f, hn])
    have h0 := hzero f hf
    have heS : IsOpen (e ⁻¹' S) := hS.2.preimage he.continuous
    have hpos : 0 < m (e ⁻¹' S) := heS.measure_pos m ⟨y, hyS⟩
    have hlt : m (e ⁻¹' S) < ⊤ := (he.isCompact_preimage hSc).measure_lt_top
    rw [weighted_val] at h0
    simp only [one_mul, f, ind_val] at h0
    have hfun : (fun a => S.indicator (fun _ => (1 : ℂ)) (e a)) =
        (e ⁻¹' S).indicator (fun _ => (1 : ℂ)) := by
      funext a; by_cases h : e a ∈ S <;> simp [h]
    rw [hfun, integral_indicator heS.measurableSet, setIntegral_const] at h0
    have hp : 0 < m.real (e ⁻¹' S) := ENNReal.toReal_pos hpos.ne' hlt.ne
    have hr := congrArg Complex.re h0
    simp [Complex.real_smul] at hr
    exact hp.ne' hr
end

section
variable {F : Type*} [NormedField F]
abbrev Gp (F : Type*) [Field F] := Fˣ × Fˣ
noncomputable def coord : Gp F × Fˣ ≃ₜ U F where
  toFun w := (w.1.1, w.1.2, w.1.1 * w.1.2 * w.2)
  invFun u := ((u.1, u.2.1), ratio u)
  left_inv w := by
    rcases w with ⟨⟨x,y⟩,t⟩
    change ((x,y), (x*y*t)/(x*y)) = ((x,y),t)
    congr 1
    rw [mul_comm (x*y) t, div_eq_mul_inv, mul_assoc, mul_inv_cancel, mul_one]
  right_inv u := by
    rcases u with ⟨x,y,z⟩
    change (x,y,x*y*(z/(x*y))) = (x,y,z)
    congr 2
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm (x*y) z, mul_assoc, mul_inv_cancel, mul_one]
  continuous_toFun := by fun_prop
  continuous_invFun := by unfold ratio; fun_prop
@[simp] lemma ratio_coord (w : Gp F × Fˣ) : ratio (coord w) = w.2 :=
  congrArg Prod.snd (coord.left_inv w)
@[simp] lemma act_coord (a : Gp F) (w : Gp F × Fˣ) :
    torusActU a (coord w) = coord (a * w.1, w.2) := by
  rcases a with ⟨a,b⟩; rcases w with ⟨⟨x,y⟩,t⟩
  change (a*x,b*y,(a*b)*((x*y)*t)) = (a*x,b*y,((a*x)*(b*y))*t)
  congr 2; ac_rfl

noncomputable def actUH (a : Gp F) : U F ≃ₜ U F := coord.symm.trans ((trH a).trans coord)

@[simp] lemma actUH_val (a : Gp F) (u : U F) : actUH a u = torusActU a u := by
  obtain ⟨w,rfl⟩ := coord.surjective u
  simp [actUH]

lemma ratio_act (a : Gp F) (u : U F) : ratio (torusActU a u) = ratio u := by
  obtain ⟨w,rfl⟩ := coord.surjective u
  simp

lemma units_range : range (Units.val : Fˣ → F) = ({0} : Set F)ᶜ := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩; exact Units.ne_zero u
  · intro hx; exact ⟨Units.mk0 x hx, rfl⟩
lemma vopen : IsOpenEmbedding (Units.val : Fˣ → F) :=
  ⟨Units.isEmbedding_val₀, by rw [units_range]; exact isOpen_compl_singleton⟩
def eX : X F ↪ F × F × F := ⟨Subtype.val, Subtype.val_injective⟩
lemma eXopen : IsOpenEmbedding (eX (F := F)) :=
  isOpen_compl_singleton.isOpenEmbedding_subtypeVal
def eG : Gp F ↪ F × F :=
  (⟨Units.val, Units.val_injective⟩ : Fˣ ↪ F).prodMap ⟨Units.val, Units.val_injective⟩
lemma eGopen : IsOpenEmbedding (eG (F := F)) := vopen.prodMap vopen
lemma incl_embed : IsOpenEmbedding (inclusion (F := F)) :=
  IsOpenEmbedding.of_comp inclusion eXopen (vopen.prodMap (vopen.prodMap vopen))
def eU : U F ↪ X F := ⟨inclusion, incl_embed.injective⟩
lemma eUopen : IsOpenEmbedding (eU (F := F)) := incl_embed

def scale (a : Gp F) (w : F × F × F) : F × F × F :=
  ((a.1 : F) * w.1, (a.2 : F) * w.2.1, ((a.1 : F) * (a.2 : F)) * w.2.2)
lemma scale_mul (a b : Gp F) (w : F × F × F) : scale a (scale b w) = scale (a*b) w := by
  rcases a with ⟨a,a'⟩; rcases b with ⟨b,b'⟩
  simp only [scale, Prod.fst_mul, Prod.snd_mul, Units.val_mul]
  exact Prod.ext (by ac_rfl) (Prod.ext (by ac_rfl) (by ac_rfl))
@[simp] lemma scale_one (w : F × F × F) : scale (1 : Gp F) w = w := by
  rcases w with ⟨x,y,z⟩; simp [scale]
noncomputable def scaleH (a : Gp F) : X F ≃ₜ X F where
  toFun := torusActX a
  invFun := torusActX a⁻¹
  left_inv x := Subtype.ext (by change scale a⁻¹ (scale a x.val) = x.val; simp [scale_mul])
  right_inv x := Subtype.ext (by change scale a (scale a⁻¹ x.val) = x.val; simp [scale_mul])
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    change Continuous (scale a ∘ Subtype.val)
    unfold Function.comp scale; fun_prop
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    change Continuous (scale a⁻¹ ∘ Subtype.val)
    unfold Function.comp scale; fun_prop
@[simp] lemma scaleH_val (a : Gp F) (x : X F) : scaleH a x = torusActX a x := rfl
lemma scale_incl (a : Gp F) (u : U F) : torusActX a (inclusion u) = inclusion (torusActU a u) := rfl

def graph (t : F) (w : F × F) : F × F × F := (w.1, w.2, w.1 * w.2 * t)
def plane (w : Gp F) : X F :=
  ⟨graph 0 (eG w), fun h => Units.ne_zero w.1 (congrArg Prod.fst h)⟩
lemma act_plane (a w : Gp F) : torusActX a (plane w) = plane (a*w) := by
  apply Subtype.ext
  change scale a (graph 0 (eG w)) = graph 0 (eG (a*w))
  rcases a with ⟨a,b⟩; rcases w with ⟨x,y⟩
  change ((a:F)*(x:F),(b:F)*(y:F),((a:F)*(b:F))*((x:F)*(y:F)*0)) =
    ((a:F)*(x:F),(b:F)*(y:F),((a:F)*(x:F))*((b:F)*(y:F))*0)
  simp
lemma plane_not_open (w : Gp F) : plane w ∉ range (eU (F := F)) := by
  rintro ⟨u, hu⟩
  have h : (u.2.2 : F) = (w.1 : F) * (w.2 : F) * 0 := congrArg (fun z : X F => z.val.2.2) hu
  simp at h

lemma inv_U (T : Distribution (X F)) (D : Distribution (U F))
    (hT : IsInvariant (torusActX (F := F)) T) (hR : RestrictsTo T D) :
    IsInvariant (torusActU (F := F)) D := by
  intro a f
  let hf := pullH (actUH a⁻¹) f
  refine ⟨hf, fun u => by simp [hf], ?_⟩
  obtain ⟨Ff, hFf, hTf⟩ := hR f
  obtain ⟨Fh, hFh, hTh⟩ := hR hf
  obtain ⟨q, hq, hTq⟩ := hT a Ff
  have heq : q = Fh := by
    apply tv_ext
    intro x
    rw [hq]
    by_cases hx : x ∈ range (inclusion (F := F))
    · obtain ⟨u,rfl⟩ := hx
      rw [scale_incl, hFf.1, hFh.1]
      simp [hf]
    · rw [hFh.2 x hx]
      apply hFf.2
      rintro ⟨u, hu⟩
      apply hx
      refine ⟨torusActU a u, ?_⟩
      rw [← scale_incl, hu]
      exact (scaleH a).right_inv x
  rw [← hTh, ← hTf, ← heq, hTq]

lemma supp_invariant (D : Distribution (U F)) (hD : IsInvariant (torusActU (F := F)) D)
    (a : Gp F) (u : U F) (hu : u ∈ distributionSupport D) : torusActU a u ∈ distributionSupport D := by
  rintro ⟨V,hV,huV,h⟩
  apply hu
  let e := actUH (F := F) a
  refine ⟨e ⁻¹' V, hV.preimage e.continuous, show e u ∈ V by simpa [e] using huV, ?_⟩
  intro f hf
  obtain ⟨q,hq,hDq⟩ := hD a f
  have hq' : q = pullH e.symm f := by
    apply tv_ext
    intro v
    rw [hq, pullH_val]
    obtain ⟨w,rfl⟩ := coord.surjective v
    simp [e, actUH]
  rw [← hDq]
  apply h
  rw [hq', pullH_support]
  intro v hv
  have hv' : e (e.symm v) ∈ V := hf hv
  simpa using hv'

lemma supp_desc [LocallyCompactSpace Fˣ] [TotallyDisconnectedSpace Fˣ]
    (D : Distribution (U F)) (hD : IsInvariant (torusActU (F := F)) D) (hn : D ≠ 0) :
    ∃ A : Set Fˣ, IsClosed A ∧ A.Nonempty ∧ distributionSupport D = ratio ⁻¹' A := by
  let A := (fun t : Fˣ => coord (1,t)) ⁻¹' distributionSupport D
  have hc : IsClosed A := (supp_closed D).preimage (coord.continuous.comp (by fun_prop))
  have heq : distributionSupport D = ratio ⁻¹' A := by
    ext u
    obtain ⟨⟨a,t⟩, rfl⟩ := coord.surjective u
    change coord (a,t) ∈ distributionSupport D ↔ coord (1,ratio (coord (a,t))) ∈ distributionSupport D
    rw [ratio_coord]
    constructor
    · intro h; simpa using supp_invariant D hD a⁻¹ (coord (a,t)) h
    · intro h; simpa using supp_invariant D hD a (coord (1,t)) h
  obtain ⟨u,hu⟩ := supp_nonempty D hn
  exact ⟨A, hc, ⟨ratio u, show u ∈ ratio ⁻¹' A from heq ▸ hu⟩, heq⟩
end

section
variable {F : Type*} [NormedField F] [SecondCountableTopology Fˣ] [MeasurableSpace Fˣ] [BorelSpace Fˣ]
lemma reg_integrable (m : Measure (Gp F)) [IsFiniteMeasureOnCompacts m]
    (f : testSpace (X F)) (t : Fˣ) :
    Integrable (fun w : Gp F => testValue f (inclusion (coord (w,t))) - testValue f (plane w)) m := by
  let P := pushZero eX eXopen f
  let h (w : F × F) := testValue P (graph t w) - testValue P (graph 0 w)
  let K := (fun v : F × F × F => (v.1,v.2.1)) '' tsupport (testValue P)
  have hc (r : F) : Continuous (graph r) := by unfold graph; fun_prop
  have hl : IsLocallyConstant h :=
    ((lc_tv P).comp_continuous (hc t)).sub ((lc_tv P).comp_continuous (hc 0))
  have hclosed : IsClosed (Function.support h) := closed_support_lc hl
  have hs : Function.support h ⊆ K := by
    intro w hw
    change testValue P (graph t w) - testValue P (graph 0 w) ≠ 0 at hw
    by_cases h0 : testValue P (graph 0 w) = 0
    · exact ⟨graph t w, subset_closure (by simpa only [Function.mem_support, h0, sub_zero] using hw), rfl⟩
    · exact ⟨graph 0 w, subset_closure h0, rfl⟩
  let q : testSpace (F × F) := mkTest h hl (P.prop.image (by fun_prop)) hs
  have hq : tsupport (testValue q) ⊆ range (eG (F := F)) := by
    change closure (Function.support h) ⊆ _
    rw [hclosed.closure_eq]
    intro w hw
    have hw1 : w.1 ≠ 0 := by
      intro hz
      apply hw
      simp [h, graph, hz]
    have hw2 : w.2 ≠ 0 := by
      intro hz
      apply hw
      simp [h, graph, hz]
    exact ⟨(Units.mk0 w.1 hw1, Units.mk0 w.2 hw2), rfl⟩
  let Q := pull eG eGopen.isEmbedding q hq
  have eqn (w : Gp F) : testValue Q w =
      testValue f (inclusion (coord (w,t))) - testValue f (plane w) := by
    change testValue (pushZero eX eXopen f) (eX (inclusion (coord (w,t)))) -
      testValue (pushZero eX eXopen f) (eX (plane w)) = _
    rw [push_on, push_on]
  have hI : Integrable (testValue Q) m := (lc_tv Q).continuous.integrable_of_hasCompactSupport Q.prop
  rwa [funext eqn] at hI

noncomputable def regMap (m : Measure (Gp F)) [IsFiniteMeasureOnCompacts m] :
    testSpace (X F) →ₗ[ℂ] (Fˣ → ℂ) where
  toFun f t := ∫ w : Gp F, (testValue f (inclusion (coord (w,t))) - testValue f (plane w)) ∂m
  map_add' f g := by
    funext t
    simp only [tv_add, Pi.add_apply]
    simp_rw [add_sub_add_comm]
    exact integral_add (reg_integrable m f t) (reg_integrable m g t)
  map_smul' c f := by
    funext t
    simp only [tv_smul, ← mul_sub, integral_const_mul]
    rfl

lemma reg_inv (m : Measure (Gp F)) [m.IsHaarMeasure] (a : Gp F) (f : testSpace (X F)) :
    regMap m (pullH (scaleH a) f) = regMap m f := by
  funext t
  change (∫ w : Gp F, (testValue (pullH (scaleH a) f) (inclusion (coord (w,t))) -
    testValue (pullH (scaleH a) f) (plane w)) ∂m) = _
  simp only [pullH_val, scaleH_val, scale_incl, act_coord, act_plane]
  exact integral_mul_left_eq_self (μ := m)
    (fun w => testValue f (inclusion (coord (w,t))) - testValue f (plane w)) a

lemma reg_on (m : Measure (Gp F)) [m.IsHaarMeasure] (f : testSpace (U F)) (t : Fˣ) :
    regMap m (pushZero eU eUopen f) t = ∫ w : Gp F, testValue f (coord (w,t)) ∂m := by
  change (∫ w : Gp F, (testValue (pushZero eU eUopen f) (eU (coord (w,t))) -
      testValue (pushZero eU eUopen f) (plane w)) ∂m) = _
  simp [push_off _ _ _ (plane_not_open _)]

lemma factor_map {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (P : V →ₗ[ℂ] W) (D : V →ₗ[ℂ] ℂ) (h : P.ker ≤ D.ker) :
    ∃ E : W →ₗ[ℂ] ℂ, ∀ f, E (P f) = D f := by
  let L : P.range →ₗ[ℂ] ℂ := (P.ker.liftQ D h).comp P.quotKerEquivRange.symm.toLinearMap
  obtain ⟨E, hE⟩ := L.exists_extend
  refine ⟨E, fun f => ?_⟩
  have he := LinearMap.congr_fun hE (P.rangeRestrict f)
  change E (P f) = P.ker.liftQ D h (P.quotKerEquivRange.symm (P.rangeRestrict f)) at he
  have hh : P.quotKerEquivRange (P.ker.mkQ f) = P.rangeRestrict f := rfl
  rw [← hh, LinearEquiv.symm_apply_apply] at he
  exact he.trans (Submodule.liftQ_apply _ _ _)

lemma extend_any (m : Measure (Gp F)) [m.IsHaarMeasure]
    (χ : testSpace (Gp F)) (hc : (∫ x, testValue χ x ∂m) = 1)
    (D : Distribution (U F)) (hD : IsInvariant (torusActU (F := F)) D) : HasInvariantExtension D := by
  let P := (regMap m).comp (pushZero eU eUopen)
  have hker : P.ker ≤ D.ker := by
    intro f hf
    let E := D.comp (pullH coord.symm)
    have hE (a : Gp F) (g : testSpace (Gp F × Fˣ)) : E (pullH (trH a) g) = E g := by
      obtain ⟨q,hq,hqD⟩ := hD a⁻¹ (pullH coord.symm g)
      have heq : q = pullH coord.symm (pullH (trH a) g) := by
        apply tv_ext
        intro u
        obtain ⟨w,rfl⟩ := coord.surjective u
        rw [hq]
        simp
      change D (pullH coord.symm (pullH (trH a) g)) = D (pullH coord.symm g)
      rwa [heq] at hqD
    have h0 (t : Fˣ) : ∫ w : Gp F, testValue (pullH coord f) (w,t) ∂m = 0 := by
      simp only [pullH_val, ← reg_on m]
      exact congrFun (LinearMap.mem_ker.mp hf) t
    have hh := inv_kills m E hE χ hc (pullH coord f) h0
    have heq : pullH coord.symm (pullH coord f) = f := tv_ext (fun u => by simp)
    change D (pullH coord.symm (pullH coord f)) = 0 at hh
    rwa [heq] at hh
  obtain ⟨E,hE⟩ := factor_map P D hker
  refine ⟨E.comp (regMap m), ?_, ?_⟩
  · intro a f
    refine ⟨pullH (scaleH a⁻¹) f, fun u => rfl, ?_⟩
    change E (regMap m (pullH (scaleH a⁻¹) f)) = E (regMap m f)
    rw [reg_inv]
  · intro f
    refine ⟨pushZero eU eUopen f, ⟨fun u => push_on _ _ _ _, fun x hx => push_off _ _ _ hx⟩, hE f⟩
end

section
variable {F : Type*} [NormedField F] [LocallyCompactSpace Fˣ] [SecondCountableTopology Fˣ]
  [MeasurableSpace Fˣ] [BorelSpace Fˣ]
lemma charAux (ψ : AddChar F Circle) (hψ : Continuous (fun x : F => ψ x))
    (m : Measure Fˣ) [m.IsHaarMeasure] :
    ∃ D : Distribution (U F), IsInvariant (torusActU (F := F)) D ∧
      ∀ f, D f = ∫ u, (ψ (ratio u : F) : ℂ) * testValue f u ∂(m.prod (m.prod m)) := by
  let μ := m.prod (m.prod m)
  let w (u : U F) := (ψ (ratio u : F) : ℂ)
  have hw : Continuous w := by
    have hc : Continuous (Units.val : Fˣ → F) := Units.isEmbedding_val₀.continuous
    have hcr : Continuous (ratio (F := F)) := by unfold ratio; fun_prop
    exact continuous_subtype_val.comp (hψ.comp (hc.comp hcr))
  let D := weightedDist μ id w IsClosedEmbedding.id hw
  refine ⟨D, ?_, fun f => rfl⟩
  intro a f
  let a' : U F := (a⁻¹.1, a⁻¹.2, a⁻¹.1 * a⁻¹.2)
  refine ⟨pullH (Homeomorph.mulLeft a') f, fun u => rfl, ?_⟩
  have wr (u : U F) : w (a' * u) = w u := by
    apply congrArg (fun t : Fˣ => (ψ (t : F) : ℂ))
    exact ratio_act a⁻¹ u
  have hm : MeasurePreserving (fun v : U F => a' * v) μ μ :=
    (measurePreserving_mul_left m a'.1).prod
      ((measurePreserving_mul_left m a'.2.1).prod (measurePreserving_mul_left m a'.2.2))
  change (∫ u, w u * testValue (pullH (Homeomorph.mulLeft a') f) u ∂μ) =
    ∫ u, w u * testValue f u ∂μ
  simp only [pullH_val]
  change (∫ u, w u * testValue f (a'*u) ∂μ) = _
  simpa only [wr] using hm.integral_comp (Homeomorph.mulLeft a').isClosedEmbedding.measurableEmbedding
    (fun u => w u * testValue f u)

variable [TotallyDisconnectedSpace Fˣ]
lemma exists_supp (m : Measure (Gp F)) [m.IsHaarMeasure] {A : Set Fˣ}
    (hc : IsClosed A) (hn : A.Nonempty) : ∃ D : Distribution (U F),
    IsInvariant (torusActU (F := F)) D ∧ D ≠ 0 ∧ distributionSupport D = ratio ⁻¹' A := by
  let : Nonempty A := hn.to_subtype
  obtain ⟨ν,hν,hν'⟩ := finite_full_measure (Y := A)
  let : IsFiniteMeasure ν := hν
  let : ν.IsOpenPosMeasure := hν'
  let μ := m.prod ν
  let j : Gp F × A → Gp F × Fˣ := Prod.map id Subtype.val
  let e : Gp F × A → U F := coord ∘ j
  have he : IsClosedEmbedding e := coord.isClosedEmbedding.comp
    (IsClosedEmbedding.id.prodMap hc.isClosedEmbedding_subtypeVal)
  let D := weightedDist μ e (fun _ => 1) he continuous_const
  have hs : distributionSupport D = ratio ⁻¹' A := by
    rw [show distributionSupport D = range e from supp_weighted μ e he]
    ext u
    obtain ⟨⟨x,t⟩,rfl⟩ := coord.surjective u
    simp only [mem_preimage, ratio_coord]
    constructor
    · rintro ⟨⟨y,z⟩, hz⟩
      have hh : z.val = t := congrArg Prod.snd (coord.injective hz)
      exact hh ▸ z.prop
    · intro ht
      exact ⟨(x,⟨t,ht⟩), rfl⟩
  refine ⟨D, ?_, ?_, hs⟩
  · intro a f
    refine ⟨pullH (actUH a⁻¹) f, fun u => by simp, ?_⟩
    let E : Gp F × A ≃ₜ Gp F × A := trH a⁻¹
    have hm' : MeasurePreserving E μ μ := by
      rw [show (E : Gp F × A → Gp F × A) = Prod.map (fun x : Gp F => a⁻¹*x) id from
        funext (fun w => by rw [show E w = (a⁻¹ * w.1,w.2) from trH_val _ _]; rfl)]
      exact (measurePreserving_mul_left m a⁻¹).prod (MeasurePreserving.id ν)
    change (∫ w, (1 : ℂ) * testValue (pullH (actUH a⁻¹) f) (e w) ∂μ) = _
    simp only [one_mul, pullH_val, actUH_val]
    have heq (w : Gp F × A) : torusActU a⁻¹ (e w) = e (E w) := by simp [e,j,E]
    simpa only [heq, D, weighted_val, one_mul] using
      hm'.integral_comp (E.isClosedEmbedding.measurableEmbedding) (fun w => testValue f (e w))
  · intro h0
    obtain ⟨t,ht⟩ := hn
    have hmem : coord ((1 : Gp F),t) ∈ distributionSupport D := by
      rw [hs, mem_preimage, ratio_coord]; exact ht
    exact hmem ⟨univ, isOpen_univ, mem_univ _, fun f _ => by simp [h0]⟩
end
end OMA.S_mo_279930

open OMA.S_mo_279930 Set Topology TopologicalSpace MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_279930.main := by
  intro p hp F hi ha hf
  let : IsUltrametricDist F := IsUltrametricDist.of_normedAlgebra (Padic p)
  let : ProperSpace F := FiniteDimensional.proper (Padic p) F
  let : SecondCountableTopology F := inferInstance
  let : LocallyCompactSpace Fˣ := (vopen (F := F)).locallyCompactSpace
  let : SecondCountableTopology Fˣ := (vopen (F := F)).isEmbedding.secondCountableTopology
  let : TotallyDisconnectedSpace Fˣ := (vopen (F := F)).isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let : MeasurableSpace Fˣ := borel Fˣ
  let : BorelSpace Fˣ := ⟨rfl⟩
  obtain ⟨S,hSc,hS,hS1,_⟩ := local_compact_clopen (Y := Gp F) isOpen_univ (mem_univ 1)
  let C : PositiveCompacts (Gp F) := ⟨⟨S,hSc⟩, ⟨1, by rwa [hS.2.interior_eq]⟩⟩
  let m : Measure (Gp F) := Measure.haarMeasure C
  let : m.IsHaarMeasure := by dsimp [m]; infer_instance
  let χ := indTest S hS hSc
  have hχ : (∫ x, testValue χ x ∂m) = 1 := by
    simp only [χ, ind_val, integral_indicator hS.2.measurableSet, setIntegral_const]
    have hm : m S = 1 := Measure.haarMeasure_self (K₀ := C)
    simp [measureReal_def, hm]
  have extn (D : Distribution (U F)) (hD : IsInvariant (torusActU (F := F)) D) := extend_any m χ hχ D hD
  obtain ⟨D,hDi,hDn,_⟩ := exists_supp m (A := {1}) isClosed_singleton ⟨1, rfl⟩
  refine ⟨⟨D, extn D hDi, hDn⟩, ?_, ?_, extn⟩
  · intro K
    constructor
    · rintro ⟨d, ⟨T,hTi,hTr⟩,hdn,rfl⟩
      exact supp_desc d (inv_U T d hTi hTr) hdn
    · rintro ⟨A,hA,hAn,rfl⟩
      obtain ⟨d,hdi,hdn,hd⟩ := exists_supp m hA hAn
      exact ⟨d,extn d hdi,hdn,hd⟩
  · intro ψ hψ ν hν
    let : ν.IsHaarMeasure := hν
    obtain ⟨d,hdi,hd⟩ := charAux ψ hψ ν
    exact ⟨d,extn d hdi,hd⟩
