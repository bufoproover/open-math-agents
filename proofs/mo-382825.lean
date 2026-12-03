import OMAStatements.S_mo_382825

open MeasureTheory Set Filter TopologicalSpace InnerProductSpace Module
open scoped ENNReal InnerProductSpace Topology

namespace KroneckerProof

lemma commonEigen {ι E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    (A : ι → End ℂ E) (hc : ∀ i j, Commute (A i) (A j)) :
    ∃ v : E, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, A i v = c • v := by
  let P : Set (Submodule ℂ E) := {S | S ≠ ⊥ ∧ ∀ i, ∀ x ∈ S, A i x ∈ S}
  have ht : (⊤ : Submodule ℂ E) ∈ P := ⟨top_ne_bot, by simp⟩
  obtain ⟨S, ⟨hS,hA⟩, hmin⟩ := (wellFounded_lt (α := Submodule ℂ E)).has_min P ⟨⊤,ht⟩
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS
  obtain ⟨v,hv⟩ := exists_ne (0 : S)
  refine ⟨v, fun h => hv (Subtype.ext h), fun i => ?_⟩
  let T : End ℂ S := (A i).restrict (hA i)
  obtain ⟨c,hc'⟩ := T.exists_eigenvalue
  let W := S ⊓ (A i).eigenspace c
  have hWP : W ∈ P := by
    constructor
    · obtain ⟨u, hu⟩ := hc'.exists_hasEigenvector
      intro hbot
      have hm : (u : E) ∈ W := ⟨u.property, Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hu.1))⟩
      rw [hbot] at hm
      exact hu.2 (Subtype.ext (by simpa using hm))
    · intro j x hx
      have hx' := Module.End.mem_eigenspace_iff.mp hx.2
      refine ⟨hA j x hx.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
      calc
        A i (A j x) = A j (A i x) := congrArg (fun L : End ℂ E => L x) (hc i j).eq
        _ = c • A j x := by rw [hx', map_smul]
  have hw : W = S := (eq_or_lt_of_le (show W ≤ S from inf_le_left)).resolve_right (hmin W hWP)
  exact ⟨c, Module.End.mem_eigenspace_iff.mp ((show (v : E) ∈ W from hw.symm ▸ v.property).2)⟩

set_option maxHeartbeats 600000 in
lemma averagedOperator {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : G → H →ₗᵢ[ℂ] H) (Uone : ∀ w, U 1 w = w)
    (Umul : ∀ g h w, U (g*h) w = U g (U h w)) (w : H) (hw : w ≠ 0)
    (hc : Continuous (fun g => U g w)) : ∃ T : H →L[ℂ] H,
      T ≠ 0 ∧ T.toLinearMap.IsSymmetric ∧ IsCompactOperator T ∧
      (∀ g y, U g (T y) = T (U g y)) ∧
      ∀ y, T y ≠ 0 → ∃ g : G, ⟪U g w,y⟫_ℂ ≠ 0 := by
  let R (g : G) : H →L[ℂ] H := rankOne ℂ (U g w) (U g w)
  have hR : Continuous R := by
    simp only [R, rankOne_def]
    exact isBoundedBilinearMap_smulRight.continuous.comp₂ ((innerSL ℂ).continuous.comp hc) hc
  have hi : Integrable R μ := hR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let T := ∫ g, R g ∂μ
  have heval (y : H) : T y = ∫ g, ⟪U g w,y⟫_ℂ • U g w ∂μ := by
    rw [ContinuousLinearMap.integral_apply hi]
    simp only [R, rankOne_apply]
  have hiy (y : H) : Integrable (fun g => ⟪U g w,y⟫_ℂ • U g w) μ :=
    hi.apply_continuousLinearMap y
  have hnon : T ≠ 0 := by
    intro ht
    have hval : (∫ g, ‖⟪w,U g w⟫_ℂ‖ ^ 2 ∂μ) = 0 := by
      have he := (innerSL ℂ w).integral_comp_comm (hiy w)
      change (∫ g, ⟪w,⟪U g w,w⟫_ℂ • U g w⟫_ℂ ∂μ) = ⟪w,∫ g, ⟪U g w,w⟫_ℂ • U g w ∂μ⟫_ℂ at he
      rw [← heval, ht] at he
      simp only [zero_apply, inner_zero_right, inner_smul_right, ← inner_conj_symm (𝕜 := ℂ) (U _ _) w, ← Complex.normSq_eq_conj_mul_self, ← Complex.norm_mul_self_eq_normSq, ← pow_two, integral_complex_ofReal] at he
      exact_mod_cast he
    have hp (g : G) : 0 ≤ ‖⟪w,U g w⟫_ℂ‖ ^ 2 := by positivity
    have hcn : Continuous (fun g => ‖⟪w,U g w⟫_ℂ‖ ^ 2) := (continuous_const.inner hc).norm.pow _
    have hin : Integrable (fun g => ‖⟪w,U g w⟫_ℂ‖ ^ 2) μ := hcn.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hs : IsOpen (Function.support (fun g => ‖⟪w,U g w⟫_ℂ‖ ^ 2)) := isOpen_ne_fun hcn continuous_const
    have hs₁ : (1 : G) ∈ Function.support (fun g => ‖⟪w,U g w⟫_ℂ‖ ^ 2) := by simp [Function.mem_support, Uone, hw]
    have hpos := (integral_pos_iff_support_of_nonneg hp hin).mpr (hs.measure_pos μ ⟨1,hs₁⟩)
    exact hpos.ne' hval
  have hsym : T.toLinearMap.IsSymmetric := by
    intro l r
    change ⟪T l,r⟫_ℂ = ⟪l,T r⟫_ℂ
    have h₁ := (innerSL ℂ r).integral_comp_comm (hiy l)
    change (∫ g, ⟪r,⟪U g w,l⟫_ℂ • U g w⟫_ℂ ∂μ) = ⟪r,∫ g, ⟪U g w,l⟫_ℂ • U g w ∂μ⟫_ℂ at h₁
    have h₁' := congrArg (starRingEnd ℂ) h₁
    rw [← integral_conj] at h₁'
    simp only [inner_conj_symm] at h₁'
    have h₂ := (innerSL ℂ l).integral_comp_comm (hiy r)
    change (∫ g, ⟪l,⟪U g w,r⟫_ℂ • U g w⟫_ℂ ∂μ) = ⟪l,∫ g, ⟪U g w,r⟫_ℂ • U g w ∂μ⟫_ℂ at h₂
    rw [heval, heval, ← h₁', ← h₂]
    apply integral_congr_ae
    apply ae_of_all
    intro g
    simp only [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
  have hcomp : IsCompactOperator T := by
    let K := compactOperator (RingHom.id ℂ) H H
    have hs : IsClosed (K : Set (H →L[ℂ] H)) := isClosed_setOfPred_isCompactOperator
    change T ∈ K
    apply ((K.restrictScalars ℝ).convex).integral_mem hs _ hi
    apply ae_of_all
    intro g
    have ht : IsCompactOperator (ContinuousLinearMap.id ℂ ℂ) := (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance
    have he := (ht.comp_clm (innerSL ℂ (U g w))).clm_comp (ContinuousLinearMap.toSpanSingleton ℂ (U g w))
    change IsCompactOperator (⇑((ContinuousLinearMap.toSpanSingleton ℂ (U g w)).comp ((ContinuousLinearMap.id ℂ ℂ).comp (innerSL ℂ (U g w))))) at he
    change IsCompactOperator (⇑(R g))
    convert he using 1
    funext y
    simp [R, rankOne_apply]
  have hcomm (g : G) (y : H) : U g (T y) = T (U g y) := by
    rw [heval, heval, ← (U g).integral_comp_comm (fun t => ⟪U t w,y⟫_ℂ • U t w)]
    have hp := (measurePreserving_mul_left μ g).integral_comp (Homeomorph.mulLeft g).measurableEmbedding (fun t => ⟪U t w,U g y⟫_ℂ • U t w)
    rw [← hp]
    apply integral_congr_ae
    exact ae_of_all _ fun t => by simp only [Umul, (U g).inner_map_map, map_smul]
  refine ⟨T,hnon,hsym,hcomp,hcomm,fun y hy => ?_⟩
  by_contra! hh
  apply hy
  simp [heval, hh]

set_option maxHeartbeats 600000 in
lemma charFromOperator {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : G → H →ₗᵢ[ℂ] H) (Uone : ∀ w, U 1 w = w)
    (Umul : ∀ g h w, U (g*h) w = U g (U h w)) (w : H) (x : G)
    (horth : ∀ v : H, U x v = v → ∀ g : G, ⟪U g w,v⟫_ℂ = 0)
    (hc : Continuous (fun g => U g w)) (T : H →L[ℂ] H) (hnon : T ≠ 0)
    (hsym : T.toLinearMap.IsSymmetric) (hcomp : IsCompactOperator T)
    (hcomm : ∀ g y, U g (T y) = T (U g y))
    (hdet : ∀ y, T y ≠ 0 → ∃ g : G, ⟪U g w,y⟫_ℂ ≠ 0) :
    ∃ χ : PontryaginDual G, χ x ≠ 1 := by
  classical
  let E := Module.End.eigenspace T.toLinearMap
  have he : ∃ c : ℂ, c ≠ 0 ∧ E c ≠ ⊥ := by
    by_contra! hh
    have hp : (⨆ c, E c) ≤ LinearMap.ker T.toLinearMap := by
      apply iSup_le
      intro c
      by_cases h : c = 0
      · subst c
        intro y hy
        have hh' : T y = (0 : ℂ) • y := Module.End.mem_eigenspace_iff.mp hy
        simpa using hh'
      · rw [hh c h]; exact bot_le
    have hd : (⨆ c, E c).topologicalClosure = ⊤ :=
      Submodule.topologicalClosure_eq_top_iff.mpr (T.orthogonalComplement_iSup_eigenspaces_eq_bot hcomp hsym)
    apply hnon
    ext y
    have hle : closure (↑(⨆ c, E c) : Set H) ⊆ {y | T y = 0} :=
      closure_minimal hp (isClosed_eq T.continuous continuous_const)
    have hy : y ∈ (↑((⨆ c, E c).topologicalClosure) : Set H) := by rw [hd]; trivial
    exact hle hy
  obtain ⟨c,hc₀,hE⟩ := he
  have : FiniteDimensional ℂ (E c) := T.finite_dimensional_eigenspace hcomp c hc₀
  have : Nontrivial (E c) := Submodule.nontrivial_iff_ne_bot.mpr hE
  have hu (g : G) (v : H) (hv : v ∈ E c) : U g v ∈ E c := by
    apply Module.End.mem_eigenspace_iff.mpr
    change T (U g v) = _
    rw [← hcomm, show T v = c • v from Module.End.mem_eigenspace_iff.mp hv, map_smul]
  let A (g : G) : End ℂ (E c) := (U g).toLinearMap.restrict (hu g)
  have ha (g h : G) : Commute (A g) (A h) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change U g (U h v) = U h (U g v)
    rw [← Umul, ← Umul, mul_comm]
  obtain ⟨v,hv,hcoef⟩ := commonEigen A ha
  choose d hd using hcoef
  have hv₀ : (v : H) ≠ 0 := fun h => hv (Subtype.ext h)
  have hd' (g : G) : U g v = d g • (v : H) := congrArg Subtype.val (hd g)
  have hvT : T v ≠ 0 := by
    rw [show T v = c • (v : H) from Module.End.mem_eigenspace_iff.mp v.property]
    exact smul_ne_zero hc₀ hv₀
  obtain ⟨b,hb⟩ := hdet v hvT
  have hdx : d x ≠ 1 := by
    intro h
    have hf : U x v = v := by simpa [h] using hd' x
    exact hb (horth v hf b)
  have hinj : Function.Injective (fun z : ℂ => z • (v : H)) := smul_left_injective ℂ hv₀
  have hnorm (g : G) : ‖d g‖ = 1 := by
    have hh := congrArg norm (hd' g)
    change ‖U g v‖ = ‖d g • (v : H)‖ at hh
    rw [(U g).norm_map, norm_smul] at hh
    have hvp := norm_pos_iff.mpr hv₀
    nlinarith
  have hd1 : d 1 = 1 := hinj (by simpa only [Uone, one_smul] using (hd' 1).symm)
  have hdm (g h : G) : d (g*h) = d g * d h := by
    apply hinj
    change d (g*h) • (v : H) = (d g * d h) • (v : H)
    rw [← hd', Umul, hd' h, map_smul, hd' g, smul_smul, mul_comm]
  have hdcont : Continuous d := by
    have hdform (g : G) : ⟪U (g⁻¹*b) w,v⟫_ℂ = d g * ⟪U b w,v⟫_ℂ := by
      calc
        _ = ⟪U g (U (g⁻¹*b) w),U g v⟫_ℂ := ((U g).inner_map_map _ _).symm
        _ = _ := by rw [← Umul, ← mul_assoc, mul_inv_cancel, one_mul, hd' g, inner_smul_right]
    have hh : d = fun g => ⟪U (g⁻¹*b) w,v⟫_ℂ / ⟪U b w,v⟫_ℂ := by
      funext g
      rw [hdform, mul_div_cancel_right₀ _ hb]
    rw [hh]
    exact ((hc.comp (continuous_id.inv.mul continuous_const)).inner continuous_const).div_const _
  have hs (g : G) : d g ∈ Submonoid.unitSphere ℂ := by
    change dist (d g) 0 = 1
    rw [dist_zero_right]
    exact hnorm g
  let χ : G →ₜ* Circle :=
    { toFun := fun g => ⟨d g, hs g⟩
      map_one' := Circle.ext hd1
      map_mul' := fun g h => Circle.ext (hdm g h)
      continuous_toFun := hdcont.subtype_mk hs }
  exact ⟨χ, fun heq => hdx (congrArg (fun z : Circle => (z : ℂ)) heq)⟩

set_option maxHeartbeats 600000 in
lemma separates {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] {x : G} (hx : x ≠ 1) : ∃ χ : PontryaginDual G, χ x ≠ 1 := by
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let μ := Measure.haarMeasure (⊤ : PositiveCompacts G)
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts G))⟩
  let H := Lp ℂ 2 μ
  let J := ContinuousMap.toLp (E := ℂ) 2 μ ℂ
  have hJ : Function.Injective J := ContinuousMap.toLp_injective μ
  have mp (g : G) : MeasurePreserving (fun s => g * s) μ μ := measurePreserving_mul_left μ g
  let U (g : G) : H →ₗᵢ[ℂ] H := Lp.compMeasurePreservingₗᵢ ℂ _ (mp g)
  have Uone (w : H) : U 1 w = w := by
    have he : (fun s : G => (1 : G) * s) = id := by ext; simp
    have h : Lp.compMeasurePreserving (E := ℂ) (p := 2) _ (mp 1) = Lp.compMeasurePreserving id (MeasurePreserving.id μ) := by
      congr 1
    change Lp.compMeasurePreserving _ (mp 1) w = w
    rw [h, Lp.compMeasurePreserving_id]
    rfl
  have Umul (g h : G) (w : H) : U (g*h) w = U g (U h w) := by
    change Lp.compMeasurePreserving _ (mp (g*h)) w = Lp.compMeasurePreserving _ (mp g) (Lp.compMeasurePreserving _ (mp h) w)
    rw [← AddMonoidHom.comp_apply, ← Lp.compMeasurePreserving_comp]
    congr 2
    ext s
    simp [mul_left_comm, mul_assoc]
  let tr (f : C(G,ℂ)) (g : G) : C(G,ℂ) := ⟨fun s => f (g*s), f.continuous.comp (continuous_const.mul continuous_id)⟩
  have htr (f : C(G,ℂ)) (g : G) : U g (J f) = J (tr f g) := by
    apply Lp.ext
    have he := (mp g).quasiMeasurePreserving.ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f)
    have he' := Lp.coeFn_compMeasurePreserving (J f) (mp g)
    filter_upwards [he, he', ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (tr f g)] with s hs hs' hs''
    exact hs'.trans (hs.trans hs''.symm)
  obtain ⟨f₀,hf0,hfx,_⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := (1 : G))) (isClosed_singleton (x := x)) (by simp [hx.symm])
  let f : C(G,ℂ) := ⟨fun s => (f₀ s : ℂ), Complex.continuous_ofReal.comp f₀.continuous⟩
  let v : G → H := fun g => U g (J f)
  have hv : Continuous v := by
    let F : C(G × G,ℂ) := ⟨fun p => f (p.1*p.2), f.continuous.comp (continuous_fst.mul continuous_snd)⟩
    have h : Continuous (fun g : G => F.curry g) := F.curry.continuous
    convert J.continuous.comp h using 1
    ext g : 1
    exact htr f g
  have hmove : U x (J f) ≠ J f := by
    rw [htr]
    intro h
    have hh := congrArg (fun m : C(G,ℂ) => m 1) (hJ h)
    have h0 : f₀ 1 = 0 := hf0 (mem_singleton 1)
    have h1 : f₀ x = 1 := hfx (mem_singleton x)
    change (f₀ (x * 1) : ℂ) = (f₀ 1 : ℂ) at hh
    simp [h0,h1] at hh
  let w : H := U x (J f) - J f
  have hw : w ≠ 0 := sub_ne_zero.mpr hmove
  have hco : Continuous (fun g => U g w) := by
    have he (g : G) : U g w = v (g*x) - v g := by simp only [w, map_sub, v, Umul]
    simp only [he]
    exact (hv.comp (continuous_id.mul continuous_const)).sub hv
  have horth (y : H) (hy : U x y = y) (g : G) : ⟪U g w,y⟫_ℂ = 0 := by
    have he : U g (U x (J f)) = U x (U g (J f)) := by rw [← Umul, ← Umul, mul_comm]
    rw [show w = U x (J f) - J f from rfl, map_sub, inner_sub_left, he, ← hy, (U x).inner_map_map]
    rw [hy, sub_self]
  obtain ⟨T,hT,hTs,hTc,hTu,hdet⟩ := averagedOperator (μ := μ) U Uone Umul w hw hco
  exact charFromOperator U Uone Umul w x horth hco T hT hTs hTc hTu hdet

lemma infiniteOrder {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (h : ∀ n : ℕ, 0 < n → ∃ g : G, g ^ n ≠ 1) : ∃ a : G, ∀ n : ℕ, 0 < n → a ^ n ≠ 1 := by
  let K (n : ℕ) := (powMonoidHom (α := G) (n+1)).ker
  have hc (n : ℕ) : IsClosed (K n : Set G) := isClosed_eq (continuous_id.pow _) continuous_const
  have hd (n : ℕ) : Dense (K n : Set G)ᶜ := by
    rw [dense_iff_closure_eq, closure_compl, ← Set.compl_empty, compl_inj_iff]
    by_contra hne
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hne
    have hn : (K n : Set G) ∈ 𝓝 (1 : G) := by
      have he : Continuous (fun y : G => x * y) := continuous_const.mul continuous_id
      have hcont : Tendsto (fun y : G => x * y) (𝓝 1) (𝓝 x) := by simpa only [mul_one] using (he.continuousAt (x := (1 : G))).tendsto
      have hz : ∀ᶠ y in 𝓝 (1 : G), x * y ∈ (K n : Set G) := hcont (mem_interior_iff_mem_nhds.mp hx)
      filter_upwards [hz] with y hy
      simpa using (K n).mul_mem ((K n).inv_mem (interior_subset hx)) hy
    have hopen : IsOpen (K n : Set G) := Subgroup.isOpen_of_mem_nhds (K n) hn
    have : DiscreteTopology (G ⧸ K n) := QuotientGroup.discreteTopology hopen
    have : Finite (G ⧸ K n) := finite_of_compact_of_discrete
    letI := Fintype.ofFinite (G ⧸ K n)
    let c := Fintype.card (G ⧸ K n)
    obtain ⟨g,hg⟩ := h (c * (n+1)) (Nat.mul_pos Fintype.card_pos (Nat.succ_pos n))
    apply hg
    rw [pow_mul]
    have hq : ((g ^ c : G) : G ⧸ K n) = 1 := by rw [QuotientGroup.mk_pow]; exact pow_card_eq_one
    exact (QuotientGroup.eq_one_iff _).mp hq
  obtain ⟨a,ha⟩ := (dense_iInter_of_isOpen_nat (fun n => (hc n).isOpen_compl) hd).nonempty
  refine ⟨a, fun n hn => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact mem_iInter.mp ha k

lemma recurrence {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [FirstCountableTopology G]
    (a : G) (U : Set G) (hU : U ∈ 𝓝 1) (N : ℕ) : ∃ n ≥ N, a ^ n ∈ U := by
  obtain ⟨b, φ, hφ, hb⟩ := SeqCompactSpace.tendsto_subseq (fun n : ℕ => a ^ n)
  have hb' : Tendsto (fun n : ℕ => a ^ φ (n+N) / a ^ φ n) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
    have h' : Tendsto (fun n : ℕ => (a ^ φ (n+N), a ^ φ n)) atTop (𝓝 (b,b)) := (hb.comp h).prodMk_nhds hb
    have hp : Continuous (fun p : G × G => p.1 / p.2) := continuous_fst.div' continuous_snd
    simpa only [Function.comp_def, div_self'] using hp.continuousAt.tendsto.comp h'
  have he : ∀ᶠ n in atTop, a ^ φ (n+N) / a ^ φ n ∈ U := hb' hU
  obtain ⟨i, hi⟩ := he.exists
  have hni (m : ℕ) : φ i + m ≤ φ (i+m) := by
    induction m with
    | zero => simp
    | succ n hn =>
      have hs : φ (i+n) < φ (i+(n+1)) := hφ (by omega)
      omega
  refine ⟨φ (i+N) - φ i, by have := hni N; omega, ?_⟩
  have hh : φ (i+N) - φ i + φ i = φ (i+N) := Nat.sub_add_cancel (by have := hni N; omega)
  have hrew : a ^ (φ (i+N) - φ i) = a ^ φ (i+N) / a ^ φ i := by
    nth_rw 2 [← hh]
    rw [pow_add, mul_div_cancel_right]
  rwa [hrew]

lemma denseEval {G : Type*} [CommGroup G] [TopologicalSpace G]
    (a : G) (h : ∀ n : ℕ, 0 < n → ∃ χ : PontryaginDual G, χ (a ^ n) ≠ 1) :
    DenseRange (fun χ : PontryaginDual G => χ a) := by
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let m : PontryaginDual G →* Circle := { toFun := fun χ => χ a, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let S : AddSubgroup (AddCircle (1 : ℝ)) := (m.range.toAddSubgroup).comap
    { toFun := fun t => Additive.ofMul (AddCircle.toCircle t)
      map_zero' := AddCircle.toCircle_zero
      map_add' := AddCircle.toCircle_add }
  have hd : Dense (S : Set (AddCircle (1 : ℝ))) := by
    apply AddCircle.dense_addSubgroup_iff_ne_zmultiples.mpr
    intro t ht he
    obtain ⟨χ,hχ⟩ := h (addOrderOf t) (Nat.pos_of_ne_zero ht)
    obtain ⟨u,hu⟩ := e.surjective (χ a)
    have hu' : AddCircle.toCircle u = χ a := by simpa only [e, AddCircle.homeomorphCircle_apply] using hu
    have hm : u ∈ S := ⟨χ, hu'.symm⟩
    rw [he] at hm
    obtain ⟨k,hk⟩ := hm
    have hz : addOrderOf t • u = 0 := by
      rw [← hk, ← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul, addOrderOf_nsmul_eq_zero, zsmul_zero]
    apply hχ
    rw [map_pow, ← hu', ← AddCircle.toCircle_nsmul, hz, AddCircle.toCircle_zero]
  have hh := e.surjective.denseRange.dense_image e.continuous hd
  refine hh.mono ?_
  rintro w ⟨u,hu,rfl⟩
  rw [show e u = AddCircle.toCircle u from AddCircle.homeomorphCircle_apply _ _]
  exact hu

lemma circleDensePow : ∃ b : Circle, DenseRange (fun i : ℤ => b ^ i) := by
  let a : AddCircle (1:ℝ) := (Real.sqrt 2 : ℝ)
  have ha : DenseRange (fun i : ℤ => i • a) := AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irrational_sqrt_two)
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hh := e.surjective.denseRange.comp ha e.continuous
  refine ⟨AddCircle.toCircle a, ?_⟩
  simpa only [Function.comp_def, e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul] using hh

lemma nearRoot (b z : Circle) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∃ t : Circle, dist t z < r ∧ t ^ k = b := by
  have he : ∀ᶠ u : ℝ in 𝓝 0, dist (z * Circle.exp u) z < r := by
    apply ((continuous_const.mul Circle.exp.continuous).dist continuous_const).continuousAt.eventually_lt continuousAt_const
    simpa using hr
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.pi / δ)
  have hN' : 0 < (N : ℝ) := (div_pos Real.pi_pos hδ).trans hN
  refine ⟨N, fun k hk => ?_⟩
  have hk' : 0 < (k : ℝ) := hN'.trans_le (by exact_mod_cast hk)
  let w : Circle := b / z ^ k
  let u : ℝ := Complex.arg (w : ℂ) / k
  refine ⟨z * Circle.exp u, hδ' ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos hk']
    have harg : |Complex.arg (w : ℂ)| ≤ Real.pi := Complex.abs_arg_le_pi _
    exact (div_le_div_of_nonneg_right harg hk'.le).trans_lt ((div_lt_iff₀ hk').mpr (by
      have hle : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have ht := (div_lt_iff₀ hδ).mp hN
      nlinarith))
  · rw [mul_pow, ← Circle.exp_natCast_mul]
    have heq : (k : ℝ) * u = Complex.arg (w : ℂ) := by dsimp [u]; field_simp
    rw [heq, Circle.exp_arg]
    dsimp [w]
    rw [mul_comm, div_mul_cancel]

set_option maxHeartbeats 450000 in
lemma charNet {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (a : G) (ha : DenseRange (fun χ : PontryaginDual G => χ a)) (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) (z : Circle) :
    ∃ χ : PontryaginDual G, dist (χ a) z < ε ∧ ∀ w : Circle,
      ∃ b : (Subgroup.zpowers a).topologicalClosure, dist b 1 < r ∧ dist (χ b) w < ε := by
  classical
  obtain ⟨b,hb⟩ := circleDensePow
  let V (i : ℤ) := Metric.ball (b ^ i) (ε/2)
  have hcov : (univ : Set Circle) ⊆ ⋃ i, V i := by
    intro w _
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := Metric.mem_closure_iff.mp (hb w) (ε/2) (half_pos hε)
    exact mem_iUnion.mpr ⟨i, by simpa [V, dist_comm] using hi⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V (fun _ => Metric.isOpen_ball) hcov
  obtain ⟨N,hN⟩ := nearRoot b z hε
  let U (i : ℤ) : Set G := {x | dist (x ^ i) 1 < r}
  have hU (i : ℤ) : U i ∈ 𝓝 (1 : G) := by
    have hc : Continuous (fun x : G => dist (x ^ i) 1) := (continuous_id.zpow i).dist continuous_const
    apply IsOpen.mem_nhds (isOpen_lt hc continuous_const)
    simpa [U] using hr
  have hUs : (⋂ i ∈ s, U i) ∈ 𝓝 (1 : G) := (Filter.biInter_finset_mem s).mpr fun i _ => hU i
  obtain ⟨k,hk,hka⟩ := recurrence a _ hUs N
  obtain ⟨t,ht,htk⟩ := hN k hk
  let W (i : ℤ) : Set Circle := {v | dist ((v ^ k) ^ i) (b ^ i) < ε/2}
  have hW (i : ℤ) : W i ∈ 𝓝 t := by
    have hc : Continuous (fun v : Circle => dist ((v ^ k) ^ i) (b ^ i)) := ((continuous_id.pow k).zpow i).dist continuous_const
    apply IsOpen.mem_nhds (isOpen_lt hc continuous_const)
    simpa [W,htk] using half_pos hε
  have hWs : Metric.ball z ε ∩ (⋂ i ∈ s, W i) ∈ 𝓝 t := inter_mem (Metric.isOpen_ball.mem_nhds ht) ((Filter.biInter_finset_mem s).mpr fun i _ => hW i)
  obtain ⟨v,hv,hvt⟩ := mem_closure_iff_nhds.mp (ha t) _ hWs
  obtain ⟨χ,rfl⟩ := hvt
  refine ⟨χ,hv.1, fun w => ?_⟩
  obtain ⟨i,hif,hi⟩ := mem_iUnion₂.mp (hs (mem_univ w))
  have h₁ := mem_iInter₂.mp hka i hif
  have h₂ := mem_iInter₂.mp hv.2 i hif
  let l : (Subgroup.zpowers a).topologicalClosure := ⟨(a ^ k) ^ i, Subgroup.le_topologicalClosure _ (by rw [← zpow_natCast, ← zpow_mul]; exact Subgroup.zpow_mem_zpowers _ _)⟩
  refine ⟨l,h₁,?_⟩
  change dist (χ ((a ^ k) ^ i)) w < ε
  rw [map_zpow, map_pow]
  have he₁ : dist (w : Circle) (b ^ i) < ε / 2 := hi
  have he₂ : dist ((χ a ^ k) ^ i) (b ^ i) < ε / 2 := h₂
  exact (dist_triangle_right _ _ (b ^ i)).trans_lt (by linarith)

lemma coverOfPoints {X A : Type*} [TopologicalSpace X] (U : A → Opens X)
    (h : ∀ x, ∃ b, x ∈ U b) : IsOpenCover U := by
  apply IsOpenCover.mk
  apply le_antisymm le_top
  intro x _
  change x ∈ (⨆ b, U b)
  exact Opens.mem_iSup.mpr (h x)

lemma leftDist (x y z : Circle) : dist (x*y) (x*z) = dist y z := by
  change dist (↑(x*y) : ℂ) (↑(x*z) : ℂ) = dist (y : ℂ) (z : ℂ)
  simp only [Circle.coe_mul, dist_eq_norm, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]

lemma clopenChoice {X A : Type*} [TopologicalSpace X] [TotallyDisconnectedSpace X]
    [T2Space X] [CompactSpace X] [TopologicalSpace A] (U : A → Opens X)
    (hU : IsOpenCover U) : ∃ f : C(X, A), ∀ x, x ∈ U (f x) := by
  classical
  obtain ⟨n, W, hW, hcov, hdis⟩ := hU.exists_finite_nonempty_disjoint_clopen_cover
  have hex (x : X) : ∃ j : Fin n, x ∈ W j := mem_iUnion.mp (hcov (mem_univ x))
  choose j hj using hex
  choose a ha using fun k => (hW k).2
  have huniq (x : X) (k : Fin n) (hx : x ∈ W k) : j x = k := by
    by_contra hn
    have hd : Disjoint (W (j x)) (W k) := hdis hn
    exact (Set.disjoint_left.mp (show Disjoint (W (j x) : Set X) (W k : Set X) from by exact_mod_cast hd)) (hj x) hx
  let f : X → A := fun x => a (j x)
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have he : f =ᶠ[𝓝 x] fun _ => f x := by
      filter_upwards [(W (j x)).isOpen.mem_nhds (hj x)] with y hy
      exact congrArg a (huniq y _ hy)
    exact continuousAt_const.congr he.symm
  exact ⟨⟨f, hf⟩, fun x => ha (j x) (hj x)⟩

set_option maxHeartbeats 600000 in
lemma conditional {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (a : G) (H : Subgroup G) (hH : IsClosed (H : Set G))
    (hchar : ∀ (r ε : ℝ), 0 < r → 0 < ε → ∀ z : Circle,
      ∃ χ : PontryaginDual G, dist (χ a) z < ε ∧ ∀ w : Circle,
        ∃ b : H, dist b 1 < r ∧ dist (χ b) w < ε) :
    ∃ F : C(ℕ → Bool, G), a ∈ range F ∧ (∀ g : G, ∃ x, g / F x ∈ H) ∧
      ∀ (f : C(ℕ → Bool, Circle)) ε, 0 < ε → ∃ χ : PontryaginDual G, ∀ x, dist (χ (F x)) (f x) < ε := by
  classical
  let X := ℕ → Bool
  obtain ⟨f₀, hf₀, hsurj⟩ := exists_nat_bool_continuous_surjective_of_compact G
  obtain ⟨x₀, hx₀⟩ := hsurj a
  have hcH : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have : CompleteSpace H := inferInstance
  let f₀c : C(X, G) := ⟨f₀, hf₀⟩
  let S : Set C(X, H) := {g | g x₀ = 1}
  have hS : IsClosed S := isClosed_eq (continuous_eval_const x₀) continuous_const
  have : CompleteSpace S := hS.completeSpace_coe
  have : Nonempty S := ⟨⟨1, rfl⟩⟩
  let F (g : S) : C(X,G) := f₀c * (⟨(↑), continuous_subtype_val⟩ : C(H,G)).comp g.val
  have hF : Continuous F := continuous_const.mul (continuous_const.compCM continuous_subtype_val)
  have hFa (g : S) : F g x₀ = a := by
    change f₀ x₀ * ((g.val x₀ : H) : G) = a
    rw [show g.val x₀ = 1 from g.property, hx₀]
    exact mul_one _
  let approx (f : C(X,Circle)) (ε : ℝ) : Set S := {g | ∃ χ : PontryaginDual G,
    dist ((⟨χ, χ.continuous⟩ : C(G,Circle)).comp (F g)) f < ε}
  have ho (f : C(X,Circle)) (ε : ℝ) : IsOpen (approx f ε) := by
    rw [show approx f ε = ⋃ χ : PontryaginDual G, {g | dist ((⟨χ, χ.continuous⟩ : C(G,Circle)).comp (F g)) f < ε} by ext; simp [approx]]
    exact isOpen_iUnion fun χ => isOpen_lt ((continuous_const.compCM hF).dist continuous_const) continuous_const
  have hd (f : C(X,Circle)) (ε : ℝ) (hε : 0 < ε) : Dense (approx f ε) := by
    intro g
    rw [Metric.mem_closure_iff]
    intro r hr
    have hmul : Continuous (fun k : C(X,H) => g.val * k) := continuous_const.mul continuous_id
    have hev : ∀ᶠ k : C(X,H) in 𝓝 1, dist (g.val * k) g.val < r := by
      apply (hmul.dist continuous_const).continuousAt.eventually_lt continuousAt_const
      simpa using hr
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hev
    obtain ⟨χ,hχ, hnet⟩ := hchar (δ/2) (ε/2) (by positivity) (by positivity) (f x₀)
    let U (b : H) : Opens X := ⟨{x | dist b 1 < δ/2 ∧ dist (χ (F g x * b)) (f x) < ε/2 ∧ (x ≠ x₀ ∨ b = 1)}, by
      exact isOpen_const.inter ((isOpen_lt ((χ.continuous.comp ((F g).continuous.mul continuous_const)).dist f.continuous) continuous_const).inter ((isOpen_ne_fun continuous_id continuous_const).union isOpen_const))⟩
    have hU : IsOpenCover U := by
      apply coverOfPoints
      intro x
      by_cases hx : x = x₀
      · subst x
        refine ⟨1, ?_⟩
        change dist (1 : H) 1 < δ / 2 ∧ dist (χ (F g x₀ * 1)) (f x₀) < ε / 2 ∧ (x₀ ≠ x₀ ∨ (1 : H) = 1)
        exact ⟨by simpa using half_pos hδ, by simpa [hFa] using hχ, Or.inr rfl⟩
      · obtain ⟨b,hb,hb'⟩ := hnet ((χ (F g x))⁻¹ * f x)
        refine ⟨b, hb, ?_, Or.inl hx⟩
        rw [map_mul]
        have hh := leftDist (χ (F g x)) (χ b) ((χ (F g x))⁻¹ * f x)
        rw [mul_inv_cancel_left] at hh
        exact hh.trans_lt hb'
    obtain ⟨k,hk⟩ := clopenChoice U hU
    have hk' (x : X) : dist (k x) 1 < δ / 2 ∧ dist (χ (F g x * k x)) (f x) < ε / 2 ∧ (x ≠ x₀ ∨ k x = 1) := hk x
    have hk₀ : k x₀ = 1 := (hk' x₀).2.2.resolve_left (fun h => h rfl)
    let v : S := ⟨g.val * k, by change g.val x₀ * k x₀ = 1; rw [show g.val x₀ = 1 from g.property, hk₀, mul_one]⟩
    refine ⟨v, ⟨χ, ?_⟩, ?_⟩
    · apply lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity : 0 ≤ ε / 2)).mpr fun x => ?_) (half_lt_self hε)
      change dist (χ (f₀ x * ((g.val x * k x : H) : G))) (f x) ≤ ε / 2
      have hh : dist (χ ((f₀ x * ↑(g.val x)) * ↑(k x))) (f x) < ε / 2 := (hk' x).2.1
      simpa only [Subgroup.coe_mul, mul_assoc] using hh.le
    · have hkball : k ∈ Metric.ball (1 : C(X,H)) δ :=
        lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity : 0 ≤ δ / 2)).mpr fun x => (hk' x).1.le) (half_lt_self hδ)
      rw [dist_comm]
      exact hball hkball
  obtain ⟨q,hq⟩ := exists_dense_seq (C(X,Circle))
  let e (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  obtain ⟨g,hg⟩ := (dense_iInter_of_isOpen (ι := ℕ × ℕ)
    (fun p => ho (q p.1) (e p.2)) (fun p => hd (q p.1) (e p.2) (he p.2))).nonempty
  refine ⟨F g, ⟨x₀,hFa g⟩, ?_, ?_⟩
  · intro b
    obtain ⟨x,hx⟩ := hsurj b
    refine ⟨x, ?_⟩
    change b / (f₀ x * ↑(g.val x)) ∈ H
    rw [hx, div_mul_eq_div_div, div_self']
    simpa using H.inv_mem (g.val x).property
  · intro f ε hε
    obtain ⟨_, ⟨i,rfl⟩, hi⟩ := Metric.mem_closure_iff.mp (hq f) (ε/2) (half_pos hε)
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨χ,hχ⟩ := mem_iInter.mp hg (i,j)
    refine ⟨χ, fun x => ?_⟩
    have h₁ : dist (χ (F g x)) (q i x) < e j := (ContinuousMap.dist_apply_le_dist (x := x)).trans_lt hχ
    have h₂ : dist (f x) (q i x) < ε/2 := (ContinuousMap.dist_apply_le_dist (x := x)).trans_lt hi
    exact (dist_triangle_right _ _ (q i x)).trans_lt (by dsimp [e] at h₁; linarith)

lemma finalOfF {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (a : G) (F : C(ℕ → Bool,G)) (ha : a ∈ range F)
    (hd : ∀ g : G, ∃ x, g / F x ∈ (Subgroup.zpowers a).topologicalClosure)
    (hinter : ∀ (f : C(ℕ → Bool,Circle)) ε, 0 < ε → ∃ χ : PontryaginDual G, ∀ x, dist (χ (F x)) (f x) < ε) :
    ∃ K : Set G, Perfect K ∧ OMA.S_mo_382825.IsKronecker K ∧ Dense (Subgroup.closure K : Set G) := by
  classical
  have hinj : Function.Injective F := by
    intro x y h
    by_contra hne
    obtain ⟨n,hn⟩ : ∃ n : ℕ, x n ≠ y n := by
      by_contra! hh
      exact hne (funext hh)
    let q : Bool → Circle := fun i => if i = x n then 1 else Circle.exp Real.pi
    have hpos : 0 < dist (q (x n)) (q (y n)) := dist_pos.mpr (by simpa [q, hn.symm] using Circle.exp_pi_ne_one.symm)
    let f : C(ℕ → Bool,Circle) := ⟨fun x => q (x n), (continuous_of_discreteTopology : Continuous q).comp (continuous_apply n)⟩
    obtain ⟨χ,hχ⟩ := hinter f (dist (q (x n)) (q (y n))/2) (half_pos hpos)
    have hx := hχ x
    have hy := hχ y
    rw [h] at hx
    have ht := dist_triangle_left (f x) (f y) (χ (F y))
    change dist (q (x n)) (q (y n)) ≤ _ at ht
    linarith
  refine ⟨range F, ⟨(isCompact_range F.continuous).isClosed, ?_⟩, ?_, ?_⟩
  · apply preperfect_iff_nhds.mpr
    rintro _ ⟨x,rfl⟩ V hV
    have hv' : F ⁻¹' V ∈ 𝓝 x := F.continuous.continuousAt hV
    obtain ⟨t, ⟨y,n,rfl⟩, hxt, ht⟩ := (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).mem_nhds_iff.mp hv'
    let z := Function.update y n (!(x n))
    have hzn : z n ≠ x n := by dsimp [z]; simp
    have hn : z ≠ x := fun hh => hzn (congrFun hh n)
    exact ⟨F z, ⟨ht (PiNat.update_mem_cylinder y n _), mem_range_self _⟩, fun hh => hn (hinj hh)⟩
  · intro f ε hε
    let i : C((ℕ → Bool), ↥(range F)) := ⟨fun x => ⟨F x, mem_range_self x⟩, F.continuous.subtype_mk _⟩
    obtain ⟨χ,hχ⟩ := hinter (f.comp i) ε hε
    refine ⟨χ, ?_⟩
    rintro ⟨_,x,rfl⟩
    change ‖(f (i x) : ℂ) - (χ (F x) : ℂ)‖ < ε
    rw [← dist_eq_norm]
    change dist (f (i x)) (χ (F x)) < ε
    rw [dist_comm]
    exact hχ x
  · let M := (Subgroup.closure (range F)).topologicalClosure
    have hM : (Subgroup.zpowers a).topologicalClosure ≤ M := Subgroup.topologicalClosure_mono (by
      apply Subgroup.zpowers_le.mpr
      exact Subgroup.subset_closure ha)
    intro g
    change g ∈ M
    obtain ⟨x,hx⟩ := hd g
    have hf : F x ∈ M := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (mem_range_self x))
    simpa using M.mul_mem (hM hx) hf

end KroneckerProof

open KroneckerProof

theorem OMA.solution : type_of% @OMA.S_mo_382825.main := by
  intro G _ _ _ _ _ h
  letI := TopologicalSpace.metrizableSpaceMetric G
  obtain ⟨a,ha⟩ := infiniteOrder (G := G) h
  have hde := denseEval a (fun n hn => separates (ha n hn))
  let H := (Subgroup.zpowers a).topologicalClosure
  obtain ⟨F,hF,hd,hχ⟩ := conditional a H (Subgroup.isClosed_topologicalClosure _) (charNet a hde)
  exact finalOfF a F hF hd hχ
