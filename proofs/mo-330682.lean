import OMAStatements.S_mo_330682

open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace OMA

lemma bad_abs_330682 {u : ℝ → ℝ} {x d : ℝ} (hu : HasDerivAt u d x)
    (hz : u x = 0) (hd : d ≠ 0) : ¬ DifferentiableAt ℝ (fun t => |u t|) x := by
  intro hq
  have hmin : IsLocalMin (fun t => |u t|) x := Filter.Eventually.of_forall (by
    intro t
    simp [hz, abs_nonneg])
  have hmin' : IsLocalMin (fun t => |u t| - u t) x := Filter.Eventually.of_forall (by
    intro t
    simpa [hz, sub_nonneg] using le_abs_self (u t))
  have hzero := hmin.hasDerivAt_eq_zero hq.hasDerivAt
  exact hd (by simpa [hzero] using hmin'.hasDerivAt_eq_zero (hq.hasDerivAt.sub hu))

lemma fat_330682 : ∃ F : Set ℝ, IsClosed F ∧ F ⊆ Icc 1 2 ∧
    volume F ≠ 0 ∧ Dense Fᶜ := by
  let S : Set ℝ := range (fun q : ℚ => (q : ℝ))
  have hs : volume S = 0 := (countable_range _).measure_zero _
  obtain ⟨U, hSU, hU, hvol⟩ := S.exists_isOpen_lt_of_lt (μ := (volume : Measure ℝ)) 1 (by simp [hs])
  refine ⟨Icc 1 2 \ U, isClosed_Icc.inter hU.isClosed_compl, sdiff_subset, ?_, ?_⟩
  · intro hzero
    have hle : volume (Icc (1 : ℝ) 2) ≤ volume (Icc (1 : ℝ) 2 \ U) + volume U :=
      (measure_mono (by intro t ht; by_cases hu : t ∈ U; exact Or.inr hu; exact Or.inl ⟨ht, hu⟩)).trans (measure_union_le _ _)
    rw [hzero, zero_add, Real.volume_Icc] at hle
    norm_num at hle
    exact (not_le_of_gt hvol) hle
  · exact Rat.isDenseEmbedding_coe_real.dense.mono (fun t ht ht' => ht'.2 (hSU ht))

lemma component_330682 {U : Set ℝ} (hU : IsOpen U) :
    ∃ (ι : Type) (_ : Countable ι) (V : ι → Set ℝ) (z : ι → ℝ),
      (∀ i, IsOpen (V i)) ∧ (∀ i, z i ∈ V i) ∧
      Pairwise (Function.onFun Disjoint V) ∧
      (∀ i, V i ⊆ U) ∧ (∀ i, IsPreconnected (V i)) ∧ (∀ y ∈ U, ∃ i, y ∈ V i) := by
  let ι := {s : Set ℝ // s ∈ (fun y => connectedComponentIn U y) '' U}
  have hrepr (i : ι) : ∃ y ∈ U, connectedComponentIn U y = i.val := i.property
  have ho (i : ι) : IsOpen i.val := by
    obtain ⟨y, hy, he⟩ := hrepr i
    rw [← he]
    exact hU.connectedComponentIn
  have hn (i : ι) : i.val.Nonempty := by
    obtain ⟨y, hy, he⟩ := hrepr i
    rw [← he]
    exact ⟨y, mem_connectedComponentIn hy⟩
  have hdis : Pairwise (Function.onFun Disjoint (fun i : ι => i.val)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro t hi hj
    change t ∈ i.val at hi
    change t ∈ j.val at hj
    obtain ⟨y, hy, hey⟩ := hrepr i
    obtain ⟨w, hw, hew⟩ := hrepr j
    rw [← hey] at hi
    rw [← hew] at hj
    exact hij (Subtype.ext (hey.symm.trans ((connectedComponentIn_eq hi).trans ((connectedComponentIn_eq hj).symm.trans hew))))
  have hcount := hdis.countable_of_isOpen_disjoint ho hn
  choose z hz using hn
  refine ⟨ι, hcount, Subtype.val, z, ho, hz, hdis, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨y, hy, he⟩ := hrepr i
    rw [← he]
    exact connectedComponentIn_subset U y
  · intro i
    obtain ⟨y, hy, he⟩ := hrepr i
    rw [← he]
    exact isPreconnected_connectedComponentIn
  · intro y hy
    exact ⟨⟨connectedComponentIn U y, ⟨y, hy, rfl⟩⟩, mem_connectedComponentIn hy⟩

lemma barriers_330682 (F : Set ℝ) : ∃ E : Set ℝ, E.Countable ∧
    ∀ x ∈ F \ E, ∀ a b, a < x → x < b → ∃ l ∈ F, ∃ r ∈ F,
      a < l ∧ l < x ∧ x < r ∧ r < b := by
  let L := {x : ℝ | x ∈ F ∧ ∃ a < x, ∀ y ∈ F, y < x → y ≤ a}
  let R := {x : ℝ | x ∈ F ∧ ∃ b > x, ∀ y ∈ F, x < y → b ≤ y}
  have hL : L.Countable := countable_image_lt_image_Iio_within F id
  have hR : R.Countable := countable_image_lt_image_Ioi_within F id
  refine ⟨L ∪ R, hL.union hR, ?_⟩
  intro x hx a b ha hb
  have hl : ∃ l ∈ F, a < l ∧ l < x := by
    by_contra! hh
    exact hx.2 (Or.inl ⟨hx.1, a, ha, fun y hy hyx => le_of_not_gt fun hay => (not_le_of_gt hyx) (hh y hy hay)⟩)
  have hr : ∃ r ∈ F, x < r ∧ r < b := by
    by_contra! hh
    exact hx.2 (Or.inr ⟨hx.1, b, hb, fun y hy hxy => hh y hy hxy⟩)
  obtain ⟨l, hl, hal, hlx⟩ := hl
  obtain ⟨r, hr, hxr, hrb⟩ := hr
  exact ⟨l, hl, r, hr, hal, hlx, hxr, hrb⟩

lemma series_330682 {ι : Type} [Countable ι] (V : ι → Set ℝ)
    (z : ι → ℝ) (ho : ∀ i, IsOpen (V i)) (hz : ∀ i, z i ∈ V i)
    (hd : Pairwise (Function.onFun Disjoint V)) :
    ∃ k : ℝ → ℝ, ContDiff ℝ 3 k ∧ (∀ t ∉ ⋃ i, V i, k t = 0) ∧
       ∀ i, k (z i) = 0 ∧ deriv k (z i) ≠ 0 := by
  classical
  have hb (i : ι) := exists_contDiff_tsupport_subset (n := 3) ((ho i).mem_nhds (hz i))
  choose b hbsub hbcomp hbd hbr hbz using hb
  let u (i : ι) (t : ℝ) := b i t * (t - z i)
  have hs (i : ι) : ContDiff ℝ 3 (u i) := (hbd i).mul (contDiff_id.sub contDiff_const)
  have hc (i : ι) : HasCompactSupport (u i) := (hbcomp i).mul_right (f' := fun t => t - z i)
  have hzero (i : ι) (t : ℝ) (ht : t ∉ V i) : u i t = 0 := by
    have ht' : b i t = 0 := by
      by_contra hn
      exact ht (hbsub i (subset_closure hn))
    simp [u, ht']
  have hdu (i : ι) : HasDerivAt (u i) 1 (z i) := by
    have h1 := ((hbd i).differentiable (by norm_num) (z i)).hasDerivAt
    have h2 := (hasDerivAt_id (z i)).sub_const (z i)
    change HasDerivAt (b i * fun t => t - z i) 1 (z i)
    simpa [hbz i] using h1.mul h2
  have hbound (i : ι) (j : ℕ) (hj : (j : ℕ∞) ≤ 3) : ∃ C : ℝ,
      ∀ t, ‖iteratedFDeriv ℝ j (u i) t‖ ≤ C := by
    have hh := ((hs i).continuous_iteratedFDeriv (by exact_mod_cast hj)).norm
    obtain ⟨C, hC⟩ := hh.bddAbove_range_of_hasCompactSupport ((hc i).iteratedFDeriv (𝕜 := ℝ) j).norm
    exact ⟨C, fun t => hC (mem_range_self t)⟩
  have hfin (i : ι) (j : Fin 4) := hbound i j (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
  choose C hC using hfin
  let M (i : ι) := 1 + ∑ j : Fin 4, max (C i j) 0
  have hM (i : ι) : 0 < M i := by
    dsimp [M]
    positivity
  have hle (i : ι) (j : ℕ) (hj : (j : ℕ∞) ≤ 3) (t : ℝ) : ‖iteratedFDeriv ℝ j (u i) t‖ ≤ M i := by
    have hj' : j < 4 := Nat.lt_succ_of_le (by exact_mod_cast hj)
    let l : Fin 4 := ⟨j, hj'⟩
    have hsum : max (C i l) 0 ≤ ∑ a : Fin 4, max (C i a) 0 :=
      Finset.single_le_sum (fun a _ => le_max_right _ _) (Finset.mem_univ l)
    exact (hC i l t).trans ((le_max_left _ _).trans (by dsimp [M]; linarith))
  letI : Encodable ι := Encodable.ofCountable ι
  let w (i : ι) : ℝ := (1 / 2 : ℝ) ^ Encodable.encode i
  have hw (i : ι) : 0 < w i := by dsimp [w]; positivity
  have hws : Summable w := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).comp_injective Encodable.encode_injective
  let v (i : ι) (t : ℝ) := (w i / M i) • u i t
  let k (t : ℝ) := ∑' i, v i t
  have hnorm (j : ℕ) (i : ι) (t : ℝ) (hj : (j : ℕ∞) ≤ 3) : ‖iteratedFDeriv ℝ j (v i) t‖ ≤ w i := by
    have he : iteratedFDeriv ℝ j (v i) t = (w i / M i) • iteratedFDeriv ℝ j (u i) t := by
      exact iteratedFDeriv_const_smul_apply' (((hs i).of_le (by exact_mod_cast hj)).contDiffAt)
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hw i) (hM i))]
    calc
      _ ≤ (w i / M i) * M i := mul_le_mul_of_nonneg_left (hle i j hj t) (by positivity)
      _ = _ := div_mul_cancel₀ _ (ne_of_gt (hM i))
  have hk : ContDiff ℝ 3 k := contDiff_tsum (N := 3) (v := fun _ => w)
    (fun i => (hs i).const_smul (w i / M i)) (fun _ _ => hws) hnorm
  refine ⟨k, hk, ?_, ?_⟩
  · intro t ht
    have h (i : ι) : v i t = 0 := by
      simp [v, hzero i t (fun hi => ht (mem_iUnion.mpr ⟨i, hi⟩))]
    simp [k, h]
  · intro i
    have he : k =ᶠ[𝓝 (z i)] v i := by
      filter_upwards [(ho i).mem_nhds (hz i)] with t ht
      apply tsum_eq_single i
      intro j hj
      simp [v, hzero j t (fun hj' => Set.disjoint_left.mp (hd hj) hj' ht)]
    have hder : HasDerivAt k (w i / M i) (z i) := by
      apply HasDerivAt.congr_of_eventuallyEq _ he
      change HasDerivAt ((w i / M i) • u i) (w i / M i) (z i)
      simpa only [smul_eq_mul, mul_one] using (hdu i).const_smul (w i / M i)
    exact ⟨(he.eq_of_nhds).trans (by simp [v, u]), hder.deriv ▸ (ne_of_gt (div_pos (hw i) (hM i)))⟩

lemma density_330682 {k : ℝ → ℝ} (hk : ContDiff ℝ 3 k) (hc : HasCompactSupport k) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 3 f ∧ (∀ t, 0 < f t) ∧
      (∫ t, f t ∂volume) = 1 ∧
      (∃ K : ℝ≥0, LipschitzWith K (deriv (fun t => Real.log (f t)))) ∧
      ∀ t, Real.log (f t) - Real.log (f 0) = k t - t^2 - k 0 := by
  let g (t : ℝ) := k t - t^2
  have hg : ContDiff ℝ 3 g := hk.sub (contDiff_id.pow 2)
  obtain ⟨C, hC⟩ := hk.continuous.bddAbove_range_of_hasCompactSupport hc
  let G (t : ℝ) := Real.exp (g t)
  have hG : ContDiff ℝ 3 G := Real.contDiff_exp.comp hg
  have hGpos (t : ℝ) : 0 < G t := Real.exp_pos _
  have hgauss : Integrable (fun t : ℝ => Real.exp (-t^2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) (by norm_num)
  have hI : Integrable G := (hgauss.const_mul (Real.exp C)).mono' hG.continuous.aestronglyMeasurable (ae_of_all _ (by
    intro t
    rw [Real.norm_of_nonneg (hGpos t).le]
    change G t ≤ Real.exp C * Real.exp (-t^2)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp [G, g]; linarith [hC (mem_range_self t)])))
  let A := ∫ t, G t
  have hA : 0 < A := by
    have hs : Function.support G = univ := eq_univ_of_forall fun t => (hGpos t).ne'
    exact (integral_pos_iff_support_of_nonneg (fun t => (hGpos t).le) hI).2 (by simp [hs])
  let f (t : ℝ) := G t / A
  have hfpos (t : ℝ) : 0 < f t := div_pos (hGpos t) hA
  have hlog : (fun t => Real.log (f t)) = fun t => g t - Real.log A := by
    funext t
    change Real.log (G t / A) = _
    rw [Real.log_div (hGpos t).ne' hA.ne']
    simp [G]
  have ha3 : (2 : WithTop ℕ∞) + 1 = 3 := by norm_num
  have ha2 : (1 : WithTop ℕ∞) + 1 = 2 := by norm_num
  have hk1 : ContDiff ℝ 2 (deriv k) := ContDiff.deriv' (n := 2) (ha3.symm ▸ hk)
  have hk2 : ContDiff ℝ 1 (deriv (deriv k)) := ContDiff.deriv' (n := 1) (ha2.symm ▸ hk1)
  obtain ⟨M, hM⟩ := hk2.continuous.norm.bddAbove_range_of_hasCompactSupport (hc.deriv.deriv.norm)
  let L : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hdk : LipschitzWith L (deriv k) :=
    lipschitzWith_of_nnnorm_deriv_le (hk1.differentiable (by norm_num))
      (fun t => by exact (hM (mem_range_self t)).trans (le_max_left _ _))
  have hlin : LipschitzWith 2 (fun t : ℝ => 2 * t) := by
    apply lipschitzWith_of_nnnorm_deriv_le (by fun_prop)
    intro t
    have hd : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    rw [hd.deriv]
    norm_num
  have he : deriv (fun t => Real.log (f t)) = fun t => deriv k t - 2 * t := by
    rw [hlog]
    funext t
    have hdt' : HasDerivAt (fun t : ℝ => t^2) (2*t) t := by
      change HasDerivAt (id ^ 2 : ℝ → ℝ) (2*t) t
      simpa using (hasDerivAt_id t).pow 2
    exact ((((hk.differentiable (by norm_num) t).hasDerivAt).sub hdt').sub_const _).deriv
  refine ⟨f, hG.div_const A, hfpos, ?_, ⟨L + 2, ?_⟩, ?_⟩
  · change (∫ t, G t / A) = 1
    rw [integral_div, div_self hA.ne']
  · rw [he]
    exact hdk.sub hlin
  · intro t
    change Real.log (f t) - Real.log (f 0) = _
    rw [congrFun hlog t, congrFun hlog 0]
    dsimp [g]
    ring

end OMA

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330682.main) := by
  classical
  intro h
  obtain ⟨F, hF, hFsub, hvol, hdense⟩ := OMA.fat_330682
  obtain ⟨E, hE, hbar⟩ := OMA.barriers_330682 F
  have hFE : volume (F \ E) ≠ 0 := by
    intro hz
    apply hvol
    have hle : volume F ≤ volume (F \ E) + volume E :=
      (measure_mono (by intro t ht; by_cases he : t ∈ E; exact Or.inr he; exact Or.inl ⟨ht, he⟩)).trans (measure_union_le _ _)
    rw [hz, hE.measure_zero volume, add_zero] at hle
    exact le_antisymm hle bot_le
  let U := Ioo (0 : ℝ) 3 ∩ Fᶜ
  obtain ⟨ι, hcount, V, z, ho, hz, hdis, hsub, hconn, hcover⟩ := OMA.component_330682 (U := U) (isOpen_Ioo.inter hF.isOpen_compl)
  obtain ⟨k, hk, hk0, hsimple⟩ := OMA.series_330682 V z ho hz hdis
  have hzI (i : ι) : z i ∈ Ioo (0 : ℝ) 3 := (hsub i (hz i)).1
  have kzero (t : ℝ) (ht : t ∉ Ioo (0 : ℝ) 3) : k t = 0 :=
    hk0 t (fun hh => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hh
      exact ht (hsub i hi).1)
  have hkc : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact (K := Icc 0 3)
    isCompact_Icc (fun t ht => Ioo_subset_Icc_self (not_not.mp (fun hnot => ht (kzero t hnot))))
  let B : ContDiffBump (0 : ℝ) := ⟨3, 4, by norm_num, by norm_num⟩
  let K (t : ℝ) := k t + B t * t^2
  have hK : ContDiff ℝ 3 K := hk.add (B.contDiff.mul (contDiff_id.pow 2))
  have hKc : HasCompactSupport K := hkc.add (B.hasCompactSupport.mul_right (f' := fun t => t^2))
  have hK0 : K 0 = 0 := by simp [K, kzero 0 (by simp)]
  obtain ⟨f, hf, hfpos, hfn, hfL, hlog⟩ := OMA.density_330682 hK hKc
  let J : ℝ → ℝ := fun t => Real.exp (Real.log (f t) - Real.log (f 0)) - 1
  have hloc : EqOn J (fun t => Real.exp (k t) - 1) (Ioo 0 3) := by
    intro t ht
    have hB : B t = 1 := B.one_of_mem_closedBall (by
      change dist t 0 ≤ 3
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.le)
    dsimp [J]
    rw [hlog, hK0]
    simp [K, hB]
  have hbad (i : ι) : ¬ DifferentiableAt ℝ (fun t => |J t|) (z i) := by
    obtain ⟨h0, hne⟩ := hsimple i
    have he : J =ᶠ[𝓝 (z i)] fun t => Real.exp (k t) - 1 := by
      filter_upwards [isOpen_Ioo.mem_nhds (hzI i)] with t ht using hloc ht
    have hder : HasDerivAt J (deriv k (z i)) (z i) := by
      apply HasDerivAt.congr_of_eventuallyEq _ he
      simpa [h0] using (((hk.differentiable (by norm_num) (z i)).hasDerivAt).exp.sub_const 1)
    exact OMA.bad_abs_330682 hder (by simpa [h0] using hloc (hzI i)) hne
  let i0 : Fin 1 := ⟨0, by decide⟩
  obtain ⟨N, hNm, hN, hgood⟩ := h f hf hfpos hfn hfL 1 (by decide) (fun _ => 0) 1 (by norm_num)
  have hNsub : univ.pi (fun _ : Fin 1 => F \ E) ⊆ N := by
    intro p hp
    by_contra hpN
    obtain ⟨a, b, hab, hdiff, _⟩ := hgood p hpN
    change p i0 ∈ Ioo a b at hab
    have hpx : p i0 ∈ F \ E := hp i0 (mem_univ _)
    obtain ⟨l, hl, r, hr, hal, hlx, hxr, hrb⟩ := hbar (p i0) hpx a b hab.1 hab.2
    obtain ⟨y, hy, hly, hyr⟩ := dense_iff_exists_between.mp hdense l r (hlx.trans hxr)
    have hyU : y ∈ U := ⟨⟨by linarith [(hFsub hl).1], by linarith [(hFsub hr).2]⟩, hy⟩
    obtain ⟨i, hi⟩ := hcover y hyU
    have hzl : l < z i := by
      by_contra! hle
      exact (hsub i ((hconn i).Icc_subset (hz i) hi ⟨hle, hly.le⟩)).2 hl
    have hzr : z i < r := by
      by_contra! hle
      exact (hsub i ((hconn i).Icc_subset hi (hz i) ⟨hyr.le, hle⟩)).2 hr
    apply hbad i
    have hh := hdiff (z i) ⟨hal.trans hzl, hzr.trans hrb⟩
    have herase : (Finset.univ : Finset (Fin 1)).erase i0 = ∅ := by
      ext j
      have hj : j = i0 := Subsingleton.elim _ _
      simp [hj]
    change DifferentiableAt ℝ (fun t => |Real.exp
      (Real.log (f (0 + 1 * Function.update p i0 t i0)) - Real.log (f 0) +
        ∑ j ∈ Finset.univ.erase i0, (Real.log (f (Function.update p i0 t j)) - Real.log (f 0))) - 1|) (z i) at hh
    simpa only [J, herase, Finset.sum_empty, one_mul, zero_add, add_zero, Function.update_self] using hh
  have hv := measure_mono (μ := (volume : Measure (Fin 1 → ℝ))) hNsub
  rw [hN, volume_pi_pi, Fin.prod_univ_one] at hv
  exact hFE (le_antisymm hv bot_le)