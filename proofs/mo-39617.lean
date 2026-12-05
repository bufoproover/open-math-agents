import OMAStatements.S_mo_39617

open OMA.S_mo_39617 Set Filter Manifold
open scoped ContDiff Manifold Topology NNReal ENNReal
namespace GeoAux
noncomputable abbrev vel (c : ℝ → E3) := derivWithin c unitInterval
noncomputable abbrev acc (c : ℝ → E3) := vel (vel c)
noncomputable abbrev speed (c : ℝ → E3) := ‖vel c 0‖
lemma ud : UniqueDiffOn ℝ unitInterval := uniqueDiffOn_Icc zero_lt_one
lemma vel_cd {c : ℝ → E3} (hc : ContDiffOn ℝ ∞ c unitInterval) : ContDiffOn ℝ ∞ (vel c) unitInterval := hc.derivWithin ud (by simp)
lemma hd {c : ℝ → E3} (hc : ContDiffOn ℝ ∞ c unitInterval) {t} (ht : t ∈ unitInterval) : HasDerivWithinAt c (vel c t) unitInterval t := (hc.differentiableOn (by simp) t ht).hasDerivWithinAt

lemma length_ge {S : Set E3} {c : ℝ → E3} (h : IsGeodesicSegment S c) : speed c ≤ (eVariationOn c unitInterval).toReal := by
  let C := ‖vel c 0‖₊
  have hl : LipschitzOnWith C c unitInterval := (convex_Icc (0:ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (fun t ht => hd h.2.1 ht) (fun t ht => by exact_mod_cast (h.2.2.2 t ht).1.le)
  let V (x y : ℝ) := (eVariationOn c (Icc x y)).toReal
  have eub {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) : eVariationOn c (Icc x y) ≤ C * ENNReal.ofReal (y-x) := by
    simpa [Function.comp_def] using (hl.comp_eVariationOn_le (g := id) (s := Icc x y) (by exact Icc_subset_Icc hx hy))
  have fin {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) : BoundedVariationOn c (Icc x y) := ne_top_of_le_ne_top (by finiteness) (eub hx hy)
  have add {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) (hxy : x ≤ y) : V 0 y = V 0 x + V x y := by
    have he := eVariationOn.Icc_add_Icc c (s := univ) hx.1 hxy (mem_univ x)
    simp only [univ_inter] at he
    simp only [V,← he,ENNReal.toReal_add (fin le_rfl hx.2) (fin hx.1 hy.2)]
  have bd {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) (hxy : x ≤ y) : |V 0 y - V 0 x| ≤ C * |y-x| := by
    rw [add hx hy hxy,add_sub_cancel_left,abs_of_nonneg ENNReal.toReal_nonneg,abs_of_nonneg (sub_nonneg.mpr hxy)]
    simpa [V,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] using ENNReal.toReal_mono (by finiteness) (eub hx.1 hy.2)
  have hV : LipschitzOnWith C (V 0) unitInterval := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq]
    rcases le_total y x with hh|hh
    · exact bd hy hx hh
    · rw [abs_sub_comm,abs_sub_comm x y]; exact bd hx hy hh
  by_contra! hh
  let k := (speed c + V 0 1)/2
  have hk : k < speed c := by dsimp [k]; change V 0 1 < speed c at hh; linarith
  have hk' : V 0 1 < k := by dsimp [k]; change V 0 1 < speed c at hh; linarith
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (s := unitInterval) ⟨0,unitInterval.zero_mem⟩ (hV.continuousOn.sub (continuousOn_const.mul continuousOn_id) : ContinuousOn (fun t => V 0 t - k*t) unitInterval)
  have hx1 : x < 1 := by
    apply lt_of_le_of_ne hx.2
    rintro rfl
    have hh := hm unitInterval.zero_mem
    simp [V] at hh
    linarith
  have H := (hasDerivWithinAt_iff_tendsto_slope.mp (hd h.2.1 hx)).norm
  have hright : 𝓝[>] x ≤ 𝓝[unitInterval \ {x}] x := by
    apply nhdsWithin_le_iff.mpr
    filter_upwards [Ioc_mem_nhdsGT hx1] with y hy
    exact ⟨⟨hx.1.trans hy.1.le,hy.2⟩,hy.1.ne'⟩
  have HH := (H.mono_left hright).eventually (lt_mem_nhds (lt_of_lt_of_eq hk (h.2.2.2 x hx).1.symm))
  obtain ⟨y,hh1,hy⟩ := (HH.and (Ioc_mem_nhdsGT hx1 : Ioc x 1 ∈ 𝓝[>] x)).exists
  have hyI : y ∈ unitInterval := ⟨hx.1.trans hy.1.le,hy.2⟩
  change k < ‖slope c x y‖ at hh1
  rw [slope, norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hy.1.le)),← div_eq_inv_mul,lt_div_iff₀ (sub_pos.mpr hy.1)] at hh1
  have hm' := hm hyI
  change V 0 y - k*y ≤ V 0 x - k*x at hm'
  rw [add hx hyI hy.1.le] at hm'
  have hbd := (fin hx.1 hy.2).dist_le (left_mem_Icc.mpr hy.1.le) (right_mem_Icc.mpr hy.1.le)
  rw [dist_comm,dist_eq_norm] at hbd
  change ‖c y-c x‖ ≤ V x y at hbd
  change k*(y-x) < ‖c y-c x‖ at hh1
  linarith

lemma immersion_data {S : Set E3} (hS : IsClosedSurface S) {x : E3} (hx : x ∈ S) :
    ∃ L : E2 →L[ℝ] E3, Function.Injective L ∧ ∀ v, L v ∈ tangentConeAt ℝ S x := by
  obtain ⟨-, atlas, hm, he⟩ := hS
  letI := atlas
  letI := hm
  let p : S := ⟨x,hx⟩
  obtain ⟨F, gi, mi, h⟩ := he.isImmersion.isImmersionAt p
  obtain ⟨φ, ψ, hφ, hψ, hφm, hψm, hs, e, H⟩ := h
  let f : E2 → E3 := Subtype.val ∘ φ.symm
  let b := φ p
  have hbt : b ∈ φ.target := φ.map_source hφ
  have heq : f b = x := congrArg Subtype.val (φ.left_inv hφ)
  have hdψ : DifferentiableAt ℝ ψ x := ((contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas hψm)).differentiableOn (by simp) x hψ).differentiableAt (ψ.open_source.mem_nhds hψ)
  have hd0 := he.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hφm)
  have hd' : DifferentiableAt ℝ f b := ((contMDiffOn_iff_contDiffOn.mp hd0).differentiableOn (by simp) b hbt).differentiableAt (φ.open_target.mem_nhds hbt)
  let L := fderiv ℝ f b
  let B : E2 →L[ℝ] E3 := e.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E2 F)
  have hev : (ψ ∘ f) =ᶠ[𝓝 b] B := by
    filter_upwards [φ.open_target.mem_nhds hbt] with y hy
    apply H
    simpa [OpenPartialHomeomorph.extend_target] using hy
  refine ⟨L, ?_, ?_⟩
  · rw [← heq] at hdψ
    have heL := ((hdψ.hasFDerivAt.comp b hd'.hasFDerivAt).congr_of_eventuallyEq hev.symm).unique B.hasFDerivAt
    intro u v huv
    have hbuv : B u = B v := by simp only [← heL, ContinuousLinearMap.comp_apply]; exact congrArg _ huv
    exact congrArg Prod.fst (e.injective hbuv)
  · intro v
    rw [← heq]
    apply tangentConeAt_mono (s := f '' univ) (t := S) (by rintro _ ⟨y, -, rfl⟩; exact (φ.symm y).2)
    apply hd'.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone
    simp

lemma normal_line {S : Set E3} (hS : IsClosedSurface S) {x n a : E3} (hx : x ∈ S)
    (hn : ‖n‖ = 1) (hN : IsNormalAt S x n) (hA : IsNormalAt S x a) : ∃ u : ℝ, a = u • n := by
  obtain ⟨L,hL, ht⟩ := immersion_data hS hx
  let W := LinearMap.range L.toLinearMap
  have hdim : Module.finrank ℝ W = 2 := by simp [W, LinearMap.finrank_range_of_inj hL, E2]
  have hdim' := W.finrank_add_finrank_orthogonal
  have ho : Module.finrank ℝ Wᗮ = 1 := by rw [add_comm,hdim,show Module.finrank ℝ E3 = 3 by simp [E3]] at hdim'; omega
  have hm (v) (hv : IsNormalAt S x v) : v ∈ Wᗮ := by rintro _ ⟨y,rfl⟩; rw [real_inner_comm]; exact hv _ (ht y)
  let nn : Wᗮ := ⟨n, hm n hN⟩
  let aa : Wᗮ := ⟨a, hm a hA⟩
  have hnn : nn ≠ 0 := by intro hz; have h := congrArg Subtype.val hz; change n = 0 at h; simp [h] at hn
  have hmem : aa ∈ ℝ ∙ nn := by rw [(finrank_eq_one_iff_of_nonzero nn hnn).mp ho]; trivial
  obtain ⟨u,hu⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨u, congrArg Subtype.val hu.symm⟩

lemma ball_bound {S : Set E3} {x n : E3} {r : ℝ} (hr : 0 < r) (hn : ‖n‖ = 1)
    (hp : Disjoint (Metric.ball (x + r • n) r) S) (hm : Disjoint (Metric.ball (x - r • n) r) S) {y} (hy : y ∈ S) : 2*r*|inner ℝ n (y-x)| ≤ ‖y-x‖^2 := by
  have aux {v : E3} (hv : ‖v‖ = 1) (he : Disjoint (Metric.ball (x + r • v) r) S) : 2*r*inner ℝ v (y-x) ≤ ‖y-x‖^2 := by
    have h := not_lt.mp (fun hh : dist y (x + r • v) < r => Set.disjoint_left.mp he hh hy)
    rw [dist_eq_norm, ← sub_sub, ← sq_le_sq₀ hr.le (norm_nonneg _), norm_sub_sq_real, real_inner_smul_right, norm_smul, hv, Real.norm_of_nonneg hr.le, mul_one, real_inner_comm] at h
    linarith
  by_cases h : 0 ≤ inner ℝ n (y-x)
  · rw [abs_of_nonneg h]; exact aux hn hp
  · rw [abs_of_neg (lt_of_not_ge h)]
    simpa [inner_neg_left] using aux (v := -n) (by simpa) (by simpa [sub_eq_add_neg] using hm)

lemma support {S : Set E3} (hS : IsClosedSurface S) {c : ℝ → E3} (h : IsGeodesicSegment S c) {t R : ℝ} (ht : t ∈ unitInterval) (hR : 0 < R) (hl : R < localReach S (c t)) : ∃ r > R, ∀ y ∈ S, 2*r*inner ℝ (acc c t) (y-c t) ≤ ‖acc c t‖*‖y-c t‖^2 := by
  unfold localReach at hl
  by_cases he : ({r : ℝ | 0 < r ∧ ∃ n : E3, ‖n‖ = 1 ∧ IsNormalAt S (c t) n ∧ Disjoint (Metric.ball (c t + r • n) r) S ∧ Disjoint (Metric.ball (c t - r • n) r) S} : Set ℝ).Nonempty
  · obtain ⟨r,⟨hr,n,hn,hN,hp,hm⟩,hRr⟩ := exists_lt_of_lt_csSup he hl
    obtain ⟨u,hu⟩ := normal_line hS (h.1 ht) hn hN (h.2.2.2 t ht).2
    change acc c t = u • n at hu
    refine ⟨r,hRr,fun y hy => ?_⟩
    rw [hu,real_inner_smul_left,norm_smul,hn,mul_one,Real.norm_eq_abs]
    have H := ball_bound hr hn hp hm hy
    calc
      2*r*(u*inner ℝ n (y-c t)) ≤ 2*r*|u*inner ℝ n (y-c t)| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ = |u| * (2*r*|inner ℝ n (y-c t)|) := by rw [abs_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left H (abs_nonneg _)
  · rw [Set.not_nonempty_iff_eq_empty.mp he, Real.sSup_empty] at hl; linarith

lemma second_nonneg {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ unitInterval) (hc : ContDiffOn ℝ ∞ f unitInterval) (h0 : f t = 0) (h1 : derivWithin f unitInterval t = 0) (hpos : ∀ y ∈ unitInterval, 0 ≤ f y) : 0 ≤ derivWithin (derivWithin f unitInterval) unitInterval t := by
  by_contra! hn
  let d := derivWithin (derivWithin f unitInterval) unitInterval t
  have ho := (taylor_isLittleO (n := 2) (convex_Icc (0:ℝ) 1) ht (hc.of_le (by norm_cast))).bound (show 0 < -d/4 by dsimp [d]; linarith)
  have hfreq : ∃ᶠ y in 𝓝[unitInterval] t, y ≠ t := by simpa [nhdsWithin,frequently_inf_principal,and_comm] using accPt_iff_frequently.mp (ud t ht).accPt
  obtain ⟨y,hne,hy,hy'⟩ := (hfreq.and_eventually ((show ∀ᶠ y in 𝓝[unitInterval] t, y ∈ unitInterval from self_mem_nhdsWithin).and ho)).exists
  have hTaylor : taylorWithinEval f 2 unitInterval t y = (1/2 : ℝ) * (y-t)^2 * d := by
    norm_num [taylor_within_apply,Finset.sum_range_succ,iteratedDerivWithin_eq_iterate,h0,h1,d]
  change ‖f y - taylorWithinEval f 2 unitInterval t y‖ ≤ -d/4 * ‖(y-t)^2‖ at hy'
  rw [hTaylor,Real.norm_eq_abs,Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (y-t))] at hy'
  have hh := le_abs_self (f y - 1/2 * (y-t)^2 * d)
  have hy2 : 0 < (y-t)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hdn : d < 0 := hn
  nlinarith [mul_neg_of_pos_of_neg hy2 hdn,hpos y hy]

lemma curvature {S : Set E3} {c : ℝ → E3} (h : IsGeodesicSegment S c) {t r : ℝ} (ht : t ∈ unitInterval)
  (hb : ∀ y ∈ S, 2*r*inner ℝ (acc c t) (y-c t) ≤ ‖acc c t‖*‖y-c t‖^2) : r * ‖acc c t‖ ≤ speed c ^ 2 := by
  let A := acc c t
  let g := fun s => c s - c t
  let f := fun s => ‖A‖ * inner ℝ (g s) (g s) - 2*r*inner ℝ A (g s)
  let v := vel c
  let f' := fun s => ‖A‖ * (inner ℝ (g s) (v s) + inner ℝ (v s) (g s)) - 2*r*inner ℝ A (v s)
  have hg s (hs : s ∈ unitInterval) : HasDerivWithinAt g (v s) unitInterval s := (hd h.2.1 hs).sub_const (c t)
  have hf s (hs : s ∈ unitInterval) : HasDerivWithinAt f (f' s) unitInterval s := by
    convert (((hg s hs).inner ℝ (hg s hs)).const_mul ‖A‖).sub (((hasDerivWithinAt_const s unitInterval A).inner ℝ (hg s hs)).const_mul (2*r)) using 1 <;> first | rfl | simp [f']
  have hv := hd (vel_cd h.2.1) ht
  have hg' := hg t ht
  have hf' := ((((hg'.inner ℝ hv).add (hv.inner ℝ hg')).const_mul ‖A‖).sub (((hasDerivWithinAt_const t unitInterval A).inner ℝ hv).const_mul (2*r)))
  have hcone : v t ∈ tangentConeAt ℝ S (c t) := by
    apply tangentConeAt_mono (image_subset_iff.mpr h.1)
    have H := (hd h.2.1 ht).hasFDerivWithinAt.mapsTo_tangent_cone
    have h1 : (1:ℝ) ∈ tangentConeAt ℝ unitInterval t := by rw [tangentConeAt_eq_univ (ud t ht).accPt]; trivial
    simpa [v] using H h1
  have h0 : inner ℝ A (v t) = 0 := (h.2.2.2 t ht).2 _ hcone
  have hc : ContDiffOn ℝ ∞ g unitInterval := h.2.1.sub contDiffOn_const
  have hfc : ContDiffOn ℝ ∞ f unitInterval := (contDiffOn_const.mul (hc.inner ℝ hc)).sub (contDiffOn_const.mul (contDiffOn_const.inner ℝ hc))
  have h2 := second_nonneg (f := f) ht hfc (by simp [f,g]) (by rw [(hf t ht).derivWithin (ud t ht)]; simp [f',g,h0]) (by intro y hy; simp only [f,g,real_inner_self_eq_norm_sq]; linarith [hb _ (h.1 hy)])
  have heq : EqOn f' (derivWithin f unitInterval) unitInterval := fun s hs => ((hf s hs).derivWithin (ud s hs)).symm
  rw [← derivWithin_congr heq (heq ht)] at h2
  rw [show derivWithin f' unitInterval t = _ from hf'.derivWithin (ud t ht)] at h2
  simp only [g,sub_self,inner_zero_left,inner_zero_right,add_zero,zero_add,v,A,acc,real_inner_self_eq_norm_sq] at h2
  change 0 ≤ ‖A‖ * (‖derivWithin c unitInterval t‖^2 + ‖derivWithin c unitInterval t‖^2) - 2*r*‖A‖^2 at h2
  rw [(h.2.2.2 t ht).1] at h2
  change 0 ≤ ‖A‖*(speed c^2+speed c^2)-2*r*‖A‖^2 at h2
  change r*‖A‖ ≤ _
  by_cases ha : ‖A‖ = 0
  · rw [ha,mul_zero]; positivity
  · exact le_of_not_gt (fun hc => by nlinarith [mul_pos (lt_of_le_of_ne (norm_nonneg A) (Ne.symm ha)) (sub_pos.mpr hc)])

lemma uniform {S : Set E3} (hS : IsClosedSurface S) {c : ℝ → E3} (h : IsGeodesicSegment S c) {d R : ℝ} (hd : 0 < d) (hR : 0 < R) (hrel : d * speed c = Real.pi * R) (hl : ∀ t ∈ unitInterval, R < localReach S (c t)) :
    ∃ k : ℝ, 0 ≤ k ∧ k < Real.pi ∧ ∀ t ∈ unitInterval, ∀ y ∈ S, 2*inner ℝ (d • (d • acc c t)) (y-c t) ≤ k^2*‖y-c t‖^2 := by
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn (s := unitInterval) ⟨0,unitInterval.zero_mem⟩ (vel_cd (vel_cd h.2.1)).continuousOn.norm
  let M := ‖acc c m‖
  obtain ⟨rm,hrm,Hm⟩ := support hS h hm hR (hl m hm)
  have hM : R*M < speed c^2 := by
    rcases eq_or_lt_of_le (norm_nonneg (acc c m)) with hz|hz
    · simp only [M,← hz,mul_zero]; exact sq_pos_of_pos h.2.2.1
    · exact (mul_lt_mul_of_pos_right hrm hz).trans_le (curvature h hm Hm)
  let k := Real.sqrt (d^2*M/R)
  have hk2 : k^2 = d^2*M/R := Real.sq_sqrt (by dsimp [M]; positivity)
  have hk : k < Real.pi := by
    have hh := mul_lt_mul_of_pos_left hM (sq_pos_of_pos hd)
    have hh' : d^2*speed c^2 = Real.pi^2*R^2 := by rw [←mul_pow,hrel,mul_pow]
    have hh'' : d^2*M/R < Real.pi^2 := by
      apply (div_lt_iff₀ hR).mpr
      apply (mul_lt_mul_iff_of_pos_right hR).mp
      nlinarith
    nlinarith [Real.pi_pos]
  refine ⟨k,Real.sqrt_nonneg _,hk,fun t ht y hy => ?_⟩
  obtain ⟨r,hr,H⟩ := support hS h ht hR (hl t ht)
  have hbound := H y hy
  have hMt : ‖acc c t‖ ≤ M := hmax ht
  rw [real_inner_smul_left,real_inner_smul_left,hk2,div_mul_eq_mul_div,le_div_iff₀ hR]
  have hQ : 2*inner ℝ (acc c t) (y-c t)*R ≤ M*‖y-c t‖^2 := by
    by_cases hh : 0 ≤ inner ℝ (acc c t) (y-c t)
    · nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) hh, mul_le_mul_of_nonneg_right hMt (sq_nonneg ‖y-c t‖)]
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hR.le).trans (by dsimp [M]; positivity)
  nlinarith [mul_le_mul_of_nonneg_left hQ (sq_nonneg d)]

noncomputable def K (k t : ℝ) := -k * Real.tan (k*(t-1/2))
lemma Kd {k t : ℝ} (hk : 0 ≤ k) (hk' : k < Real.pi) (ht : t ∈ unitInterval) : HasDerivAt (K k) (-(k^2+(K k t)^2)) t := by
  have hc : 0 < Real.cos (k*(t-1/2)) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [mul_nonneg hk ht.1],by nlinarith [mul_nonneg hk (sub_nonneg.mpr ht.2)]⟩
  have u := (Real.hasDerivAt_tan hc.ne').comp t (((hasDerivAt_id t).sub_const (1/2 : ℝ)).const_mul k)
  convert u.const_mul (-k) using 1 <;> try rfl
  dsimp only [K]
  generalize hz : k * (t-1/2) = z at *
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc.ne']
  nlinarith [congrArg (fun x : ℝ => k^2*x) (Real.sin_sq_add_cos_sq z)]
noncomputable def W (k : ℝ) (a v b : ℝ → E3) (t : ℝ) := 2*inner ℝ (v t) (b t - a t) + K k t * inner ℝ (b t - a t) (b t - a t)
abbrev Good (k : ℝ) (a v w b b' : ℝ → E3) (J : Set ℝ) := ∀ t ∈ J, HasDerivWithinAt a (v t) J t ∧ HasDerivWithinAt v (w t) J t ∧ HasDerivWithinAt b (b' t) J t ∧ ‖b' t‖ = ‖v t‖ ∧ 2*inner ℝ (w t) (b t-a t) ≤ k^2*‖b t-a t‖^2
lemma Wd {k t : ℝ} {J : Set ℝ} {a v b : ℝ → E3} {A B : E3} (hk : 0 ≤ k) (hk' : k < Real.pi) (ht : t ∈ unitInterval) (ha : HasDerivWithinAt a (v t) J t) (hv : HasDerivWithinAt v A J t) (hb : HasDerivWithinAt b B J t) :
    HasDerivWithinAt (W k a v b) (2*(inner ℝ (v t) (B-v t) + inner ℝ A (b t-a t)) + (-(k^2+(K k t)^2)*‖b t-a t‖^2 + K k t*(2*inner ℝ (B-v t) (b t-a t)))) J t := by
  have d := hb.sub ha
  have H := ((hv.inner ℝ d).const_mul 2).add ((Kd hk hk' ht).hasDerivWithinAt.mul (d.inner ℝ d))
  convert H using 1 <;> first | rfl | simp [two_mul, real_inner_comm (b t - a t) (B-v t)]
lemma Wsign {k τ : ℝ} {v A B D : E3} (h : ‖B‖ = ‖v‖) (hA : 2*inner ℝ A D ≤ k^2*‖D‖^2) : 2*(inner ℝ v (B-v) + inner ℝ A D) + (-(k^2+τ^2)*‖D‖^2 + τ*(2*inner ℝ (B-v) D)) ≤ 0 := by
  have H := sq_nonneg ‖B-v-τ • D‖
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_right,Real.norm_eq_abs,mul_pow, sq_abs] at H
  have H' := norm_sub_sq_real B v
  rw [h,real_inner_comm v B] at H'
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  nlinarith
lemma compare {k m n : ℝ} {a v w b b' : ℝ → E3} (hk : 0 ≤ k) (hk' : k < Real.pi) (hJ : Icc m n ⊆ unitInterval) (hder : Good k a v w b b' (Icc m n)) : AntitoneOn (W k a v b) (Icc m n) := by
  have H t ht := Wd hk hk' (hJ ht) (hder t ht).1 (hder t ht).2.1 (hder t ht).2.2.1
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t ht => (H t ht).continuousWithinAt)
  · intro t ht; exact (H t (interior_subset ht)).differentiableWithinAt.mono interior_subset
  intro t ht
  rw [(H t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht) |>.deriv]
  exact Wsign (hder t (interior_subset ht)).2.2.2.1 (hder t (interior_subset ht)).2.2.2.2
lemma velocities {k m : ℝ} {a v w b b' c c' : ℝ → E3} (hk : 0 ≤ k) (hk' : k < Real.pi) (hm : 0 < m) (hm' : m ≤ 1) (h0 : b 0 = a 0) (hj : b m = c m) (h1 : c 1 = a 1)
  (ga : Good k a v w b b' (Icc 0 m)) (gb : Good k a v w c c' (Icc m 1)) : b' 0 = v 0 := by
  have H := compare hk hk' (Icc_subset_Icc le_rfl hm') ga
  have G := compare hk hk' (Icc_subset_Icc hm.le le_rfl) gb
  have hz : W k a v b 0 = 0 := by simp [W,h0]
  have he : W k a v c 1 = 0 := by simp [W,h1]
  have hmid : W k a v b m = W k a v c m := by simp only [W,hj]
  have hg := G (left_mem_Icc.mpr hm') (right_mem_Icc.mpr hm') hm'
  rw [he,← hmid] at hg
  have hzero : EqOn (fun _ => (0:ℝ)) (W k a v b) (Icc 0 m) := by
    intro t ht
    have ht0 := H (left_mem_Icc.mpr hm.le) ht ht.1
    have htm := H ht (right_mem_Icc.mpr hm.le) ht.2
    linarith
  obtain ⟨ha,hv,hb,hb',-⟩ := ga 0 (left_mem_Icc.mpr hm.le)
  have hd' := Wd hk hk' unitInterval.zero_mem ha hv hb
  have hdu := uniqueDiffOn_Icc hm 0 (left_mem_Icc.mpr hm.le)
  have Z := (hd'.congr hzero (hzero (left_mem_Icc.mpr hm.le))).derivWithin hdu
  simp [h0,inner_sub_right] at Z
  have hh := norm_sub_sq_real (b' 0) (v 0)
  rw [hb',real_inner_comm (v 0) (b' 0)] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (b' 0-v 0)]))

lemma oriented {S : Set E3} (hS : IsClosedSurface S) {a b : ℝ → E3} (ha : IsGeodesicSegment S a) (hb : IsGeodesicSegment S b) (hle : speed b ≤ speed a) (h0 : a 0 = b 0) (h1 : a 1 = b 1)
  (hl : ∀ t ∈ unitInterval, (speed a + speed b) / (2*Real.pi) < localReach S (a t)) : initialDirection a = initialDirection b := by
  let A := speed a
  let B := speed b
  have hA : 0 < A := ha.2.2.1
  have hB : 0 < B := hb.2.2.1
  let L := (A+B)/2
  have hL : 0 < L := by dsimp [L]; positivity
  let d := L/A
  let e := L/B
  let m := B/L
  have hd' : 0 < d := div_pos hL hA
  have he' : 0 < e := div_pos hL hB
  have hm : 0 < m := div_pos hB hL
  have hda : d*A = L := div_mul_cancel₀ _ hA.ne'
  have heb : e*B = L := div_mul_cancel₀ _ hB.ne'
  have hem : e*m = 1 := by dsimp [e,m]; field_simp
  have hdm : d*(2-m) = 1 := by dsimp [d,m]; field_simp; dsimp [L]; ring
  have hm' : m ≤ 1 := (div_le_one hL).2 (by change B ≤ (A+B)/2; change B ≤ A at hle; linarith)
  have hd1 : d ≤ 1 := (div_le_one hA).2 (by change (A+B)/2 ≤ A; change B ≤ A at hle; linarith)
  obtain ⟨k,hk,hk',suppt⟩ := uniform hS ha hd' (div_pos hL Real.pi_pos) (by change d*A = _; rw [hda]; field_simp) (by convert hl using 3 <;> dsimp [L,A,B] <;> ring)
  let f := fun t : ℝ => d*t
  let g := fun t : ℝ => e*t
  let j := fun t : ℝ => d*(2-t)
  have F : MapsTo f unitInterval unitInterval := fun t ht => ⟨mul_nonneg hd'.le ht.1,(mul_le_mul_of_nonneg_left ht.2 hd'.le).trans (by simpa using hd1)⟩
  have G : MapsTo g (Icc 0 m) unitInterval := fun t ht => ⟨mul_nonneg he'.le ht.1,(mul_le_mul_of_nonneg_left ht.2 he'.le).trans hem.le⟩
  have J : MapsTo j (Icc m 1) unitInterval := fun t ht => ⟨mul_nonneg hd'.le (by linarith [ht.2]),(mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 2) hd'.le).trans hdm.le⟩
  have df t : HasDerivAt f d t := by simpa [f] using (hasDerivAt_id t).const_mul d
  have dg t : HasDerivAt g e t := by simpa [g] using (hasDerivAt_id t).const_mul e
  have dj t : HasDerivAt j (-d) t := by simpa [j] using ((hasDerivAt_id t).const_sub 2).const_mul d
  let v := fun t => d • vel a (f t)
  let w := fun t => d • (d • acc a (f t))
  have ajet {I : Set ℝ} (hI : I ⊆ unitInterval) {t} (ht : t ∈ I) : HasDerivWithinAt (a ∘ f) (v t) I t ∧ HasDerivWithinAt v (w t) I t := by
    constructor
    · exact (hd ha.2.1 (F (hI ht))).scomp t (df t).hasDerivWithinAt (F.mono_left hI)
    · exact ((hd (vel_cd ha.2.1) (F (hI ht))).scomp t (df t).hasDerivWithinAt (F.mono_left hI)).const_smul d
  have vnorm {t} (ht : t ∈ unitInterval) : ‖v t‖ = L := by simp only [v,norm_smul,Real.norm_of_nonneg hd'.le,vel,(ha.2.2.2 _ (F ht)).1]; exact hda
  have Hv := velocities (a := a ∘ f) (v := v) (w := w) (b := b ∘ g) (b' := fun t => e • vel b (g t)) (c := a ∘ j) (c' := fun t => (-d) • vel a (j t)) hk hk' hm hm' (by simpa [f,g] using h0.symm) (by simpa [g,j,hem,hdm] using h1.symm) (by norm_num [j,f])
  have H1 : Icc 0 m ⊆ unitInterval := Icc_subset_Icc le_rfl hm'
  have H2 : Icc m 1 ⊆ unitInterval := Icc_subset_Icc hm.le le_rfl
  specialize Hv (by
    intro t ht; refine ⟨(ajet H1 ht).1,(ajet H1 ht).2,(hd hb.2.1 (G ht)).scomp t (dg t).hasDerivWithinAt G, ?_,suppt _ (F (H1 ht)) _ (hb.1 (G ht))⟩
    simpa only [norm_smul,Real.norm_of_nonneg he'.le,vel,(hb.2.2.2 _ (G ht)).1,vnorm (H1 ht)] using heb) (by
    intro t ht; refine ⟨(ajet H2 ht).1,(ajet H2 ht).2,(hd ha.2.1 (J ht)).scomp t (dj t).hasDerivWithinAt J, ?_,suppt _ (F (H2 ht)) _ (ha.1 (J ht))⟩
    simpa only [norm_smul,norm_neg,Real.norm_of_nonneg hd'.le,vel,(ha.2.2.2 _ (J ht)).1,vnorm (H2 ht)] using hda)
  have Hv' : e • vel b 0 = d • vel a 0 := by simpa [v,f,g] using Hv
  change A⁻¹ • vel a 0 = B⁻¹ • vel b 0
  have HE := congrArg (fun z : E3 => L⁻¹ • z) Hv'.symm
  simpa [d,e,div_eq_mul_inv,← mul_smul,← mul_assoc,hL.ne'] using HE
end GeoAux

open GeoAux in
theorem OMA.solution : type_of% @OMA.S_mo_39617.main := by
  intro S hS p q a b ha hb ha0 hb0 ha1 hb1 hn
  by_contra! hf
  have hle : (speed a + speed b)/(2*Real.pi) ≤ ((eVariationOn a unitInterval).toReal + (eVariationOn b unitInterval).toReal)/(2*Real.pi) := by gcongr <;> first | exact length_ge ha | exact length_ge hb
  apply hn
  rcases le_total (speed b) (speed a) with h|h
  · exact oriented hS ha hb h (ha0.trans hb0.symm) (ha1.trans hb1.symm) (fun t ht => hle.trans_lt (hf _ (Or.inl ⟨t,ht,rfl⟩)))
  · apply Eq.symm
    apply oriented hS hb ha h (hb0.trans ha0.symm) (hb1.trans ha1.symm)
    intro t ht
    rw [add_comm]
    exact hle.trans_lt (hf _ (Or.inr ⟨t,ht,rfl⟩))