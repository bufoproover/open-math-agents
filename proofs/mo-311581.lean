import OMAStatements.S_mo_311581

open MeasureTheory Filter Set Topology
open OMA.S_mo_311581
open scoped ContDiff NNReal

namespace MorreyAux
variable {n : ℕ}

noncomputable def avg (g f : E n → ℝ) (t : ℝ) (y : E n) : ℝ :=
  ∫ z, f (y - t • z) * g z
noncomputable def vec (g : E n → E n) (f : E n → ℝ) (t : ℝ) (y : E n) : E n :=
  ∫ z, f (y - t • z) • g z
noncomputable def avgDer (g f : E n → ℝ) (t : ℝ) (y : E n) : ℝ :=
  ∫ z, fderiv ℝ f (y - t • z) z * g z

lemma integral_fderiv {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : E n → F) (hw : Continuous w) (hwc : HasCompactSupport w)
    (f : E n → ℝ) (hf : ContDiff ℝ 1 f) {L : ℝ≥0} (hl : LipschitzWith L f)
    (p : E n → E n) (hp : Continuous p)
    (q : E n → P →L[ℝ] E n) (hq : Continuous q) (x : P) :
    let A := fun z => ((fderiv ℝ f (p z + q z x)).comp (q z)).smulRight (w z)
    Integrable A volume ∧ HasFDerivAt (fun x => ∫ z, f (p z + q z x) • w z)
      (∫ z, A z) x := by
  dsimp only
  have harg (y : P) : Continuous (fun z => p z + q z y) := hp.add (hq.clm_apply continuous_const)
  have hi (y : P) : Integrable (fun z => f (p z + q z y) • w z) volume :=
    ((hf.continuous.comp (harg y)).smul hw).integrable_of_hasCompactSupport hwc.smul_left
  have hfc := hf.continuous_fderiv (by simp)
  have hD : Continuous (fun z => ((fderiv ℝ f (p z + q z x)).comp (q z)).smulRight (w z)) := by
    fun_prop
  let b : E n → ℝ := fun z => (L : ℝ) * ‖q z‖ * ‖w z‖
  have hb : Integrable b volume :=
    ((continuous_const.mul hq.norm).mul hw.norm).integrable_of_hasCompactSupport hwc.norm.mul_left
  refine hasFDerivAt_integral_of_dominated_loc_of_lip (s := Set.univ) (bound := b)
    Filter.univ_mem (Eventually.of_forall fun y => (hi y).aestronglyMeasurable)
    (hi x) hD.aestronglyMeasurable ?_ hb ?_
  · filter_upwards [] with z
    apply LipschitzOnWith.of_dist_le_mul
    intro a _ c _
    rw [dist_eq_norm, ← sub_smul, norm_smul]
    have he : dist (p z + q z a) (p z + q z c) = ‖q z (a - c)‖ := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, map_sub]
    have hh := hl.dist_le_mul (p z + q z a) (p z + q z c)
    rw [he, Real.dist_eq] at hh
    rw [Real.coe_nnabs, abs_of_nonneg (by dsimp [b]; positivity), dist_eq_norm, Real.norm_eq_abs]
    calc
      _ ≤ ((L : ℝ) * ‖q z (a - c)‖) * ‖w z‖ := by gcongr
      _ ≤ _ := by
        dsimp [b]
        rw [show (L : ℝ) * ‖q z‖ * ‖w z‖ * ‖a - c‖ =
          ((L : ℝ) * (‖q z‖ * ‖a - c‖)) * ‖w z‖ by ring]
        gcongr
        exact (q z).le_opNorm _
  · filter_upwards [] with z
    have harg' : HasFDerivAt (fun y => p z + q z y) (q z) x := (q z).hasFDerivAt.const_add _
    have h := (hf.differentiable (by simp) _).hasFDerivAt.comp x harg'
    simpa using h.smul_const (w z)

noncomputable def tr (n : ℕ) : (E n →L[ℝ] E n) →L[ℝ] ℝ :=
  ((LinearMap.trace ℝ (E n)).comp
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E n) (F' := E n)).symm.toLinearMap).toContinuousLinearMap
lemma tr_apply (A : E n →L[ℝ] E n) : tr n A = LinearMap.trace ℝ (E n) A.toLinearMap := rfl

lemma div_form (g f : E n → ℝ) (t : ℝ) (y : E n)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hf : ContDiff ℝ 1 f)
    {L : ℝ≥0} (hl : LipschitzWith L f) :
    divergence (vec (fun z => g z • z) f t) y = avgDer g f t y := by
  have hw : Continuous (fun z => g z • z) := hg.smul continuous_id
  have hwc : HasCompactSupport (fun z => g z • z) := hgc.smul_right
  obtain ⟨hi, hh⟩ := integral_fderiv _ hw hwc f hf hl (fun z => -(t • z))
    (by fun_prop) (fun _ => ContinuousLinearMap.id ℝ (E n)) continuous_const y
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_id, neg_add_eq_sub] at hi hh
  rw [divergence, show fderiv ℝ (vec (fun z => g z • z) f t) y = _ from hh.fderiv,
    ← tr_apply, ← (tr n).integral_comp_comm hi]
  simp [avgDer, tr_apply, mul_comm]

lemma time_form (g f : E n → ℝ) (t : ℝ) (y : E n)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hf : ContDiff ℝ 1 f)
    {L : ℝ≥0} (hl : LipschitzWith L f) :
    HasDerivAt (fun t => avg g f t y) (-avgDer g f t y) t := by
  let q : E n → ℝ →L[ℝ] E n := fun z => (ContinuousLinearMap.id ℝ ℝ).smulRight (-z)
  have hq : Continuous q := by dsimp [q]; fun_prop
  let A : E n → ℝ →L[ℝ] ℝ := fun z => ((fderiv ℝ f (y - t • z)).comp (q z)).smulRight (g z)
  have he (s : ℝ) (z : E n) : y + q z s = y - s • z := by simp [q, sub_eq_add_neg]
  obtain ⟨hi, hh⟩ := integral_fderiv g hg hgc f hf hl (fun _ => y) continuous_const q hq t
  simp only [he, smul_eq_mul] at hi hh
  have hA : (∫ z, A z) 1 = -avgDer g f t y := by
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (∫ z, A z) = _
    rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).integral_comp_comm (show Integrable A volume from hi)]
    simp [A, q, avgDer, ← integral_neg]
  rw [← hA]
  exact hh.hasDerivAt

lemma pair_deriv (u g f : E n → ℝ) (hu : Integrable u volume)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hf1 : ∀ y, ‖f y‖ ≤ 1)
    (htime : ∀ s y, HasDerivAt (fun t => avg g f t y) (-avgDer g f s y) s)
    (t : ℝ) :
    HasDerivAt (fun t => ∫ y, u y * avg g f t y) (-(∫ y, u y * avgDer g f t y)) t := by
  have hgi := hg.integrable_of_hasCompactSupport hgc (μ := (volume : Measure (E n)))
  have hm (s : ℝ) : StronglyMeasurable (avg g f s) := by
    unfold avg
    apply StronglyMeasurable.integral_prod_right
    apply Continuous.stronglyMeasurable
    change Continuous (fun p : E n × E n => f (p.1 - s • p.2) * g p.2)
    have := hf.continuous
    fun_prop
  have hm' (s : ℝ) : StronglyMeasurable (avgDer g f s) := by
    unfold avgDer
    apply StronglyMeasurable.integral_prod_right
    apply Continuous.stronglyMeasurable
    change Continuous (fun p : E n × E n => fderiv ℝ f (p.1 - s • p.2) p.2 * g p.2)
    have := hf.continuous_fderiv (by simp)
    fun_prop
  have hbound (s : ℝ) (y : E n) : ‖avg g f s y‖ ≤ ∫ z, ‖g z‖ := by
    apply norm_integral_le_of_norm_le hgi.norm
    filter_upwards [] with z
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf1 _)
  obtain ⟨L, hL⟩ := (hfc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  let b : E n → ℝ := fun z => L * ‖z‖ * ‖g z‖
  have hb : Integrable b volume :=
    ((continuous_const.mul continuous_norm).mul hg.norm).integrable_of_hasCompactSupport hgc.norm.mul_left
  have hbound' (s : ℝ) (y : E n) : ‖avgDer g f s y‖ ≤ ∫ z, b z := by
    apply norm_integral_le_of_norm_le hb
    filter_upwards [] with z
    rw [norm_mul]
    dsimp [b]
    gcongr
    exact ((fderiv ℝ f (y - s • z)).le_opNorm z).trans (by gcongr; exact hL _)
  have hi (s : ℝ) : Integrable (fun y => u y * avg g f s y) volume :=
    hu.mul_bdd (hm s).aestronglyMeasurable (Eventually.of_forall (hbound s))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
    (F := fun s y => u y * avg g f s y) (F' := fun s y => u y * (-avgDer g f s y))
    (bound := fun y => ‖u y‖ * ∫ z, b z) (x₀ := t)
    Filter.univ_mem (Eventually.of_forall fun s => (hi s).aestronglyMeasurable)
    (hi t) (hu.aestronglyMeasurable.mul (hm' t).neg.aestronglyMeasurable)
    (Eventually.of_forall fun y s _ => by rw [norm_mul, norm_neg]; gcongr; exact hbound' s y)
    (hu.norm.mul_const _) (Eventually.of_forall fun y s _ => (htime s y).const_mul (u y))).2
  simpa [mul_neg, integral_neg] using h

noncomputable def sm (n : ℕ) : E n →L[ℝ] ℝ →L[ℝ] E n :=
  (ContinuousLinearMap.lsmul ℝ ℝ).flip
noncomputable def scl (n : ℕ) (t : ℝ) : E n →L[ℝ] E n := t • ContinuousLinearMap.id ℝ (E n)
lemma scl_apply (t : ℝ) (x : E n) : scl n t x = t • x := rfl
lemma scl_proper (t : ℝ) (ht : t ≠ 0) : IsClosedEmbedding (scl n t) := by
  let e : E n ≃ₜ E n := Homeomorph.smul (Units.mk0 t ht)
  exact e.isClosedEmbedding
lemma vec_conv (g : E n → E n) (f : E n → ℝ) (t : ℝ) (ht : t ≠ 0) :
    vec g f t = (convolution g (f ∘ scl n t) (sm n) volume) ∘ scl n t⁻¹ := by
  funext y
  unfold vec
  simp only [Function.comp_apply, convolution_def, scl_apply]
  change (∫ z, f (y - t • z) • g z) = ∫ z, f (t • (t⁻¹ • y - z)) • g z
  simp [smul_sub, smul_smul, ht]
lemma vec_smooth (g : E n → E n) (f : E n → ℝ) (t : ℝ) (ht : t ≠ 0)
    (hg : HasCompactSupport g) (hgd : ContDiff ℝ ∞ g)
    (hf : HasCompactSupport f) (hfd : Continuous f) :
    HasCompactSupport (vec g f t) ∧ ContDiff ℝ ∞ (vec g f t) := by
  rw [vec_conv g f t ht]
  have hft : HasCompactSupport (f ∘ scl n t) := hf.comp_isClosedEmbedding (scl_proper t ht)
  have hd : Continuous (f ∘ scl n t) := hfd.comp (scl n t).continuous
  refine ⟨(hg.convolution (sm n) hft).comp_isClosedEmbedding (scl_proper _ (inv_ne_zero ht)), ?_⟩
  exact (hg.contDiff_convolution_left (sm n) hgd (hd.integrable_of_hasCompactSupport hft).locallyIntegrable).comp
    (scl n t⁻¹).contDiff

lemma vec_bounds (g : E n → E n) (hg : HasCompactSupport g) (hgd : ContDiff ℝ ∞ g) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : E n → ℝ), HasCompactSupport f → Continuous f →
      (∀ x, ‖f x‖ ≤ 1) → ∀ (t : ℝ), 0 < t →
      (∀ x, ‖vec g f t x‖ ≤ D) ∧
      (∀ x y, dist (vec g f t x) (vec g f t y) ≤ (D/t) * dist x y) := by
  have hgd1 : ContDiff ℝ 1 g := hgd.of_le (by simp)
  have hgi : Integrable g volume := hgd.continuous.integrable_of_hasCompactSupport hg
  have hg'i : Integrable (fderiv ℝ g) volume :=
    (hgd1.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hg.fderiv (𝕜 := ℝ))
  let D : ℝ := (∫ z, ‖g z‖) + ∫ z, ‖fderiv ℝ g z‖
  have h1 : 0 ≤ ∫ z, ‖g z‖ := integral_nonneg fun _ => norm_nonneg _
  have h2 : 0 ≤ ∫ z, ‖fderiv ℝ g z‖ := integral_nonneg fun _ => norm_nonneg _
  have hD : 0 ≤ D := add_nonneg h1 h2
  refine ⟨D, hD, ?_⟩
  intro f hf hfc hf1 t ht
  constructor
  · intro x
    unfold vec
    calc
      _ ≤ ∫ z, ‖g z‖ := by
        apply norm_integral_le_of_norm_le hgi.norm
        filter_upwards [] with z
        rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hf1 _)
      _ ≤ D := le_add_of_nonneg_right h2
  · rw [vec_conv g f t ht.ne']
    let F := f ∘ scl n t
    have hF : LocallyIntegrable F volume :=
      ((hfc.comp (scl n t).continuous).integrable_of_hasCompactSupport
        (hf.comp_isClosedEmbedding (scl_proper t ht.ne'))).locallyIntegrable
    let c : ℝ≥0 := ⟨D, hD⟩
    have hh (x : E n) := hg.hasFDerivAt_convolution_left (sm n) hgd1 hF x
    have hLip : LipschitzWith c (convolution g F (sm n) volume) := by
      apply lipschitzWith_of_nnnorm_fderiv_le (fun x => (hh x).differentiableAt)
      intro x
      rw [(hh x).fderiv]
      change ‖convolution (fderiv ℝ g) F (ContinuousLinearMap.precompL (E n) (sm n)) volume x‖ ≤ D
      rw [convolution_def]
      calc
        _ ≤ ∫ z, ‖fderiv ℝ g z‖ := by
          apply norm_integral_le_of_norm_le hg'i.norm
          filter_upwards [] with z
          change ‖F (x - z) • fderiv ℝ g z‖ ≤ _
          rw [norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hf1 _)
        _ ≤ D := le_add_of_nonneg_left h1
    intro x y
    have hxy := hLip.dist_le_mul (scl n t⁻¹ x) (scl n t⁻¹ y)
    change _ ≤ D * dist (scl n t⁻¹ x) (scl n t⁻¹ y) at hxy
    simpa [F, Function.comp_apply, scl_apply, dist_eq_norm, ← smul_sub, norm_smul, abs_of_pos ht,
      abs_inv, div_eq_mul_inv, mul_assoc] using hxy

lemma holder_bound (α : ℝ≥0) (ha : α ≤ 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (D : ℝ) (hD : 0 ≤ D) (v : E n → E n) (hv : ∀ x, ‖v x‖ ≤ D)
    (hl : ∀ x y, dist (v x) (v y) ≤ (D / t) * dist x y) :
    (⨆ x, ‖v x‖) + (nnHolderNorm α v : ℝ) ≤ 3 * D * t ^ (-(α : ℝ)) := by
  have hp : 0 ≤ (α : ℝ) := α.coe_nonneg
  have hpa : (α : ℝ) ≤ 1 := by exact_mod_cast ha
  have hpw : 0 ≤ t ^ (-(α : ℝ)) := Real.rpow_nonneg ht.le _
  let C : ℝ≥0 := ⟨2 * D * t ^ (-(α : ℝ)), by positivity⟩
  have hsmall (d : ℝ) (hd : 0 ≤ d) (hdt : d ≤ t) :
      d ≤ t ^ (1 - (α : ℝ)) * d ^ (α : ℝ) := by
    calc
      d = d ^ ((1 - (α : ℝ)) + (α : ℝ)) := by rw [sub_add_cancel, Real.rpow_one]
      _ = d ^ (1 - (α : ℝ)) * d ^ (α : ℝ) := Real.rpow_add' hd (by linarith)
      _ ≤ _ := by gcongr
  have hh : HolderWith C α v := by
    intro x y
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (C : ℝ)), ENNReal.ofReal_le_ofReal_iff (by positivity)]
    change dist (v x) (v y) ≤ (2 * D * t ^ (-(α : ℝ))) * dist x y ^ (α : ℝ)
    by_cases h : dist x y ≤ t
    · calc
        _ ≤ D / t * dist x y := hl x y
        _ ≤ D / t * (t ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by
          gcongr
          exact hsmall _ dist_nonneg h
        _ ≤ _ := by
          rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]
          have he : D / t * (t * t ^ (-(α : ℝ)) * dist x y ^ (α : ℝ)) =
              D * t ^ (-(α : ℝ)) * dist x y ^ (α : ℝ) := by field_simp
          rw [he]
          gcongr
          linarith
    · calc
        _ ≤ ‖v x‖ + ‖v y‖ := dist_le_norm_add_norm _ _
        _ ≤ 2 * D := by linarith [hv x, hv y]
        _ = (2 * D * t ^ (-(α : ℝ))) * t ^ (α : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, mul_one]
        _ ≤ _ := by gcongr; exact le_of_not_ge h
  have hs : (⨆ x, ‖v x‖) ≤ D := ciSup_le hv
  have hh' : (nnHolderNorm α v : ℝ) ≤ (C : ℝ) := by exact_mod_cast hh.nnholderNorm_le
  have hbase : 1 ≤ t ^ (-(α : ℝ)) := by
    rw [Real.rpow_neg ht.le, one_le_inv₀ (Real.rpow_pos_of_pos ht _)]
    exact Real.rpow_le_one ht.le ht1 hp
  change (nnHolderNorm α v : ℝ) ≤ 2 * D * t ^ (-(α : ℝ)) at hh'
  nlinarith [mul_le_mul_of_nonneg_right hbase hD]

lemma compare (F : ℝ → ℝ) (hd : Differentiable ℝ F) (β A : ℝ) (hβ : 0 < β)
    (hder : ∀ s : ℝ, 0 < s → s ≤ 1 → -(A * s ^ (β - 1)) ≤ deriv F s)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) : F 0 ≤ F t + A / β * t ^ β := by
  let G : ℝ → ℝ := fun s => F s + A / β * s ^ β
  have hc : Continuous G := hd.continuous.add (continuous_const.mul (Real.continuous_rpow_const hβ.le))
  have hm : MonotoneOn G (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc.continuousOn
      (f' := fun s => deriv F s + A * s ^ (β - 1))
    · intro s hs
      rw [interior_Icc] at hs
      apply HasDerivAt.hasDerivWithinAt
      have hh := (hd s).hasDerivAt.add ((Real.hasDerivAt_rpow_const (p := β) (Or.inl hs.1.ne')).const_mul (A / β))
      have he : A / β * (β * s ^ (β - 1)) = A * s ^ (β - 1) := by field_simp
      rw [he] at hh
      exact hh
    · intro s hs
      rw [interior_Icc] at hs
      linarith [hder s hs.1 hs.2.le]
  have hh := hm (show (0 : ℝ) ∈ Icc 0 1 by simp) (show t ∈ Icc 0 1 from ⟨ht.le, ht1⟩) ht.le
  simpa [G, Real.zero_rpow hβ.ne'] using hh

lemma avg_coarse (g f : E n → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (M : ℝ) (hM : ∀ z, ‖g z‖ ≤ M) {t : ℝ} (ht : 0 < t) (y : E n) :
    ‖avg g f t y‖ ≤ M * (t ^ n)⁻¹ * ∫ z, ‖f z‖ := by
  have harg : IsClosedEmbedding (fun z : E n => y - t • z) := by
    let e : E n ≃ₜ E n := (Homeomorph.smul (Units.mk0 t ht.ne')).trans (Homeomorph.subLeft y)
    exact e.isClosedEmbedding
  have hi : Integrable (fun z => ‖f (y - t • z)‖ * M) volume :=
    (((hf.comp harg.continuous).integrable_of_hasCompactSupport (hfc.comp_isClosedEmbedding harg)).norm).mul_const M
  calc
    _ ≤ ∫ z, ‖f (y - t • z)‖ * M := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [] with z
      rw [norm_mul]
      gcongr
      exact hM z
    _ = _ := by
      rw [integral_mul_const]
      have he := Measure.integral_comp_smul (volume : Measure (E n)) (fun z => ‖f (y - z)‖) t
      rw [integral_sub_left_eq_self (fun z => ‖f z‖) volume y, finrank_euclideanSpace, Fintype.card_fin] at he
      rw [he, abs_of_nonneg (by positivity), smul_eq_mul]
      ring

lemma smooth_estimate (α : ℝ≥0) (hα : α < 1) (u : E n → ℝ) (hu : Integrable u volume)
    (K : ℝ) (hK : 0 ≤ K)
    (H : ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens (E n)) (E n) ⊤,
      |-(∫ x, u x * divergence φ.toFun x)| ≤
        K * ((⨆ x, ‖φ.toFun x‖) + (nnHolderNorm α φ.toFun : ℝ))) :
    ∃ M A : ℝ, 0 ≤ M ∧ 0 ≤ A ∧ ∀ f : E n → ℝ,
      ContDiff ℝ ∞ f → HasCompactSupport f → (∀ y, ‖f y‖ ≤ 1) →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        (∫ y, u y * f y) ≤ M * (∫ y, ‖u y‖) * (t^n)⁻¹ * (∫ y, ‖f y‖) + A * t^(1 - (α : ℝ)) := by
  let b : ContDiffBump (0 : E n) := ⟨1, 2, by norm_num, by norm_num⟩
  let g : E n → ℝ := b.normed volume
  have hg : ContDiff ℝ ∞ g := b.contDiff_normed
  have hgc : HasCompactSupport g := b.hasCompactSupport_normed
  have hgi : (∫ y, g y) = 1 := b.integral_normed
  let w : E n → E n := fun y => g y • y
  have hw : ContDiff ℝ ∞ w := hg.smul contDiff_id
  have hwc : HasCompactSupport w := hgc.smul_right
  obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hg.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨D, hD, hDb⟩ := vec_bounds w hwc hw
  let β : ℝ := 1 - (α : ℝ)
  have hβ : 0 < β := sub_pos.mpr (by exact_mod_cast hα)
  let A := K * (3 * D)
  refine ⟨M, A / β, hM0, by dsimp [A]; positivity, ?_⟩
  intro f hfd hfc hf1 t ht ht1
  have hf : ContDiff ℝ 1 f := hfd.of_le (by simp)
  obtain ⟨L, hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hfd (by simp)
  let F : ℝ → ℝ := fun s => ∫ y, u y * avg g f s y
  have hd (s : ℝ) := pair_deriv u g f hu hg.continuous hgc hf hfc hf1
    (fun a y => time_form g f a y hg.continuous hgc hf hl) s
  have hlow (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) : -(A * s ^ (β - 1)) ≤ deriv F s := by
    obtain ⟨hc, hsm⟩ := vec_smooth w f s hs.ne' hwc hw hfc hfd.continuous
    let φ : TestFunction (⊤ : TopologicalSpace.Opens (E n)) (E n) ⊤ :=
      ⟨vec w f s, hsm, hc, by simp⟩
    obtain ⟨hval, hlip⟩ := hDb f hfc hfd.continuous hf1 s hs
    have hb := holder_bound α hα.le hs hs1 D hD (vec w f s) hval hlip
    have h := (H φ).trans (mul_le_mul_of_nonneg_left hb hK)
    have hform (y : E n) : divergence φ.toFun y = avgDer g f s y :=
      div_form g f s y hg.continuous hgc hf hl
    simp only [hform] at h
    have hpow : β - 1 = -(α : ℝ) := by dsimp [β]; ring
    rw [show deriv F s = _ from (hd s).deriv, hpow]
    exact (abs_le.mp (by simpa [A, mul_assoc] using h)).1
  have hFt : F 0 ≤ F t + A / β * t ^ β :=
    compare F (fun s => (hd s).differentiableAt) β A hβ hlow t ht ht1
  have hzero (y : E n) : avg g f 0 y = f y := by simp [avg, integral_const_mul, hgi]
  have h0 : F 0 = ∫ y, u y * f y := by simp only [F, hzero]
  have hcoarse (y : E n) := avg_coarse g f hfd.continuous hfc M hM ht y
  have h1 : F t ≤ M * (∫ y, ‖u y‖) * (t^n)⁻¹ * ∫ y, ‖f y‖ := by
    let c : ℝ := M * (t^n)⁻¹ * ∫ y, ‖f y‖
    have he : M * (∫ y, ‖u y‖) * (t^n)⁻¹ * ∫ y, ‖f y‖ = ∫ y, ‖u y‖ * c := by
      rw [integral_mul_const]; dsimp [c]; ring
    rw [he]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hu.norm.mul_const c)
    filter_upwards [] with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hcoarse y) (norm_nonneg _)
  rw [← h0]
  exact hFt.trans (add_le_add h1 le_rfl)

lemma extend_tests (u : E n → ℝ) (hu : Integrable u volume) (S : Set (E n)) (B : ℝ) (hB : 0 ≤ B)
    (H : ∀ f : E n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → Function.support f ⊆ S →
      (∀ y, ‖f y‖ ≤ 1) → (∫ y, u y * f y) ≤ B)
    (f : E n → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) (hSf : Function.support f ⊆ S)
    (h1 : ∀ y, ‖f y‖ ≤ 1) : (∫ y, u y * f y) ≤ B := by
  let U : ℝ := ∫ y, ‖u y‖
  have hU : 0 ≤ U := integral_nonneg fun _ => norm_nonneg _
  apply le_of_forall_pos_le_add
  intro e he
  let η := e / (B + U + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨g, hg, hgf, hsg⟩ := hf.exists_contDiff_approx (ε := fun _ => η) ⊤ continuous_const (fun _ => hη)
  have hgc : HasCompactSupport g := hfc.mono hsg
  have hg1 (y : E n) : ‖g y‖ ≤ 1 + η := by
    have ht : ‖g y‖ ≤ ‖g y - f y‖ + ‖f y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (g y - f y) (f y)
    have hs := hgf y
    rw [dist_eq_norm] at hs
    linarith [h1 y]
  let k : E n → ℝ := fun y => (1 + η)⁻¹ * g y
  have hk1 (y : E n) : ‖k y‖ ≤ 1 := by
    rw [show k y = (1 + η)⁻¹ * g y from rfl, norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1+η)⁻¹),
      inv_mul_eq_div, div_le_one (by positivity)]
    exact hg1 y
  have hks : Function.support k ⊆ Function.support g := by
    intro y
    contrapose!
    simp +contextual [k]
  have hk : ContDiff ℝ ∞ k := contDiff_const.mul hg
  have h := H k hk (hgc.mono hks) (hks.trans (hsg.trans hSf)) hk1
  have heq : (∫ y, u y * g y) = (1 + η) * ∫ y, u y * k y := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp [k]
    rw [show (1+η) * (u y * ((1+η)⁻¹ * g y)) = ((1+η) * (1+η)⁻¹) * (u y * g y) by ring,
      mul_inv_cancel₀ (by positivity), one_mul]
  have hd : (∫ y, u y * f y) - (∫ y, u y * g y) ≤ η * U := by
    have hi := hu.mul_bdd hf.aestronglyMeasurable (Eventually.of_forall h1)
    have hj := hu.mul_bdd hg.continuous.aestronglyMeasurable (Eventually.of_forall hg1)
    rw [← integral_sub hi hj, ← integral_const_mul]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hu.norm.const_mul _)
    filter_upwards [] with y
    rw [← mul_sub, norm_mul, mul_comm η]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa [dist_eq_norm, norm_sub_rev] using (hgf y).le
  have hm : (∫ y, u y * g y) ≤ (1 + η) * B := by rw [heq]; gcongr
  have hηe : η * (B + U + 1) = e := by dsimp [η]; field_simp
  nlinarith

lemma regular_sign (v ε : ℝ) (he : 0 < ε) :
    ‖v / (‖v‖ + ε)‖ ≤ 1 ∧ ‖v‖ ≤ v * (v / (‖v‖ + ε)) + ε := by
  have hp : 0 < ‖v‖ + ε := by positivity
  have hq : ‖v / (‖v‖ + ε)‖ = ‖v‖ / (‖v‖ + ε) := by rw [norm_div, Real.norm_of_nonneg hp.le]
  refine ⟨hq.le.trans (by rw [div_le_one hp]; linarith), ?_⟩
  rw [← sub_le_iff_le_add, ← mul_div_assoc, le_div_iff₀ hp]
  have hs : ‖v‖ * ‖v‖ = v * v := by
    rw [Real.norm_eq_abs]
    by_cases hv : 0 ≤ v
    · rw [abs_of_nonneg hv]
    · rw [abs_of_neg (lt_of_not_ge hv)]; ring
  nlinarith

lemma test_abs (u : E n → ℝ) (hu : Integrable u volume) (S T : Set (E n)) (hT : MeasurableSet T)
    (χ : E n → ℝ) (hc : Continuous χ) (hcc : HasCompactSupport χ) (hχs : Function.support χ ⊆ S)
    (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1) (hχT : ∀ y ∈ T, χ y = 1) (B : ℝ)
    (H : ∀ f : E n → ℝ, Continuous f → HasCompactSupport f → Function.support f ⊆ S →
      (∀ y, ‖f y‖ ≤ 1) → (∫ y, u y * f y) ≤ B) :
    (∫ y in T, ‖u y‖) ≤ B := by
  have hci : Integrable χ volume := hc.integrable_of_hasCompactSupport hcc
  let V : ℝ := ∫ y, χ y
  have hV : 0 ≤ V := integral_nonneg hχ0
  have hhχ (y : E n) : ‖χ y‖ ≤ 1 := by simpa [Real.norm_of_nonneg (hχ0 y)] using hχ1 y
  have hI := hu.norm.bdd_mul hc.aestronglyMeasurable (Eventually.of_forall hhχ)
  have hTle : (∫ y in T, ‖u y‖) ≤ ∫ y, χ y * ‖u y‖ := by
    rw [← integral_indicator hT]
    apply integral_mono (hu.norm.indicator hT) hI
    intro y
    by_cases hm : y ∈ T
    · simp [hm, hχT y hm]
    · rw [Set.indicator_of_notMem hm]; exact mul_nonneg (hχ0 y) (norm_nonneg _)
  refine hTle.trans ?_
  apply le_of_forall_pos_le_add
  intro e he
  let η := e / (V + 2)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨v, _, hvu, hvc, hv⟩ := hu.exists_hasCompactSupport_integral_sub_le hη
  let σ : E n → ℝ := fun y => v y / (‖v y‖ + η)
  have hσ : Continuous σ := hvc.div (hvc.norm.add continuous_const) (by intro y; positivity)
  let f : E n → ℝ := fun y => χ y * σ y
  have hf : Continuous f := hc.mul hσ
  have hf1 (y : E n) : ‖f y‖ ≤ 1 := by
    rw [show f y = χ y * σ y from rfl, norm_mul]
    exact mul_le_one₀ (hhχ y) (norm_nonneg _) (regular_sign (v y) η hη).1
  have hfs : Function.support f ⊆ Function.support χ := by
    intro y
    contrapose!
    simp +contextual [f]
  have htest := H f hf (hcc.mono hfs) (hfs.trans hχs) hf1
  have hfi := hu.mul_bdd hf.aestronglyMeasurable (Eventually.of_forall hf1)
  have hdi : Integrable (fun y => 2 * ‖u y - v y‖) volume := (hu.sub hv).norm.const_mul 2
  have hηi := hci.const_mul η
  have hi2 : Integrable (fun y => u y * f y + 2 * ‖u y - v y‖) volume := hfi.add hdi
  have hmain : (∫ y, χ y * ‖u y‖) ≤ (∫ y, u y * f y) + 2 * (∫ y, ‖u y - v y‖) + η * V := by
    change _ ≤ _ + 2 * (∫ y, ‖u y - v y‖) + η * (∫ y, χ y)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hfi hdi, ← integral_add hi2 hηi]
    apply integral_mono hI (hi2.add hηi)
    intro y
    have ht : ‖u y‖ ≤ ‖u y - v y‖ + ‖v y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (u y - v y) (v y)
    have hs : (v y - u y) * σ y ≤ ‖u y - v y‖ := by
      apply (le_abs_self _).trans
      rw [← Real.norm_eq_abs, norm_mul, norm_sub_rev (v y)]
      exact mul_le_of_le_one_right (norm_nonneg _) (regular_sign (v y) η hη).1
    have hs' : ‖v y‖ ≤ v y * σ y + η := (regular_sign (v y) η hη).2
    have hh : ‖u y‖ ≤ u y * σ y + 2 * ‖u y - v y‖ + η := by
      linarith only [ht, hs, hs']
    have hh' := mul_le_mul_of_nonneg_left hh (hχ0 y)
    have hb := mul_le_mul_of_nonneg_right (hχ1 y) (norm_nonneg (u y - v y))
    change χ y * ‖u y‖ ≤ u y * (χ y * σ y) + 2 * ‖u y - v y‖ + η * χ y
    nlinarith only [hh', hb]
  have hηe : η * (V + 2) = e := by dsimp [η]; field_simp
  linarith

lemma ball_reduce (u : E n → ℝ) (hu : Integrable u volume) (x : E n) (r : ℝ) (hr : 0 < r)
    (B : ℝ) (hB : 0 ≤ B) (H : ∀ f : E n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Function.support f ⊆ Metric.ball x (2*r) → (∀ y, ‖f y‖ ≤ 1) → (∫ y, u y * f y) ≤ B) :
    (∫ y in Metric.ball x r, ‖u y‖) ≤ B := by
  let χ : ContDiffBump x := ⟨r, 2*r, hr, by linarith⟩
  apply test_abs u hu (Metric.ball x (2*r)) (Metric.ball x r) Metric.isOpen_ball.measurableSet
    (χ : E n → ℝ) χ.continuous χ.hasCompactSupport _ (fun _ => χ.nonneg) (fun _ => χ.le_one) _ B
    (extend_tests u hu _ B hB H)
  · rw [χ.support_eq]
  · intro y hy
    exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)

lemma volume_bound (n : ℕ) (hn : 0 < n) (x : E n) (r : ℝ) (hr : 0 < r) :
    (volume : Measure (E n)).real (Metric.ball x (2*r)) = (2*r)^n * volume.real (Metric.ball (0 : E n) 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Measure.real, Measure.addHaar_ball _ _ (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), Measure.real, finrank_euclideanSpace, Fintype.card_fin]

lemma norm_int_test (f : E n → ℝ) (h1 : ∀ y, ‖f y‖ ≤ 1)
    (S : Set (E n)) (hSf : Function.support f ⊆ S) (hSfin : volume S ≠ ⊤) :
    ∫ y, ‖f y‖ ≤ volume.real S := by
  have : IsFiniteMeasure ((volume : Measure (E n)).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hSfin⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (f := fun y => ‖f y‖)]
  · simpa using (integral_mono_of_nonneg (μ := (volume : Measure (E n)).restrict S)
      (Eventually.of_forall fun y => norm_nonneg (f y)) (integrable_const (1 : ℝ)) (Eventually.of_forall h1))
  · intro x hx
    have hh : x ∉ Function.support f := fun h => hx (hSf h)
    simp [Function.notMem_support.mp hh]

lemma pow_cancel (n : ℕ) {r t : ℝ} (ht : 0 < t) (htr : t ^ 2 = r) :
    ((t ^ n)⁻¹ * (2*r)^n : ℝ) = 2^n * t^n := by
  rw [← htr, mul_pow, pow_two t, mul_pow]
  field_simp

lemma conclude (n : ℕ) (hn : 0 < n) (u : E n → ℝ) (hu : Integrable u volume)
    (β M A : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (Hs : ∀ f : E n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → (∀ y, ‖f y‖ ≤ 1) →
      ∀ t : ℝ, 0 < t → t ≤ 1 → (∫ y, u y * f y) ≤ M * (∫ y, ‖u y‖) * (t^n)⁻¹ * (∫ y, ‖f y‖) + A * t^β) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : E n) (r : ℝ), 0 < r → (∫ y in Metric.ball x r, |u y|) ≤ C * r ^ δ := by
  let U : ℝ := ∫ y, ‖u y‖
  have hU : 0 ≤ U := integral_nonneg fun _ => norm_nonneg _
  let V : ℝ := volume.real (Metric.ball (0 : E n) 1)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let C : ℝ := U + M * U * (2^n * V) + A
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨β / 2, by positivity, C, hC, ?_⟩
  intro x r hr
  simp only [← Real.norm_eq_abs]
  by_cases hr1 : r ≤ 1
  · let t := Real.sqrt r
    have ht : 0 < t := Real.sqrt_pos.2 hr
    have ht1 : t ≤ 1 := Real.sqrt_le_one.2 hr1
    have htr : t^2 = r := Real.sq_sqrt hr.le
    have htβ : t^β = r^(β/2) := by
      rw [← htr, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      norm_num
      ring_nf
    have htN : t^n ≤ t^β := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_ge ht ht1
      exact hβ1.trans (by exact_mod_cast hn)
    refine ball_reduce u hu x r hr _ (by positivity) (fun f hfd hfc hfs hf1 => ?_)
    have hIf : (∫ y, ‖f y‖) ≤ (2*r)^n * V := by
      rw [← volume_bound n hn x r hr]
      exact norm_int_test f hf1 _ hfs (measure_ball_lt_top.ne)
    calc
      _ ≤ M * U * (t^n)⁻¹ * (∫ y, ‖f y‖) + A * t^β := Hs f hfd hfc hf1 t ht ht1
      _ ≤ M * U * (t^n)⁻¹ * ((2*r)^n * V) + A * t^β := by gcongr
      _ = M * U * (((t^n)⁻¹ * (2*r)^n) * V) + A * t^β := by ring
      _ = M * U * ((2^n * t^n) * V) + A * t^β := by rw [pow_cancel n ht htr]
      _ ≤ M * U * ((2^n * t^β) * V) + A * t^β := by gcongr
      _ = (M * U * (2^n * V) + A) * r ^ (β/2) := by rw [← htβ]; ring
      _ ≤ C * r ^ (β/2) := by dsimp [C]; gcongr; linarith
  · have hU' : (∫ y in Metric.ball x r, ‖u y‖) ≤ U :=
      setIntegral_le_integral hu.norm (Eventually.of_forall fun _ => norm_nonneg _)
    have hp : 1 ≤ r ^ (β/2) := Real.one_le_rpow (le_of_not_ge hr1) (by positivity)
    have hUC : U ≤ C := by dsimp [C]; linarith [show 0 ≤ M * U * (2^n * V) by positivity]
    exact hU'.trans (hUC.trans (by simpa using mul_le_mul_of_nonneg_left hp hC))

end MorreyAux

theorem OMA.solution : type_of% @OMA.S_mo_311581.main := by
  intro n hn α _hαpos hα u hu H
  obtain ⟨K, hK, H⟩ := H
  obtain ⟨M, A, hM, hA, Hs⟩ := MorreyAux.smooth_estimate α hα u hu K hK H
  have hα' : (α : ℝ) < 1 := by exact_mod_cast hα
  exact MorreyAux.conclude n hn u hu (1 - (α : ℝ)) M A (sub_pos.mpr hα')
    (sub_le_self _ α.coe_nonneg) hM hA Hs