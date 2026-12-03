import OMAStatements.S_mo_349306

open MeasureTheory Set Metric Filter OMA.S_mo_349306
open scoped NNReal ENNReal Topology
namespace AreaOMA
abbrev P := EuclideanSpace ℝ (Fin 2)
abbrev Q := EuclideanSpace ℝ (Fin 3)
noncomputable def pr {k : ℕ} (i : Fin k) : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
  PiLp.proj 2 (𝕜 := ℝ) (fun _ => ℝ) i
@[simp] lemma pr_apply {k} (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) : pr i x = x i := rfl
noncomputable def mk {k : ℕ} (x : Fin k → ℝ) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 x
noncomputable def G (f : P → ℝ) (x : P) : Q := mk ![x 0, x 1, f x]
noncomputable def AL (L : P →L[ℝ] ℝ) : P →L[ℝ] Q :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![pr 0, pr 1, L])
@[simp] lemma AL_apply (L : P →L[ℝ] ℝ) (x : P) : AL L x = G L x := by
  ext i
  fin_cases i <;> rfl
lemma G_inj (f : P → ℝ) : Function.Injective (G f) := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg (fun z : Q => z 0) h
  · exact congrArg (fun z : Q => z 1) h
lemma G_lower (f : P → ℝ) (x y : P) : dist x y ≤ dist (G f x) (G f y) := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg]
  simp only [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_three,
    Real.norm_eq_abs, sq_abs]
  change (x 0 - y 0)^2 + (x 1 - y 1)^2 ≤
    (x 0 - y 0)^2 + (x 1 - y 1)^2 + (f x - f y)^2
  nlinarith [sq_nonneg (f x - f y)]
noncomputable def J (L : P →L[ℝ] ℝ) := Real.sqrt (1 + L (EuclideanSpace.basisFun (Fin 2) ℝ 0)^2 + L (EuclideanSpace.basisFun (Fin 2) ℝ 1)^2)
lemma J_ge (L : P →L[ℝ] ℝ) : 1 ≤ J L := by
  calc
    1 = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ J L := Real.sqrt_le_sqrt (by linarith [sq_nonneg (L (EuclideanSpace.basisFun (Fin 2) ℝ 0)), sq_nonneg (L (EuclideanSpace.basisFun (Fin 2) ℝ 1))])
lemma J_cont : Continuous J := by
  unfold J
  fun_prop
lemma AL_area (L : P →L[ℝ] ℝ) (s : Set P) : μHE[2] (AL L '' s) = ENNReal.ofReal (J L) * volume s := by
  have h := (AL L).toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume s
  have hr : Module.finrank ℝ P = 2 := by simp
  rw [hr] at h
  change μHE[2] (AL L '' s) = _ at h
  rw [h]
  suffices (AL L).toLinearMap.normDet = J L by rw [this]
  apply (sq_eq_sq₀ (LinearMap.normDet_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  have he := (AL L).toLinearMap.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin 2) ℝ)
  change (AL L).toLinearMap.normDet ^ 2 = _ at he
  rw [he, Matrix.det_fin_two]
  simp [Matrix.gram, PiLp.inner_apply, Fin.sum_univ_three, G, mk, EuclideanSpace.basisFun_apply]
  ring
lemma lip_area {X Y : Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] {K : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : LipschitzOnWith K f s) : μHE[2] (f '' s) ≤ (K : ℝ≥0∞)^2 * μHE[2] s := by
  have h : μH[(2 : ℝ)] (f '' s) ≤ (K : ℝ≥0∞) ^ (2 : ℝ) * μH[(2 : ℝ)] s :=
    hf.hausdorffMeasure_image_le (by norm_num)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at h
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [mul_left_comm]
  gcongr
lemma compare {f g : P → Q} (hf : Function.Injective f) (s : Set P) (K : ℝ≥0)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (g x) (g y) ≤ K * dist (f x) (f y)) :
    μHE[2] (g '' s) ≤ (K : ℝ≥0∞)^2 * μHE[2] (f '' s) := by
  classical
  let e := Function.invFun f
  have he (x : P) : e (f x) = x := Function.leftInverse_invFun hf x
  have hh : LipschitzOnWith K (g ∘ e) (f '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa only [Function.comp_apply, he x, he y] using h x hx y hy
  have hi : (g ∘ e) '' (f '' s) = g '' s := by
    rw [image_image]
    congr 1
    funext x
    simp only [Function.comp_apply, he x]
  rw [← hi]
  exact lip_area hh
lemma le_of_mult (u v : ℝ≥0∞) (h : ∀ ε : ℝ≥0, 0 < ε → u ≤ ((1 + ε : ℝ≥0) : ℝ≥0∞)^3 * v) : u ≤ v := by
  by_cases hv : v = ⊤
  · simp [hv]
  have ht' : ContinuousAt (fun ε : ℝ≥0 => ((1 + ε : ℝ≥0) : ℝ≥0∞)^3 * v) 0 :=
    ((ENNReal.continuous_mul_const hv).comp ((ENNReal.continuous_pow 3).comp
      (ENNReal.continuous_coe.comp (continuous_const.add continuous_id)))).continuousAt
  have ht := ht'.continuousWithinAt (s := Ioi (0 : ℝ≥0))
  have ht'' : Tendsto (fun ε : ℝ≥0 => ((1 + ε : ℝ≥0) : ℝ≥0∞)^3 * v) (𝓝[>] (0 : ℝ≥0)) (𝓝 v) := by
    simpa [ContinuousWithinAt] using ht
  have : (𝓝[>] (0 : ℝ≥0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact ge_of_tendsto ht'' (eventually_nhdsWithin_of_forall fun ε hε => h ε hε)
lemma g_cont {f : P → ℝ} {s : Set P} (hf : ContinuousOn f s) : ContinuousOn (G f) s := by
  apply ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp_continuousOn _)
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact (pr 0 : P →L[ℝ] ℝ).continuous.continuousOn
  · exact (pr 1 : P →L[ℝ] ℝ).continuous.continuousOn
  · exact hf
lemma graph_diff (f g : P → ℝ) (x y : P) :
    |dist (G f x) (G f y) - dist (G g x) (G g y)| ≤ ‖(f x - g x) - (f y - g y)‖ := by
  simp only [dist_eq_norm]
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  change ((x 0 - y 0) - (x 0 - y 0))^2 + ((x 1 - y 1) - (x 1 - y 1))^2 +
    ((f x - f y) - (g x - g y))^2 = _
  ring
lemma local_dist (f : P → ℝ) (L : P →L[ℝ] ℝ) (s : Set P) (ε : ℝ≥0)
    (h : ∀ x ∈ s, ∀ y ∈ s, ‖(f x - L x) - (f y - L y)‖ ≤ ε * dist x y) :
    μHE[2] (G f '' s) ≤ ((1 + ε : ℝ≥0) : ℝ≥0∞)^2 * μHE[2] (AL L '' s) ∧
    μHE[2] (AL L '' s) ≤ ((1 + ε : ℝ≥0) : ℝ≥0∞)^2 * μHE[2] (G f '' s) := by
  simp only [AL_apply]
  constructor
  · apply compare (G_inj L)
    intro x hx y hy
    have h₁ := (abs_le.mp ((graph_diff f L x y).trans (h x hx y hy))).2
    have h₂ := mul_le_mul_of_nonneg_left (G_lower L x y) ε.coe_nonneg
    push_cast
    linarith
  · apply compare (G_inj f)
    intro x hx y hy
    have h₁ := (abs_le.mp ((graph_diff f L x y).trans (h x hx y hy))).1
    have h₂ := mul_le_mul_of_nonneg_left (G_lower f x y) ε.coe_nonneg
    push_cast
    linarith
lemma local_bounds {j : P → ℝ} {s : Set P} (hsm : MeasurableSet s) (F A : Set P → ℝ≥0∞) (ε : ℝ≥0) (j₀ : ℝ)
    (hA : A s = ENNReal.ofReal j₀ * volume s)
    (hF : F s ≤ ((1 + ε : ℝ≥0) : ℝ≥0∞)^2 * A s ∧ A s ≤ ((1 + ε : ℝ≥0) : ℝ≥0∞)^2 * F s)
    (hJ : ∀ x ∈ s, j x ≤ (1 + (ε : ℝ)) * j₀ ∧ j₀ ≤ (1 + (ε : ℝ)) * j x) :
    F s ≤ ((1 + ε : ℝ≥0) : ℝ≥0∞)^3 * (∫⁻ x in s, ENNReal.ofReal (j x)) ∧
    (∫⁻ x in s, ENNReal.ofReal (j x)) ≤ ((1 + ε : ℝ≥0) : ℝ≥0∞)^3 * F s := by
  let v : ℝ≥0∞ := ((1 + ε : ℝ≥0) : ℝ≥0∞)
  have hv (z : ℝ) : ENNReal.ofReal ((1 + (ε : ℝ)) * z) = v * ENNReal.ofReal z := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + (ε : ℝ))]
    have he := ENNReal.ofReal_coe_nnreal (p := (1 + ε : ℝ≥0))
    simpa [v] using congrArg (fun w : ℝ≥0∞ => w * ENNReal.ofReal z) he
  let I := ∫⁻ x in s, ENNReal.ofReal (j x)
  have h₁ : I ≤ v * A s := by
    dsimp only [I]
    rw [hA, ← mul_assoc, ← hv, ← setLIntegral_const]
    apply setLIntegral_mono' hsm
    intro x hx
    exact ENNReal.ofReal_le_ofReal (hJ x hx).1
  have h₂ : A s ≤ v * I := by
    dsimp only [I]
    rw [hA, ← setLIntegral_const, ← lintegral_const_mul' v _ (by simp [v])]
    apply setLIntegral_mono' hsm
    intro x hx
    rw [← hv]
    exact ENNReal.ofReal_le_ofReal (hJ x hx).2
  change F s ≤ v^3 * I ∧ I ≤ v^3 * F s
  refine ⟨hF.1.trans ?_, h₁.trans ?_⟩
  · calc
      v^2 * A s ≤ v^2 * (v * I) := mul_le_mul_of_nonneg_left h₂ (zero_le : 0 ≤ v^2)
      _ = v^3 * I := by rw [← mul_assoc, ← pow_succ]
  · calc
      v * A s ≤ v * (v^2 * F s) := mul_le_mul_of_nonneg_left hF.2 (zero_le : 0 ≤ v)
      _ = v^3 * F s := by rw [← mul_assoc, ← pow_succ']
lemma glue {f : P → Q} {j : P → ℝ≥0∞} {s : Set P}
    (hf : ContinuousOn f s) (hi : Function.Injective f) (k : ℝ≥0∞)
    (h : ∀ x ∈ s, ∃ r > 0, ball x r ⊆ s ∧ ∀ t ⊆ ball x r, MeasurableSet t →
      μHE[2] (f '' t) ≤ k * (∫⁻ y in t, j y) ∧ (∫⁻ y in t, j y) ≤ k * μHE[2] (f '' t)) :
    μHE[2] (f '' s) ≤ k * (∫⁻ y in s, j y) ∧ (∫⁻ y in s, j y) ≤ k * μHE[2] (f '' s) := by
  by_cases hsne : s.Nonempty
  · choose ρ hp hsub hb using fun x : s => h x x.property
    have hu : (⋃ x : s, ball (x : P) (ρ x)) = s := by
      apply Subset.antisymm (iUnion_subset hsub)
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (hp ⟨x,hx⟩)⟩
    obtain ⟨t, ht, he⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : s => ball (x : P) (ρ x)) (fun _ => isOpen_ball)
    have he' := he.trans hu
    have htne : t.Nonempty := by
      obtain ⟨x,hx⟩ := hsne
      have hx' := he'.symm ▸ hx
      obtain ⟨y, hy⟩ := mem_iUnion.mp hx'
      exact ⟨y, (mem_iUnion.mp hy).choose⟩
    obtain ⟨a, ha⟩ := ht.exists_eq_range htne
    let T (n : ℕ) := ball (a n : P) (ρ (a n))
    let U := disjointed T
    have hU : (⋃ i, U i) = s := by
      rw [iUnion_disjointed]
      calc
        (⋃ i, T i) = ⋃ i ∈ t, ball (↑i) (ρ i) := by rw [ha, biUnion_range]
        _ = s := he'
    have hsubU (n : ℕ) : U n ⊆ T n := disjointed_subset T n
    have hm : ∀ n, MeasurableSet (U n) := MeasurableSet.disjointed fun _ => isOpen_ball.measurableSet
    have hd : Pairwise (Function.onFun Disjoint U) := disjoint_disjointed T
    have hmf (n : ℕ) : MeasurableSet (f '' U n) :=
      (hm n).image_of_continuousOn_injOn (hf.mono ((hsubU n).trans (hsub (a n)))) hi.injOn
    have hdf : Pairwise (Function.onFun Disjoint fun n => f '' U n) := by
      intro i j hij
      exact (hd hij).image hi.injOn (subset_univ _) (subset_univ _)
    have he₁ : μHE[2] (f '' s) = ∑' i, μHE[2] (f '' U i) := by
      conv_lhs => rw [← hU, image_iUnion, measure_iUnion hdf hmf]
    have he₂ : (∫⁻ y in s, j y) = ∑' i, ∫⁻ y in U i, j y := by
      conv_lhs => rw [← hU, lintegral_iUnion hm hd]
    rw [he₁, he₂, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact ⟨ENNReal.tsum_le_tsum fun n => (hb (a n) (U n) (hsubU n) (hm n)).1,
      ENNReal.tsum_le_tsum fun n => (hb (a n) (U n) (hsubU n) (hm n)).2⟩
  · simp [not_nonempty_iff_eq_empty.mp hsne]
lemma graph_local (f : P → ℝ) (d : P → P →L[ℝ] ℝ) (s : Set P) (hs : IsOpen s)
    (hd : ∀ x ∈ s, HasFDerivAt f (d x) x) (hc : ContinuousOn d s)
    (x : P) (hx : x ∈ s) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ r > 0, ball x r ⊆ s ∧
      (∀ y ∈ ball x r, J (d y) ≤ (1 + (ε : ℝ)) * J (d x) ∧ J (d x) ≤ (1 + (ε : ℝ)) * J (d y)) ∧
      (∀ y ∈ ball x r, ∀ z ∈ ball x r,
        ‖(f y - d x y) - (f z - d x z)‖ ≤ ε * dist y z) := by
  have he : (0 : ℝ) < ε := hε
  have h₁ : ∀ᶠ y in 𝓝 x, d y ∈ ball (d x) ε :=
    (hc x hx).continuousAt (hs.mem_nhds hx) (ball_mem_nhds _ he)
  have h₂ : ∀ᶠ y in 𝓝 x, J (d y) ∈ ball (J (d x)) ε :=
    ((J_cont.comp_continuousOn hc) x hx).continuousAt (hs.mem_nhds hx) (ball_mem_nhds _ he)
  have hh := (show ∀ᶠ y in 𝓝 x, y ∈ s from hs.mem_nhds hx).and (h₁.and h₂)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hh
  have hys (y : P) (hy : y ∈ ball x r) : y ∈ s := (hsub hy).1
  refine ⟨r, hr, fun _ hy => hys _ hy, ?_, ?_⟩
  · intro y hy
    have hjd : |J (d y) - J (d x)| < ε := by simpa [mem_ball, Real.dist_eq] using (hsub hy).2.2
    have h3 := mul_le_mul_of_nonneg_left (J_ge (d x)) ε.coe_nonneg
    have h4 := mul_le_mul_of_nonneg_left (J_ge (d y)) ε.coe_nonneg
    obtain ⟨hl,hu⟩ := abs_lt.mp hjd
    constructor <;> nlinarith
  · intro y hy z hz
    rw [dist_eq_norm]
    refine (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun u => f u - d x u) (f' := fun u => d u - d x) ?_ ?_ hz hy
    · intro u hu
      exact ((hd u (hys u hu)).sub (d x).hasFDerivAt).hasFDerivWithinAt
    · intro u hu
      exact le_of_lt (by simpa [mem_ball, dist_eq_norm] using (hsub hu).2.1)
lemma graph_area (f : P → ℝ) (d : P → P →L[ℝ] ℝ) (s : Set P) (hs : IsOpen s)
    (hd : ∀ x ∈ s, HasFDerivAt f (d x) x) (hc : ContinuousOn d s) :
    μHE[2] (G f '' s) = ∫⁻ x in s, ENNReal.ofReal (J (d x)) := by
  have hg := g_cont (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  have h (ε : ℝ≥0) (hε : 0 < ε) := glue (j := fun x => ENNReal.ofReal (J (d x))) hg (G_inj f)
    (((1 + ε : ℝ≥0) : ℝ≥0∞)^3) (by
      intro x hx
      obtain ⟨r, hr, hsub, hJ, hL⟩ := graph_local f d s hs hd hc x hx ε hε
      refine ⟨r, hr, hsub, fun t ht htm => ?_⟩
      exact local_bounds htm (fun t => μHE[2] (G f '' t)) (fun t => μHE[2] (AL (d x) '' t)) ε (J (d x))
        (AL_area (d x) t) (local_dist f (d x) t ε (fun y hy z hz => hL y (ht hy) z (ht hz))) (fun y hy => hJ y (ht hy)))
  exact le_antisymm (le_of_mult _ _ fun ε hε => (h ε hε).1) (le_of_mult _ _ fun ε hε => (h ε hε).2)

noncomputable def xy (x : P) : ℝ × ℝ := (x 0,x 1)
lemma mp_xy : MeasurePreserving xy volume volume := by
  exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
lemma mb_xy : MeasurableEmbedding xy := by
  exact ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow).measurableEmbedding
lemma transfer (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (j : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ x in xy ⁻¹' s, j (xy x) ∂volume) = ∫⁻ y in s, j y ∂volume := by
  rw [← mb_xy.lintegral_map, ← Measure.restrict_map mp_xy.measurable hs, mp_xy.map_eq]
lemma cont_xy : Continuous xy := by
  unfold xy
  fun_prop
noncomputable def R (a b m n : ℝ) (x : P) : ℝ := heightBase a b m n (xy x)
noncomputable def H (a b c m n p : ℝ) (x : P) : ℝ := c * R a b m n x ^ (1 / p)
noncomputable def D (a b m n : ℝ) : Set P := xy ⁻¹' positiveDomain a b m n
noncomputable def DX (a m : ℝ) (x : ℝ) := (m / a) * (x / a) ^ (m - 1)
noncomputable def K (c p r : ℝ) := (c / p) * r ^ (1 / p - 1)
noncomputable def DL (a b c m n p : ℝ) (x : P) : P →L[ℝ] ℝ :=
  -(K c p (R a b m n x) * DX a m (x 0)) • pr 0 - (K c p (R a b m n x) * DX b n (x 1)) • pr 1
lemma base_cont (a b m n : ℝ) (hm : 0 < m) (hn : 0 < n) : Continuous (heightBase a b m n) := by
  unfold heightBase
  exact (continuous_const.sub ((continuous_fst.div_const a).rpow_const (fun _ => Or.inr hm.le))).sub
    ((continuous_snd.div_const b).rpow_const (fun _ => Or.inr hn.le))
lemma height_open (a b m n : ℝ) (hm : 0 < m) (hn : 0 < n) : IsOpen (positiveDomain a b m n) :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_const (base_cont a b m n hm hn)))
lemma H_fderiv (a b c m n p : ℝ) (ha : 0 < a) (hb : 0 < b) (x : P) (hx : x ∈ D a b m n) :
    HasFDerivAt (H a b c m n p) (DL a b c m n p x) x := by
  change 0 < x 0 ∧ 0 < x 1 ∧ 0 < R a b m n x at hx
  have hr (i : Fin 2) (d e : ℝ) (h : 0 < x i / d) :
      HasFDerivAt (fun z : P => (z i / d) ^ e) (DX d e (x i) • pr i) x := by
    have hd : HasFDerivAt (fun z : P => z i / d) (d⁻¹ • pr i) x := by
      have he : (fun z : P => z i / d) = ⇑(d⁻¹ • pr i) := by
        funext z
        simp [div_eq_mul_inv, mul_comm]
      rw [he]
      exact ContinuousLinearMap.hasFDerivAt _
    have he : DX d e (x i) • pr i = (e * (x i / d) ^ (e-1)) • (d⁻¹ • pr i) := by
      rw [smul_smul]
      congr 1
      unfold DX
      ring
    rw [he]
    exact hd.rpow_const (Or.inl h.ne')
  have hd := (((hasFDerivAt_const (1 : ℝ) x).sub (hr 0 a m (div_pos hx.1 ha))).sub (hr 1 b n (div_pos hx.2.1 hb)))
  have hd' : HasFDerivAt (R a b m n)
      (0 - DX a m (x 0) • pr 0 - DX b n (x 1) • pr 1) x := hd
  rw [zero_sub] at hd'
  have he : DL a b c m n p x =
      c • (((1 / p) * R a b m n x ^ (1 / p - 1)) •
        (- (DX a m (x 0) • pr 0) - DX b n (x 1) • pr 1)) := by
    ext z
    simp [DL, K, div_eq_mul_inv]
    ring
  rw [he]
  exact (hd'.rpow_const (Or.inl hx.2.2.ne')).const_mul c
lemma DL_cont (a b c m n p : ℝ) (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) :
    ContinuousOn (DL a b c m n p) (D a b m n) := by
  have hx (i : Fin 2) : Continuous (fun x : P => x i) := (pr i).continuous
  have hR : Continuous (R a b m n) := (base_cont a b m n hm hn).comp cont_xy
  have hK : ContinuousOn (fun x => K c p (R a b m n x)) (D a b m n) :=
    continuousOn_const.mul (hR.continuousOn.rpow_const (fun x hx => Or.inl (show 0 < R a b m n x from hx.2.2).ne'))
  have hX (i : Fin 2) (d e : ℝ) (hd : 0 < d) (hpos : ∀ x ∈ D a b m n, 0 < x i) :
      ContinuousOn (fun x => DX d e (x i)) (D a b m n) :=
    continuousOn_const.mul (((hx i).div_const d).continuousOn.rpow_const (fun x hx => Or.inl (div_pos (hpos x hx) hd).ne'))
  exact ((hK.mul (hX 0 a m ha fun _ h => h.1)).neg.smul continuousOn_const).sub
    ((hK.mul (hX 1 b n hb fun _ h => h.2.1)).smul continuousOn_const)
lemma J_eq (a b c m n p : ℝ) (x : P) : J (DL a b c m n p x) = areaDensity a b c m n p (xy x) := by
  unfold J DL areaDensity K DX R xy
  simp [EuclideanSpace.basisFun_apply, mul_assoc]
lemma positive_graph (a b c m n p : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : 0 < p) :
    G (H a b c m n p) '' D a b m n = superellipsoid a b c m n p ∩ {v : Q | ∀ i, 0 < v i} := by
  have hpow (r : ℝ) (hr : 0 < r) : (r ^ (1 / p : ℝ)) ^ p = r := by
    rw [← Real.rpow_mul hr.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    change 0 < x 0 ∧ 0 < x 1 ∧ 0 < R a b m n x at hx
    have hz : 0 < H a b c m n p x := mul_pos hc (Real.rpow_pos_of_pos hx.2.2 _)
    refine ⟨?_, ?_⟩
    · change |x 0 / a| ^ m + |x 1 / b| ^ n + |H a b c m n p x / c| ^ p = 1
      rw [abs_of_pos (div_pos hx.1 ha), abs_of_pos (div_pos hx.2.1 hb), abs_of_pos (div_pos hz hc)]
      rw [H, mul_div_cancel_left₀ _ hc.ne', hpow _ hx.2.2]
      change (x 0 / a) ^ m + (x 1 / b) ^ n + (1 - (x 0 / a) ^ m - (x 1 / b) ^ n) = 1
      ring
    · intro i
      fin_cases i
      · exact hx.1
      · exact hx.2.1
      · exact hz
  · rintro ⟨hv, hpos⟩
    let x : P := mk ![v 0, v 1]
    have h0 : x 0 = v 0 := rfl
    have h1 : x 1 = v 1 := rfl
    change |v 0 / a| ^ m + |v 1 / b| ^ n + |v 2 / c| ^ p = 1 at hv
    rw [abs_of_pos (div_pos (hpos 0) ha), abs_of_pos (div_pos (hpos 1) hb), abs_of_pos (div_pos (hpos 2) hc)] at hv
    have hr : R a b m n x = (v 2 / c) ^ p := by
      change 1 - (x 0 / a) ^ m - (x 1 / b) ^ n = _
      rw [h0,h1]
      linarith
    have hx : x ∈ D a b m n := by
      change 0 < x 0 ∧ 0 < x 1 ∧ 0 < R a b m n x
      rw [h0, h1, hr]
      exact ⟨hpos 0, hpos 1, Real.rpow_pos_of_pos (div_pos (hpos 2) hc) p⟩
    refine ⟨x, hx, ?_⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · change H a b c m n p x = v 2
      rw [H, hr, ← Real.rpow_mul (div_pos (hpos 2) hc).le]
      rw [show p * (1 / p) = 1 by field_simp, Real.rpow_one]
      field_simp

noncomputable def seam (a b m n : ℝ) : Set (ℝ × ℝ) := {q | |q.1/a| ^ m + |q.2/b| ^ n = 1}
lemma seam_meas (a b m n : ℝ) (hm : 0 < m) (hn : 0 < n) : MeasurableSet (seam a b m n) := by
  have hcont : Continuous fun q : ℝ × ℝ => |q.1/a| ^ m + |q.2/b| ^ n :=
    (((continuous_fst.div_const a).abs).rpow_const (fun _ => Or.inr hm.le)).add
      (((continuous_snd.div_const b).abs).rpow_const (fun _ => Or.inr hn.le))
  exact (isClosed_eq hcont continuous_const).measurableSet
lemma seam_null (a b m n : ℝ) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) : volume (seam a b m n) = 0 := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) (seam a b m n) = 0
  rw [Measure.prod_apply (seam_meas a b m n hm hn)]
  have h (x : ℝ) : volume (Prod.mk x ⁻¹' seam a b m n) = 0 := by
    let t := (1 - |x / a| ^ m) ^ (1/n) * b
    apply measure_mono_null (t := ({t, -t} : Set ℝ)) _ ((Set.toFinite ({t, -t} : Set ℝ)).countable.measure_zero volume)
    intro y hy
    change |x / a| ^ m + |y / b| ^ n = 1 at hy
    have h' : |y / b| ^ n = 1 - |x / a| ^ m := by linarith
    have h'' : |y| = t := by
      dsimp [t]
      rw [← h', ← Real.rpow_mul (abs_nonneg _), show n * (1/n) = 1 by field_simp, Real.rpow_one,
        abs_div, abs_of_pos hb, div_mul_cancel₀ _ hb.ne']
    rcases le_or_gt 0 y with hh | hh
    · rw [abs_of_nonneg hh] at h''
      simp [h'']
    · rw [abs_of_neg hh] at h''
      have : y = -t := by linarith
      simp [this]
  simp [h]
lemma seam_z (a b c m n p : ℝ) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) :
    μHE[2] (superellipsoid a b c m n p ∩ {v : Q | v 2 = 0}) = 0 := by
  have hsub : superellipsoid a b c m n p ∩ {v : Q | v 2 = 0} ⊆ G (fun _ => 0) '' (xy ⁻¹' seam a b m n) := by
    rintro v ⟨hv,hz⟩
    change v 2 = 0 at hz
    change |v 0/a| ^ m + |v 1/b| ^ n + |v 2/c| ^ p = 1 at hv
    rw [hz, zero_div, abs_zero, Real.zero_rpow hp.ne', add_zero] at hv
    refine ⟨mk ![v 0, v 1], hv, ?_⟩
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact hz.symm
  apply measure_mono_null hsub
  have hA := AL_area 0 (xy ⁻¹' seam a b m n)
  simp only [AL_apply, zero_apply, J, zero_pow (by decide : 2 ≠ 0), add_zero,
    Real.sqrt_one, ENNReal.ofReal_one, one_mul] at hA
  change μHE[2] (G (fun _ => 0) '' (xy ⁻¹' seam a b m n)) = volume (xy ⁻¹' seam a b m n) at hA
  rw [hA, mp_xy.measure_preimage (seam_meas a b m n hm hn).nullMeasurableSet, seam_null a b m n hb hm hn]
noncomputable def rot (v : Q) : Q := mk ![v 2, v 0, v 1]
lemma rot_isometry : Isometry rot := by
  apply Isometry.of_dist_eq
  intro x y
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  change (x 2 - y 2)^2 + (x 0-y 0)^2 + (x 1-y 1)^2 = (x 0-y 0)^2 + (x 1-y 1)^2 + (x 2-y 2)^2
  ring
lemma rot_coord (v : Q) : rot v 0 = v 2 ∧ rot v 1 = v 0 ∧ rot v 2 = v 1 := ⟨rfl,rfl,rfl⟩
lemma rot_mem (a b c m n p : ℝ) (v : Q) (h : v ∈ superellipsoid a b c m n p) :
    rot v ∈ superellipsoid c a b p m n := by
  unfold superellipsoid at *
  simp only [Set.mem_ofPred_eq, (rot_coord v).1, (rot_coord v).2.1, (rot_coord v).2.2] at *
  linarith
lemma seams (a b c m n p : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) :
    μHE[2] (superellipsoid a b c m n p ∩ {v : Q | ∃ i, v i = 0}) = 0 := by
  have ht : (superellipsoid a b c m n p ∩ {v : Q | ∃ i, v i = 0}) =
      ⋃ i : Fin 3, superellipsoid a b c m n p ∩ {v : Q | v i = 0} := by
    ext v
    simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq]
    aesop
  rw [ht, measure_iUnion_null_iff]
  intro i
  fin_cases i
  · rw [← (rot_isometry.comp rot_isometry).euclideanHausdorffMeasure_image]
    apply measure_mono_null _ (seam_z b c a n p m hc hn hp hm)
    rintro _ ⟨v,⟨hv,hz⟩,rfl⟩
    exact ⟨rot_mem c a b p m n _ (rot_mem a b c m n p _ hv), hz⟩
  · rw [← rot_isometry.euclideanHausdorffMeasure_image]
    apply measure_mono_null _ (seam_z c a b p m n ha hp hm hn)
    rintro _ ⟨v,⟨hv,hz⟩,rfl⟩
    exact ⟨rot_mem a b c m n p _ hv, hz⟩
  · exact seam_z a b c m n p hb hm hn hp

noncomputable def Sgn (s : Fin 3 → Bool) (v : Q) : Q := mk (fun i => if s i then -(v i) else v i)
@[simp] lemma Sgn_apply (s : Fin 3 → Bool) (v : Q) (i : Fin 3) : Sgn s v i = if s i then -(v i) else v i := rfl
lemma Sgn_isometry (s : Fin 3 → Bool) : Isometry (Sgn s) := by
  apply Isometry.of_dist_eq
  intro x y
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  apply Finset.sum_congr rfl
  intro i _
  change (Sgn s x i - Sgn s y i)^2 = (x i - y i)^2
  simp only [Sgn_apply]
  split <;> ring
lemma Sgn_mem (s : Fin 3 → Bool) (v : Q) (a b c m n p : ℝ) :
    Sgn s v ∈ superellipsoid a b c m n p ↔ v ∈ superellipsoid a b c m n p := by
  have h (i : Fin 3) (d : ℝ) : |Sgn s v i / d| = |v i / d| := by
    simp only [Sgn_apply]; split <;> simp [neg_div]
  unfold superellipsoid
  simp only [mem_ofPred_eq, h]
lemma Sgn_self (s : Fin 3 → Bool) (v : Q) : Sgn s (Sgn s v) = v := by
  ext i
  simp only [Sgn_apply]; split <;> simp_all
lemma factor8 (a b c m n p : ℝ) (hpos : MeasurableSet (superellipsoid a b c m n p ∩ {v : Q | ∀ i, 0 < v i}))
    (hz : μHE[2] (superellipsoid a b c m n p ∩ {v : Q | ∃ i, v i = 0}) = 0) :
    μHE[2] (superellipsoid a b c m n p) = 8 * μHE[2] (superellipsoid a b c m n p ∩ {v : Q | ∀ i, 0 < v i}) := by
  classical
  let E := superellipsoid a b c m n p
  let U := E ∩ {v : Q | ∀ i, 0 < v i}
  let Z := E ∩ {v : Q | ∃ i, v i = 0}
  let V (s : Fin 3 → Bool) := Sgn s '' U
  have hm (s : Fin 3 → Bool) : MeasurableSet (V s) :=
    hpos.image_of_continuousOn_injOn (Sgn_isometry s).continuous.continuousOn (Sgn_isometry s).injective.injOn
  have hd : Pairwise (Function.onFun Disjoint V) := by
    intro s t hst
    apply Set.disjoint_left.mpr
    rintro v ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩
    apply hst
    funext i
    have hx' : 0 < x i := hx.2 i
    have hy' : 0 < y i := hy.2 i
    have he : Sgn s x i = Sgn t y i := congrArg (fun z : Q => z i) (hxe.trans hye.symm)
    cases hs : s i <;> cases ht : t i
    · rfl
    · exfalso
      simp [Sgn_apply, hs, ht] at he
      linarith only [he, hx', hy']
    · exfalso
      simp [Sgn_apply, hs, ht] at he
      linarith only [he, hx', hy']
    · rfl
  have hE : E = (⋃ s, V s) ∪ Z := by
    ext v
    constructor
    · intro hv
      by_cases h : ∃ i : Fin 3, v i = 0
      · exact Or.inr ⟨hv, h⟩
      · left
        let s (i : Fin 3) := decide (v i < 0)
        refine mem_iUnion.mpr ⟨s, Sgn s v, ⟨(Sgn_mem s v a b c m n p).2 hv, ?_⟩, Sgn_self s v⟩
        intro i
        have hi : v i ≠ 0 := fun e => h ⟨i,e⟩
        rcases lt_or_gt_of_ne hi with hlt | hgt
        · simp [s, hlt]
        · simp [s, not_lt_of_ge hgt.le, hgt]
    · rintro (hv | hv)
      · obtain ⟨s,x,hx,rfl⟩ := mem_iUnion.mp hv
        exact (Sgn_mem s x a b c m n p).2 hx.1
      · exact hv.1
  have hZ : μHE[2] ((⋃ s, V s) ∪ Z) = μHE[2] (⋃ s, V s) := by
    refine le_antisymm ((measure_union_le _ _).trans ?_) (measure_mono subset_union_left)
    change μHE[2] (⋃ s, V s) + μHE[2] Z ≤ _
    rw [show μHE[2] Z = 0 from hz, add_zero]
  change μHE[2] E = 8 * μHE[2] U
  rw [hE, hZ, measure_iUnion hd hm]
  simp_rw [V, fun s => (Sgn_isometry s).euclideanHausdorffMeasure_image (d := 2) U]
  simp [tsum_fintype, nsmul_eq_mul]
end AreaOMA

open AreaOMA

theorem OMA.solution : type_of% @OMA.S_mo_349306.main := by
  intro a b c m n p ha hb hc hm hn hp _ _
  have ho := height_open a b m n hm hn
  have hD : IsOpen (D a b m n) := ho.preimage cont_xy
  have hd := H_fderiv a b c m n p ha hb
  have he := positive_graph a b c m n p ha hb hc hp
  have hmeas : MeasurableSet (G (H a b c m n p) '' D a b m n) :=
    hD.measurableSet.image_of_continuousOn_injOn
      (g_cont fun x hx => (hd x hx).continuousAt.continuousWithinAt) (G_inj _).injOn
  rw [factor8 a b c m n p (he ▸ hmeas) (seams a b c m n p ha hb hc hm hn hp), ← he,
    graph_area _ _ _ hD hd (DL_cont a b c m n p ha hb hm hn)]
  simp_rw [J_eq]
  unfold D
  rw [transfer _ ho.measurableSet (fun q => ENNReal.ofReal (areaDensity a b c m n p q))]
