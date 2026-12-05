import OMAStatements.S_mo_392723

open MeasureTheory Set Metric Filter
open scoped BigOperators RealInnerProductSpace ENNReal Topology Pointwise

namespace OMA.S_mo_392723

instance sphereProb (d : ℕ) [NeZero d] : IsProbabilityMeasure (sphereLaw d) := by
  constructor
  rw [sphereLaw, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel]
  · rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
    exact mul_ne_zero (by simp [NeZero.ne d]) (isOpen_ball.measure_ne_zero volume ⟨0, mem_ball_self one_pos⟩)
  · exact measure_ne_top _ _

instance walkProb (d n : ℕ) [NeZero d] : IsProbabilityMeasure (walkLaw d n) := by
  unfold walkLaw
  infer_instance

@[simp] theorem dir_norm {d : ℕ} (u : Direction d) : ‖(u : RSpace d)‖ = 1 := by simp

theorem spaceNontrivial (d : ℕ) [NeZero d] : Nontrivial (RSpace d) :=
  Module.finrank_pos_iff.mp (show 0 < Module.finrank ℝ (RSpace d) by
    rw [finrank_euclideanSpace_fin]
    exact Nat.pos_of_ne_zero (NeZero.ne d))

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def pv (c y : E) := y + ‖y‖ • c
noncomputable def q (c y : E) : ℝ := ‖y‖ + inner ℝ y c
noncomputable def pd (c y : E) := ContinuousLinearMap.id ℝ E + ((‖y‖⁻¹ : ℝ) • innerSL ℝ y).smulRight c

theorem pv_deriv (c y : E) (hy : y ≠ 0) : HasFDerivAt (pv c) (pd c y) y := by
  have H := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))
  have H' : HasFDerivAt (fun z : E => ‖z‖) ((‖y‖⁻¹ : ℝ) • innerSL ℝ y) y := by
    convert H using 1
    · funext z
      simp [Real.sqrt_sq (norm_nonneg z)]
    · rw [Real.sqrt_sq (norm_nonneg y)]
      ext z
      simp [smul_eq_mul]
      field_simp [norm_ne_zero_iff.mpr hy]
  exact (hasFDerivAt_id y).add (H'.smul_const c)

theorem detRank [FiniteDimensional ℝ E] (l : E →L[ℝ] ℝ) (v : E) :
    (ContinuousLinearMap.id ℝ E + l.smulRight v).det = 1 + l v := by
  classical
  by_cases hv : v = 0
  · simp [hv, ContinuousLinearMap.det]
  let h : LinearIndepOn ℝ id {v} := LinearIndepOn.singleton hv
  let b := Module.Basis.extend h
  let j : (h.extend (Set.subset_univ _)) := ⟨v, h.subset_extend _ (by simp)⟩
  have hb : b j = v := by simp [b, Module.Basis.coe_extend, j]
  letI := Fintype.ofFinite (h.extend (Set.subset_univ _))
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
  have hm : LinearMap.toMatrix b b (ContinuousLinearMap.id ℝ E + l.smulRight v).toLinearMap =
      (1 : Matrix _ _ ℝ).updateRow j (fun i => (1 : Matrix _ _ ℝ) j i + l (b i)) := by
    ext k i
    rw [LinearMap.toMatrix_apply]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      Finsupp.add_apply, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul,
      Finsupp.single_apply, Matrix.updateRow_apply, Matrix.one_apply]
    rw [congrArg b.repr hb.symm]
    simp only [Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hk : k = j <;> by_cases hi : k = i <;> simp_all [eq_comm]
  rw [hm]
  let c := fun i => (1 : Matrix _ _ ℝ) j i + l (b i)
  change ((1 : Matrix _ _ ℝ).updateRow j c).det = _
  have hrow : (∑ k, c k • (1 : Matrix _ _ ℝ) k) = c := by
    funext i
    simp [Finset.sum_apply, Matrix.one_apply, Pi.smul_apply, mul_ite, eq_comm]
  rw [← hrow, Matrix.det_updateRow_sum]
  simp [c, hb]

theorem pd_det [FiniteDimensional ℝ E] (c y : E) : (pd c y).det = 1 + ‖y‖⁻¹ * inner ℝ y c := by
  simp [pd, detRank, smul_eq_mul]

theorem q_poly (c y : E) :
    ‖pv c y‖ ^ 2 - 2 * inner ℝ (pv c y) c * ‖y‖ + (‖c‖ ^ 2 - 1) * ‖y‖ ^ 2 = 0 := by
  simp [pv, norm_add_sq_real, inner_add_left, real_inner_smul_left, real_inner_smul_right, norm_smul]
  ring

theorem q_push (c y : E) : q c y = inner ℝ (pv c y) c - (‖c‖ ^ 2 - 1) * ‖y‖ := by
  simp [q, pv, inner_add_left, real_inner_smul_left]
  ring

theorem push_inj (c : E) (s : ℝ) : InjOn (pv c) {y | 0 < s * q c y} := by
  intro x hx y hy h
  change 0 < s * q c x at hx
  change 0 < s * q c y at hy
  have hx' := q_poly c x
  have hy' := q_poly c y
  rw [← h] at hy'
  have hb : (‖x‖ - ‖y‖) * (q c x + q c y) = 0 := by
    rw [q_push c x, q_push c y, ← h]
    linear_combination hy' - hx'
  have hq : q c x + q c y ≠ 0 := by
    intro hh
    have ht : 0 < s * (q c x + q c y) := by rw [mul_add]; positivity
    simp [hh] at ht
  have hn := sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right hq)
  simpa [pv, hn] using h

theorem push_back (c z : E) {r : ℝ} (hr : 0 ≤ r)
    (hp : ‖z‖ ^ 2 - 2 * inner ℝ z c * r + (‖c‖ ^ 2 - 1) * r ^ 2 = 0) :
    ‖z - r • c‖ = r ∧ pv c (z - r • c) = z := by
  have hh : ‖z - r • c‖ ^ 2 = r ^ 2 := by
    rw [norm_sub_sq_real]
    simp [real_inner_smul_right, norm_smul, abs_of_nonneg hr]
    linarith only [hp]
  have hs : ‖z - r • c‖ = r := by nlinarith [norm_nonneg (z - r • c)]
  exact ⟨hs, by simp [pv, hs]⟩

theorem push_pos {c y : E} (hc : ‖c‖ < 1) (hy : y ≠ 0) : 0 < q c y := by
  have h := real_inner_le_norm (-y) c
  rw [norm_neg, inner_neg_left] at h
  have hp : 0 < ‖y‖ := norm_pos_iff.mpr hy
  dsimp [q]
  nlinarith

theorem push_cover {c z : E} (hc : ‖c‖ < 1) (hz : z ≠ 0) : ∃ y, 0 < q c y ∧ pv c y = z := by
  let A := ‖c‖ ^ 2 - 1
  let B := inner ℝ z c
  let C := ‖z‖ ^ 2
  have hA : A < 0 := by dsimp [A]; nlinarith [norm_nonneg c]
  have hC : 0 < C := by dsimp [C]; positivity
  let D := B ^ 2 - A * C
  have hd : B ^ 2 < D := by dsimp [D]; nlinarith
  have hsq : (Real.sqrt D)^2 = D := Real.sq_sqrt (by linarith [sq_nonneg B])
  have hs : B < Real.sqrt D := by nlinarith [Real.sqrt_nonneg D]
  let r := (B - Real.sqrt D) / A
  have hr : 0 < r := div_pos_of_neg_of_neg (sub_neg.mpr hs) hA
  have hp : C - 2 * B * r + A * r ^ 2 = 0 := by
    dsimp only [r]
    field_simp [hA.ne]
    dsimp only [D] at hsq
    first | linear_combination A * hsq | linear_combination hsq
  obtain ⟨hn, he⟩ := push_back c z hr.le hp
  exact ⟨z - r • c, push_pos hc (norm_pos_iff.mp (hn.symm ▸ hr)), he⟩

theorem push_other {c y : E} (hc : 1 < ‖c‖) (hq : q c y ≠ 0) :
    ∃ y', q c y' = -q c y ∧ pv c y' = pv c y := by
  let z := pv c y
  let A := ‖c‖ ^ 2 - 1
  let B := inner ℝ z c
  let r := ‖y‖
  let r' := 2 * B / A - r
  have hA : 0 < A := by dsimp [A]; nlinarith [norm_nonneg c]
  have hr : 0 < r := norm_pos_iff.mpr (by intro hh; simp [hh, q] at hq)
  have hp : ‖z‖ ^ 2 - 2 * B * r + A * r ^ 2 = 0 := q_poly c y
  have hsum : A * (r' + r) = 2 * B := by dsimp only [r']; field_simp [hA.ne']; ring
  have hprod : A * r * r' = ‖z‖ ^ 2 := by linear_combination r * hsum - hp
  have hr' : 0 ≤ r' := by
    by_contra! hn
    exact (not_lt_of_ge (sq_nonneg ‖z‖)) (hprod ▸ mul_neg_of_pos_of_neg (mul_pos hA hr) hn)
  have hp' : ‖z‖ ^ 2 - 2 * B * r' + A * r' ^ 2 = 0 := by linear_combination hp + (r' - r) * hsum
  obtain ⟨hn, he⟩ := push_back c z hr' hp'
  refine ⟨_, ?_, he⟩
  rw [q_push, q_push c y, he, hn]
  change B - A * r' = -(B - A * r)
  linarith only [hsum]
end

noncomputable def K {d : ℕ} (s : ℝ) (c : RSpace d) (u : Direction d) : ℝ :=
  max 0 (s * (1 + inner ℝ (u : RSpace d) c)) / ‖(u : RSpace d) + c‖ ^ d

theorem K_nonneg {d : ℕ} (s : ℝ) (c : RSpace d) (u : Direction d) : 0 ≤ K s c u :=
  div_nonneg (le_max_left _ _) (by positivity)

def D {d : ℕ} (s : ℝ) (c : RSpace d) : Set (RSpace d) := {y | ‖pv c y‖ < 1 ∧ 0 < s * q c y}

theorem Dbnd {d : ℕ} (s : ℝ) (c : RSpace d) : pv c '' D s c ⊆ ball 0 1 := by
  rintro _ ⟨y,hy,rfl⟩
  exact mem_ball_zero_iff.mpr hy.1

theorem radial_formula {d : ℕ} [NeZero d] (f : RSpace d → ℝ≥0∞) :
    (∫⁻ x, f x) = ∫⁻ z : Direction d × Ioi (0 : ℝ), f ((z.2 : ℝ) • (z.1 : RSpace d)) ∂
      ((volume : Measure (RSpace d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
  letI := spaceNontrivial d
  calc
    _ = ∫⁻ x : ({(0 : RSpace d)}ᶜ : Set (RSpace d)), f x ∂((volume : Measure (RSpace d)).comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = _ := by
      have h := ((volume : Measure (RSpace d)).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        (Homeomorph.measurableEmbedding _) (fun z : Direction d × Ioi (0 : ℝ) => f ((z.2 : ℝ) • (z.1 : RSpace d))))
      rw [finrank_euclideanSpace_fin] at h
      rw [← h]
      apply lintegral_congr
      intro x
      have hx : (x : RSpace d) ≠ 0 := x.property
      simp [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe, smul_smul, hx]

theorem radial_calc {d : ℕ} [NeZero d] (s : ℝ) (c : RSpace d) :
    (∫⁻ y, ({y : RSpace d | ‖pv c y‖ < 1}).indicator
      (fun y => ENNReal.ofReal (max 0 (s * (1 + ‖y‖⁻¹ * inner ℝ y c)))) y) =
      (volume : Measure (RSpace d)) (ball 0 1) * (∫⁻ u : Direction d, ENNReal.ofReal (K s c u) ∂sphereLaw d) := by
  let σ := (volume : Measure (RSpace d)).toSphere
  let ρ := Measure.volumeIoiPow (d - 1)
  let S : Set (Direction d × Ioi (0 : ℝ)) := {z | (z.2 : ℝ) * ‖(z.1 : RSpace d) + c‖ < 1}
  have hmS : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  let A : Direction d → ℝ := fun u => max 0 (s * (1 + inner ℝ (u : RSpace d) c))
  let G : Direction d × Ioi (0 : ℝ) → ℝ≥0∞ := S.indicator (fun z => ENNReal.ofReal (A z.1))
  rw [radial_formula]
  trans ∫⁻ z, G z ∂(σ.prod ρ)
  · apply lintegral_congr
    intro z
    have hr : 0 < (z.2 : ℝ) := z.2.property
    have hn : ‖(z.2 : ℝ) • (z.1 : RSpace d)‖ = (z.2 : ℝ) := by simp [norm_smul, abs_of_pos hr]
    have hp : pv c ((z.2 : ℝ) • (z.1 : RSpace d)) = (z.2 : ℝ) • ((z.1 : RSpace d) + c) := by simp [pv, hn, smul_add]
    have hm : ((z.2 : ℝ) • (z.1 : RSpace d)) ∈ {y : RSpace d | ‖pv c y‖ < 1} ↔ z ∈ S := by
      change ‖pv c ((z.2 : ℝ) • (z.1 : RSpace d))‖ < 1 ↔ _
      rw [hp, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      rfl
    by_cases hz : z ∈ S
    · rw [indicator_of_mem (hm.mpr hz), show G z = ENNReal.ofReal (A z.1) from indicator_of_mem hz _]
      simp [A, hn, real_inner_smul_left, hr.ne']
    · rw [indicator_of_notMem (mt hm.mp hz), show G z = 0 from indicator_of_notMem hz _]
  · have hmG : Measurable G := ((show Measurable (fun z : Direction d × Ioi (0 : ℝ) => ENNReal.ofReal (A z.1)) by unfold A; fun_prop).indicator hmS)
    rw [lintegral_prod _ hmG.aemeasurable]
    have hh (u : Direction d) : (∫⁻ r, G (u, r) ∂ρ) = ENNReal.ofReal (K s c u / d) := by
      by_cases hu : (u : RSpace d) + c = 0
      · have hc : c = -(u : RSpace d) := eq_neg_of_add_eq_zero_right hu
        have ha : A u = 0 := by simp [A, hc]
        have hg (r : Ioi (0 : ℝ)) : G (u,r) = 0 := by
          by_cases hr : (u,r) ∈ S <;> simp [G, hr, ha]
        simp [hg, K, hu, NeZero.ne d]
      · have hn := norm_pos_iff.mpr hu
        let t : Ioi (0 : ℝ) := ⟨‖(u : RSpace d) + c‖⁻¹, inv_pos.mpr hn⟩
        have heq : (fun r => G (u, r)) = (Iio t).indicator (fun _ => ENNReal.ofReal (A u)) := by
          funext r
          have hh : (u, r) ∈ S ↔ r ∈ Iio t := by
            change (r : ℝ) * ‖(u : RSpace d) + c‖ < 1 ↔ (r : ℝ) < ‖(u : RSpace d) + c‖⁻¹
            rw [← one_div, lt_div_iff₀ hn]
          by_cases hr : r ∈ Iio t
          · rw [show G (u, r) = ENNReal.ofReal (A u) from indicator_of_mem (hh.mpr hr) _, indicator_of_mem hr]
          · rw [show G (u, r) = 0 from indicator_of_notMem (mt hh.mp hr) _, indicator_of_notMem hr]
        rw [heq, lintegral_indicator measurableSet_Iio, lintegral_const, Measure.restrict_apply_univ]
        have hd := Nat.pos_of_ne_zero (NeZero.ne d)
        simp only [ρ, Measure.volumeIoiPow_apply_Iio, Nat.sub_add_cancel hd, Nat.cast_sub hd, Nat.cast_one, sub_add_cancel]
        rw [← ENNReal.ofReal_mul (le_max_left _ _)]
        congr 1
        change A u * (‖(u : RSpace d) + c‖⁻¹ ^ d / d) = (A u / ‖(u : RSpace d) + c‖ ^ d) / d
        rw [inv_pow]
        ring
    simp_rw [hh, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity : 0 ≤ (d : ℝ)⁻¹)]
    have hmK : Measurable (fun u => ENNReal.ofReal (K s c u)) := by unfold K; fun_prop
    rw [lintegral_const_mul _ hmK]
    unfold sphereLaw
    rw [lintegral_smul_measure, smul_eq_mul, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
    let b := (volume : Measure (RSpace d)) (ball 0 1)
    have hb : b ≠ 0 := isOpen_ball.measure_ne_zero volume ⟨0, mem_ball_self one_pos⟩
    rw [ENNReal.mul_inv (Or.inl (by simp [NeZero.ne d])) (Or.inl (by simp)), ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_inv_of_pos (by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne d)))]
    generalize (∫⁻ u : Direction d, ENNReal.ofReal (K s c u) ∂σ) = J
    change _ = b * ((ENNReal.ofReal (d : ℝ))⁻¹ * b⁻¹ * J)
    rw [show b * ((ENNReal.ofReal (d : ℝ))⁻¹ * b⁻¹ * J) = (b * b⁻¹) * ((ENNReal.ofReal (d : ℝ))⁻¹ * J) by ac_rfl,
      ENNReal.mul_inv_cancel hb measure_ball_lt_top.ne, one_mul]

theorem vol_D {d : ℕ} [NeZero d] (s : ℝ) (c : RSpace d) (hs : |s| = 1) :
    (volume : Measure (RSpace d)) (pv c '' D s c) =
    (volume : Measure (RSpace d)) (ball 0 1) * (∫⁻ u : Direction d, ENNReal.ofReal (K s c u) ∂sphereLaw d) := by
  letI := spaceNontrivial d
  rw [← radial_calc]
  have hmD : MeasurableSet (D s c) :=
    (measurableSet_lt (show Measurable (fun y => ‖pv c y‖) by unfold pv; fun_prop) measurable_const).inter
      (measurableSet_lt measurable_const (show Measurable (fun y => s * q c y) by unfold q; fun_prop))
  have hd (y : RSpace d) (hy : y ∈ D s c) : HasFDerivWithinAt (pv c) (pd c y) (D s c) y := by
    apply HasFDerivAt.hasFDerivWithinAt
    exact pv_deriv c y (by intro hh; have := hy.2; simp [hh, q] at this)
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hmD hd ((push_inj c s).mono (fun _ h => h.2)), ← lintegral_indicator hmD]
  apply lintegral_congr_ae
  have hne : ∀ᵐ y ∂volume, y ≠ (0 : RSpace d) := by rw [ae_iff]; simpa using measure_singleton (0 : RSpace d)
  filter_upwards [hne] with y hz
  by_cases hy : y ∈ {y : RSpace d | ‖pv c y‖ < 1}
  · have hD : y ∈ D s c ↔ 0 < s * q c y := ⟨fun h => h.2, fun h => ⟨hy,h⟩⟩
    have hn := norm_pos_iff.mpr hz
    have hq : s * (1 + ‖y‖⁻¹ * inner ℝ y c) = ‖y‖⁻¹ * (s * q c y) := by unfold q; field_simp [hn.ne']
    by_cases hp : 0 < s * q c y
    · have hpos : 0 < s * (1 + ‖y‖⁻¹ * inner ℝ y c) := by rw [hq]; positivity
      rw [indicator_of_mem (hD.mpr hp), indicator_of_mem hy, pd_det, max_eq_right hpos.le]
      congr 1
      rw [← abs_of_pos hpos, abs_mul, hs, one_mul]
    · rw [indicator_of_notMem (mt hD.mp hp), indicator_of_mem hy, max_eq_left (by rw [hq]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hp)), ENNReal.ofReal_zero]
  · rw [indicator_of_notMem (show y ∉ D s c from fun h => hy h.1), indicator_of_notMem hy]

theorem images {d : ℕ} (c : RSpace d) :
    (‖c‖ < 1 → pv c '' D 1 c = ball 0 1 \ {0} ∧ pv c '' D (-1) c = ∅) ∧
    (1 < ‖c‖ → pv c '' D 1 c = pv c '' D (-1) c) := by
  have h0 {s y : ℝ} : 0 < s * y → y ≠ 0 := fun h => by intro hh; simp [hh] at h
  constructor
  · intro hc
    constructor
    · apply Subset.antisymm
      · rintro z ⟨y,hy,rfl⟩
        refine ⟨mem_ball_zero_iff.mpr hy.1, ?_⟩
        intro h
        have hh : pv c y = 0 := h
        have hq := h0 hy.2
        have hy0 : y ≠ 0 := by intro he; simp [he, q] at hq
        have hz := congrArg norm (eq_neg_of_add_eq_zero_left hh)
        simp only [norm_neg, norm_smul, Real.norm_eq_abs, abs_norm] at hz
        nlinarith [norm_pos_iff.mpr hy0]
      · intro z hz
        obtain ⟨y,hy,rfl⟩ := push_cover hc (show z ≠ 0 from fun h => hz.2 h)
        exact ⟨y, ⟨mem_ball_zero_iff.mp hz.1, by simpa using hy⟩, rfl⟩
    · apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨y,hy,rfl⟩
      have hq := h0 hy.2
      have hy0 : y ≠ 0 := by intro he; simp [he, q] at hq
      have hpos := push_pos hc hy0
      exact (not_lt_of_ge (by linarith : (-1 : ℝ) * q c y ≤ 0)) hy.2
  · intro hc
    have step (s : ℝ) : pv c '' D s c ⊆ pv c '' D (-s) c := by
      rintro z ⟨y,hy,rfl⟩
      obtain ⟨v,hv,hvv⟩ := push_other hc (h0 hy.2)
      exact ⟨v, ⟨hvv ▸ hy.1, by simpa only [hv, neg_mul_neg] using hy.2⟩, hvv⟩
    exact Subset.antisymm (step 1) (by simpa using step (-1))

theorem kernel_sum {d : ℕ} [NeZero d] (c : RSpace d) :
    (∀ s : ℝ, |s| = 1 → (∫⁻ u : Direction d, ENNReal.ofReal (K s c u) ∂sphereLaw d) ≤ 1) ∧
    (‖c‖ ≠ 1 → (∫ u : Direction d, K 1 c u - K (-1) c u ∂sphereLaw d) = if ‖c‖ < 1 then 1 else 0) := by
  letI := spaceNontrivial d
  let b := (volume : Measure (RSpace d)) (ball 0 1)
  have hb : b ≠ 0 := isOpen_ball.measure_ne_zero volume ⟨0, mem_ball_self one_pos⟩
  have hbt : b ≠ ∞ := measure_ball_lt_top.ne
  let J := fun s => ∫⁻ u : Direction d, ENNReal.ofReal (K s c u) ∂sphereLaw d
  have hv (s : ℝ) (hs : |s| = 1) : (volume : Measure (RSpace d)) (pv c '' D s c) = J s * b :=
    (vol_D s c hs).trans (mul_comm _ _)
  have hbound (s : ℝ) (hs : |s| = 1) : J s ≤ 1 := by
    have h := measure_mono (μ := (volume : Measure (RSpace d))) (Dbnd s c)
    rw [hv s hs] at h
    exact (ENNReal.mul_le_mul_iff_left hb hbt).1 (by simpa using h)
  refine ⟨hbound, fun hc => ?_⟩
  have hInt (s : ℝ) (hs : |s| = 1) : Integrable (K s c) (sphereLaw d) := by
    refine ⟨(show Measurable (K s c) by unfold K; fun_prop).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall (K_nonneg s c))]
    exact lt_of_le_of_lt (hbound s hs) ENNReal.one_lt_top
  have he (s : ℝ) (hs : |s| = 1) : (∫ u, K s c u ∂sphereLaw d) = (J s).toReal :=
    integral_eq_lintegral_of_nonneg_ae (.of_forall (K_nonneg s c)) (hInt s hs).aestronglyMeasurable
  rw [integral_sub (hInt 1 (by norm_num)) (hInt (-1) (by norm_num)), he 1 (by norm_num), he (-1) (by norm_num)]
  rcases lt_or_gt_of_ne hc with hl | hg
  · obtain ⟨h₁,h₂⟩ := (images c).1 hl
    have hv₁ := hv 1 (by norm_num)
    have hv₂ := hv (-1) (by norm_num)
    rw [h₁, measure_sdiff_null (measure_singleton _)] at hv₁
    rw [h₂, measure_empty] at hv₂
    have he₁ : J 1 = 1 := (ENNReal.mul_left_inj hb hbt).1 (by simpa using hv₁.symm)
    have he₂ : J (-1) = 0 := (ENNReal.mul_left_inj hb hbt).1 (by simpa only [zero_mul] using hv₂.symm)
    simp [if_pos hl, he₁, he₂]
  · have hv₁ := hv 1 (by norm_num)
    have hv₂ := hv (-1) (by norm_num)
    rw [(images c).2 hg, hv₂] at hv₁
    simp [(ENNReal.mul_left_inj hb hbt).1 hv₁, not_lt_of_ge hg.le]

theorem K_scale {d : ℕ} (a : ℝ) (ha : 0 < a) (v : RSpace d) (u : Direction d) :
    inner ℝ (a • (u : RSpace d)) (a • (u : RSpace d) + v) / ‖a • (u : RSpace d) + v‖ ^ d =
    (a^2 / a^d) * (K 1 (a⁻¹ • v) u - K (-1) (a⁻¹ • v) u) := by
  have hmax (x : ℝ) : max 0 x - max 0 (-x) = x := by
    rcases le_total 0 x with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hv : a • (u : RSpace d) + v = a • ((u : RSpace d) + a⁻¹ • v) := by simp [smul_add, smul_smul, ha.ne']
  rw [hv]
  simp only [K, one_mul, neg_mul, ← sub_div, hmax, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow,
    real_inner_smul_left, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, dir_norm, one_pow]
  ring

set_option maxHeartbeats 3000000 in
theorem conditional {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : ℝ) (ha : 0 < a) (R : Ω → RSpace d) (hR : Measurable R) (hN : ∀ᵐ x ∂μ, ‖R x‖ ≠ a) :
    let F := fun z : Ω × Direction d => inner ℝ (a • (z.2 : RSpace d)) (a • (z.2 : RSpace d) + R z.1) /
      ‖a • (z.2 : RSpace d) + R z.1‖ ^ d
    Integrable F (μ.prod (sphereLaw d)) ∧
      (∫ z, F z ∂(μ.prod (sphereLaw d))) = (a^2 / a^d) * μ.real {x | ‖R x‖ < a} := by
  dsimp only
  let H := fun s (z : Ω × Direction d) => K s (a⁻¹ • R z.1) z.2
  have hH (s : ℝ) : Measurable (H s) := by unfold H K; fun_prop
  have hi (s : ℝ) (hs : |s| = 1) : Integrable (H s) (μ.prod (sphereLaw d)) := by
    refine ⟨(hH s).aestronglyMeasurable, ?_⟩
    have hp : ∀ᵐ z ∂μ.prod (sphereLaw d), 0 ≤ H s z := .of_forall fun z => K_nonneg s (a⁻¹ • R z.1) z.2
    rw [hasFiniteIntegral_iff_ofReal hp, lintegral_prod _ (hH s).ennreal_ofReal.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun x => (kernel_sum (a⁻¹ • R x)).1 s hs) ?_
    simp
  have hJ : Integrable (fun z => H 1 z - H (-1) z) (μ.prod (sphereLaw d)) := (hi 1 (by norm_num)).sub (hi (-1) (by norm_num))
  have hF : (fun z : Ω × Direction d => inner ℝ (a • (z.2 : RSpace d)) (a • (z.2 : RSpace d) + R z.1) /
      ‖a • (z.2 : RSpace d) + R z.1‖ ^ d) = fun z => (a^2 / a^d) * (H 1 z - H (-1) z) := by
    funext z
    exact K_scale a ha (R z.1) z.2
  rw [hF]
  refine ⟨hJ.const_mul _, ?_⟩
  rw [integral_const_mul, integral_prod _ hJ]
  congr 1
  have hmeas : MeasurableSet {x | ‖R x‖ < a} := measurableSet_lt hR.norm measurable_const
  have hint : (∫ x, ({x | ‖R x‖ < a} : Set Ω).indicator (fun _ => (1 : ℝ)) x ∂μ) = μ.real {x | ‖R x‖ < a} := by
    rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]
  rw [← hint]
  apply integral_congr_ae
  filter_upwards [hN] with x hx
  have heq : ‖a⁻¹ • R x‖ = ‖R x‖ / a := by simp [norm_smul, abs_of_pos ha, div_eq_mul_inv, mul_comm]
  have hne : ‖a⁻¹ • R x‖ ≠ 1 := by rw [heq]; exact fun h => hx ((div_eq_iff ha.ne').mp h |>.trans (one_mul _))
  change (∫ u : Direction d, K 1 (a⁻¹ • R x) u - K (-1) (a⁻¹ • R x) u ∂sphereLaw d) = _
  rw [(kernel_sum _).2 hne]
  simp [Set.indicator, heq, div_lt_one ha]

theorem vol_null_lines {d : ℕ} (v : RSpace d) (A : Set (RSpace d)) (hm : MeasurableSet A)
    (h : ∀ x : RSpace d, {t : ℝ | x + t • v ∈ A}.Countable) : (volume : Measure (RSpace d)) A = 0 := by
  let U : Set (RSpace d × ℝ) := {p | p.1 + p.2 • v ∈ A}
  have hmU : MeasurableSet U := hm.preimage (by fun_prop)
  have hU : ((volume : Measure (RSpace d)).prod (volume : Measure ℝ)) U = 0 :=
    (Measure.measure_prod_null hmU).2 (.of_forall fun x => (h x).measure_zero volume)
  have hUs : ((volume : Measure ℝ).prod (volume : Measure (RSpace d))) (Prod.swap ⁻¹' U) = 0 := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap (measurable_swap hmU), ← preimage_comp]
    exact hU
  have he := (Measure.measure_prod_null (measurable_swap hmU)).1 hUs
  obtain ⟨t,ht⟩ := he.exists
  change (volume : Measure (RSpace d)) ((fun x => x + t • v) ⁻¹' A) = 0 at ht
  have hh := congrArg (fun m : Measure (RSpace d) => m A) (map_add_right_eq_self volume (t • v))
  change (Measure.map (fun x => x + t • v) volume) A = volume A at hh
  rw [Measure.map_apply (by fun_prop) hm] at hh
  rwa [hh] at ht

theorem choose_v {d : ℕ} (hd : 1 < d) (c : RSpace d) (hc : c ≠ 0) (b : ℝ) :
    ∃ v : RSpace d, (inner ℝ c v)^2 - b^2 * ‖v‖^2 ≠ 0 := by
  by_cases hb : b = 0
  · exact ⟨c, by simp [hb, hc]⟩
  · let P : Submodule ℝ (RSpace d) := ℝ ∙ c
    have hp : Module.finrank ℝ P = 1 := finrank_span_singleton hc
    have he := Submodule.finrank_add_finrank_orthogonal P
    rw [hp, finrank_euclideanSpace_fin] at he
    have hpos : 0 < Module.finrank ℝ Pᗮ := by omega
    letI : Nontrivial Pᗮ := Module.finrank_pos_iff.mp hpos
    obtain ⟨w,hw⟩ := exists_ne (0 : Pᗮ)
    have ho : inner ℝ c (w : RSpace d) = 0 := w.property _ (Submodule.mem_span_singleton_self c)
    have hw' : (w : RSpace d) ≠ 0 := fun hx => hw (Subtype.ext hx)
    exact ⟨w, by simp [ho, hb, hw']⟩

theorem projection_cone_null {d : ℕ} (hd : 1 < d) (c : RSpace d) (hc : c ≠ 0) (b : ℝ) :
    (volume : Measure (RSpace d)) {x | inner ℝ c x = b * ‖x‖} = 0 := by
  obtain ⟨v,hv⟩ := choose_v hd c hc b
  apply vol_null_lines v _ (measurableSet_eq_fun (show Measurable (fun x => inner ℝ c x) by fun_prop) (by fun_prop))
  intro x
  let A := inner ℝ c v ^ 2 - b ^ 2 * ‖v‖ ^ 2
  let B := 2 * inner ℝ c x * inner ℝ c v - b ^ 2 * (2 * inner ℝ x v)
  let C := inner ℝ c x ^ 2 - b ^ 2 * ‖x‖ ^ 2
  let P : Polynomial ℝ := Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C
  have hP : P ≠ 0 := by
    intro h
    have he := congrArg (fun f : Polynomial ℝ => f.coeff 2) h
    change P.coeff 2 = 0 at he
    apply hv
    change A = 0
    simpa only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C, if_pos rfl, Nat.reduceEqDiff, if_false, if_true, mul_one, mul_zero, add_zero] using he
  apply (Polynomial.finite_setOfPred_isRoot hP).countable.mono
  intro t ht
  change inner ℝ c (x + t • v) = b * ‖x + t • v‖ at ht
  have he := congrArg (fun r : ℝ => r ^ 2) ht
  simp only [inner_add_right, real_inner_smul_right, mul_pow, norm_add_sq_real, norm_smul, Real.norm_eq_abs, sq_abs] at he
  change P.eval t = 0
  simp [P, A, B, C]
  linear_combination he

theorem projection_null {d : ℕ} (hd : 1 < d) (c : RSpace d) (hc : c ≠ 0) (b : ℝ) :
    sphereLaw d {u | inner ℝ c (u : RSpace d) = b} = 0 := by
  let S : Set (Direction d) := {u | inner ℝ c (u : RSpace d) = b}
  have hm : MeasurableSet S := measurableSet_eq_fun (by fun_prop : Measurable (fun u : Direction d => inner ℝ c (u : RSpace d))) measurable_const
  rw [sphereLaw, Measure.smul_apply, Measure.toSphere_apply' _ hm]
  suffices h : (volume : Measure (RSpace d)) (Ioo (0 : ℝ) 1 • (Subtype.val '' S)) = 0 by simp [h]
  refine measure_mono_null ?_ (projection_cone_null hd c hc b)
  rintro _ ⟨r, hr, _, ⟨u,hu,rfl⟩,rfl⟩
  change inner ℝ c (r • (u : RSpace d)) = b * ‖r • (u : RSpace d)‖
  change inner ℝ c (u : RSpace d) = b at hu
  simp [real_inner_smul_right, hu, norm_smul, abs_of_pos hr.1, mul_comm]

theorem point_null {d : ℕ} (hd : 1 < d) (v : RSpace d) : sphereLaw d {u | (u : RSpace d) = v} = 0 := by
  let c := EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)
  have hc : c ≠ 0 := by simp [c]
  exact measure_mono_null (fun _ h => congrArg (inner ℝ c) h) (projection_null hd c hc (inner ℝ c v))

theorem scaled_norm_null {d : ℕ} (hd : 1 < d) {a : ℝ} (ha : 0 < a) {c : RSpace d} (hc : c ≠ 0) (b : ℝ) :
    sphereLaw d {u | ‖a • (u : RSpace d) + c‖ = b} = 0 := by
  refine measure_mono_null ?_ (projection_null hd c hc ((b^2 - a^2 - ‖c‖^2) / (2*a)))
  intro u hu
  have hn := congrArg (fun r : ℝ => r^2) (show ‖a • (u : RSpace d) + c‖ = b from hu)
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ha, dir_norm, mul_one, real_inner_smul_left, real_inner_comm c (u : RSpace d)] at hn
  change inner ℝ c (u : RSpace d) = _
  field_simp
  linarith only [hn]

noncomputable def spin (d n : ℕ) (i : Fin (n+1)) : (Fin (n+1) → Direction d) ≃ᵐ (Fin (n+1) → Direction d) :=
  (MeasurableEquiv.piCongrLeft (fun _ => Direction d) (Equiv.addLeft i)).symm

noncomputable def splitStep (d n : ℕ) (i : Fin (n+1)) :
    (Fin (n+1) → Direction d) ≃ᵐ ((Fin n → Direction d) × Direction d) :=
  (spin d n i).trans ((MeasurableEquiv.piFinSuccAbove (fun _ => Direction d) 0).trans MeasurableEquiv.prodComm)

theorem split_meas (d n : ℕ) [NeZero d] (i : Fin (n+1)) :
    MeasurePreserving (splitStep d n i) (walkLaw d (n+1)) ((walkLaw d n).prod (sphereLaw d)) := by
  unfold splitStep spin walkLaw
  exact Measure.measurePreserving_swap.comp ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => sphereLaw d) 0).comp
    (measurePreserving_piCongrLeft (fun _ : Fin (n+1) => sphereLaw d) (Equiv.addLeft i)).symm)

theorem split_eval (d n : ℕ) (i : Fin (n+1)) (u : Fin (n+1) → Direction d) :
    (splitStep d n i u).2 = u i ∧ ∀ j : Fin n, (splitStep d n i u).1 j = u (i + j.succ) := by
  constructor
  · change u (i+0) = u i; simp
  · intro j
    change u (i + Fin.succAbove (0 : Fin (n+1)) j) = u (i + j.succ)
    simp

theorem split_endpoint (d n : ℕ) (i : Fin (n+1)) (a : Fin (n+1) → ℝ) (u : Fin (n+1) → Direction d) :
    endpoint d a u = a i • ((splitStep d n i u).2 : RSpace d) +
      endpoint d (fun j : Fin n => a (i + j.succ)) (splitStep d n i u).1 := by
  unfold endpoint
  rw [← Equiv.sum_comp (Equiv.addLeft i) (fun j => a j • (u j : RSpace d)), Fin.sum_univ_succ]
  simp [(split_eval d n i u).1, (split_eval d n i u).2]

theorem endpoint_meas {d n : ℕ} (a : Fin n → ℝ) : Measurable (endpoint d a) := by unfold endpoint; fun_prop

theorem zero_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {g : α → β} (hg : MeasurePreserving g μ ν) {S : Set β} (hS : MeasurableSet S) (hν : ν S = 0) : μ (g ⁻¹' S) = 0 := by
  rw [← Measure.map_apply hg.measurable hS, hg.map_eq, hν]

set_option maxHeartbeats 2000000 in
theorem walk_ne_zero {d n : ℕ} [NeZero d] (hd : 1 < d) (a : Fin (n+1) → ℝ) (ha : 0 < a 0) :
    ∀ᵐ u ∂walkLaw d (n+1), endpoint d a u ≠ 0 := by
  let R := endpoint d (fun j : Fin n => a (0 + j.succ))
  let S : Set ((Fin n → Direction d) × Direction d) := {z | a 0 • (z.2 : RSpace d) + R z.1 = 0}
  have hmS : MeasurableSet S := by
    have hr : Measurable R := endpoint_meas _
    exact measurableSet_eq_fun (show Measurable (fun z : (Fin n → Direction d) × Direction d => a 0 • (z.2 : RSpace d) + R z.1) by fun_prop) measurable_const
  have hS : ((walkLaw d n).prod (sphereLaw d)) S = 0 := by
    apply (Measure.measure_prod_null hmS).2
    refine .of_forall fun v => ?_
    refine measure_mono_null ?_ (point_null hd (-(a 0)⁻¹ • R v))
    intro u hu
    have h : a 0 • (u : RSpace d) + R v = 0 := hu
    change (u : RSpace d) = -(a 0)⁻¹ • R v
    have he := congrArg (fun x : RSpace d => (a 0)⁻¹ • x) (eq_neg_of_add_eq_zero_left h)
    simpa [smul_smul, ha.ne', smul_neg, neg_smul] using he
  rw [ae_iff]
  have he : {u | ¬endpoint d a u ≠ 0} = splitStep d n 0 ⁻¹' S := by
    ext u
    simp only [S, Set.mem_setOf_eq, Set.mem_preimage, not_not, split_endpoint d n 0 a u]
    rfl
  rw [he]
  exact zero_preimage (split_meas d n 0) hmS hS

set_option maxHeartbeats 2000000 in
theorem walk_norm_ne {d n : ℕ} [NeZero d] (hd : 1 < d) (a : Fin (n+1+1) → ℝ) (ha : ∀ i, 0 < a i) (b : ℝ) :
    ∀ᵐ u ∂walkLaw d (n+1+1), ‖endpoint d a u‖ ≠ b := by
  let R := endpoint d (fun j : Fin (n+1) => a (0 + j.succ))
  let S : Set ((Fin (n+1) → Direction d) × Direction d) := {z | ‖a 0 • (z.2 : RSpace d) + R z.1‖ = b}
  have hmS : MeasurableSet S := by
    have hr : Measurable R := endpoint_meas _
    exact measurableSet_eq_fun (show Measurable (fun z : (Fin (n+1) → Direction d) × Direction d => ‖a 0 • (z.2 : RSpace d) + R z.1‖) by fun_prop) measurable_const
  have hS : ((walkLaw d (n+1)).prod (sphereLaw d)) S = 0 := by
    apply (Measure.measure_prod_null hmS).2
    filter_upwards [walk_ne_zero hd (fun j : Fin (n+1) => a (0+j.succ)) (ha _)] with v hv
    exact scaled_norm_null hd (ha 0) hv b
  rw [ae_iff]
  have he : {u | ¬‖endpoint d a u‖ ≠ b} = splitStep d (n+1) 0 ⁻¹' S := by
    ext u
    simp only [S, Set.mem_setOf_eq, Set.mem_preimage, not_not, split_endpoint d (n+1) 0 a u]
    rfl
  rw [he]
  exact zero_preimage (split_meas d (n+1) 0) hmS hS

theorem one_norm {d : ℕ} (a : Fin 1 → ℝ) (ha : 0 < a 0) (u : Fin 1 → Direction d) : ‖endpoint d a u‖ = a 0 := by
  simp [endpoint, norm_smul, abs_of_pos ha]

theorem border_ne {d n : ℕ} [NeZero d] (hd : 1 < d) (hn : 0 < n) (a : Fin (n+1) → ℝ) (ha : ∀ i, 0 < a i)
    (hg : 1 < n ∨ ∃ i j, a i ≠ a j) (i : Fin (n+1)) :
    ∀ᵐ u ∂walkLaw d n, ‖endpoint d (fun j : Fin n => a (i + j.succ)) u‖ ≠ a i := by
  rcases n with _ | n
  · omega
  rcases n with _ | n
  · have hne : a 0 ≠ a 1 := by
      intro he
      rcases hg with h | ⟨j,k,h⟩
      · omega
      · fin_cases j <;> fin_cases k <;> exact h (by first | rfl | exact he | exact he.symm)
    refine .of_forall fun u => ?_
    rw [one_norm _ (ha _)]
    fin_cases i
    · exact Ne.symm hne
    · exact hne
  · exact walk_norm_ne hd _ (fun _ => ha _) (a i)

theorem zratio {d : ℕ} (x : ℝ) (hx : x ≠ 0) : x ^ (2 - (d : ℤ)) = x^2 / x^d := by rw [zpow_sub₀ hx]; rfl

set_option maxHeartbeats 3000000 in
theorem walk_identity {d n : ℕ} [NeZero d] (a : Fin (n+1) → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, ∀ᵐ u ∂walkLaw d n, ‖endpoint d (fun j : Fin n => a (i + j.succ)) u‖ ≠ a i) :
    let F := fun u => ‖endpoint d a u‖ ^ 2 / ‖endpoint d a u‖ ^ d
    Integrable F (walkLaw d (n+1)) ∧
      (∑ i, (a i ^ 2 / a i ^ d) * cyclicW d a i) = ∫ u, F u ∂walkLaw d (n+1) := by
  dsimp only
  let B := fun i (u : Fin (n+1) → Direction d) => inner ℝ (a i • (u i : RSpace d)) (endpoint d a u) / ‖endpoint d a u‖ ^ d
  have hb' (i : Fin (n+1)) : Integrable (B i) (walkLaw d (n+1)) ∧
      (∫ u, B i u ∂walkLaw d (n+1)) = (a i ^ 2 / a i ^ d) * cyclicW d a i := by
    let R := endpoint d (fun j : Fin n => a (i + j.succ))
    let F := fun z : (Fin n → Direction d) × Direction d => inner ℝ (a i • (z.2 : RSpace d)) (a i • (z.2 : RSpace d) + R z.1) /
      ‖a i • (z.2 : RSpace d) + R z.1‖ ^ d
    have he : B i = fun u => F (splitStep d n i u) := by
      funext u
      change inner ℝ (a i • (u i : RSpace d)) (endpoint d a u) / ‖endpoint d a u‖ ^ d = _
      rw [split_endpoint d n i a u]
      simp [F, R, (split_eval d n i u).1]
    have hF : Integrable F ((walkLaw d n).prod (sphereLaw d)) ∧
        (∫ z, F z ∂((walkLaw d n).prod (sphereLaw d))) = (a i ^ 2 / a i ^ d) * cyclicW d a i :=
      conditional (walkLaw d n) (a i) (ha i) R (endpoint_meas _) (hb i)
    rw [he]
    have hp := split_meas d n i
    exact ⟨(hp.integrable_comp_emb (splitStep d n i).measurableEmbedding).2 hF.1,
      (hp.integral_comp (splitStep d n i).measurableEmbedding F).trans hF.2⟩
  have hsum : (fun u => ‖endpoint d a u‖ ^ 2 / ‖endpoint d a u‖ ^ d) = fun u => ∑ i, B i u := by
    funext u
    simp only [B, ← Finset.sum_div, ← sum_inner, endpoint, real_inner_self_eq_norm_sq]
  rw [hsum]
  exact ⟨integrable_finsetSum _ fun i _ => (hb' i).1, by
    rw [integral_finsetSum _ (fun i _ => (hb' i).1)]
    exact Finset.sum_congr rfl (fun i _ => (hb' i).2.symm)⟩

section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

theorem cuts (f : Ω → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (ha : ∀ t : ℝ, μ {x | f x = t} = 0) (S : Set Ω) (hS : MeasurableSet S) (r : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ μ.real S) : ∃ T, MeasurableSet T ∧ T ⊆ S ∧ μ.real T = r := by
  let C := fun t : ℝ => S ∩ {x | f x ≤ t}
  have hm (t : ℝ) : MeasurableSet (C t) := hS.inter (measurableSet_le hf measurable_const)
  have hC : Continuous (fun t => μ.real (C t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have he (s : ℝ) : (∫ x, (C s).indicator (fun _ => (1 : ℝ)) x ∂μ) = μ.real (C s) := by
      rw [integral_indicator (hm s), setIntegral_const, smul_eq_mul, mul_one]
    simp_rw [← he]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact .of_forall fun s => (measurable_const.indicator (hm s)).aestronglyMeasurable
    · exact .of_forall fun s => .of_forall fun x => by by_cases hx : x ∈ C s <;> simp [hx]
    · exact integrable_const _
    · have hne : ∀ᵐ x ∂μ, f x ≠ t := by simpa [ae_iff] using ha t
      filter_upwards [hne] with x hx
      apply tendsto_const_nhds.congr'
      rcases lt_or_gt_of_ne hx with ht | ht
      · filter_upwards [eventually_gt_nhds ht] with s hs
        by_cases hh : x ∈ S <;> simp [C, hh, ht.le, hs.le]
      · filter_upwards [eventually_lt_nhds ht] with s hs
        simp [C, not_le.mpr ht, not_le.mpr hs]
  have h0 : C (-2) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have ht := hx.2
    change f x ≤ -2 at ht
    linarith [neg_abs_le (f x), hb x]
  have h1 : C 2 = S := by
    ext x
    simp [C, show f x ≤ 2 by linarith [le_abs_self (f x), hb x]]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 2) hC.continuousOn
    (show r ∈ Icc (μ.real (C (-2))) (μ.real (C 2)) by simp [h0, h1, hr, hr'])
  exact ⟨C t, hm t, inter_subset_left, ht⟩

theorem partitions (split : ∀ S : Set Ω, MeasurableSet S → ∀ r : ℝ, 0 ≤ r → r ≤ μ.real S →
    ∃ T, MeasurableSet T ∧ T ⊆ S ∧ μ.real T = r)
    (n : ℕ) (w : Fin (n+1) → ℝ) (hw : ∀ i, 0 ≤ w i) (S : Set Ω) (hS : MeasurableSet S)
    (hs : ∑ i, w i = μ.real S) :
    ∃ E : Fin (n+1) → Set Ω, (∀ i, MeasurableSet (E i)) ∧
      Pairwise (fun i j => Disjoint (E i) (E j)) ∧ (⋃ i, E i) = S ∧ ∀ i, μ.real (E i) = w i := by
  induction n generalizing S with
  | zero =>
    refine ⟨fun _ => S, fun _ => hS, ?_, ?_, ?_⟩
    · intro i j hij
      exact (hij ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)).elim
    · ext x
      rw [mem_iUnion]
      exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨0,h⟩⟩
    · intro i
      rw [Fin.eq_zero i]
      simpa using hs.symm
  | succ n ih =>
    rw [Fin.sum_univ_succ] at hs
    have hnon : 0 ≤ ∑ i : Fin (n+1), w i.succ := Finset.sum_nonneg fun i _ => hw i.succ
    obtain ⟨T,hT,hTS,ht⟩ := split S hS (w 0) (hw 0) (by linarith)
    have H : ∑ i : Fin (n+1), w i.succ = μ.real (S \ T) := by rw [measureReal_sdiff hTS hT, ht]; linarith
    obtain ⟨E,hE,hdis,hU,hwE⟩ := ih (fun i => w i.succ) (fun i => hw i.succ) (S \ T) (hS.diff hT) H
    have hsub i : E i ⊆ S \ T := by rw [← hU]; exact subset_iUnion _ i
    have hd i : Disjoint T (E i) := disjoint_sdiff_right.mono_right (hsub i)
    refine ⟨Fin.cons T E, Fin.cases hT hE, ?_, ?_, Fin.cases ht hwE⟩
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hij rfl).elim
      · simpa using hd _
      · simpa using (hd _).symm
      · exact hdis (fun h => hij (congrArg Fin.succ h))
    · rw [← union_sdiff_cancel hTS, ← hU]
      ext x
      simp only [mem_iUnion, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, mem_union]
end

theorem walk_cuts (n : ℕ) (S : Set (Fin (n+1) → Direction 2)) (hS : MeasurableSet S) (r : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ (walkLaw 2 (n+1)).real S) :
    ∃ T, MeasurableSet T ∧ T ⊆ S ∧ (walkLaw 2 (n+1)).real T = r := by
  let c : RSpace 2 := EuclideanSpace.single 0 1
  have hc : c ≠ 0 := by simp [c]
  have hn : ‖c‖ = 1 := by simp [c]
  let f := fun u : Fin (n+1) → Direction 2 => inner ℝ c (u 0 : RSpace 2)
  refine cuts (walkLaw 2 (n+1)) f (by unfold f; fun_prop) (fun u => ?_) (fun t => ?_) S hS r hr hr'
  · simpa [f, hn] using abs_real_inner_le_norm c (u 0 : RSpace 2)
  · exact zero_preimage (measurePreserving_eval (fun _ : Fin (n+1) => sphereLaw 2) 0)
      (measurableSet_eq_fun (show Measurable (fun u : Direction 2 => inner ℝ c (u : RSpace 2)) by fun_prop) measurable_const)
      (projection_null (by norm_num) c hc t)
end OMA.S_mo_392723

open OMA.S_mo_392723

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_392723.main := by
  classical
  intro n hn a ha
  dsimp only
  let G : Prop := 1 < n ∨ ∃ i j, a i ≠ a j
  have hformula (hg : G) (d : ℕ) (hd : 1 < d) :
      (∀ᵐ u ∂walkLaw d (n+1), endpoint d a u ≠ 0) ∧
      Integrable (fun u => ‖endpoint d a u‖ ^ 2 / ‖endpoint d a u‖ ^ d) (walkLaw d (n+1)) ∧
      (∑ i, (a i ^ 2 / a i ^ d) * cyclicW d a i) = ∫ u, ‖endpoint d a u‖ ^ 2 / ‖endpoint d a u‖ ^ d ∂walkLaw d (n+1) := by
    letI : NeZero d := ⟨by omega⟩
    exact ⟨walk_ne_zero hd a (ha 0), walk_identity a ha (border_ne hd hn a ha hg)⟩
  have hsum : (∑ i, cyclicW 2 a i) = 1 ↔ G := by
    constructor
    · intro hs
      by_contra! hh
      have hh' : ¬ (1 < n) ∧ ∀ i j, a i = a j := by simpa [G, not_or] using hh
      obtain rfl : n = 1 := by omega
      have hz (i : Fin (1+1)) : cyclicW 2 a i = 0 := by
        unfold cyclicW W
        have hE : {u : Fin 1 → Direction 2 | ‖endpoint 2 (fun j : Fin 1 => a (i + j.succ)) u‖ < a i} = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro u hu
          have h : ‖endpoint 2 (fun j : Fin 1 => a (i + j.succ)) u‖ < a i := hu
          rw [one_norm _ (ha _), hh'.2 _ i] at h
          exact (lt_irrefl _) h
        simp [hE]
      simp [hz] at hs
    · intro hg
      obtain ⟨hne, _, h⟩ := hformula hg 2 (by norm_num)
      have hi : (∫ u, ‖endpoint 2 a u‖ ^ 2 / ‖endpoint 2 a u‖ ^ 2 ∂walkLaw 2 (n+1)) = 1 := by
        trans ∫ _ : Fin (n+1) → Direction 2, (1 : ℝ) ∂walkLaw 2 (n+1)
        · apply integral_congr_ae
          filter_upwards [hne] with u hu
          exact div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))
        · simp
      rw [hi] at h
      simpa [div_self (pow_ne_zero 2 (ha _).ne')] using h
  refine ⟨hsum, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨E,hE,hdis,hU,hEq⟩
    apply hsum.mp
    have h := measure_iUnion (μ := walkLaw 2 (n+1)) hdis hE
    rw [hU, measure_univ, tsum_fintype] at h
    have ht := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)] at ht
    exact (Finset.sum_congr rfl fun i _ => (hEq i).symm).trans ht.symm
  · intro hg
    exact partitions (walkLaw 2 (n+1)) (walk_cuts n) n (cyclicW 2 a) (fun _ => measureReal_nonneg)
      univ MeasurableSet.univ ((hsum.mpr hg).trans probReal_univ.symm)
  · intro hg d hd
    have hd' : 1 < d := by omega
    obtain ⟨hne, hint, h⟩ := hformula hg d hd'
    have he : (fun u => ‖endpoint d a u‖ ^ (2 - (d : ℤ))) =ᵐ[walkLaw d (n+1)]
        (fun u => ‖endpoint d a u‖ ^ 2 / ‖endpoint d a u‖ ^ d) := by
      filter_upwards [hne] with u hu
      exact zratio _ (norm_ne_zero_iff.mpr hu)
    refine ⟨hint.congr he.symm, ?_⟩
    simp_rw [zratio _ (ha _).ne']
    exact h.trans (integral_congr_ae he.symm)
