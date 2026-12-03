import OMAStatements.S_mo_413890
open MeasureTheory Filter Set SchwartzMap
open scoped FourierTransform Topology ENNReal ComplexInnerProductSpace BigOperators
namespace OMA
open S_mo_413890
variable {n : ℕ}

noncomputable def dilation (R : ℝ) (hR : R ≠ 0) : Rn n ≃L[ℝ] Rn n where
  toLinearEquiv :=
    { toFun := fun x => R • x
      invFun := fun x => R⁻¹ • x
      left_inv := fun x => by dsimp; rw [smul_smul, inv_mul_cancel₀ hR, one_smul]
      right_inv := fun x => by dsimp; rw [smul_smul, mul_inv_cancel₀ hR, one_smul]
      map_add' := fun x y => smul_add R x y
      map_smul' := fun c x => smul_comm R c x }

noncomputable def dil (χ : SchwartzMap (Rn n) ℂ) (R : ℝ) : SchwartzMap (Rn n) ℂ :=
  if h : R = 0 then 0 else compCLMOfContinuousLinearEquiv ℂ (dilation R h) χ

lemma dil_apply (χ : SchwartzMap (Rn n) ℂ) {R : ℝ} (h : R ≠ 0) (x : Rn n) :
    dil χ R x = χ (R • x) := by
  rw [dil, dif_neg h]; rfl

lemma dil_compact (χ : SchwartzMap (Rn n) ℂ) (hc : HasCompactSupport (⇑χ)) (R : ℝ) :
    HasCompactSupport (⇑(dil χ R)) := by
  by_cases h : R = 0
  · simpa [dil, h] using (HasCompactSupport.zero : HasCompactSupport (fun _ : Rn n => (0 : ℂ)))
  · rw [dil, dif_neg h]
    exact hc.comp_homeomorph (dilation R h).toHomeomorph

noncomputable def prodTest (u v : SchwartzMap (Rn n) ℂ) := smulLeftCLM ℂ (⇑u) v

lemma prodTest_coe (u v : SchwartzMap (Rn n) ℂ) : ⇑(prodTest u v) = (⇑u) * (⇑v) := by
  rw [prodTest, smulLeftCLM_apply u.hasTemperateGrowth]; rfl

lemma cutoff_integrable {f : Rn n → ℂ} (hf : LocallyIntegrable f volume)
    (χ : SchwartzMap (Rn n) ℂ) (hc : HasCompactSupport (⇑χ)) {R : ℝ} (hR : R ≠ 0) :
    Integrable (fun x => χ (R⁻¹ • x) * f x) := by
  have hh := hf.integrable_smul_left_of_hasCompactSupport (dil χ R⁻¹).continuous (dil_compact χ hc R⁻¹)
  simpa only [smul_eq_mul, dil_apply χ (inv_ne_zero hR)] using hh

lemma cutoff_pair {f : Rn n → ℂ} {T : TemperedDistribution (Rn n) ℂ} (hf : Represents f T)
    (u : SchwartzMap (Rn n) ℂ) (hu : HasCompactSupport (⇑u)) (v : SchwartzMap (Rn n) ℂ) :
    (∫ x, (𝓕 (fun x => u x * f x)) x * v x) = T (prodTest u (𝓕 v)) := by
  have hi : Integrable (fun x => u x * f x) := hf.1.integrable_smul_left_of_hasCompactSupport u.continuous hu
  have hcomp : HasCompactSupport (⇑(prodTest u (𝓕 v))) := by
    rw [prodTest_coe]
    exact hu.mul_right
  rw [hf.2 _ hcomp]
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip (ContinuousLinearMap.mul ℂ ℂ)
    (L := innerₗ (Rn n)) (μ := (volume : Measure (Rn n))) (ν := (volume : Measure (Rn n))) Real.continuous_fourierChar
    (show Continuous (fun p : Rn n × Rn n => inner ℝ p.1 p.2) from continuous_inner) hi v.integrable
  have hflip : (innerₗ (Rn n)).flip = innerₗ (Rn n) := by
    ext x y
    change inner ℝ y x = inner ℝ x y
    exact real_inner_comm _ _
  rw [hflip] at h
  change (∫ x, (𝓕 (fun x => u x * f x)) x * v x) =
    ∫ x, (u x * f x) * (𝓕 (⇑v)) x at h
  rw [h, prodTest_coe, ← fourier_coe]
  congr 1
  funext x
  simp only [Pi.mul_apply]
  ring

noncomputable def kernel (v : SchwartzMap (Rn n) ℂ) (ξ : Rn n) : SchwartzMap (Rn n) ℂ :=
  compSubConstCLM ℂ ξ (compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ : Rn n ≃ₗᵢ[ℝ] Rn n) v)

lemma kernel_apply (v : SchwartzMap (Rn n) ℂ) (ξ x : Rn n) : kernel v ξ x = v (ξ - x) := by
  simp [kernel, neg_sub]

lemma fourier_kernel (u : SchwartzMap (Rn n) ℂ) (ξ x : Rn n) :
    (𝓕 (kernel (𝓕 u) ξ) : SchwartzMap (Rn n) ℂ) x =
      (Real.fourierChar (-inner ℝ x ξ) : ℂ) * u x := by
  have hu : u x = (𝓕⁻ (⇑(𝓕 u : SchwartzMap (Rn n) ℂ))) x := by
    rw [← fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  rw [fourier_coe, Real.fourier_eq, hu, Real.fourierInv_eq, ← integral_const_mul]
  rw [← integral_sub_left_eq_self (fun y => Real.fourierChar (-inner ℝ y x) • kernel (𝓕 u) ξ y) volume ξ]
  congr 1
  funext y
  rw [kernel_apply, sub_sub_cancel, inner_sub_left, neg_sub, sub_eq_add_neg,
    AddChar.map_add_eq_mul, real_inner_comm x ξ]
  change ((Real.fourierChar (inner ℝ y x) * Real.fourierChar (-inner ℝ x ξ) : Circle) : ℂ) * _ = _
  rw [Circle.coe_mul]
  change (Real.fourierChar (inner ℝ y x) : ℂ) * (Real.fourierChar (-inner ℝ x ξ) : ℂ) *
    (𝓕 u : SchwartzMap (Rn n) ℂ) y = (Real.fourierChar (-inner ℝ x ξ) : ℂ) *
      ((Real.fourierChar (inner ℝ y x) : ℂ) * (𝓕 u : SchwartzMap (Rn n) ℂ) y)
  ring

lemma cutoff_eval {f : Rn n → ℂ} {T : TemperedDistribution (Rn n) ℂ} (hf : Represents f T)
    (u : SchwartzMap (Rn n) ℂ) (hu : HasCompactSupport (⇑u)) (ξ : Rn n) :
    (𝓕 (fun x => u x * f x)) ξ = (𝓕 T) (kernel (𝓕 u) ξ) := by
  rw [TemperedDistribution.fourier_apply, hf.2 _ ?_]
  · rw [Real.fourier_eq]
    congr 1
    funext x
    rw [fourier_kernel]
    change (Real.fourierChar (-inner ℝ x ξ) : ℂ) * (u x * f x) = _
    ring
  · have he : (⇑(𝓕 (kernel (𝓕 u) ξ) : SchwartzMap (Rn n) ℂ)) =
        (fun x => (Real.fourierChar (-inner ℝ x ξ) : ℂ)) * (⇑u) := funext (fourier_kernel _ ξ)
    rw [he]
    exact hu.mul_left

lemma scaled_fourier (χ : SchwartzMap (Rn n) ℂ) {R : ℝ} (hR : 0 < R) (x : Rn n) :
    (𝓕 (dil χ R⁻¹) : SchwartzMap (Rn n) ℂ) x =
      R ^ Module.finrank ℝ (Rn n) • (𝓕 χ : SchwartzMap (Rn n) ℂ) (R • x) := by
  rw [fourier_coe, fourier_coe, Real.fourier_eq, Real.fourier_eq]
  rw [← Measure.integral_comp_inv_smul_of_nonneg volume _ hR.le]
  congr 1
  funext y
  rw [dil_apply χ (inv_ne_zero hR.ne'), real_inner_smul_left, real_inner_smul_right,
    inv_mul_cancel_left₀ hR.ne']

lemma fourier_mass (χ : SchwartzMap (Rn n) ℂ) :
    (∫ y, (𝓕 χ : SchwartzMap (Rn n) ℂ) y) = χ 0 := by
  have hh : χ 0 = (𝓕⁻ (⇑(𝓕 χ : SchwartzMap (Rn n) ℂ))) 0 := by
    rw [← fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  rw [hh, Real.fourierInv_eq]
  simp

lemma deriv_scale (v : SchwartzMap (Rn n) ℂ) (t : ℝ) (j : ℕ) (x : Rn n) :
    ‖iteratedFDeriv ℝ j (fun y => v (t • y)) x‖ ≤ |t| ^ j * ‖iteratedFDeriv ℝ j (⇑v) (t • x)‖ := by
  let L : Rn n →L[ℝ] Rn n := t • ContinuousLinearMap.id ℝ (Rn n)
  change ‖iteratedFDeriv ℝ j ((⇑v) ∘ ⇑L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (v.smooth j) x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change ‖iteratedFDeriv ℝ j (⇑v) (t • x)‖ * ‖L‖ ^ j ≤ _
  rw [mul_comm (|t| ^ j)]
  gcongr
  exact (norm_smul_le t (ContinuousLinearMap.id ℝ (Rn n))).trans (by
    simpa [Real.norm_eq_abs] using mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Rn n)) (abs_nonneg t))

lemma deriv_rem_bound (u v : SchwartzMap (Rn n) ℂ) (b D B : ℝ) (k m : ℕ)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hu : ∀ x, ‖x‖ < b → u x = 1)
    (hv : ∀ x, b ≤ ‖x‖ → ∀ j ≤ m, ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (⇑v) x‖ ≤ D)
    (hBu : ∀ x, ∀ j ≤ m, ‖iteratedFDeriv ℝ j (⇑u) x‖ ≤ B) :
    SchwartzMap.seminorm ℂ k m (v - prodTest u v) ≤
      (1 + ‖ContinuousLinearMap.mul ℝ ℂ‖ * (∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * B)) * D := by
  let M := ContinuousLinearMap.mul ℝ ℂ
  let P := prodTest u v
  have hP : (⇑P) = fun x => (M (u x)) (v x) := prodTest_coe u v
  apply SchwartzMap.seminorm_le_bound
  · positivity
  intro x
  by_cases hx : ‖x‖ < b
  · have he : (⇑(v - P)) =ᶠ[𝓝 x] (fun _ : Rn n => (0 : ℂ)) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      change v y - P y = 0
      have hpy := congrFun hP y
      change P y = u y * v y at hpy
      rw [hpy, hu y hy, one_mul, sub_self]
    rw [(he.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
    positivity
  · push Not at hx
    change ‖x‖ ^ k * ‖iteratedFDeriv ℝ m ((⇑v) - (⇑P)) x‖ ≤ _
    rw [iteratedFDeriv_sub_apply (v.smooth _).contDiffAt (P.smooth _).contDiffAt]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
    rw [mul_add, add_mul, one_mul]
    apply add_le_add (hv x hx m le_rfl)
    have hh := M.norm_iteratedFDeriv_le_of_bilinear (u.smooth m) (v.smooth m) x (n := m) le_rfl
    rw [hP]
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    change _ ≤ (‖M‖ * _) * D
    rw [mul_left_comm, mul_assoc ‖M‖, Finset.sum_mul, Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg M)
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc
      ‖x‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑u) x‖ * ‖iteratedFDeriv ℝ (m-i) (⇑v) x‖) =
          ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑u) x‖) * (‖x‖ ^ k * ‖iteratedFDeriv ℝ (m-i) (⇑v) x‖) := by ring
      _ ≤ ((m.choose i : ℝ) * B) * D := by
        gcongr
        · exact hBu x i hi'
        · exact hv x hx _ (Nat.sub_le ..)

lemma uniform_schwartz_bound (v : SchwartzMap (Rn n) ℂ) (k m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ∀ j ≤ m, ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (⇑v) x‖ ≤ B := by
  refine ⟨∑ j ∈ Finset.range (m+1), SchwartzMap.seminorm ℂ k j v, by positivity, ?_⟩
  intro x j hj
  refine (SchwartzMap.le_seminorm ℂ k j v x).trans ?_
  exact Finset.single_le_sum (fun i _ => apply_nonneg (SchwartzMap.seminorm ℂ k i) v) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

lemma cutoff_tendsto (χ v : SchwartzMap (Rn n) ℂ) {δ : ℝ} (hδ : 0 < δ)
    (he : ∀ x, ‖x‖ < δ → χ x = 1) :
    Tendsto (fun R : ℝ => prodTest (dil χ R⁻¹) v) atTop (𝓝 v) := by
  apply ((schwartz_withSeminorms ℂ (Rn n) ℂ).tendsto_nhds _ _).mpr
  intro ⟨k,m⟩ ε hε
  obtain ⟨B, hB, hbound⟩ := uniform_schwartz_bound χ 0 m
  obtain ⟨C, hC, hdecay⟩ := uniform_schwartz_bound v (k+1) m
  let L := (1 + ‖ContinuousLinearMap.mul ℝ ℂ‖ * (∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * B)) * (C / δ)
  have ht : Tendsto (fun R : ℝ => L * R⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.const_mul L)
  filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_ge_atTop (1 : ℝ)] with R hRε hR
  have hp : 0 < R := by linarith
  let p : Seminorm ℂ (SchwartzMap (Rn n) ℂ) := SchwartzMap.seminorm ℂ k m
  change p (prodTest (dil χ R⁻¹) v - v) < ε
  have hn (w : SchwartzMap (Rn n) ℂ) : p (-w) = p w := p.neg' w
  rw [← neg_sub v, hn]
  refine lt_of_le_of_lt ?_ hRε
  have hb := deriv_rem_bound (dil χ R⁻¹) v (δ * R) ((C / δ) * R⁻¹) B k m hB (by positivity) ?_ ?_ ?_
  · simpa only [p, L, mul_assoc] using hb
  · intro x hx
    rw [dil_apply χ (inv_ne_zero hp.ne')]
    apply he
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_lt_iff₀ hp]
    simpa only [mul_comm R δ] using hx
  · intro x hx j hj
    have hh := hdecay x j hj
    rw [pow_succ, mul_right_comm] at hh
    rw [← div_eq_mul_inv, div_div]
    apply (le_div_iff₀ (mul_pos hδ hp)).mpr
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans hh
  · intro x j hj
    rw [show (⇑(dil χ R⁻¹)) = fun y => χ (R⁻¹ • y) from funext (dil_apply χ (inv_ne_zero hp.ne'))]
    refine (deriv_scale χ R⁻¹ j x).trans ?_
    have hpow : |R⁻¹| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) (by rw [abs_of_pos (inv_pos.mpr hp)]; exact inv_le_one_of_one_le₀ hR)
    exact (mul_le_of_le_one_left (norm_nonneg _) hpow).trans (by simpa using hbound (R⁻¹ • x) j hj)

lemma weak_limit {f : Rn n → ℂ} {T : TemperedDistribution (Rn n) ℂ} (hf : Represents f T)
    (χ : SchwartzMap (Rn n) ℂ) (hc : HasCompactSupport (⇑χ)) {δ : ℝ} (hδ : 0 < δ)
    (he : ∀ x, ‖x‖ < δ → χ x = 1) (v : SchwartzMap (Rn n) ℂ) :
    Tendsto (fun R : ℝ => ∫ x, (𝓕 (fun y => χ (R⁻¹ • y) * f y)) x * v x) atTop (𝓝 ((𝓕 T) v)) := by
  rw [TemperedDistribution.fourier_apply]
  refine ((T.continuous.tendsto _).comp (cutoff_tendsto χ (𝓕 v) hδ he)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  change T (prodTest (dil χ R⁻¹) (𝓕 v)) = _
  rw [← cutoff_pair hf (dil χ R⁻¹) (dil_compact χ hc R⁻¹) v]
  have hEq : (fun x => dil χ R⁻¹ x * f x) = (fun x => χ (R⁻¹ • x) * f x) := by
    funext x
    rw [dil_apply χ (inv_ne_zero hR.ne')]
  exact congrArg (fun q : Rn n → ℂ => ∫ x, (𝓕 q) x * v x) hEq

lemma translated_scaled_deriv (K v : SchwartzMap (Rn n) ℂ) {R : ℝ} (hR : 0 < R) (ξ : Rn n)
    (hv : ∀ y, v y = R ^ Module.finrank ℝ (Rn n) • K (R • (ξ - y))) (j : ℕ) (x : Rn n) :
    ‖iteratedFDeriv ℝ j (⇑v) x‖ ≤
      R ^ Module.finrank ℝ (Rn n) * (R ^ j * ‖iteratedFDeriv ℝ j (⇑K) (R • (ξ - x))‖) := by
  let q (z : Rn n) := K ((-R) • z)
  have he : (⇑v) = R ^ Module.finrank ℝ (Rn n) • (fun y => q (y - ξ)) := by
    funext y
    rw [hv, Pi.smul_apply, show q (y - ξ) = K (R • (ξ-y)) by simp [q, neg_smul, smul_sub]]
  have hq : ContDiff ℝ (j : WithTop ℕ∞) (fun y => q (y - ξ)) := by
    apply (K.smooth j).comp
    fun_prop
  rw [he, iteratedFDeriv_const_smul_apply hq.contDiffAt, norm_smul, Real.norm_eq_abs,
    abs_of_pos (pow_pos hR _), iteratedFDeriv_comp_sub]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa [q, neg_smul, smul_sub, abs_of_pos hR, sub_eq_add_neg, add_comm] using deriv_scale K (-R) j (x - ξ)

lemma scaled_decay (K v : SchwartzMap (Rn n) ℂ) {R : ℝ} (hR : 1 ≤ R) {a : ℝ} (ha : 0 ≤ a)
    {ξ x : Rn n} (hξ : ‖ξ‖ ≤ a) (hx : 2 * a + 2 ≤ ‖x‖) (k m j : ℕ) (hj : j ≤ m)
    (hv : ‖iteratedFDeriv ℝ j (⇑v) x‖ ≤
      R ^ Module.finrank ℝ (Rn n) * (R ^ j * ‖iteratedFDeriv ℝ j (⇑K) (R • (ξ - x))‖))
    {C : ℝ} (hC : ‖R • (ξ - x)‖ ^ (k + Module.finrank ℝ (Rn n) + m + 1) *
      ‖iteratedFDeriv ℝ j (⇑K) (R • (ξ - x))‖ ≤ C) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (⇑v) x‖ ≤ (2 ^ k * C) * R⁻¹ := by
  let d := Module.finrank ℝ (Rn n)
  let p := k + d + m + 1
  let z := ‖ξ - x‖
  have htriangle : ‖x‖ ≤ z + ‖ξ‖ := by simpa [z, norm_sub_rev] using norm_le_norm_sub_add x ξ
  have hz : 1 ≤ z := by linarith
  have hzx : ‖x‖ ≤ 2 * z := by linarith
  have hRp : 0 < R := by linarith
  rw [← div_eq_mul_inv, le_div_iff₀ hRp]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) hRp.le |>.trans ?_
  have hzR : ‖R • (ξ - x)‖ = R * z := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRp]
  have hrpow : R ^ (d+j+1) ≤ R ^ p := pow_le_pow_right₀ hR (by dsimp only [p]; omega)
  have hzpow : ‖x‖ ^ k ≤ 2 ^ k * z ^ p := calc
    ‖x‖ ^ k ≤ (2 * z) ^ k := pow_le_pow_left₀ (norm_nonneg _) hzx _
    _ ≤ 2 ^ k * z ^ p := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (show k ≤ p by dsimp only [p]; omega)) (by positivity)
  calc
    ‖x‖ ^ k * (R ^ d * (R ^ j * ‖iteratedFDeriv ℝ j (⇑K) (R • (ξ - x))‖)) * R =
        (R ^ (d+j+1) * ‖x‖ ^ k) * ‖iteratedFDeriv ℝ j (⇑K) (R • (ξ - x))‖ := by rw [pow_succ, pow_add]; ring
    _ ≤ (R ^ p * (2 ^ k * z ^ p)) * ‖iteratedFDeriv ℝ j (⇑K) (R • (ξ - x))‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hrpow hzpow (by positivity) (by positivity)) (by positivity)
    _ = 2 ^ k * (‖R • (ξ - x)‖ ^ p * ‖iteratedFDeriv ℝ j (⇑K) (R • (ξ - x))‖) := by rw [hzR, mul_pow]; ring
    _ ≤ 2 ^ k * C := mul_le_mul_of_nonneg_left hC (by positivity)

lemma uniform_error (u χ : SchwartzMap (Rn n) ℂ) (U : TemperedDistribution (Rn n) ℂ)
    {a : ℝ} (ha : 0 ≤ a) (hu : ∀ x, ‖x‖ < 2 * a + 2 → u x = 1)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ R : ℝ in atTop, ∀ ξ : Rn n, ‖ξ‖ ≤ a →
      ‖U (kernel (𝓕 (dil χ R⁻¹)) ξ - prodTest u (kernel (𝓕 (dil χ R⁻¹)) ξ))‖ < ε := by
  let L : Filter (ℝ × Rn n) := atTop ×ˢ 𝓟 {ξ | ‖ξ‖ ≤ a}
  let V (R : ℝ) (ξ : Rn n) := kernel (𝓕 (dil χ R⁻¹)) ξ
  let W (p : ℝ × Rn n) := V p.1 p.2 - prodTest u (V p.1 p.2)
  have hW : Tendsto W L (𝓝 0) := by
    apply ((schwartz_withSeminorms ℂ (Rn n) ℂ).tendsto_nhds _ _).mpr
    intro ⟨k,m⟩ η hη
    obtain ⟨B, hB, hBu⟩ := uniform_schwartz_bound u 0 m
    let K : SchwartzMap (Rn n) ℂ := 𝓕 χ
    obtain ⟨C, hC, hCV⟩ := uniform_schwartz_bound K (k + Module.finrank ℝ (Rn n) + m + 1) m
    let D := (1 + ‖ContinuousLinearMap.mul ℝ ℂ‖ * (∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * B)) * (2 ^ k * C)
    have ht : Tendsto (fun R : ℝ => D * R⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.const_mul D)
    apply eventually_prod_iff.mpr
    refine ⟨fun R => 1 ≤ R ∧ D * R⁻¹ < η, (eventually_ge_atTop 1).and (ht.eventually (gt_mem_nhds hη)),
      fun ξ => ‖ξ‖ ≤ a, mem_principal_self _, ?_⟩
    intro R hR ξ hξ
    have hp : 0 < R := by linarith [hR.1]
    change SchwartzMap.seminorm ℂ k m (W (R, ξ) - 0) < η
    rw [sub_zero]
    refine lt_of_le_of_lt ?_ hR.2
    have hv (y : Rn n) : V R ξ y = R ^ Module.finrank ℝ (Rn n) • K (R • (ξ - y)) := by
      dsimp only [V]
      rw [kernel_apply, scaled_fourier χ hp]
    have h := deriv_rem_bound u (V R ξ) (2*a+2) ((2 ^ k * C) * R⁻¹) B k m hB
      (by positivity) hu (fun y hy j hj => scaled_decay K (V R ξ) hR.1 ha hξ hy k m j hj
        (translated_scaled_deriv K (V R ξ) hp ξ hv j y) (hCV _ j hj)) (by simpa using hBu)
    simpa only [W, D, mul_assoc] using h
  have hU := ((U.continuous.tendsto 0).comp hW).norm
  change Tendsto (fun p => ‖U (W p)‖) L (𝓝 ‖U 0‖) at hU
  have hz : ‖U 0‖ < ε := calc
    ‖U 0‖ = ‖(0 : ℂ)‖ := congrArg (fun z : ℂ => ‖z‖) (ContinuousLinearMap.map_zero U)
    _ = 0 := norm_zero
    _ < ε := hε
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.mp (hU.eventually (gt_mem_nhds hz))
  filter_upwards [hP] with R hR ξ hξ
  exact hPQ hR (hQ hξ)

lemma distL1_fun {E : Type*} [MeasurableSpace E] {μ : Measure E} {f g : E → ℂ}
    (hf : MemLp f 1 μ) (hg : MemLp g 1 μ) :
    dist (hf.toLp f) (hg.toLp g) = ∫ x, ‖f x - g x‖ ∂μ := by
  change _ = ∫ x, ‖(f-g) x‖ ∂μ
  rw [dist_eq_norm, ← MemLp.toLp_sub hf hg, Lp.norm_toLp, eLpNorm_one_eq_lintegral_enorm,
    integral_norm_eq_lintegral_enorm (hf.sub hg).aestronglyMeasurable]

set_option maxHeartbeats 900000 in
lemma local_L1_limit {E : Type*} [MeasurableSpace E] (s : ℕ → Set E) (hs : ∀ j, MeasurableSet (s j))
    (hmono : Monotone s) (hcover : ∀ x, ∃ j, x ∈ s j) (F : ℕ → E → ℂ) {μ : Measure E}
    (hi : ∀ j m, IntegrableOn (F m) (s j) μ)
    (hc : ∀ j ε, 0 < ε → ∃ N, ∀ m l, N ≤ m → N ≤ l → ∫ x in s j, ‖F m x - F l x‖ ∂μ < ε) :
    ∃ g : E → ℂ, (∀ j, IntegrableOn g (s j) μ) ∧
      ∀ j, Tendsto (fun m => ∫ x in s j, ‖F m x - g x‖ ∂μ) atTop (𝓝 0) := by
  classical
  have hmem (j m : ℕ) : MemLp (F m) 1 (μ.restrict (s j)) := memLp_one_iff_integrable.mpr (hi j m)
  let P (j m : ℕ) : Lp ℂ 1 (μ.restrict (s j)) := (hmem j m).toLp (F m)
  have hdist (j m l : ℕ) : dist (P j m) (P j l) = ∫ x in s j, ‖F m x - F l x‖ ∂μ :=
    distL1_fun (hmem j m) (hmem j l)
  have hPL (j : ℕ) : ∃ v : Lp ℂ 1 (μ.restrict (s j)), Tendsto (P j) atTop (𝓝 v) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hc j ε hε
    exact ⟨N, fun m hm l hl => (hdist j m l).trans_lt (hN m l hm hl)⟩
  choose v hv using hPL
  have hvInt (j : ℕ) : IntegrableOn (v j) (s j) μ := L1.integrable_coeFn _
  have hvL (j : ℕ) : Tendsto (fun m => ∫ x in s j, ‖F m x - v j x‖ ∂μ) atTop (𝓝 0) := by
    have hh := (hv j).dist (tendsto_const_nhds (x := v j))
    rw [dist_self] at hh
    refine hh.congr fun m => ?_
    simpa only [Lp.toLp_coeFn] using distL1_fun (hmem j m) (Lp.memLp (v j))
  have hcoh (j k : ℕ) (hjk : j ≤ k) : (⇑(v j)) =ᵐ[μ.restrict (s j)] (⇑(v k)) := by
    have hw : MemLp (⇑(v k)) 1 (μ.restrict (s j)) := memLp_one_iff_integrable.mpr ((hvInt k).mono_set (hmono hjk))
    let w := hw.toLp (v k)
    suffices he : v j = w from he ▸ MemLp.coeFn_toLp hw
    apply tendsto_nhds_unique (hv j)
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ (hvL k)
    intro m
    rw [show dist (P j m) w = ∫ x in s j, ‖F m x - v k x‖ ∂μ from distL1_fun (hmem j m) hw]
    exact integral_mono_measure (Measure.restrict_mono (hmono hjk) le_rfl)
      (ae_of_all _ fun x => norm_nonneg _) ((hi k m).sub (hvInt k)).norm
  let g (x : E) := v (Nat.find (hcover x)) x
  have hg (j : ℕ) : g =ᵐ[μ.restrict (s j)] (⇑(v j)) := by
    apply (ae_restrict_iff' (hs j)).mpr
    have hb (k : ℕ) : ∀ᵐ x ∂μ, x ∈ s (min j k) → v j x = v k x := by
      by_cases h : j ≤ k
      · rw [min_eq_left h]
        exact (ae_restrict_iff' (hs j)).mp (hcoh j k h)
      · have h' := le_of_not_ge h
        rw [min_eq_right h']
        exact (ae_restrict_iff' (hs k)).mp (hcoh k j h').symm
    filter_upwards [ae_all_iff.2 hb] with x hx hxj
    exact (hx (Nat.find (hcover x)) (by
      rw [min_eq_right (Nat.find_min' (hcover x) hxj)]
      exact Nat.find_spec (hcover x))).symm
  refine ⟨g, fun j => Integrable.congr (hvInt j) (hg j).symm, fun j => (hvL j).congr ?_⟩
  intro m
  apply integral_congr_ae
  filter_upwards [hg j] with x hx
  rw [hx]

lemma test_tendsto (v : SchwartzMap (Rn n) ℂ) (F : ℕ → Rn n → ℂ) (g : Rn n → ℂ)
    (s : Set (Rn n)) (hs : tsupport (⇑v) ⊆ s) (hFi : ∀ m, IntegrableOn (F m) s) (hgi : IntegrableOn g s)
    (hL : Tendsto (fun m => ∫ x in s, ‖F m x - g x‖) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, F m x * v x) atTop (𝓝 (∫ x, g x * v x)) := by
  let C := SchwartzMap.seminorm ℂ 0 0 v
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa using hL.const_mul C)
  intro m
  have he (u : Rn n → ℂ) : (∫ x, u x * v x) = ∫ x in s, u x * v x := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
  rw [he, he]
  have hi (u : Rn n → ℂ) (hu : IntegrableOn u s) : IntegrableOn (fun x => u x * v x) s := by
    apply (hu.norm.const_mul C).mono'
    · exact hu.aestronglyMeasurable.mul v.continuous.aestronglyMeasurable
    · exact ae_of_all _ fun x => by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ v x) (norm_nonneg _)
  rw [← integral_sub (hi _ (hFi m)) (hi _ hgi)]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ((Integrable.norm ((hFi m).sub hgi)).const_mul C)
  filter_upwards [] with x
  rw [← sub_mul, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ v x) (norm_nonneg _)

lemma reverse_imp (F : ℝ → Rn n → ℂ) (U : TemperedDistribution (Rn n) ℂ)
    (hF : ∀ R > 0, Continuous (F R))
    (hweak : ∀ v : SchwartzMap (Rn n) ℂ, Tendsto (fun R : ℝ => ∫ x, F R x * v x) atTop (𝓝 (U v)))
    (hc : ∀ (a : Rn n) (r : ℝ), 0 < r → ∀ ε : ℝ, 0 < ε →
      ∃ A : ℝ, 0 < A ∧ ∀ R S, A ≤ R → A ≤ S → (∫ ξ in Metric.ball a r, ‖F R ξ - F S ξ‖) < ε) :
    ∃ g : Rn n → ℂ, Represents g U := by
  let s (j : ℕ) := Metric.ball (0 : Rn n) ((j : ℝ) + 1)
  let G (m : ℕ) := F ((m : ℝ) + 1)
  have hmono : Monotone s := fun a b hab => Metric.ball_subset_ball (by exact_mod_cast Nat.succ_le_succ hab)
  have hsub (K : Set (Rn n)) (hK : IsCompact K) : ∃ j, K ⊆ s j := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : Rn n)
    obtain ⟨j, hj⟩ := exists_nat_gt r
    exact ⟨j, hr.trans (Metric.ball_subset_ball (by linarith))⟩
  have hi (j m : ℕ) : IntegrableOn (G m) (s j) :=
    ((hF ((m : ℝ) + 1) (by positivity)).locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall 0 _)).mono_set Metric.ball_subset_closedBall
  obtain ⟨g, hgi, hgL⟩ := local_L1_limit s (fun _ => Metric.isOpen_ball.measurableSet) hmono
    (fun x => by obtain ⟨j, hj⟩ := hsub {x} isCompact_singleton; exact ⟨j, hj (mem_singleton x)⟩) G hi (by
      intro j ε hε
      obtain ⟨A, _, hA⟩ := hc 0 ((j : ℝ) + 1) (by positivity) ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt A
      refine ⟨N, fun m l hm hl => hA _ _ ?_ ?_⟩
      · have : (N : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      · have : (N : ℝ) ≤ l := by exact_mod_cast hl
        linarith)
  refine ⟨g, locallyIntegrable_iff.mpr ?_, ?_⟩
  · intro K hK
    obtain ⟨j, hj⟩ := hsub K hK
    exact (hgi j).mono_set hj
  · intro v hcv
    obtain ⟨j, hj⟩ := hsub _ hcv
    have hw := (hweak v).comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    exact tendsto_nhds_unique hw (test_tendsto v G g (s j) hj (hi j) (hgi j) (hgL j))

noncomputable def smoothConv (K : SchwartzMap (Rn n) ℂ) (g : Rn n → ℂ) (x : Rn n) : ℂ :=
  ∫ y, g y * K (x - y)

lemma smoothConv_integrand (K : SchwartzMap (Rn n) ℂ) {g : Rn n → ℂ} (hg : Integrable g) (x : Rn n) :
    Integrable (fun y => g y * K (x - y)) := by
  let C := SchwartzMap.seminorm ℂ 0 0 K
  refine (hg.norm.const_mul C).mono' (hg.aestronglyMeasurable.mul (K.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
  exact ae_of_all _ fun y => by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ K (x-y)) (norm_nonneg _)

lemma smoothConv_sub (K : SchwartzMap (Rn n) ℂ) {f g : Rn n → ℂ} (hf : Integrable f) (hg : Integrable g) (x : Rn n) :
    smoothConv K f x - smoothConv K g x = smoothConv K (f-g) x := by
  rw [smoothConv, smoothConv, smoothConv, ← integral_sub (smoothConv_integrand K hf x) (smoothConv_integrand K hg x)]
  apply integral_congr_ae
  exact ae_of_all _ fun y => (sub_mul ..).symm

lemma smoothConv_integrable (K : SchwartzMap (Rn n) ℂ) {g : Rn n → ℂ} (hg : Integrable g) :
    Integrable (smoothConv K g) :=
  hg.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) K.integrable

lemma smoothConv_bound (K : SchwartzMap (Rn n) ℂ) {g : Rn n → ℂ} (hg : Integrable g) :
    (∫ x, ‖smoothConv K g x‖) ≤ (∫ x, ‖g x‖) * (∫ x, ‖K x‖) := by
  let H := MeasureTheory.convolution (fun x => ‖g x‖) (fun x => ‖K x‖) (ContinuousLinearMap.mul ℝ ℝ) volume
  have hi : Integrable H := hg.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) K.integrable.norm
  have he : (∫ x, H x) = (∫ x, ‖g x‖) * (∫ x, ‖K x‖) :=
    integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hg.norm K.integrable.norm
  rw [← he]
  apply integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) hi
  exact ae_of_all _ fun x => by
    change ‖∫ y, g y * K (x-y)‖ ≤ ∫ y, ‖g y‖ * ‖K (x-y)‖
    simpa only [norm_mul] using (norm_integral_le_integral_norm (fun y => g y * K (x-y)))

lemma smoothConv_smooth_error (K h : SchwartzMap (Rn n) ℂ) (hK : (∫ y, K y) = 1) (x : Rn n) :
    ‖smoothConv K h x - h x‖ ≤ (SchwartzMap.seminorm ℂ 0 1 h) * (∫ y, ‖y‖ * ‖K y‖) := by
  have he : h x = ∫ y, h x * K (x-y) := by
    rw [integral_const_mul, integral_sub_left_eq_self _ volume x, hK, mul_one]
  have hi : Integrable (fun y => h x * K (x-y)) :=
    ((integrable_comp_sub_left (⇑K) x).2 K.integrable).const_mul _
  rw [smoothConv, he, ← integral_sub (smoothConv_integrand K h.integrable x) hi]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul, ← integral_sub_left_eq_self (fun y => (SchwartzMap.seminorm ℂ 0 1 h) * (‖y‖ * ‖K y‖)) volume x]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
  · have hm : Integrable (fun y => ‖y‖ * ‖K y‖) := by simpa [pow_one] using K.integrable_pow_mul volume 1
    exact (integrable_comp_sub_left (fun y => (SchwartzMap.seminorm ℂ 0 1 h) * (‖y‖ * ‖K y‖)) x).2 (hm.const_mul _)
  · exact ae_of_all _ fun y => by
      dsimp only
      rw [← sub_mul, norm_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hL := lipschitzWith_of_nnnorm_fderiv_le (C := ⟨SchwartzMap.seminorm ℂ 0 1 h, apply_nonneg _ _⟩)
        h.differentiable (fun y => by
          change ‖fderiv ℝ (⇑h) y‖ ≤ _
          simpa [norm_iteratedFDeriv_one] using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ h 1 y)
      have hle := hL.norm_sub_le y x
      rw [norm_sub_rev y x] at hle
      exact hle

lemma scaled_moment (K V : SchwartzMap (Rn n) ℂ) {R : ℝ} (hR : 0 < R)
    (hV : ∀ y, V y = R ^ Module.finrank ℝ (Rn n) • K (R • y)) :
      (∫ y, ‖V y‖) = (∫ y, ‖K y‖) ∧
      (∫ y, ‖y‖ * ‖V y‖) = R⁻¹ * (∫ y, ‖y‖ * ‖K y‖) := by
  let d := Module.finrank ℝ (Rn n)
  have hp : R ^ d ≠ 0 := pow_ne_zero _ hR.ne'
  have e (y : Rn n) : ‖V (R⁻¹ • y)‖ = R ^ d * ‖K y‖ := by
    rw [hV, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hR _)]
  have hh := Measure.integral_comp_inv_smul_of_nonneg volume (fun y => ‖V y‖) hR.le
  simp_rw [e, integral_const_mul, smul_eq_mul] at hh
  constructor
  · exact (mul_left_cancel₀ hp hh).symm
  · have hh := Measure.integral_comp_inv_smul_of_nonneg volume (fun y => ‖y‖ * ‖V y‖) hR.le
    change (∫ y : Rn n, ‖R⁻¹ • y‖ * ‖V (R⁻¹ • y)‖) = R ^ d * _ at hh
    simp_rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)] at hh
    have ht : (fun y : Rn n => R⁻¹ * ‖y‖ * (R ^ d * ‖K y‖)) =
        fun y => R ^ d * (R⁻¹ * (‖y‖ * ‖K y‖)) := by funext y; ring
    rw [ht, integral_const_mul, integral_const_mul] at hh
    exact (mul_left_cancel₀ hp hh).symm

lemma L1_dense_schwartz {g : Rn n → ℂ} (hg : Integrable g) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : SchwartzMap (Rn n) ℂ, (∫ x, ‖g x - h x‖) < ε := by
  have hmem := memLp_one_iff_integrable.mpr hg
  have hd := SchwartzMap.denseRange_toLpCLM (E := Rn n) (F := ℂ) (μ := volume) (p := 1) (by simp)
  obtain ⟨h, hh⟩ := Metric.mem_closure_iff.mp (hd (hmem.toLp g)) ε hε
  obtain ⟨v, rfl⟩ := hh.1
  refine ⟨v, ?_⟩
  rw [← distL1_fun hmem (v.memLp _ _)]
  exact hh.2

lemma normInt_triangle {μ : Measure (Rn n)} {u v w : Rn n → ℂ}
    (hu : Integrable u μ) (hv : Integrable v μ) (hw : Integrable w μ) :
    (∫ x, ‖u x - w x‖ ∂μ) ≤ (∫ x, ‖u x - v x‖ ∂μ) + (∫ x, ‖v x - w x‖ ∂μ) := by
  change _ ≤ (∫ x, ‖(u-v) x‖ ∂μ) + (∫ x, ‖(v-w) x‖ ∂μ)
  rw [← integral_add (hu.sub hv).norm (hv.sub hw).norm]
  apply integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) ((hu.sub hv).norm.add (hv.sub hw).norm)
  exact ae_of_all _ fun x => norm_sub_le_norm_sub_add_norm_sub _ _ _

lemma normInt_le_const {μ : Measure (Rn n)} [IsFiniteMeasure μ] {u v : Rn n → ℂ} {c : ℝ}
    (h : ∀ᵐ x ∂μ, ‖u x - v x‖ ≤ c) : (∫ x, ‖u x - v x‖ ∂μ) ≤ (μ univ).toReal * c := by
  change _ ≤ μ.real univ • c
  rw [← integral_const]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _) h

set_option maxHeartbeats 1000000 in
lemma approx_L1 (χ : SchwartzMap (Rn n) ℂ) (hχ : χ 0 = 1)
    (g : Rn n → ℂ) (hg : Integrable g) (s : Set (Rn n)) (hm : volume s < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, (∫ x in s, ‖smoothConv (𝓕 (dil χ R⁻¹)) g x - g x‖) < ε := by
  let K : SchwartzMap (Rn n) ℂ := 𝓕 χ
  let KR (R : ℝ) : SchwartzMap (Rn n) ℂ := 𝓕 (dil χ R⁻¹)
  let M := ∫ x, ‖K x‖
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  obtain ⟨h, hh⟩ := L1_dense_schwartz hg (ε := ε / (4 * (M + 1))) (by positivity)
  let Q := SchwartzMap.seminorm ℂ 0 1 h * (∫ y, ‖y‖ * ‖K y‖)
  let : IsFiniteMeasure ((volume : Measure (Rn n)).restrict s) := ⟨by simpa using hm⟩
  have ht : Tendsto (fun R : ℝ => ((volume s).toReal * Q) * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul ((volume s).toReal * Q)
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))] with R hR hRε
  change (∫ x in s, ‖smoothConv (KR R) g x - g x‖) < ε
  change ((volume s).toReal * Q) * R⁻¹ < ε / 4 at hRε
  have hMom := scaled_moment K (KR R) hR (scaled_fourier χ hR)
  have hmass : (∫ x, KR R x) = 1 := by
    dsimp only [KR]
    rw [fourier_mass, dil_apply χ (inv_ne_zero hR.ne'), smul_zero, hχ]
  have hi := smoothConv_integrable (KR R) hg
  have hi' := smoothConv_integrable (KR R) h.integrable
  have hdiff : (∫ x in s, ‖smoothConv (KR R) g x - smoothConv (KR R) h x‖) ≤ (∫ x, ‖g x - h x‖) * M := by
    simp_rw [smoothConv_sub (KR R) hg h.integrable]
    refine (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => norm_nonneg _)
      (smoothConv_integrable (KR R) (hg.sub h.integrable)).norm).trans ?_
    simpa only [hMom.1, Pi.sub_apply, M] using smoothConv_bound (KR R) (hg.sub h.integrable)
  have hlocal : (∫ x in s, ‖h x - g x‖) ≤ ∫ x, ‖g x - h x‖ := by
    simp_rw [norm_sub_rev (h _)]
    exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => norm_nonneg _) (hg.sub h.integrable).norm
  have herr : (∫ x in s, ‖smoothConv (KR R) h x - h x‖) ≤ ((volume s).toReal * Q) * R⁻¹ := by
    have hb := normInt_le_const (μ := volume.restrict s) (u := smoothConv (KR R) h) (v := h)
      (c := Q * R⁻¹) (ae_of_all _ fun x => by
      refine (smoothConv_smooth_error (KR R) h hmass x).trans_eq ?_
      rw [hMom.2]
      dsimp [Q]
      ring)
    simpa only [Measure.restrict_apply_univ, mul_assoc] using hb
  have hsplit := normInt_triangle (μ := volume.restrict s) (u := smoothConv (KR R) g)
    (v := smoothConv (KR R) h) (w := g) hi.restrict hi'.restrict hg.restrict
  have hsplit' := normInt_triangle (μ := volume.restrict s) (u := smoothConv (KR R) h)
    (v := ⇑h) (w := g) hi'.restrict h.integrable.restrict hg.restrict
  have hq : (∫ x, ‖g x - h x‖) * M + (∫ x, ‖g x - h x‖) < ε / 4 := by
    have he := (lt_div_iff₀ (show 0 < 4 * (M + 1) by positivity)).mp hh
    linarith only [he]
  linarith only [hsplit, hsplit', hdiff, herr, hlocal, hq, hRε, hε]

set_option maxHeartbeats 1000000 in
lemma forward_imp {f g : Rn n → ℂ} {T : TemperedDistribution (Rn n) ℂ} (hf : Represents f T)
    (hg : Represents g (𝓕 T)) (χ : SchwartzMap (Rn n) ℂ) (hc : HasCompactSupport (⇑χ))
    {δ : ℝ} (hδ : 0 < δ) (he : ∀ x, ‖x‖ < δ → χ x = 1)
    (F : ℝ → Rn n → ℂ) (hFdef : ∀ R, F R = 𝓕 (fun x => χ (R⁻¹ • x) * f x))
    (hF : ∀ R > 0, Continuous (F R)) (a : Rn n) (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ R S, A ≤ R → A ≤ S → (∫ ξ in Metric.ball a r, ‖F R ξ - F S ξ‖) < ε := by
  let b := ‖a‖ + r
  let u := dil χ (δ / (2*b+2))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hp : 0 < δ / (2*b+2) := by positivity
  have hu : ∀ x, ‖x‖ < 2*b+2 → u x = 1 := by
    intro x hx
    dsimp only [u]
    rw [dil_apply χ hp.ne']
    apply he
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left hx hδ
  have huc := dil_compact χ hc (δ / (2*b+2))
  let g₀ (x : Rn n) := u x * g x
  have hg₀ : Integrable g₀ := hg.1.integrable_smul_left_of_hasCompactSupport u.continuous huc
  let s := Metric.ball a r
  have hfin : volume s < ⊤ := measure_ball_lt_top
  let : IsFiniteMeasure ((volume : Measure (Rn n)).restrict s) := ⟨by simpa using hfin⟩
  have hsa : ∀ ξ ∈ s, ‖ξ‖ ≤ b := by
    intro ξ hξ
    have hh : ‖ξ-a‖ < r := by simpa [s, Metric.mem_ball, dist_eq_norm] using hξ
    dsimp [b]
    linarith [norm_le_norm_sub_add ξ a]
  have hnorm : 0 ≤ (volume s).toReal := ENNReal.toReal_nonneg
  let η := (ε / 4) / ((volume s).toReal + 1)
  have hη : 0 < η := by positivity
  have hχ : χ 0 = 1 := he 0 (by simpa using hδ)
  have happ := approx_L1 χ hχ g₀ hg₀ s hfin (show 0 < ε/4 by positivity)
  have hUF := uniform_error u χ (𝓕 T) hb hu hη
  have hgood : ∀ᶠ R : ℝ in atTop, 0 < R ∧ (∫ x in s, ‖F R x - g₀ x‖) < ε / 2 := by
    filter_upwards [happ, hUF, eventually_gt_atTop (0 : ℝ)] with R hRapp hRUF hR
    refine ⟨hR, ?_⟩
    let KR : SchwartzMap (Rn n) ℂ := 𝓕 (dil χ R⁻¹)
    have hFR : IntegrableOn (F R) s := ((hF R hR).locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall a r)).mono_set Metric.ball_subset_closedBall
    have herror (ξ : Rn n) (hξ : ξ ∈ s) : ‖F R ξ - smoothConv KR g₀ ξ‖ ≤ η := by
      have hcut : F R ξ = (𝓕 T) (kernel KR ξ) := by
        rw [hFdef]
        simpa only [KR, dil_apply χ (inv_ne_zero hR.ne')] using cutoff_eval hf (dil χ R⁻¹) (dil_compact χ hc R⁻¹) ξ
      have hprod : (𝓕 T) (prodTest u (kernel KR ξ)) = smoothConv KR g₀ ξ := by
        rw [hg.2 _ (by rw [prodTest_coe]; exact huc.mul_right), smoothConv]
        congr 1
        funext x
        rw [prodTest_coe, Pi.mul_apply, kernel_apply]
        dsimp [g₀]
        ring
      rw [hcut, ← hprod, ← map_sub]
      exact (hRUF ξ (hsa ξ hξ)).le
    have hnormerr : (∫ x in s, ‖F R x - smoothConv KR g₀ x‖) ≤ (volume s).toReal * η := by
      have hh := normInt_le_const (μ := volume.restrict s) (u := F R) (v := smoothConv KR g₀)
        (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet herror)
      simpa only [Measure.restrict_apply_univ] using hh
    have hη' : (volume s).toReal * η ≤ ε/4 := by
      dsimp only [η]
      rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < (volume s).toReal + 1)]
      nlinarith only [hε]
    have htri := normInt_triangle (μ := volume.restrict s) (u := F R) (v := smoothConv KR g₀) (w := g₀)
      hFR (smoothConv_integrable KR hg₀).restrict hg₀.restrict
    change (∫ x in s, ‖smoothConv KR g₀ x - g₀ x‖) < ε/4 at hRapp
    linarith only [htri, hnormerr, hη', hRapp]
  obtain ⟨A, hA⟩ := eventually_atTop.mp hgood
  refine ⟨max A 1, by positivity, fun R S hR hS => ?_⟩
  obtain ⟨hRp, hRε⟩ := hA R ((le_max_left _ _).trans hR)
  obtain ⟨hSp, hSε⟩ := hA S ((le_max_left _ _).trans hS)
  have hI (R : ℝ) (hR : 0 < R) : IntegrableOn (F R) s :=
    ((hF R hR).locallyIntegrable.integrableOn_isCompact (isCompact_closedBall a r)).mono_set Metric.ball_subset_closedBall
  have ht := normInt_triangle (μ := volume.restrict s) (u := F R) (v := g₀) (w := F S) (hI R hRp) hg₀.restrict (hI S hSp)
  simp_rw [norm_sub_rev (g₀ _)] at ht
  linarith only [ht, hRε, hSε]

end OMA

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_413890.main := by
  intro n f T χ hf hc hχ
  dsimp only
  obtain ⟨δ, hδ, hχ⟩ := hχ
  have he : ∀ x, ‖x‖ < δ → χ x = 1 := fun x hx => hχ x (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  let F (R : ℝ) : OMA.S_mo_413890.Rn n → ℂ := 𝓕 (fun x => χ (R⁻¹ • x) * f x)
  have hF (R : ℝ) (hR : 0 < R) : Continuous (F R) := by
    let g : OMA.S_mo_413890.Rn n → ℂ := fun x => χ (R⁻¹ • x) * f x
    have hi := memLp_one_iff_integrable.mpr (OMA.cutoff_integrable hf.1 χ hc hR.ne')
    rw [show F R = ⇑(Real.Lp.fourierTransform (hi.toLp g)) by
      funext x
      rw [Real.Lp.coe_fourierTransform]
      exact (Real.fourier_congr_ae hi.coeFn_toLp x).symm]
    exact (Real.Lp.fourierTransform (hi.toLp g)).continuous
  constructor
  · rintro ⟨g, hg⟩
    exact OMA.forward_imp hf hg χ hc hδ he F (fun _ => rfl) hF
  · exact OMA.reverse_imp F (𝓕 T) hF (OMA.weak_limit hf χ hc hδ he)
