import OMAStatements.S_mo_369287

open OMA.S_mo_369287 Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Frobenius BigOperators ENNReal

namespace OMA

lemma prodBound {ι : Type} [Fintype ι] (d : ι → ℝ) (hd : ∀ j, 0 < d j) (r : ℝ) (hr : 0 < r)
    (h : ∑ j, d j ≤ Fintype.card ι * r) :
    (∏ j, d j) ≤ r ^ Fintype.card ι ∧ ((∏ j, d j) = r ^ Fintype.card ι → ∀ j, d j = r) := by
  classical
  let a : ι → ℝ := fun j => d j / r
  have ha j : 0 < a j := div_pos (hd j) hr
  have hsum : ∑ j, (a j - 1) ≤ 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, a, ← Finset.sum_div]
    exact sub_nonpos.mpr ((div_le_iff₀ hr).mpr h)
  have hf j : Real.log (a j) ≤ a j - 1 := Real.log_le_sub_one_of_pos (ha j)
  have hlog : Real.log (∏ j, a j) ≤ 0 := by
    rw [Real.log_prod (fun j _ => (ha j).ne')]
    exact (Finset.sum_le_sum (fun j _ => hf j)).trans hsum
  have hpa : 0 < ∏ j, a j := Finset.prod_pos fun j _ => ha j
  have hpa' : (∏ j, a j) = (∏ j, d j) / r ^ Fintype.card ι := by
    simp only [a, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  constructor
  · have hh := (Real.log_nonpos_iff hpa.le).mp hlog
    rwa [hpa', div_le_iff₀ (pow_pos hr _), one_mul] at hh
  · intro he j
    have hp : (∏ j, a j) = 1 := by rw [hpa', he, div_self (pow_pos hr _).ne']
    have hlg : (∑ j, Real.log (a j)) = 0 := by
      rw [← Real.log_prod (fun j _ => (ha j).ne'), hp, Real.log_one]
    by_contra hj
    have hlt := Real.log_lt_sub_one_of_pos (ha j) (by simpa [a, div_eq_iff hr.ne'] using hj)
    have hs : (∑ j, Real.log (a j)) < ∑ j, (a j - 1) :=
      Finset.sum_lt_sum (fun j _ => hf j) ⟨j, Finset.mem_univ j, hlt⟩
    linarith

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι]

lemma centerZero (u : ι → E) (h₀ : ∀ x, ∑ i, inner ℝ (u i) x = 0)
    (h₁ : ∀ x, ∑ i, (inner ℝ (u i) x)^2 = ‖x‖^2)
    (c : E) (hc : ∀ i, inner ℝ (u i) c ≤ 0) : c = 0 := by
  classical
  have hc' : ∀ i, inner ℝ (u i) c = 0 := by
    intro i
    by_contra hi
    have hh : ∑ j, inner ℝ (u j) c < ∑ j, (0 : ℝ) :=
      Finset.sum_lt_sum (fun j _ => hc j) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hc i) hi⟩
    simp [h₀] at hh
  simpa [hc', eq_comm] using h₁ c

variable [FiniteDimensional ℝ E]
open Finset

lemma frameDet (u : ι → E) (h₀ : ∀ x, ∑ i, inner ℝ (u i) x = 0)
    (h₁ : ∀ x, ∑ i, (inner ℝ (u i) x)^2 = ‖x‖^2)
    (L : E ≃ₗ[ℝ] E) (c : E) (r k : ℝ) (hr : 0 < r) (hk : 0 < k)
    (hn : ∀ i, ‖u i‖ = k)
    (h : ∀ i, inner ℝ (u i) c + ‖L.toLinearMap.adjoint (u i)‖ ≤ r * k) :
    |L.toLinearMap.det| ≤ r ^ Module.finrank ℝ E ∧
    (|L.toLinearMap.det| = r ^ Module.finrank ℝ E → c = 0 ∧ ∀ x, ‖L x‖ = r * ‖x‖) := by
  classical
  let A := L.toLinearMap
  let T := A.comp A.adjoint
  have hT : T.IsPositive := A.isPositive_self_comp_adjoint
  let n := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin n) ℝ E := hT.isSymmetric.eigenvectorBasis rfl
  let e : Fin n → ℝ := hT.isSymmetric.eigenvalues rfl
  let d := fun j => Real.sqrt (e j)
  have hTb j : T (b j) = e j • b j := hT.isSymmetric.apply_eigenvectorBasis _ j
  have hquad (x : E) : inner ℝ x (T x) = ‖A.adjoint x‖ ^ 2 := by
    change inner ℝ x (A (A.adjoint x)) = _
    rw [← LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  have hpos j : 0 < e j := by
    have hz : 0 ≤ e j := hT.nonneg_eigenvalues _ j
    apply lt_of_le_of_ne hz
    intro hh
    have he := hquad (b j)
    rw [hTb, ← hh, zero_smul, inner_zero_right] at he
    have hj : A.adjoint (b j) = 0 := by simpa using he.symm
    have hh' := LinearMap.adjoint_inner_left A (L.symm (b j)) (b j)
    change inner ℝ (A.adjoint (b j)) (L.symm (b j)) = inner ℝ (b j) (L (L.symm (b j))) at hh'
    rw [L.apply_symm_apply, hj, inner_zero_left, real_inner_self_eq_norm_sq, b.norm_eq_one] at hh'
    norm_num at hh'
  have hd j : 0 < d j := Real.sqrt_pos_of_pos (hpos j)
  have hd2 j : (d j)^2 = e j := Real.sq_sqrt (hpos j).le
  have hb0 (x : E) : (∑ j, inner ℝ (b j) x • b j) = x := by
    simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr x
  have hb1 (x : E) : (∑ j, (inner ℝ (b j) x)^2) = ‖x‖^2 := by
    simpa only [real_inner_comm x, ← pow_two, real_inner_self_eq_norm_sq] using b.sum_inner_mul_inner x x
  have hb2 (x : E) : (∑ j, e j * (inner ℝ (b j) x)^2) = ‖A.adjoint x‖^2 := by
    rw [← hquad]
    calc
      _ = ∑ j, inner ℝ x (T ((inner ℝ (b j) x) • b j)) := by
        apply Fintype.sum_congr
        intro j
        rw [map_smul, hTb, real_inner_smul_right, real_inner_smul_right, real_inner_comm x]
        ring
      _ = _ := by rw [← inner_sum, ← map_sum, hb0]
  have hCS (x : E) : (∑ j, d j * (inner ℝ (b j) x)^2) ≤ ‖x‖ * ‖A.adjoint x‖ := by
    have he j : inner ℝ (b j) x * (d j * inner ℝ (b j) x) = d j * (inner ℝ (b j) x)^2 := by ring
    have hh := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => inner ℝ (b j) x) (fun j => d j * inner ℝ (b j) x)
    simp only [he, mul_pow, hd2, hb1, hb2] at hh
    exact (sq_le_sq₀ (sum_nonneg fun j _ => mul_nonneg (hd j).le (sq_nonneg _)) (by positivity)).mp (by
      simpa only [mul_pow] using hh)
  have hrow j : (∑ i, (inner ℝ (b j) (u i))^2) = 1 := by
    calc
      _ = ∑ i, (inner ℝ (u i) (b j))^2 := by
        apply Fintype.sum_congr
        intro i
        rw [real_inner_comm (u i) (b j)]
      _ = _ := by rw [h₁, b.norm_eq_one, one_pow]
  have hsum : ∑ j, d j ≤ n * r := by
    have hu : ∑ i, ‖u i‖^2 = n := calc
      _ = ∑ i, ∑ j, (inner ℝ (b j) (u i))^2 := Fintype.sum_congr _ _ (fun i => (hb1 (u i)).symm)
      _ = ∑ j, ∑ i, (inner ℝ (b j) (u i))^2 := sum_comm
      _ = _ := by simp [hrow]
    calc
      _ = ∑ i, ∑ j, d j * (inner ℝ (b j) (u i))^2 := by
        rw [sum_comm]
        symm
        apply Fintype.sum_congr
        intro j
        rw [← mul_sum, hrow, mul_one]
      _ ≤ ∑ i, (k * inner ℝ (u i) c + ‖u i‖ * ‖A.adjoint (u i)‖) := by
        rw [sum_add_distrib, ← mul_sum, h₀, mul_zero, zero_add]
        exact sum_le_sum fun i _ => hCS (u i)
      _ ≤ r * ∑ i, ‖u i‖^2 := by
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        have hi := mul_le_mul_of_nonneg_left (h i) hk.le
        rw [hn]
        linarith only [hi, show k * (r * k) = r * k^2 by ring, mul_add k (inner ℝ (u i) c) ‖A.adjoint (u i)‖]
      _ = _ := by rw [hu, mul_comm]
  have hadj : A.adjoint.det = A.det := by
    have ht (M : Matrix (Fin n) (Fin n) ℝ) : M.conjTranspose = M.transpose := by ext; rfl
    rw [← LinearMap.det_toMatrix b.toBasis A.adjoint, ← LinearMap.det_toMatrix b.toBasis A,
      LinearMap.toMatrix_adjoint, ht, Matrix.det_transpose]
  have hdet : |A.det| = ∏ j, d j := by
    have hh := hT.isSymmetric.det_eq_prod_eigenvalues (rfl : Module.finrank ℝ E = n)
    change T.det = ∏ j, e j at hh
    have hp : (∏ j, d j)^2 = |A.det|^2 := by
      rw [← prod_pow, ← abs_pow, abs_of_nonneg (sq_nonneg _)]
      simp only [T, LinearMap.det_comp, hadj] at hh
      simp only [hd2, ← hh, pow_two]
    exact ((sq_le_sq₀ (abs_nonneg _) (prod_nonneg fun j _ => (hd j).le)).mp hp.ge).antisymm
      ((sq_le_sq₀ (prod_nonneg fun j _ => (hd j).le) (abs_nonneg _)).mp hp.le)
  change |A.det| ≤ _ ∧ (|A.det| = _ → _)
  rw [hdet]
  obtain ⟨hpa, hp⟩ := prodBound d hd r hr (by simpa using hsum)
  refine ⟨by simpa using hpa, fun he => ?_⟩
  have hdi := hp (by simpa using he)
  have he' j : e j = r^2 := by rw [← hd2, hdi]
  have hTx (x : E) : T x = r^2 • x := by
    calc
      T x = T (∑ j, (inner ℝ (b j) x) • b j) := by rw [hb0]
      _ = ∑ j, r^2 • ((inner ℝ (b j) x) • b j) := by
        simp only [map_sum, map_smul, hTb, he', smul_comm (r^2 : ℝ)]
      _ = _ := by rw [← smul_sum, hb0]
  have hnorm (x : E) : ‖A.adjoint x‖ = r * ‖x‖ := by
    have hh := hquad x
    rw [hTx, real_inner_smul_right, real_inner_self_eq_norm_sq, ← mul_pow] at hh
    exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hh.ge)
      ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hh.le)
  refine ⟨centerZero u h₀ h₁ c (fun i => ?_), fun x => ?_⟩
  · have hh := h i
    change _ + ‖A.adjoint (u i)‖ ≤ _ at hh
    rw [hnorm, hn] at hh
    linarith only [hh]
  · have hAx : A.adjoint (A x) = r^2 • x := L.injective (by
      change T (A x) = A (r^2 • x)
      rw [hTx, map_smul])
    have hh := hnorm (A x)
    rw [hAx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hh
    change ‖A x‖ = r * ‖x‖
    apply mul_left_cancel₀ hr.ne'
    linear_combination -hh

end

section

variable {E : Type} [NormedAddCommGroup E]

noncomputable def kindBall (closed : Bool) (c : E) (r : ℝ) : Set E :=
  if closed then Metric.closedBall c r else Metric.ball c r

lemma openSubsetKind (closed : Bool) (c : E) (r : ℝ) : Metric.ball c r ⊆ kindBall closed c r := by
  cases closed <;> simp [kindBall, Metric.ball_subset_closedBall]

lemma kindSubsetClosed (closed : Bool) (c : E) (r : ℝ) : kindBall closed c r ⊆ Metric.closedBall c r := by
  cases closed <;> simp [kindBall, Metric.ball_subset_closedBall]

variable [NormedSpace ℝ E]

lemma affApply (f : E ≃ᵃ[ℝ] E) (x : E) : f x = f.linear x + f 0 := by
  simpa using f.map_vadd (0 : E) x

noncomputable def scaleAff (c : E) (r : ℝ) (hr : 0 < r) : E ≃ᵃ[ℝ] E :=
  (LinearEquiv.smulOfNeZero ℝ E r hr.ne').toAffineEquiv.trans (AffineEquiv.vaddConst ℝ c)

lemma scaleAffApply (c : E) (r : ℝ) (hr : 0 < r) (x : E) : scaleAff c r hr x = r • x + c := rfl

lemma scaleAffLin (c : E) (r : ℝ) (hr : 0 < r) : (scaleAff c r hr).linear.toLinearMap = r • LinearMap.id := by
  ext x
  rfl

lemma scaleAffDet (c : E) (r : ℝ) (hr : 0 < r) :
    (scaleAff c r hr).linear.toLinearMap.det = r ^ Module.finrank ℝ E := by
  rw [scaleAffLin, LinearMap.det_smul, LinearMap.det_id, mul_one]

lemma imageBall (f : E ≃ᵃ[ℝ] E) (c : E) (r : ℝ) (hr : 0 < r) (hc : f 0 = c)
    (h : ∀ x, ‖f.linear x‖ = r * ‖x‖) (b : Bool) :
    f '' kindBall b 0 1 = kindBall b c r := by
  have hd x : dist (f x) c = r * ‖x‖ := by
    rw [affApply, hc, dist_eq_norm, add_sub_cancel_right, h]
  ext y
  obtain ⟨x, rfl⟩ := f.surjective y
  have he : f x ∈ f '' kindBall b 0 1 ↔ x ∈ kindBall b 0 1 :=
    ⟨fun ⟨z,hz,hzx⟩ => f.injective hzx ▸ hz, fun hh => ⟨x, hh, rfl⟩⟩
  rw [he]
  cases b
  · simp only [kindBall, Bool.false_eq_true, if_false, Metric.mem_ball, dist_zero_right, hd]
    simpa only [mul_one] using (mul_lt_mul_iff_right₀ hr : r * ‖x‖ < r * 1 ↔ ‖x‖ < 1).symm
  · simp only [kindBall, if_true, Metric.mem_closedBall, dist_zero_right, hd]
    simpa only [mul_one] using (mul_le_mul_iff_right₀ hr : r * ‖x‖ ≤ r * 1 ↔ ‖x‖ ≤ 1).symm

lemma imageScale (c : E) (r : ℝ) (hr : 0 < r) (b : Bool) :
    scaleAff c r hr '' kindBall b 0 1 = kindBall b c r := by
  apply imageBall _ c r hr (by simp [scaleAffApply])
  intro x
  change ‖r • x‖ = _
  simp [norm_smul, abs_of_pos hr]

end

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma boundAff (f : E ≃ᵃ[ℝ] E) (u : E) (R : ℝ)
    (h : ∀ x ∈ Metric.ball (0 : E) 1, inner ℝ u (f x) ≤ R) :
    inner ℝ u (f 0) + ‖f.linear.toLinearMap.adjoint u‖ ≤ R := by
  have hcont : Continuous (fun x => inner ℝ u (f x)) := by
    have he : (fun x : E => f x) = fun x => f.linear.toLinearMap x + f 0 := funext (affApply f)
    have hc : Continuous (fun x : E => f.linear.toLinearMap x + f 0) :=
      f.linear.toLinearMap.continuous_of_finiteDimensional.add continuous_const
    change Continuous (fun x => inner ℝ u ((fun y => f y) x))
    rw [he]
    exact continuous_const.inner hc
  have hcl := closure_minimal (show Metric.ball (0 : E) 1 ⊆ {x | inner ℝ u (f x) ≤ R} from h)
    (isClosed_le hcont continuous_const)
  rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)] at hcl
  let w := f.linear.toLinearMap.adjoint u
  by_cases hw : w = 0
  · change _ + ‖w‖ ≤ R
    simpa [hw] using h 0 (Metric.mem_ball_self zero_lt_one)
  · let y : E := ‖w‖⁻¹ • w
    have hwy : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hyn : ‖y‖ = 1 := by simp [y, norm_smul, hwy]
    have hy := hcl (show y ∈ Metric.closedBall 0 1 by simp [Metric.mem_closedBall, hyn])
    change inner ℝ u (f y) ≤ R at hy
    have hy' : inner ℝ u (f y) = inner ℝ u (f 0) + ‖w‖ := by
      rw [affApply f y, inner_add_right]
      change inner ℝ u (f.linear.toLinearMap y) + _ = _
      rw [← LinearMap.adjoint_inner_left]
      change inner ℝ w (‖w‖⁻¹ • w) + _ = _
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
      ring
    exact hy' ▸ hy

end

section

variable (𝕜 : Type) [RCLike 𝕜] [StarModule ℝ 𝕜]

noncomputable instance : FiniteDimensional ℝ (Directions 𝕜) := by
  letI : FiniteDimensional ℝ 𝕜 := FiniteDimensional.rclike_to_real
  let e : Directions 𝕜 →ₗ[ℝ] (Index → Index → 𝕜) :=
    { toFun := fun x i j => x.val i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective e (fun x y h => Subtype.ext (funext fun i => funext fun j => congrFun (congrFun h i) j))

noncomputable def coords : Directions 𝕜 ≃ₗ[ℝ] (Fin (Module.finrank ℝ (Directions 𝕜)) → ℝ) :=
  (Module.finBasis ℝ (Directions 𝕜)).equivFun

lemma relVol (S : Set (Directions 𝕜)) : relativeVolume 𝕜 S = volume (coords 𝕜 '' S) := rfl

lemma volumeAdd {ι : Type} [Fintype ι] (c : ι → ℝ) (S : Set (ι → ℝ)) :
    volume ((fun x => c + x) '' S) = volume S := by
  let e : (ι → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.addLeft c
  have h : Measure.map e volume = volume := map_add_left_eq_self volume c
  change volume (e '' S) = volume S
  calc
    _ = Measure.map e volume (e '' S) := by rw [h]
    _ = _ := by rw [MeasurableEquiv.map_apply, e.preimage_image]

lemma volAffine (f : Directions 𝕜 ≃ᵃ[ℝ] Directions 𝕜) (S : Set (Directions 𝕜)) :
    relativeVolume 𝕜 (f '' S) = ENNReal.ofReal |f.linear.toLinearMap.det| * relativeVolume 𝕜 S := by
  let e := coords 𝕜
  let L := e.toLinearMap.comp (f.linear.toLinearMap.comp e.symm.toLinearMap)
  have he : e '' (f '' S) = (fun x => e (f 0) + x) '' (L '' (e '' S)) := by
    simp only [Set.image_image]
    apply Set.image_congr
    intro x _
    change e (f x) = e (f 0) + e (f.linear (e.symm (e x)))
    rw [e.symm_apply_apply, affApply f x, map_add, add_comm]
  change volume (e '' (f '' S)) = _ * volume (e '' S)
  rw [he, volumeAdd, Measure.addHaar_image_linearMap, LinearMap.det_conj]

lemma volUnit (b : Bool) : relativeVolume 𝕜 (kindBall b 0 1) ≠ 0 ∧ relativeVolume 𝕜 (kindBall b 0 1) ≠ ⊤ := by
  rw [relVol]
  let e := (coords 𝕜).toContinuousLinearEquiv
  change volume (e '' kindBall b 0 1) ≠ 0 ∧ volume (e '' kindBall b 0 1) ≠ ⊤
  constructor
  · apply ne_of_gt
    have ho : IsOpen (e '' Metric.ball (0 : Directions 𝕜) 1) := e.isOpenMap _ Metric.isOpen_ball
    have hn : (e '' Metric.ball (0 : Directions 𝕜) 1).Nonempty :=
      (Metric.nonempty_ball.mpr zero_lt_one).image _
    exact (ho.measure_pos volume hn).trans_le (measure_mono (Set.image_mono (openSubsetKind b 0 1)))
  · exact ne_of_lt (lt_of_le_of_lt (measure_mono (Set.image_mono (kindSubsetClosed b 0 1)))
      (((isCompact_closedBall (0 : Directions 𝕜) 1).image e.continuous).measure_lt_top))

end

section

variable (𝕜 : Type) [RCLike 𝕜]

lemma normMatSq (A : Mat 𝕜) : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

noncomputable instance : InnerProductSpace ℝ (Mat 𝕜) where
  inner A B := ∑ i, ∑ j, inner ℝ (A i j) (B i j)
  norm_sq_eq_re_inner A := by simp [normMatSq]
  conj_inner_symm A B := by simp only [RCLike.conj_to_real]; simp_rw [real_inner_comm]
  add_left A B C := by simp only [Matrix.add_apply, inner_add_left, Finset.sum_add_distrib]
  smul_left A B r := by simp only [Matrix.smul_apply, real_inner_smul_left, RCLike.conj_to_real, Finset.mul_sum]

lemma innerMat (A B : Mat 𝕜) : inner ℝ A B = ∑ i, ∑ j, RCLike.re (star (A i j) * B i j) := by
  change (∑ i, ∑ j, RCLike.re (B i j * star (A i j))) = _
  simp only [mul_comm (B _ _)]

lemma innerDir [StarModule ℝ 𝕜] (A B : Directions 𝕜) : inner ℝ A B = inner ℝ A.val B.val := rfl

lemma quarter : (1 / 4 : 𝕜) = RCLike.ofReal (1 / 4) := by
  simp only [map_div₀, map_one]
  norm_cast

noncomputable def eye : Mat 𝕜 := (1 / 4 : 𝕜) • 1

lemma eyeHermitian : (eye 𝕜).IsHermitian := by
  change IsHermitian ((1 / 4 : 𝕜) • (1 : Mat 𝕜))
  rw [quarter 𝕜]
  exact Matrix.isHermitian_one.smul (RCLike.conj_ofReal _)

lemma eyeTrace : (eye 𝕜).trace = 1 := by
  simp [eye, Matrix.trace_smul, Matrix.trace_one]

noncomputable def outer (v : Index → 𝕜) : Mat 𝕜 := Matrix.of fun i j => v i * star (v j)

lemma outerHermitian (v : Index → 𝕜) : (outer 𝕜 v).IsHermitian := by
  ext i j
  simp [outer, Matrix.conjTranspose_apply, mul_comm]

lemma outerTrace (v : Index → 𝕜) : (outer 𝕜 v).trace = RCLike.ofReal (∑ i, ‖v i‖ ^ 2) := by
  simp [outer, Matrix.trace, RCLike.mul_conj]

lemma eyeInner (A : Mat 𝕜) : inner ℝ (eye 𝕜) A = (1 / 4) * RCLike.re A.trace := by
  rw [innerMat]
  simp only [eye, Matrix.one_apply, quarter 𝕜, Matrix.trace, Matrix.smul_apply, smul_eq_mul,
    mul_zero, mul_one, apply_ite, star_zero, RCLike.star_def, RCLike.conj_ofReal,
    ite_mul, zero_mul, map_zero, map_sum,
    RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero, Finset.mul_sum, Matrix.diag_apply]
  simp [Finset.sum_ite_eq]

noncomputable def evalVec {𝕜 : Type} [RCLike 𝕜] (A : Mat 𝕜) (v : Index → 𝕜) :=
  ∑ i, ∑ j, RCLike.re (star (v i) * A i j * v j)

lemma outerEval (A : Mat 𝕜) (v : Index → 𝕜) : inner ℝ (outer 𝕜 v) A = evalVec A v := by
  simp only [innerMat, outer, evalVec, of_apply, star_mul, star_star]
  apply Fintype.sum_congr
  intro i
  apply Fintype.sum_congr
  intro j
  congr 1
  ring

lemma outerInner (A : Mat 𝕜) (v : Index → 𝕜) : inner ℝ (outer 𝕜 v) A =
    RCLike.re (star v ⬝ᵥ A *ᵥ v) := by
  rw [outerEval]
  simp only [evalVec, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, map_sum]
  apply Fintype.sum_congr
  intro i
  apply Fintype.sum_congr
  intro j
  congr 1
  ring

lemma normOuterSq (v : Index → 𝕜) : ‖outer 𝕜 v‖ ^ 2 = (∑ i, ‖v i‖ ^ 2) ^ 2 := by
  rw [normMatSq, pow_two]
  simp only [outer, of_apply, norm_mul, norm_star, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]

lemma normEyeSq : ‖eye 𝕜‖ ^ 2 = 1/4 := by
  rw [← real_inner_self_eq_norm_sq, eyeInner, eyeTrace, RCLike.one_re, mul_one]

noncomputable def rad : ℝ := 1 / Real.sqrt 12

lemma radPos : 0 < rad := by unfold rad; positivity

lemma radSq : rad ^ 2 = 1 / 12 := by
  rw [rad, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma shiftedNorm (v : Index → 𝕜) (t : ℝ) (ht : t = ∑ i, ‖v i‖ ^ 2) :
    rad * ‖t • eye 𝕜 - outer 𝕜 v‖ = t/4 := by
  have ht0 : 0 ≤ t := ht ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs : ‖t • eye 𝕜 - outer 𝕜 v‖ ^ 2 = (3/4) * t ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, normEyeSq,
      real_inner_smul_left, eyeInner, outerTrace, normOuterSq, ← ht, RCLike.ofReal_re]
    ring
  have he : (rad * ‖t • eye 𝕜 - outer 𝕜 v‖)^2 = (t/4)^2 := by rw [mul_pow, radSq, hs]; ring
  have ha := mul_nonneg radPos.le (norm_nonneg (t • eye 𝕜 - outer 𝕜 v))
  have hb : 0 ≤ t / 4 := by positivity
  exact le_antisymm ((sq_le_sq₀ ha hb).mp he.le) ((sq_le_sq₀ hb ha).mp he.ge)

variable [StarModule ℝ 𝕜]

lemma herm (x : Directions 𝕜) : x.val.IsHermitian := x.property.1
lemma trzero (x : Directions 𝕜) : x.val.trace = 0 := x.property.2

noncomputable def contact (v : Index → 𝕜) (hv : ∑ i, ‖v i‖ ^ 2 = 1) : Directions 𝕜 :=
  ⟨eye 𝕜 - outer 𝕜 v, (eyeHermitian 𝕜).sub (outerHermitian 𝕜 v), by
    change (eye 𝕜 - outer 𝕜 v).trace = 0
    simp [Matrix.trace_sub, eyeTrace, outerTrace, hv]⟩

lemma shiftedInner (x : Directions 𝕜) (v : Index → 𝕜) (t : ℝ) (ht : t = ∑ i, ‖v i‖ ^ 2) :
    inner ℝ (t • eye 𝕜 - outer 𝕜 v) x.val = t/4 - RCLike.re (star v ⬝ᵥ (toDensityMatrix 𝕜 x) *ᵥ v) := by
  rw [← outerInner]
  change inner ℝ (t • eye 𝕜 - outer 𝕜 v) x.val = t/4 - inner ℝ (outer 𝕜 v) (eye 𝕜 + x.val)
  rw [inner_sub_left, real_inner_smul_left, inner_add_right, eyeInner, trzero, map_zero,
      mul_zero, mul_zero, real_inner_comm (eye 𝕜) (outer 𝕜 v), eyeInner, outerTrace, ← ht, RCLike.ofReal_re]
  ring

lemma contactEval (x : Directions 𝕜) (v : Index → 𝕜) (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    inner ℝ (contact 𝕜 v hv) x = -evalVec x.val v := by
  rw [innerDir]
  change inner ℝ (eye 𝕜 - outer 𝕜 v) x.val = _
  rw [inner_sub_left, eyeInner, trzero, map_zero, mul_zero, zero_sub, outerEval]

lemma contactInner (x : Directions 𝕜) (v : Index → 𝕜) (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    inner ℝ (contact 𝕜 v hv) x = 1/4 - RCLike.re (star v ⬝ᵥ (toDensityMatrix 𝕜 x) *ᵥ v) := by
  simpa [innerDir, contact] using shiftedInner 𝕜 x v 1 hv.symm

lemma contactNorm (v : Index → 𝕜) (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    rad * ‖contact 𝕜 v hv‖ = 1/4 := by
  change rad * ‖eye 𝕜 - outer 𝕜 v‖ = _
  simpa using shiftedNorm 𝕜 v 1 hv.symm

lemma ballPosSemidef (x : Directions 𝕜) (hx : ‖x‖ ≤ rad) : (toDensityMatrix 𝕜 x).PosSemidef := by
  have hm : (toDensityMatrix 𝕜 x).IsHermitian := (eyeHermitian 𝕜).add (herm 𝕜 x)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hm, fun v => RCLike.nonneg_iff.mpr ⟨?_, hm.im_star_dotProduct_mulVec_self v⟩⟩
  let t := ∑ i, ‖v i‖ ^ 2
  have h := real_inner_le_norm (t • eye 𝕜 - outer 𝕜 v) x.val
  have h' : ‖t • eye 𝕜 - outer 𝕜 v‖ * ‖x.val‖ ≤ t/4 := by
    rw [← shiftedNorm 𝕜 v t rfl, mul_comm rad]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  rw [shiftedInner 𝕜 x v t rfl] at h
  linarith

lemma ballPosDef (x : Directions 𝕜) (hx : ‖x‖ < rad) : (toDensityMatrix 𝕜 x).PosDef := by
  have hm : (toDensityMatrix 𝕜 x).IsHermitian := (eyeHermitian 𝕜).add (herm 𝕜 x)
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hm, fun {v} hv => RCLike.pos_iff.mpr ⟨?_, hm.im_star_dotProduct_mulVec_self v⟩⟩
  let t := ∑ i, ‖v i‖ ^ 2
  have ht : 0 < t := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by contrapose! hv; exact funext hv
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi)) (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i))
  have h := real_inner_le_norm (t • eye 𝕜 - outer 𝕜 v) x.val
  have hp := shiftedNorm 𝕜 v t rfl
  have hp' : 0 < ‖t • eye 𝕜 - outer 𝕜 v‖ := by
    by_contra! hq
    nlinarith [mul_nonpos_of_nonneg_of_nonpos radPos.le hq]
  have h' : ‖t • eye 𝕜 - outer 𝕜 v‖ * ‖x.val‖ < t/4 := by
    rw [← hp, mul_comm rad]
    exact mul_lt_mul_of_pos_left hx hp'
  rw [shiftedInner 𝕜 x v t rfl] at h
  linarith

noncomputable def ptDir (x : Directions 𝕜) : Directions 𝕜 := by
  refine ⟨partialTranspose x.val, ?_, ?_⟩
  · change (partialTranspose x.val).IsHermitian
    ext i j
    exact congrFun (congrFun (herm 𝕜 x).eq (i.1,j.2)) (j.1,i.2)
  · change (partialTranspose x.val).trace = 0
    exact trzero 𝕜 x

lemma ptDen (x : Directions 𝕜) : partialTranspose (toDensityMatrix 𝕜 x) = toDensityMatrix 𝕜 (ptDir 𝕜 x) := by
  ext i j
  have h : ((i.1,j.2) : Index) = (j.1,i.2) ↔ i = j := by
    rcases i with ⟨a,b⟩
    rcases j with ⟨c,d⟩
    simp [Prod.mk.injEq, eq_comm (a := d)]
  simp only [partialTranspose, Matrix.of_apply, toDensityMatrix, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, ptDir, h]

lemma ptNorm (x : Directions 𝕜) : ‖ptDir 𝕜 x‖ = ‖x‖ := by
  change ‖partialTranspose x.val‖ = ‖x.val‖
  have he : ‖partialTranspose x.val‖^2 = ‖x.val‖^2 := by
    rw [normMatSq, normMatSq]
    simp only [← Fintype.sum_prod_type']
    let e : Index × Index ≃ Index × Index :=
      ⟨fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2)), fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2)), fun _ => rfl, fun _ => rfl⟩
    exact e.sum_comp (fun p => ‖x.val p.1 p.2‖^2)
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.ge)

lemma nonsymm : ¬ ∃ c : Directions 𝕜, ∀ x ∈ densitySet 𝕜 Matrix.PosDef,
    c + (c - x) ∈ densitySet 𝕜 Matrix.PosDef := by
  intro ⟨c, hc⟩
  let v (i j : Index) : ℝ := if j = i then 3/4 else 1/12
  have hv (i : Index) : ∑ j, v i j = 1 := by
    classical
    have hv' (j : Index) : v i j = (if j = i then (2/3 : ℝ) else 0) + 1/12 := by
      unfold v
      split <;> norm_num
    simp [hv', Finset.sum_add_distrib]
    norm_num
  let X (i : Index) : Mat 𝕜 := Matrix.diagonal (fun j => RCLike.ofReal (v i j - 1/4))
  have hx (i : Index) : X i ∈ traceZero 𝕜 := by
    refine ⟨?_, ?_⟩
    · change (X i).IsHermitian
      apply Matrix.isHermitian_diagonal_of_self_adjoint
      ext j
      exact RCLike.conj_ofReal _
    · change (X i).trace = 0
      simp only [X, trace_diagonal, ← map_sum, Finset.sum_sub_distrib, hv, Finset.sum_const,
        Finset.card_univ]
      norm_num
  let x (i : Index) : Directions 𝕜 := ⟨X i, hx i⟩
  have hxD (i : Index) : toDensityMatrix 𝕜 (x i) = Matrix.diagonal (fun j => RCLike.ofReal (v i j)) := by
    ext j k
    by_cases he : j = k
    · subst k
      simp only [toDensityMatrix, x, X, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, Matrix.diagonal_apply_eq, quarter 𝕜, ← map_add]
      congr 1
      ring
    · simp [toDensityMatrix, x, X, he]
  have xPos (i : Index) : x i ∈ densitySet 𝕜 Matrix.PosDef := by
    change (toDensityMatrix 𝕜 (x i)).PosDef
    rw [hxD]
    apply Matrix.PosDef.diagonal
    intro j
    apply RCLike.ofReal_pos.mpr
    dsimp [v]
    split <;> norm_num
  have hgt (i : Index) : 1/8 < RCLike.re (c.val i i) := by
    have hy : (toDensityMatrix 𝕜 (c + (c - x i))).PosDef := hc _ (xPos i)
    have hi' : 0 < toDensityMatrix 𝕜 (c + (c - x i)) i i := hy.diag_pos
    have hi := (RCLike.pos_iff.mp hi').1
    have hxi : RCLike.re ((x i).val i i) = 1/2 := by
      change RCLike.re (X i i i) = _
      simp only [X, Matrix.diagonal_apply_eq, RCLike.ofReal_re, v]
      norm_num
    change 0 < RCLike.re (((1 / 4 : 𝕜) • (1 : Mat 𝕜)) i i + (c.val i i + (c.val i i - (x i).val i i))) at hi
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, quarter 𝕜,
      map_add, map_sub, RCLike.ofReal_re, hxi] at hi
    linarith
  have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hgt i)
  have hzero := congrArg RCLike.re (trzero 𝕜 c)
  simp [Matrix.trace, Matrix.diag_apply] at hzero
  simp [hzero] at hsum
  norm_num at hsum

noncomputable def kindPos (b : Bool) (A : Mat 𝕜) : Prop :=
  if b then A.PosSemidef else A.PosDef

lemma kindPpt (b : Bool) : kindBall b 0 rad ⊆ pptSet 𝕜 (kindPos 𝕜 b) := by
  intro x hx
  change kindPos 𝕜 b (toDensityMatrix 𝕜 x) ∧ kindPos 𝕜 b (partialTranspose (toDensityMatrix 𝕜 x))
  rw [ptDen]
  cases b
  · have h : ‖x‖ < rad := by
      change dist x 0 < rad at hx
      rwa [dist_zero_right] at hx
    exact ⟨ballPosDef 𝕜 x h, ballPosDef 𝕜 (ptDir 𝕜 x) ((ptNorm 𝕜 x).symm ▸ h)⟩
  · have h : ‖x‖ ≤ rad := by
      change dist x 0 ≤ rad at hx
      rwa [dist_zero_right] at hx
    exact ⟨ballPosSemidef 𝕜 x h, ballPosSemidef 𝕜 (ptDir 𝕜 x) ((ptNorm 𝕜 x).symm ▸ h)⟩

lemma kindPosSemi (b : Bool) {A : Mat 𝕜} (h : kindPos 𝕜 b A) : A.PosSemidef := by
  cases b
  · exact Matrix.PosDef.posSemidef h
  · exact h

end

abbrev ix (a b : Fin 2) : Index := (a,b)

lemma sumIndex {α : Type} [AddCommMonoid α] (f : Index → α) : ∑ i, f i = f (ix 0 0) + f (ix 0 1) + (f (ix 1 0) + f (ix 1 1)) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two]

noncomputable def walsh {𝕜 : Type} [Ring 𝕜] (k j : Index) : 𝕜 :=
  (if k.1 = 1 ∧ j.1 = 1 then -1 else 1) * (if k.2 = 1 ∧ j.2 = 1 then -1 else 1)

noncomputable def realVec : Index ⊕ (Fin 2 × Index) → Index → ℝ
  | .inl i, j => if i = j then 1 else 0
  | .inr (s,k), j => (if s = 1 ∧ j = ix 0 0 then -1 else 1) * walsh k j * (1/2)

noncomputable def complexVec : Index ⊕ (Index × Index) → Index → ℂ
  | .inl i, j => if i = j then 1 else 0
  | .inr (s,k), j => (if s = j then Complex.I else 1) * walsh k j * ((1/2 : ℝ) : ℂ)

lemma realVecUnit (i) : ∑ j, ‖realVec i j‖ ^ 2 = 1 := by
  rcases i with ⟨a,b⟩ | ⟨s,a,b⟩
  · fin_cases a <;> fin_cases b <;> norm_num [sumIndex, realVec, Prod.mk.injEq]
  · fin_cases s <;> fin_cases a <;> fin_cases b <;> norm_num [sumIndex, realVec, walsh, Prod.mk.injEq]

lemma complexVecUnit (i) : ∑ j, ‖complexVec i j‖ ^ 2 = 1 := by
  rcases i with ⟨a,b⟩ | ⟨⟨a,b⟩,c,d⟩
  · fin_cases a <;> fin_cases b <;> norm_num [sumIndex, complexVec, Prod.mk.injEq]
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num [sumIndex, complexVec, walsh, Prod.mk.injEq, norm_mul]

lemma evalReal (A : Mat ℝ) (v : Index → ℝ) : evalVec A v = ∑ i, ∑ j, v i * A i j * v j := rfl
lemma evalComplex (A : Mat ℂ) (v : Index → ℂ) : evalVec A v = ∑ i, ∑ j, (star (v i) * A i j * v j).re := rfl

set_option maxHeartbeats 1200000 in
lemma realDesign (A : Mat ℝ) (hA : A.IsHermitian) (ht : A.trace = 0) :
    (∑ i, evalVec A (realVec i)) = 0 ∧
    (∑ i, (evalVec A (realVec i)) ^ 2) = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  have h i j : A i j = A j i := congrFun (congrFun hA.eq j) i
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, evalReal]
  simp only [Matrix.trace, Matrix.diag_apply, sumIndex] at ht
  norm_num [realVec, walsh, Prod.mk.injEq, Real.norm_eq_abs, sq_abs]
  constructor
  · linear_combination 3 * ht
  · rw [h (ix 0 1) (ix 0 0), h (ix 1 0) (ix 0 0), h (ix 1 1) (ix 0 0),
      h (ix 1 0) (ix 0 1), h (ix 1 1) (ix 0 1), h (ix 1 1) (ix 1 0)]
    linear_combination (A (ix 0 0) (ix 0 0) + A (ix 0 1) (ix 0 1) + (A (ix 1 0) (ix 1 0) + A (ix 1 1) (ix 1 1))) / 2 * ht

set_option maxHeartbeats 2400000 in
lemma complexDesign (A : Mat ℂ) (hA : A.IsHermitian) (ht : A.trace = 0) :
    (∑ i, evalVec A (complexVec i)) = 0 ∧
    (∑ i, (evalVec A (complexVec i)) ^ 2) = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  have h i j : star (A j i) = A i j := congrFun (congrFun hA.eq i) j
  have hre i j : (A i j).re = (A j i).re := by rw [← h i j]; rfl
  have him i j : (A i j).im = -(A j i).im := by rw [← h i j]; rfl
  have hii i : (A i i).im = 0 := by linarith [him i i]
  have ht' := congrArg Complex.re ht
  simp only [Matrix.trace, Matrix.diag_apply, sumIndex, Complex.add_re, Complex.zero_re] at ht'
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, evalComplex, Complex.sq_norm]
  norm_num [complexVec, walsh, Prod.mk.injEq, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
    Complex.conj_re, Complex.conj_im, Complex.star_def]
  constructor
  · linear_combination 5 * ht'
  · simp only [hii, hre (ix 0 1) (ix 0 0), hre (ix 1 0) (ix 0 0), hre (ix 1 1) (ix 0 0),
      hre (ix 1 0) (ix 0 1), hre (ix 1 1) (ix 0 1), hre (ix 1 1) (ix 1 0),
      him (ix 0 1) (ix 0 0), him (ix 1 0) (ix 0 0), him (ix 1 1) (ix 0 0),
      him (ix 1 0) (ix 0 1), him (ix 1 1) (ix 0 1), him (ix 1 1) (ix 1 0)]
    linear_combination ((A (ix 0 0) (ix 0 0)).re + (A (ix 0 1) (ix 0 1)).re + ((A (ix 1 0) (ix 1 0)).re + (A (ix 1 1) (ix 1 1)).re)) * ht'

section

variable (𝕜 : Type) [RCLike 𝕜] [StarModule ℝ 𝕜]
variable {ι : Type} [Fintype ι] [Nonempty ι]

set_option maxHeartbeats 1600000 in
lemma solveKind (b : Bool) (v : ι → Index → 𝕜) (hv : ∀ i, ∑ j, ‖v i j‖^2 = 1)
    (hdesign : ∀ A : Mat 𝕜, A.IsHermitian → A.trace = 0 →
      (∑ i, evalVec A (v i)) = 0 ∧ (∑ i, (evalVec A (v i))^2) = ∑ j, ∑ k, ‖A j k‖^2) :
    EllipsoidAnswer 𝕜 (kindPos 𝕜 b) (kindBall b) := by
  classical
  let K := densitySet 𝕜 (kindPos 𝕜 b)
  let P := pptSet 𝕜 (kindPos 𝕜 b)
  let U := kindBall b (0 : Directions 𝕜) 1
  let B := kindBall b (0 : Directions 𝕜) rad
  let u := fun i => contact 𝕜 (v i) (hv i)
  have h₀ x : ∑ i, inner ℝ (u i) x = 0 := by
    simp only [u, contactEval, Finset.sum_neg_distrib, (hdesign x.val (herm 𝕜 x) (trzero 𝕜 x)).1, neg_zero]
  have h₁ x : ∑ i, (inner ℝ (u i) x)^2 = ‖x‖^2 := by
    change ∑ i, (inner ℝ (u i) x)^2 = ‖x.val‖^2
    rw [normMatSq]
    simpa only [u, contactEval, neg_sq] using (hdesign x.val (herm 𝕜 x) (trzero 𝕜 x)).2
  let k : ℝ := 1/4 / rad
  have hk : 0 < k := div_pos (by norm_num) radPos
  have hrk : rad * k = 1/4 := by dsimp [k]; field_simp [radPos.ne']
  have hn i : ‖u i‖ = k := by
    apply mul_left_cancel₀ radPos.ne'
    rw [hrk]
    exact contactNorm 𝕜 (v i) (hv i)
  have hsup (f : Directions 𝕜 ≃ᵃ[ℝ] Directions 𝕜) (hf : f '' U ⊆ K) (i : ι) :
      inner ℝ (u i) (f 0) + ‖f.linear.toLinearMap.adjoint (u i)‖ ≤ rad * k := by
    apply boundAff
    intro x hx
    have hx' : f x ∈ K := hf ⟨x, openSubsetKind b 0 1 hx, rfl⟩
    have hx'' : (toDensityMatrix 𝕜 (f x)).PosSemidef := kindPosSemi 𝕜 b hx'
    have hp := hx''.re_dotProduct_nonneg (v i)
    rw [hrk, contactInner]
    linarith
  have hP : B ⊆ P := kindPpt 𝕜 b
  have hPK : P ⊆ K := fun _ h => h.1
  have hsc : B = scaleAff (0 : Directions 𝕜) rad radPos '' U := (imageScale _ _ radPos b).symm
  have hJohn : IsJohnEllipsoid 𝕜 K U B := by
    refine ⟨⟨_, hsc⟩, hP.trans hPK, fun f hf => ?_⟩
    obtain ⟨hle, heq⟩ := frameDet u h₀ h₁ f.linear (f 0) rad k radPos hk hn (hsup f hf)
    have hvb : relativeVolume 𝕜 B = ENNReal.ofReal (rad ^ Module.finrank ℝ (Directions 𝕜)) * relativeVolume 𝕜 U := by
      rw [hsc, volAffine, scaleAffDet, abs_of_pos (pow_pos radPos _)]
    rw [volAffine, hvb]
    obtain ⟨hU0, hUt⟩ := volUnit 𝕜 b
    refine ⟨(ENNReal.mul_le_mul_iff_left hU0 hUt).mpr (ENNReal.ofReal_le_ofReal hle), fun h => ?_⟩
    have hm := (ENNReal.mul_left_inj hU0 hUt).mp h
    have he : |f.linear.toLinearMap.det| = rad ^ Module.finrank ℝ (Directions 𝕜) := by
      simpa only [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (pow_nonneg radPos.le _)] using congrArg ENNReal.toReal hm
    obtain ⟨hc, hn'⟩ := heq he
    exact imageBall f 0 rad radPos hc hn' b
  change IsJohnEllipsoid 𝕜 K U B ∧ IsJohnEllipsoid 𝕜 P U B ∧ B ∩ P = B ∧ _
  refine ⟨hJohn, ⟨hJohn.1, hP, fun f hf => hJohn.2.2 f (hf.trans hPK)⟩,
    Set.inter_eq_left.mpr hP, fun c s hs hball => ?_⟩
  let f := scaleAff c s hs
  have hsub : f '' U ⊆ K := by rw [imageScale]; exact hball
  have hsupp i : inner ℝ (u i) c + s * k ≤ rad * k := by
    have hh := hsup f hsub i
    dsimp only [f] at hh
    rwa [scaleAffApply, smul_zero, zero_add, scaleAffLin, map_smul, LinearMap.adjoint_id,
      LinearMap.smul_apply, LinearMap.id_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hs, hn] at hh
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsupp i)
  simp only [Finset.sum_add_distrib, h₀, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hsle := (mul_le_mul_iff_left₀ hk).mp ((mul_le_mul_iff_right₀ hcard).mp hsum)
  refine ⟨hsle, fun he => ?_⟩
  change s = rad at he
  have hc : c = 0 := centerZero u h₀ h₁ c fun i => by
    have hi := hsupp i
    rw [he] at hi
    linarith only [hi]
  rw [hc, he]
  rfl

lemma solveFor (v : ι → Index → 𝕜) (hv : ∀ i, ∑ j, ‖v i j‖^2 = 1)
    (hdesign : ∀ A : Mat 𝕜, A.IsHermitian → A.trace = 0 →
      (∑ i, evalVec A (v i)) = 0 ∧ (∑ i, (evalVec A (v i))^2) = ∑ j, ∑ k, ‖A j k‖^2) :
    AnswerFor 𝕜 :=
  ⟨nonsymm 𝕜, solveKind 𝕜 false v hv hdesign, solveKind 𝕜 true v hv hdesign⟩

end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_369287.main := by
  exact ⟨solveFor ℝ realVec realVecUnit realDesign, solveFor ℂ complexVec complexVecUnit complexDesign⟩
