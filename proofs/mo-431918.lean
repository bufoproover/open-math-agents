import OMAStatements.S_mo_431918

open MeasureTheory Set Metric Polynomial Finset
open scoped BigOperators Pointwise ENNReal

namespace OMA.S_mo_431918

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

lemma sp_form (d : ℕ) : sphereProbability d =
    ((volume : Measure (E d)).toSphere Set.univ)⁻¹ • (volume : Measure (E d)).toSphere := by
  simp [sphereProbability, ProbabilityTheory.cond]

lemma sp_prob (d : ℕ) (hd : 0 < d) : IsProbabilityMeasure (sphereProbability d) := by
  refine ⟨?_⟩
  rw [sp_form, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel]
  · rw [Measure.toSphere_apply_univ]
    have hd' : (d : ℝ≥0∞) ≠ 0 := by simpa using hd.ne'
    have he : Module.finrank ℝ (E d) = d := by simp [E]
    rw [he]
    exact mul_ne_zero hd' (measure_ball_pos volume _ zero_lt_one).ne'
  · exact measure_ne_top _ _

lemma cone_meas {d : ℕ} (s : Set (Sphere d)) (hs : MeasurableSet s) : MeasurableSet (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  let H := homeomorphUnitSphereProd (E d)
  let tr : Set (Sphere d × Set.Ioi (0 : ℝ)) := s ×ˢ Set.Iio ⟨1, by norm_num⟩
  have hcone : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s) = Subtype.val '' (H.symm '' tr) := by
    ext y
    constructor
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨H.symm (x, ⟨r, hr.1⟩), ⟨(x, ⟨r, hr.1⟩), ⟨hx, hr.2⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨x, r⟩, hr, rfl⟩, rfl⟩
      exact ⟨r.val, ⟨r.property, hr.2⟩, x.val, ⟨x, hr.1, rfl⟩, rfl⟩
  rw [hcone]
  exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).measurableSet_image.mpr
    (H.symm.measurableEmbedding.measurableSet_image.mpr (hs.prod measurableSet_Iio))

lemma sp_comp {d : ℕ} (L : E d ≃ₗᵢ[ℝ] E d) (f : Sphere d → ℝ) :
    (∫ x : Sphere d, f ⟨L x.val, mem_sphere_zero_iff_norm.mpr ((L.norm_map x.val).trans (mem_sphere_zero_iff_norm.mp x.property))⟩ ∂(sphereProbability d)) =
      ∫ x : Sphere d, f x ∂(sphereProbability d) := by
  let l : Sphere d ≃ᵐ Sphere d :=
    { toEquiv :=
        { toFun := fun x => ⟨L x.val, mem_sphere_zero_iff_norm.mpr ((L.norm_map x.val).trans (mem_sphere_zero_iff_norm.mp x.property))⟩
          invFun := fun x => ⟨L.symm x.val, mem_sphere_zero_iff_norm.mpr ((L.symm.norm_map x.val).trans (mem_sphere_zero_iff_norm.mp x.property))⟩
          left_inv := fun x => Subtype.ext (L.symm_apply_apply x.val)
          right_inv := fun x => Subtype.ext (L.apply_symm_apply x.val) }
      measurable_toFun := (L.continuous.comp continuous_subtype_val).measurable.subtype_mk
      measurable_invFun := (L.symm.continuous.comp continuous_subtype_val).measurable.subtype_mk }
  have hp : MeasurePreserving l (volume : Measure (E d)).toSphere (volume : Measure (E d)).toSphere := by
    refine ⟨l.measurable, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply l.measurable hs, Measure.toSphere_apply' _ (l.measurable hs), Measure.toSphere_apply' _ hs]
    congr 1
    have hset : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (l ⁻¹' s)) =
        L ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
      ext y
      constructor
      · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨r, hr, L x.val, ⟨l x, hx, rfl⟩, (L.map_smul r x.val).symm⟩
      · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, heq⟩
        refine ⟨r, hr, L.symm x.val, ⟨l.symm x, ?_, rfl⟩, ?_⟩
        · change l (l.symm x) ∈ s
          simpa only [MeasurableEquiv.apply_symm_apply] using hx
        · apply L.injective
          rw [L.map_smul, L.apply_symm_apply]
          exact heq
    rw [hset]
    exact L.measurePreserving.measure_preimage (cone_meas s hs).nullMeasurableSet
  have hp' : MeasurePreserving l (sphereProbability d) (sphereProbability d) := by
    rw [sp_form]
    exact hp.smul_measure _
  exact hp'.integral_comp l.measurableEmbedding f

lemma ci {d : ℕ} (hd : 0 < d) {f : Sphere d → ℝ} (hf : Continuous f) : Integrable f (sphereProbability d) := by
  have := sp_prob d hd
  have : CompactSpace (Sphere d) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E d) 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

noncomputable def b {d : ℕ} (i : Fin d) : E d := EuclideanSpace.basisFun (Fin d) ℝ i
lemma bnorm {d} (i : Fin d) : ‖b i‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one i
lemma bip {d} (i j : Fin d) : inner ℝ (b i) (b j) = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal i j
noncomputable def bs {d} (i : Fin d) : Sphere d := ⟨b i, mem_sphere_zero_iff_norm.mpr (bnorm i)⟩
noncomputable def coord {d} (i : Fin d) (x : Sphere d) : ℝ := inner ℝ (b i) x.val
noncomputable def mom {d} (i : Fin d) (n : ℕ) : ℝ :=
  ∫ x : Sphere d, coord i x ^ (2*n) ∂(sphereProbability d)
lemma ccoord {d} (i : Fin d) : Continuous (coord i) := by
  unfold coord
  fun_prop

lemma refl_to {d} (u v : E d) (hu : ‖u‖ = ‖v‖) : ∃ L : E d ≃ₗᵢ[ℝ] E d, L u = v := by
  by_cases h : u + v = 0
  · refine ⟨LinearIsometryEquiv.neg ℝ, ?_⟩
    change -u = v
    exact (eq_neg_of_add_eq_zero_right h).symm
  · refine ⟨(ℝ ∙ (u + v)).reflection, ?_⟩
    rw [Submodule.reflection_singleton_apply, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
    change (2 : ℝ) • (inner ℝ (u+v) u / ‖u+v‖^2) • (u+v) - u = v
    have hden : ‖u + v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr h)
    have hi : 2 * inner ℝ (u + v) u = ‖u + v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, real_inner_comm u v]
      ring
    have hcoeff : (2 : ℝ) * (inner ℝ (u+v) u / ‖u+v‖^2) = 1 := by
      field_simp
      exact hi
    rw [← mul_smul, hcoeff, one_smul]
    abel

lemma mom_rad {d} (i : Fin d) (v : E d) (n : ℕ) :
    (∫ x : Sphere d, (inner ℝ v x.val) ^ (2*n) ∂(sphereProbability d)) = mom i n * (inner ℝ v v) ^ n := by
  obtain ⟨L, hL⟩ := refl_to (‖v‖ • b i) v (by simp [norm_smul, bnorm])
  rw [← sp_comp L (fun x => inner ℝ v x.val ^ (2*n))]
  have H (x : Sphere d) : inner ℝ v (L x.val) = ‖v‖ * coord i x := by
    nth_rw 1 [← hL]
    rw [L.inner_map_map, real_inner_smul_left, coord]
  change (∫ x : Sphere d, inner ℝ v (L x.val) ^ (2*n) ∂(sphereProbability d)) = _
  simp only [H, mul_pow, integral_const_mul, real_inner_self_eq_norm_sq, ← pow_mul, mom]
  ring

lemma mom_mix {d} (i j : Fin d) (hij : i ≠ j) (p q : ℕ) :
    (↑((2*(p+q)).choose (2*q)) : ℝ) * (∫ x : Sphere d, coord i x ^ (2*p) * coord j x ^ (2*q) ∂(sphereProbability d)) =
      ((p+q).choose q : ℝ) * mom i (p+q) := by
  let n := p+q
  let M (k : ℕ) := ∫ x : Sphere d, coord i x ^ (2*n-k) * coord j x ^ k ∂(sphereProbability d)
  let P : ℝ[X] := ∑ k ∈ range (2*n+1), C ((2*n).choose k * M k) * X^k
  let Q : ℝ[X] := C (mom i n) * (X^2 + 1)^n
  have that (t : ℝ) : P.eval t = Q.eval t := by
    have hnorm : inner ℝ (b i + t • b j) (b i + t • b j) = t^2 + 1 := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, bip, if_neg hij, if_neg (Ne.symm hij), if_true]
      ring
    have h := mom_rad i (b i + t • b j) n
    rw [hnorm] at h
    simp only [inner_add_left, real_inner_smul_left] at h
    change (∫ x : Sphere d, (coord i x + t * coord j x) ^ (2*n) ∂(sphereProbability d)) = _ at h
    simp only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one]
    rw [← h]
    simp only [add_comm (coord i _) (_ * _), add_pow, mul_pow]
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro k hk
      rw [← integral_const_mul, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    · intro k hk
      exact ci (Nat.zero_lt_of_lt i.isLt) (((continuous_const.mul ((ccoord j).pow _)).mul ((ccoord i).pow _)).mul continuous_const)
  have hpq : P = Q := Polynomial.eq_of_infinite_eval_eq _ _ (by simpa only [that, Set.ofPred_true] using (Set.infinite_univ : (Set.univ : Set ℝ).Infinite))
  have hc : P.coeff (2*q) = Q.coeff (2*q) := congrArg (fun r : ℝ[X] => r.coeff (2*q)) hpq
  have hp : P.coeff (2*q) = ((2*n).choose (2*q) : ℝ) * M (2*q) := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (2*q)]
    · simp
    · intro k hk hne
      simp [Ne.symm hne]
    · intro hm
      exact False.elim (hm (Finset.mem_range.mpr (by dsimp [n]; omega)))
  have hq : Q.coeff (2*q) = mom i n * (n.choose q : ℝ) := by
    dsimp [Q]
    rw [Polynomial.coeff_C_mul, add_pow, Polynomial.finsetSum_coeff, Finset.sum_eq_single q]
    · simp [← pow_mul]
    · intro k hk hne
      simp [← pow_mul, Polynomial.coeff_X_pow, show 2*q ≠ 2*k by omega]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by dsimp [n]; omega)))
  rw [hp, hq] at hc
  simpa [M, n, show 2*(p+q)-2*q=2*p by omega, mul_comm (mom i n)] using hc

lemma sumcoord {d} (x : Sphere d) : ∑ j : Fin d, coord j x ^ 2 = 1 := by
  simp only [coord, b, EuclideanSpace.basisFun_inner, ← EuclideanSpace.real_norm_sq_eq,
    mem_sphere_zero_iff_norm.mp x.property, one_pow]

lemma mom_step {d} (i : Fin d) (n : ℕ) :
    ((d : ℝ)+2*n) * mom i (n+1) = (2*n+1) * mom i n := by
  classical
  let D (j : Fin d) := ∫ x : Sphere d, coord i x ^ (2*n) * coord j x ^ 2 ∂(sphereProbability d)
  have hsum : ∑ j : Fin d, D j = mom i n := by
    dsimp [D, mom]
    rw [← integral_finsetSum]
    · congr 1
      funext x
      rw [← Finset.mul_sum, sumcoord, mul_one]
    · intro j hj
      exact ci (Nat.zero_lt_of_lt i.isLt) (((ccoord i).pow _).mul ((ccoord j).pow _))
  have hm : ∀ j, (2*(n : ℝ)+1) * D j = (if j = i then (2*(n : ℝ)+1) else 1) * mom i (n+1) := by
    intro j
    by_cases hj : j = i
    · subst j
      rw [if_pos rfl]
      congr 1
      simp only [D, mom, ← pow_add]
      congr 1
    · rw [if_neg hj, one_mul]
      have H := mom_mix i j (Ne.symm hj) n 1
      change (↑((2*(n+1)).choose 2) : ℝ) * D j = _ at H
      rw [Nat.cast_choose_two, Nat.choose_one_right, Nat.cast_mul, Nat.cast_succ] at H
      norm_num at H
      have H' : ((n : ℝ)+1) * ((2*n+1) * D j) = ((n : ℝ)+1) * mom i (n+1) := by
        convert H using 1 <;> ring
      exact mul_left_cancel₀ (by positivity : (n : ℝ)+1 ≠ 0) H'
  have hm' (j : Fin d) : (2*(n : ℝ)+1) * D j = ((if j=i then 2*(n : ℝ) else 0) + 1) * mom i (n+1) := by
    rw [hm]
    split <;> simp_all
  have H := sum_congr (rfl : (Finset.univ : Finset (Fin d)) = Finset.univ) (fun j _ => hm' j)
  rw [← Finset.mul_sum, hsum, ← Finset.sum_mul, Finset.sum_add_distrib] at H
  simpa [add_comm] using H.symm

noncomputable def dd (x : ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, (x+2*i)
def ff (n : ℕ) : ℕ := ∏ i ∈ range n, (2*i+1)
lemma ddpos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < dd x n := by
  apply prod_pos
  intro i hi
  positivity
lemma ddadd (x : ℝ) (n m : ℕ) : dd x (n+m) = dd x n * dd (x+2*n) m := by
  induction m with
  | zero => simp [dd]
  | succ m ih =>
    simp only [Nat.add_succ, dd, prod_range_succ] at ih ⊢
    rw [ih]
    push_cast
    ring
lemma mom_val {d} (i : Fin d) (n : ℕ) : dd d n * mom i n = ff n := by
  have := sp_prob d (Nat.zero_lt_of_lt i.isLt)
  induction n with
  | zero => simp [dd, ff, mom]
  | succ n ih =>
    calc
      _ = dd d n * (((d : ℝ)+2*n) * mom i (n+1)) := by simp [dd, prod_range_succ, mul_assoc]
      _ = (2*(n : ℝ)+1) * (dd d n * mom i n) := by rw [mom_step]; ring
      _ = _ := by rw [ih]; simp [ff, prod_range_succ, mul_comm]

lemma ff_lower (n : ℕ) : n.factorial ≤ ff n := by
  induction n with
  | zero => simp [ff]
  | succ n ih =>
    simp only [ff, Nat.factorial_succ, prod_range_succ] at ih ⊢
    exact (Nat.mul_le_mul (by omega) ih).trans_eq (Nat.mul_comm _ _)

lemma moment_lower (d n : ℕ) (hn : 0 < n) (hd : 2*n ≤ d) (m : ℝ)
    (hm : dd d n * m = ff n) : ((n : ℝ)/(2*Real.exp 1))^n ≤ (d : ℝ)^n * m := by
  have dh : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hD : dd d n ≤ (2*(d : ℝ))^n := by
    unfold dd
    calc
      _ ≤ ∏ i ∈ range n, (2*(d : ℝ)) := by
        apply prod_le_prod
        · intro i hi; positivity
        · intro i hi
          have hi' : (2 : ℝ)*i ≤ d := by exact_mod_cast (show 2*i ≤ d by have := mem_range.mp hi; omega)
          linarith
      _ = _ := by simp
  have hff : 0 < (ff n : ℝ) := by exact_mod_cast (Nat.factorial_pos n).trans_le (ff_lower n)
  have hm' : 0 ≤ m := le_of_lt (pos_of_mul_pos_right (hm ▸ hff) (ddpos dh n).le)
  have hpi : 1 ≤ Real.sqrt (2*Real.pi*n) := by
    apply Real.one_le_sqrt.mpr
    have a : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ Real.pi by positivity)]
  have hs : ((n : ℝ)/Real.exp 1)^n ≤ (n.factorial : ℝ) :=
    (le_mul_of_one_le_left (by positivity) hpi).trans (Stirling.le_factorial_stirling n)
  have hbig : ((n : ℝ)/Real.exp 1)^n ≤ (2*(d : ℝ))^n * m :=
    (hs.trans (by exact_mod_cast ff_lower n)).trans (hm ▸ mul_le_mul_of_nonneg_right hD hm')
  rw [mul_pow] at hbig
  rw [show (n : ℝ)/(2*Real.exp 1) = ((n : ℝ)/Real.exp 1)/2 by ring, div_pow]
  apply (div_le_iff₀ (by positivity)).2
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hbig

lemma c_lower (c : ℝ) (H : ∀ n : ℕ, 0 < n → ((n : ℝ)/(2*Real.exp 1))^n ≤
    (2*(n : ℝ)).rpow (c*(2*(n : ℝ)))) : 1/2 ≤ c := by
  by_contra! hc
  have hh : 0 < 1-2*c := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((4*Real.exp 1).rpow (1/(1-2*c))))
  have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hnpos : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hx : 0 < 2*(n : ℝ) := by positivity
  have huv : (4*Real.exp 1).rpow (1/(1-2*c)) < 2*(n : ℝ) := by
    linarith [lt_of_le_of_lt (le_max_right 1 ((4*Real.exp 1).rpow (1/(1-2*c)))) hn]
  have hs := Real.rpow_lt_rpow (Real.rpow_pos_of_pos (by positivity : 0 < 4*Real.exp 1) _).le huv hh
  rw [← Real.rpow_mul (by positivity : 0 ≤ 4*Real.exp 1), one_div_mul_cancel hh.ne', Real.rpow_one] at hs
  have hb := H n hnpos
  change ((n : ℝ)/(2*Real.exp 1))^n ≤ (2*(n : ℝ)) ^ (c*(2*(n : ℝ))) at hb
  rw [show c*(2*(n : ℝ)) = (2*c)*(n : ℝ) by ring, Real.rpow_mul hx.le, Real.rpow_natCast] at hb
  have hz : (n : ℝ)/(2*Real.exp 1) ≤ (2*(n : ℝ)) ^ (2*c) := by
    exact le_of_pow_le_pow_left₀ hnpos.ne' (Real.rpow_nonneg hx.le _) hb
  rw [Real.rpow_sub hx, Real.rpow_one] at hs
  have hs' := (lt_div_iff₀ (Real.rpow_pos_of_pos hx _)).mp hs
  have hz' := (div_le_iff₀ (by positivity : 0 < 2*Real.exp 1)).mp hz
  linarith only [hs', hz']

lemma g_one (x t : ℝ) : gegenbauer ((x-2)/2) 1 t = (x-2)*t := by
  norm_num [gegenbauer, sum_range_succ]
  ring

lemma fsphere1 {d} (i : Fin d) (hd : (2 : ℝ) < d) (x : Sphere d) :
    zonal (bs i) 1 x = Real.sqrt d * coord i x := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hm := mom_val i 1
  norm_num [dd, ff, prod_range_succ] at hm
  have hm' : mom i 1 = (d : ℝ)⁻¹ := by
    apply mul_left_cancel₀ hd0
    rw [hm, mul_inv_cancel₀ hd0]
  change gegenbauer (((d:ℝ)-2)/2) 1 (coord i x) / Real.sqrt (∫ y : Sphere d, (gegenbauer (((d:ℝ)-2)/2) 1 (coord i y))^2 ∂(sphereProbability d)) = _
  simp only [g_one, mul_pow, integral_const_mul]
  change ((d:ℝ)-2) * coord i x / Real.sqrt (((d:ℝ)-2)^2 * mom i 1) = _
  rw [hm', Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith), Real.sqrt_inv]
  have hn : (Real.sqrt (d : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hsub : (d : ℝ) - 2 ≠ 0 := by linarith
  field_simp

noncomputable def cf (x : ℝ) (j : ℕ) : ℝ :=
   (-1 : ℝ)^j * (ascPochhammer ℝ (12-j)).eval ((x-2)/2) * (2 : ℝ)^(12-2*j) / ((j.factorial : ℝ) * ((12-2*j : ℕ).factorial : ℝ))
noncomputable def mm (x : ℝ) (p q : ℕ) : ℝ :=
  ((p+q).choose q : ℝ) / ((2*(p+q)).choose (2*q) : ℝ) * ff (p+q) * dd (x+2*(p+q : ℕ)) (12-(p+q))

lemma g_expand (x t : ℝ) : gegenbauer ((x-2)/2) 12 t = ∑ j ∈ range 7, cf x j * t ^ (2*(6-j)) := by
  unfold gegenbauer cf
  apply sum_congr rfl
  intro j hj
  rw [mul_pow, show 12-2*j = 2*(6-j) by omega]
  ring

lemma cross_form {d} (i j : Fin d) (m : ℕ → ℕ → ℝ)
    (intM : ∀ p q : ℕ, p+q ≤ 12 → dd d 12 * (∫ x : Sphere d, coord i x ^ (2*p) * coord j x ^ (2*q) ∂(sphereProbability d)) = m p q) :
    dd d 12 * (∫ x : Sphere d, gegenbauer (((d:ℝ)-2)/2) 12 (coord i x) * gegenbauer (((d:ℝ)-2)/2) 12 (coord j x) ∂(sphereProbability d)) =
    ∑ a ∈ range 7, ∑ b' ∈ range 7, cf d a * cf d b' * m (6-a) (6-b') := by
  simp only [g_expand]
  simp_rw [sum_mul]
  simp_rw [mul_sum]
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  rw [integral_finsetSum]
  · rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    rw [integral_finsetSum]
    · rw [mul_sum]
      apply sum_congr rfl
      intro b hb
      rw [show (fun x : Sphere d => cf d a * coord i x ^ (2*(6-a)) * (cf d b * coord j x ^ (2*(6-b)))) =
          (fun x => (cf d a * cf d b) * (coord i x ^ (2*(6-a)) * coord j x ^ (2*(6-b)))) from by funext x; ring]
      rw [integral_const_mul, mul_left_comm, intM _ _ (by omega)]
    · intro b hb
      exact ci hd ((continuous_const.mul ((ccoord i).pow _)).mul (continuous_const.mul ((ccoord j).pow _)))
  · intro a ha
    apply ci hd
    exact continuous_finsetSum _ fun b hb => (continuous_const.mul ((ccoord i).pow _)).mul (continuous_const.mul ((ccoord j).pow _))

lemma dmom12 {d} (i : Fin d) (n : ℕ) (hn : n ≤ 12) : dd d 12 * mom i n = mm d n 0 := by
  have hs : dd d 12 = dd d n * dd (d+2*n) (12-n) := by
    rw [← ddadd, Nat.add_sub_of_le hn]
  rw [hs, mul_right_comm, mom_val]
  simp [mm]

lemma dmix12 {d} (i j : Fin d) (hij : i ≠ j) (p q : ℕ) (hn : p+q ≤ 12) :
    dd d 12 * (∫ x : Sphere d, coord i x ^ (2*p) * coord j x ^ (2*q) ∂(sphereProbability d)) = mm d p q := by
  have hs : dd d 12 = dd d (p+q) * dd (d+2*(p+q : ℕ)) (12-(p+q)) := by
    rw [← ddadd, Nat.add_sub_of_le hn]
  have hm := mom_mix i j hij p q
  have hchoose : (↑((2*(p+q)).choose (2*q)) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show 2*q ≤ 2*(p+q) by omega)).ne'
  unfold mm
  rw [hs, ← mom_val i (p+q)]
  field_simp
  linear_combination (dd d (p+q) * dd (d+2*(p+q : ℕ)) (12-(p+q))) * hm

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3000 in
lemma calc_cross (x : ℝ) :
    (∑ j ∈ range 7, ∑ k ∈ range 7, cf x j * cf x k * mm x (6-j) (6-k)) =
    dd x 11 * (x-2) * dd (x-2) 6 / 46080 := by
  norm_num [sum_range_succ, prod_range_succ, cf, mm, ff, dd, ascPochhammer_succ_eval, Nat.factorial, Nat.choose]
  ring

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3000 in
lemma calc_norm (x : ℝ) :
    (∑ j ∈ range 7, ∑ k ∈ range 7, cf x j * cf x k * mm x ((6-j)+(6-k)) 0) =
    dd x 11 * (x-2) * (ascPochhammer ℝ 12).eval (x-2) / 479001600 := by
  norm_num [sum_range_succ, prod_range_succ, cf, mm, ff, dd, ascPochhammer_succ_eval, Nat.factorial, Nat.choose]
  ring

noncomputable def oddD (x : ℝ) : ℝ := dd (x-1) 6
lemma factor12 (x : ℝ) : (ascPochhammer ℝ 12).eval (x-2) = dd (x-2) 6 * oddD x := by
  norm_num [ascPochhammer_succ_eval, oddD, dd, prod_range_succ]
  ring

lemma ratio_gt {x : ℝ} (hx : 100 ≤ x) : (2 / Real.sqrt x)^12 < 10395 / oddD x := by
  have hpos : 0 < x := by linarith
  have hodd : 0 < oddD x := ddpos (by linarith) _
  have hle : oddD x ≤ ((11/10 : ℝ)*x)^6 := by
    unfold oddD dd
    calc
      _ ≤ ∏ i ∈ range 6, ((11/10 : ℝ)*x) := by
        apply prod_le_prod
        · intro i hi
          have : 0 ≤ (i : ℝ) := by positivity
          linarith
        · intro i hi
          have : (i : ℝ) ≤ 5 := by exact_mod_cast (show i ≤ 5 by have := mem_range.mp hi; omega)
          linarith
      _ = _ := by simp
  rw [div_pow, show (12 : ℕ) = 2*6 by rfl, pow_mul (Real.sqrt x), Real.sq_sqrt hpos.le]
  norm_num
  apply (div_lt_div_iff₀ (pow_pos hpos _) hodd).mpr
  calc
    _ ≤ 4096 * (((11/10 : ℝ)*x)^6) := by gcongr
    _ < _ := by
      rw [mul_pow, ← mul_assoc]
      exact mul_lt_mul_of_pos_right (by norm_num) (pow_pos hpos _)

noncomputable def gg {d} (i : Fin d) (x : Sphere d) : ℝ := gegenbauer (((d:ℝ)-2)/2) 12 (coord i x)
lemma norm_ratio {d : ℕ} (i j : Fin d) (hd : (100 : ℝ) ≤ d) (hij : i ≠ j) :
    (∫ x : Sphere d, zonal (bs i) 12 x * zonal (bs j) 12 x ∂(sphereProbability d)) = 10395 / oddD d := by
  let A := dd d 11 * ((d : ℝ)-2) * dd ((d:ℝ)-2) 6
  let V := A * oddD d / (479001600 * dd d 12)
  have hDb : 0 < dd (d:ℝ) 12 := ddpos (by linarith) _
  have hA : 0 < A := mul_pos (mul_pos (ddpos (by linarith) _) (by linarith)) (ddpos (by linarith) _)
  have hO : 0 < oddD (d:ℝ) := ddpos (by linarith) _
  have hV : 0 < V := by dsimp [V]; positivity
  have hv (a : Fin d) : (∫ x : Sphere d, (gg a x)^2 ∂(sphereProbability d)) = V := by
    have H := (cross_form a a (fun p q => mm d (p+q) 0) (fun p q hpq => by
      simpa only [mom, pow_add, Nat.mul_add] using dmom12 a (p+q) hpq)).trans (calc_norm d)
    rw [factor12] at H
    apply mul_left_cancel₀ hDb.ne'
    simp only [pow_two]
    change dd d 12 * (∫ x : Sphere d, gg a x * gg a x ∂(sphereProbability d)) = _ at H
    rw [H]
    dsimp [V, A]
    field_simp
  have hc : (∫ x : Sphere d, gg i x * gg j x ∂(sphereProbability d)) = A / (46080 * dd d 12) := by
    have H := (cross_form i j _ (dmix12 i j hij)).trans (calc_cross d)
    apply mul_left_cancel₀ hDb.ne'
    change dd d 12 * (∫ x : Sphere d, gg i x * gg j x ∂(sphereProbability d)) = _ at H
    rw [H]
    dsimp [A]
    field_simp
  change (∫ x : Sphere d, (gg i x / Real.sqrt (∫ y : Sphere d, (gg i y)^2 ∂(sphereProbability d))) * (gg j x / Real.sqrt (∫ y : Sphere d, (gg j y)^2 ∂(sphereProbability d))) ∂(sphereProbability d)) = _
  rw [hv i, hv j]
  simp only [div_mul_div_comm, ← pow_two, Real.sq_sqrt hV.le, integral_div, hc]
  dsimp [V]
  field_simp [hA.ne', hO.ne', hDb.ne']
  <;> ring

end OMA.S_mo_431918

open OMA.S_mo_431918

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431918.main) := by
  rintro ⟨c, ε, hc, hε, _, H⟩
  have hc' : 1/2 ≤ c := by
    apply c_lower
    intro n hn
    obtain ⟨d, hd⟩ := exists_nat_gt (max (max 2 (2*(n : ℝ))) (2*(n : ℝ)/ε))
    have hd2 : (2 : ℝ) < d := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hd)
    have hdn : 2*n ≤ d := by
      have : (2*(n : ℝ)) < d := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hd)
      exact_mod_cast this.le
    have hdε : (↑(2*n : ℕ) : ℝ) ≤ ε * d := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm ε]
      exact (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hd) |>.le
    let i : Fin d := ⟨0, by exact_mod_cast (show (0:ℝ) < d by linarith)⟩
    have hsqrt : 1 ≤ Real.sqrt (d : ℝ) := Real.one_le_sqrt.mpr (by linarith)
    have h := H d (2*n) 1 (fun _ => bs i) (fun _ => 1) (by omega) hdε
      ((div_le_iff₀ (by linarith : 0 < Real.sqrt (d : ℝ))).2 (by simpa using hsqrt))
      (fun _ _ _ => by change |inner ℝ (b i) (b i)| ≤ 1; simp [bnorm])
    dsimp only at h
    have hk : (∑ _ : Fin (2*n), (1:ℕ)) = 2*n := by simp
    simp only [hk, fsphere1 i hd2, prod_const, card_univ, Fintype.card_fin, mul_one, mul_pow, pow_mul, Real.sq_sqrt (by positivity : (0:ℝ) ≤ d), Nat.cast_mul, Nat.cast_ofNat, integral_const_mul] at h
    exact (moment_lower d n hn hdn _ (mom_val i n)).trans (by simpa only [mom, pow_mul] using h)
  obtain ⟨d, hd⟩ := exists_nat_gt (max 100 (2/ε))
  have hd100 : (100 : ℝ) ≤ d := (le_max_left _ _).trans hd.le
  have hdε : (2 : ℝ) ≤ ε * d := by
    rw [mul_comm ε]
    exact ((div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hd)).le
  let i : Fin d := ⟨0, by exact_mod_cast (show (0:ℝ) < d by linarith)⟩
  let j : Fin d := ⟨1, by exact_mod_cast (show (1:ℝ) < d by linarith)⟩
  have hij : i ≠ j := by intro h; have hh := congrArg Fin.val h; change (0 : ℕ) = 1 at hh; omega
  let a : Fin 2 → Sphere d := ![bs i, bs j]
  have hp : ∀ p q : Fin 2, p ≠ q → |inner ℝ (a p).val (a q).val| ≤ 1 / Real.sqrt (d : ℝ) := by
    intro p q h
    fin_cases p <;> fin_cases q
    · exact (h rfl).elim
    · change |inner ℝ (b i) (b j)| ≤ _
      rw [bip, if_neg hij, abs_zero]
      positivity
    · change |inner ℝ (b j) (b i)| ≤ _
      rw [bip, if_neg (Ne.symm hij), abs_zero]
      positivity
    · exact (h rfl).elim
  have h := H d 2 (1/Real.sqrt (d:ℝ)) a (fun _ => 12) (by norm_num) (by exact hdε) le_rfl hp
  dsimp only at h
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, a, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  norm_num at h
  rw [norm_ratio i j hd100 hij, ← div_eq_mul_inv (2:ℝ) (Real.sqrt (d:ℝ))] at h
  have hs : 0 < Real.sqrt (d:ℝ) := Real.sqrt_pos.2 (by linarith)
  have hs2 : 2 ≤ Real.sqrt (d:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hb := Real.rpow_le_rpow_of_exponent_ge (div_pos (by norm_num : (0:ℝ) < 2) hs)
    ((div_le_iff₀ hs).2 (by simpa using hs2)) (show (12:ℝ) ≤ c*24 by linarith)
  rw [Real.rpow_ofNat] at hb
  exact (not_lt_of_ge (h.trans hb)) (ratio_gt hd100)
