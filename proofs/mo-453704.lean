import OMAStatements.S_mo_453704

open Filter Set OMA.S_mo_453704 PowerSeries Asymptotics

lemma exists_flat_u : ∃ u : SchwartzMap ℝ ℝ, (fun x => u x) =ᶠ[nhds 0] (fun _ => 1) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  refine ⟨b.hasCompactSupport.toSchwartzMap b.contDiff, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < b.rIn by norm_num [b])] with x hx
  exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)

lemma flat_series {f : ℝ → PowerSeries ℂ} {s : PowerSeries ℂ} {x : ℝ}
    (h : f =ᶠ[nhds x] fun _ => s) : seriesDeriv f x = 0 := by
  ext n
  have h' : (fun y => coeff n (f y)) =ᶠ[nhds x] (fun _ => coeff n s) := h.fun_comp (coeff n)
  simp [seriesDeriv, h'.deriv_eq]

noncomputable def flatStep (e : ℝ) (m : SeriesMatrix) : SeriesMatrix :=
  (X : PowerSeries ℂ) • (C (1 / 2 : ℂ) • (m ^ 2 + (sigma1 * m) ^ 2)) - scaledForcing e 1 0

noncomputable def flatMatrix (e : ℝ) : ℕ → SeriesMatrix
  | 0 => 0
  | k+1 => flatStep e (flatMatrix e k)

lemma flat_matrix (e : ℝ) (u : SchwartzMap ℝ ℝ)
    (hu : (fun x => u x) =ᶠ[nhds 0] (fun _ => 1)) (k : ℕ) :
    matrixIter u 0 e k =ᶠ[nhds 0] fun _ => flatMatrix e k := by
  induction k with
  | zero => exact Filter.EventuallyEq.rfl
  | succ k ih =>
    filter_upwards [hu, ih, eventually_eventually_nhds.mpr ih] with x hx hm hl
    have hl' : matrixIter u 0 e k =ᶠ[nhds x] fun _ => flatMatrix e k := hl
    have hd : (Matrix.of fun i j => seriesDeriv (fun y => matrixIter u 0 e k y i j) x) = 0 := by
      apply Matrix.ext
      intro i j
      exact flat_series (hl'.fun_comp (fun a => a i j))
    simp [matrixIter, flatMatrix, flatStep, hd, hm, hx]

noncomputable def flatScalar (c : ℂ) : ℕ → PowerSeries ℂ
  | 0 => 0
  | k+1 => X * (flatScalar c k ^ 2 - C c)

lemma flat_scalar (f : ℝ → ℂ) (c : ℂ) (hf : f =ᶠ[nhds 0] fun _ => c) (k : ℕ) :
    scalarIter f k =ᶠ[nhds 0] fun _ => flatScalar c k := by
  induction k with
  | zero => exact Filter.EventuallyEq.rfl
  | succ k ih =>
    filter_upwards [hf, ih, eventually_eventually_nhds.mpr ih] with x hx hm hl
    simp [scalarIter, flatScalar, flat_series hl, hm, hx]

lemma mul_c0 (a b : PowerSeries ℂ) : coeff 0 (a*b) = coeff 0 a * coeff 0 b := by
  simp [PowerSeries.coeff_mul]

lemma mul_c1 (a b : PowerSeries ℂ) : coeff 1 (a*b) = coeff 0 a * coeff 1 b + coeff 1 a * coeff 0 b := by
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]

lemma mul_c2 (a b : PowerSeries ℂ) : coeff 2 (a*b) = coeff 0 a * coeff 2 b + coeff 1 a * coeff 1 b + coeff 2 a * coeff 0 b := by
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, add_assoc]

lemma c0_X (a : PowerSeries ℂ) : coeff 0 (X*a) = 0 := by
  simp [mul_c0]

lemma flat_scalar_three : coeff 3 (flatScalar (-1) 4) = 1 := by
  norm_num [flatScalar, pow_two, PowerSeries.coeff_succ_X_mul, mul_c2, mul_c1, mul_c0, c0_X, PowerSeries.coeff_C]

lemma flat_scalar_zero (k : ℕ) : flatScalar 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [flatScalar, ih]

noncomputable def quad (m : SeriesMatrix) : SeriesMatrix := m ^ 2 + (sigma1 * m) ^ 2

lemma quad_entries (m : SeriesMatrix) :
    quad m = !![m 0 0 ^ 2 + m 0 1 * m 1 0 + (m 1 0 ^ 2 + m 1 1 * m 0 0),
      m 0 0 * m 0 1 + m 0 1 * m 1 1 + (m 1 0 * m 1 1 + m 1 1 * m 0 1);
      m 1 0 * m 0 0 + m 1 1 * m 1 0 + (m 0 0 * m 1 0 + m 0 1 * m 0 0),
      m 1 0 * m 0 1 + m 1 1 ^ 2 + (m 0 0 * m 1 1 + m 0 1 ^ 2)] := by
  have hs : sigma1 * m = !![m 1 0, m 1 1; m 0 0, m 0 1] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [sigma1, Matrix.mul_apply, Fin.sum_univ_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [quad, pow_two, hs, Matrix.mul_apply, Fin.sum_univ_two]

lemma flat_c0 (e : ℝ) (m : SeriesMatrix) (i j : Fin 2) :
    coeff 0 (flatStep e m i j) = -coeff 0 (scaledForcing e 1 0 i j) := by
  simp [flatStep, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

lemma flat_cs (e : ℝ) (m : SeriesMatrix) (i j : Fin 2) (n : ℕ) :
    coeff (n+1) (flatStep e m i j) = (1 / 2 : ℂ) * coeff n (quad m i j) - coeff (n+1) (scaledForcing e 1 0 i j) := by
  simp [flatStep, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, coeff_succ_X_mul, quad, mul_add]

noncomputable def r2c : ℂ := (Real.sqrt 2 : ℂ)

lemma r2c_sq : r2c ^ 2 = 2 := by
  unfold r2c
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

noncomputable def baseB (e : ℝ) : ℂ := -(e : ℂ) * r2c / 4

lemma forcing_0 (e : ℝ) (he : e ≠ 0) :
    coeff 0 (scaledForcing e 1 0 0 0) = 0 ∧
    coeff 0 (scaledForcing e 1 0 1 1) = 0 ∧
    coeff 0 (scaledForcing e 1 0 0 1) = -baseB e ∧
    coeff 0 (scaledForcing e 1 0 1 0) = -baseB e := by
  have hE : (e : ℂ) ≠ 0 := by exact_mod_cast he
  constructor
  · simp [scaledForcing]
  constructor
  · simp [scaledForcing]
  constructor <;>
    norm_num [scaledForcing, reciprocalRootOverT, baseB, r2c, pow_two, mul_c0, c0_X] <;>
    field_simp <;> ring_nf <;> simp [Complex.I_sq]

lemma forcing_1 (e : ℝ) :
    coeff 1 (scaledForcing e 1 0 0 0) = -1 ∧
    coeff 1 (scaledForcing e 1 0 1 1) = 0 ∧
    coeff 1 (scaledForcing e 1 0 0 1) = 0 ∧
    coeff 1 (scaledForcing e 1 0 1 0) = 0 := by
  norm_num [scaledForcing, reciprocalRootOverT, pow_two, mul_c1, mul_c0, c0_X, coeff_succ_X_mul, PowerSeries.coeff_C]

lemma forcing_diff_2 (e : ℝ) :
    coeff 2 (scaledForcing e 1 0 0 1) - coeff 2 (scaledForcing e 1 0 1 0) = r2c / (e : ℂ) := by
  norm_num [scaledForcing, reciprocalRootOverT, r2c, pow_two, mul_c2, mul_c1, mul_c0, c0_X, coeff_succ_X_mul, PowerSeries.coeff_C]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma forcing_3 (e : ℝ) :
    coeff 3 (scaledForcing e 1 0 0 0) = 0 ∧
    coeff 3 (scaledForcing e 1 0 1 1) = 0 := by
  norm_num [scaledForcing, PowerSeries.coeff_X]

lemma matrix_0 (e : ℝ) (he : e ≠ 0) (k : ℕ) :
    coeff 0 (flatMatrix e (k+1) 0 0) = 0 ∧
    coeff 0 (flatMatrix e (k+1) 1 1) = 0 ∧
    coeff 0 (flatMatrix e (k+1) 0 1) = baseB e ∧
    coeff 0 (flatMatrix e (k+1) 1 0) = baseB e := by
  obtain ⟨ha, hd, hb, hc⟩ := forcing_0 e he
  simp only [flatMatrix, flat_c0, ha, hd, hb, hc, neg_zero, neg_neg, and_self]

lemma matrix_1 (e : ℝ) (he : e ≠ 0) (k : ℕ) :
    coeff 1 (flatMatrix e (k+2) 0 0) = 1 + baseB e ^ 2 ∧
    coeff 1 (flatMatrix e (k+2) 1 1) = baseB e ^ 2 ∧
    coeff 1 (flatMatrix e (k+2) 0 1) = 0 ∧
    coeff 1 (flatMatrix e (k+2) 1 0) = 0 := by
  obtain ⟨ha, hd, hb, hc⟩ := matrix_0 e he k
  obtain ⟨fa, fd, fb, fc⟩ := forcing_1 e
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [show k+2 = (k+1)+1 by rfl, flatMatrix, flat_cs, quad_entries] <;>
    simp [-PowerSeries.coeff_zero_eq_constantCoeff, pow_two, mul_c0, ha, hd, hb, hc, fa, fd, fb, fc] <;> ring

lemma matrix_diff_2 (e : ℝ) (he : e ≠ 0) (k : ℕ) :
    coeff 2 (flatMatrix e (k+3) 1 0) - coeff 2 (flatMatrix e (k+3) 0 1) = r2c / (e : ℂ) + baseB e := by
  obtain ⟨ha, hd, hb, hc⟩ := matrix_0 e he (k+1)
  obtain ⟨ha', hd', hb', hc'⟩ := matrix_1 e he k
  rw [show k+3 = (k+2)+1 by rfl, flatMatrix, flat_cs, flat_cs, quad_entries]
  simp [mul_c1, ha, hd, hb, hc, ha', hd', hb', hc']
  linear_combination forcing_diff_2 e

lemma matrix_diff_3 (e : ℝ) (he : e ≠ 0) :
    coeff 3 (flatMatrix e 4 0 0) - coeff 3 (flatMatrix e 4 1 1) = (e : ℂ)^2 / 4 := by
  obtain ⟨ha, hd, hb, hc⟩ := matrix_0 e he 2
  obtain ⟨ha', hd', hb', hc'⟩ := matrix_1 e he 1
  obtain ⟨fa, fd⟩ := forcing_3 e
  calc
    _ = 1/2 + (baseB e)^2 + baseB e * (coeff 2 (flatMatrix e 3 1 0) - coeff 2 (flatMatrix e 3 0 1)) := by
      rw [show 4 = 3+1 by rfl, flatMatrix, flat_cs, flat_cs, quad_entries]
      simp [pow_two, mul_c2, ha, hd, hb, hc, ha', hd', hb', hc', fa, fd]
      ring
    _ = _ := by
      have hE : (e : ℂ) ≠ 0 := by exact_mod_cast he
      have hp : baseB e * (r2c / (e : ℂ)) = -(1/2 : ℂ) := calc
        _ = -(r2c ^ 2) / 4 := by
          unfold baseB
          field_simp
        _ = _ := by rw [r2c_sq]; norm_num
      have hb2 : baseB e ^ 2 = (e : ℂ)^2 / 8 := calc
        _ = (e : ℂ)^2 * r2c ^ 2 / 16 := by unfold baseB; ring
        _ = _ := by rw [r2c_sq]; ring
      rw [matrix_diff_2 e he 0, mul_add, hp, ← pow_two, hb2]
      ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453704.main) := by
  intro h
  obtain ⟨u, hu⟩ := exists_flat_u
  have hφ : scalarIter (fun y => -(u y : ℂ)) 4 0 = flatScalar (-1) 4 := by
    apply (flat_scalar _ _ ?_ 4).eq_of_nhds
    filter_upwards [hu] with x hx
    simp [hx]
  have hψ : scalarIter (fun y => ((0 : SchwartzMap ℝ ℝ) y : ℂ)) 4 0 = 0 := by
    rw [← flat_scalar_zero 4]
    exact (flat_scalar _ _ (by simp) 4).eq_of_nhds
  have hb := h u 0 3 0
  have ht : Tendsto (fun e : ℝ => e^2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hh : ContinuousAt (fun e : ℝ => e^2) 0 := by fun_prop
    simpa using hh.tendsto.mono_left nhdsWithin_le_nhds
  have hz := (hb.1.sub hb.2).trans_tendsto ht
  have hlim : Tendsto (fun e : ℝ => (e : ℂ)^2 / 4 - 1) (nhdsWithin 0 (Ioi 0)) (nhds (-1)) := by
    have hh : ContinuousAt (fun e : ℝ => (e : ℂ)^2 / 4 - 1) 0 := by fun_prop
    simpa using hh.tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun e : ℝ =>
      (coeff 3 (matrixIter u 0 e 4 0 0 0) - coeff 3 (scalarIter (fun y => -(u y : ℂ)) 4 0)) -
      (coeff 3 (matrixIter u 0 e 4 0 1 1) - coeff 3 (scalarIter (fun y => ((0 : SchwartzMap ℝ ℝ) y : ℂ)) 4 0)))
      =ᶠ[nhdsWithin 0 (Ioi 0)] (fun e => (e : ℂ)^2 / 4 - 1) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with e he
    rw [hφ, hψ, flat_scalar_three, (flat_matrix e u hu 4).eq_of_nhds]
    simp only [map_zero, sub_zero]
    linear_combination matrix_diff_3 e (ne_of_gt he)
  have : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := by infer_instance
  have hh : (-1 : ℂ) = 0 := tendsto_nhds_unique hlim ((tendsto_congr' heq).mp hz)
  norm_num at hh