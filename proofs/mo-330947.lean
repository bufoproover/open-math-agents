import OMAStatements.S_mo_330947

open OMA.S_mo_330947 Set Filter MeasureTheory InnerProductSpace Complex Metric
open scoped ContDiff Topology

lemma isoHarmonic {X Y F : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup F] [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y]
    [NormedSpace ℝ F] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) (g : Y → F) (x : X) (h : HarmonicAt g (e x)) :
    HarmonicAt (g ∘ e) x := by
  have hdiff : ContDiffAt ℝ 2 (g ∘ e) x := h.1.comp x e.toContinuousLinearEquiv.contDiff.contDiffAt
  refine ⟨hdiff, ?_⟩
  filter_upwards [e.continuous.continuousAt.eventually h.2] with y hy
  let b := stdOrthonormalBasis ℝ X
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (b.map e)] at hy
  change (∑ i, iteratedFDeriv ℝ 2 (g ∘ e) y ![b i, b i]) = 0
  change (∑ i, iteratedFDeriv ℝ 2 g (e y) ![b.map e i, b.map e i]) = 0 at hy
  rw [← hy]
  apply Finset.sum_congr rfl
  intro i hi
  have he := e.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right g
    (s := Set.univ) uniqueDiffOn_univ (x := y) (Set.mem_univ _) 2
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at he
  rw [show g ∘ e = g ∘ e.toContinuousLinearEquiv from rfl, he]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, OrthonormalBasis.map_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

noncomputable def planarIso : ℂ ≃ₗᵢ[ℝ] E 2 := Complex.orthonormalBasisOneI.repr
noncomputable def quadDisk (x : E 2) : E 2 := planarIso (planarIso.symm x ^ 2)

lemma quadDisk_smooth : SmoothHarmonic quadDisk := by
  have ha (z : ℂ) : AnalyticAt ℂ (fun z : ℂ => z ^ 2) z := analyticAt_id.pow 2
  have han (x : E 2) : AnalyticAt ℝ quadDisk x :=
    (planarIso.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp
      (((ha (planarIso.symm x)).restrictScalars (𝕜 := ℝ)).comp
        (planarIso.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt x))
  refine ⟨(contDiff_iff_contDiffAt.mpr fun x => (han x).contDiffAt).contDiffOn, fun x _ => han x, ?_⟩
  intro x hx
  exact (isoHarmonic planarIso.symm _ x (ha _).harmonicAt).comp_CLM planarIso.toContinuousLinearEquiv.toContinuousLinearMap

lemma jacMat (L : ℂ →L[ℝ] ℂ) : L.det = (L 1).re * (L I).im - (L I).re * (L 1).im := by
  rw [ContinuousLinearMap.det, ←LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

lemma quadAt (z : ℂ) : HasFDerivAt (fun z : ℂ => z ^ 2)
    ((ContinuousLinearMap.mul ℂ ℂ (2 * z)).restrictScalars ℝ) z := by
  have h : HasFDerivAt (fun u : ℂ => u * u)
      (z • ContinuousLinearMap.id ℝ ℂ + z • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).mul (hasFDerivAt_id (𝕜 := ℝ) z)
  have he : z • ContinuousLinearMap.id ℝ ℂ + z • ContinuousLinearMap.id ℝ ℂ =
      (ContinuousLinearMap.mul ℂ ℂ (2 * z)).restrictScalars ℝ := by
    ext u
    change z * u + z * u = (2 * z) * u
    ring
  rw [he] at h
  simpa only [pow_two] using h

lemma ball_unique : UniqueDiffOn ℝ (D 2) := by
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  refine ⟨0, interior_mono ball_subset_closedBall ?_⟩
  rw [isOpen_ball.interior_eq]
  exact mem_ball_self zero_lt_one

lemma detTransport (L : ℂ →L[ℝ] ℂ) :
    (planarIso.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (L.comp planarIso.symm.toContinuousLinearEquiv.toContinuousLinearMap)).det = L.det :=
  LinearMap.det_conj L.toLinearMap planarIso.toLinearEquiv

lemma quadDisk_ae : ∀ᵐ x ∂ballMeasure 2, 0 < jacobian quadDisk x := by
  have h0' : ∀ᵐ x : E 2 ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using (measure_singleton (μ := volume) (0 : E 2))
  have h0 : ∀ᵐ x : E 2 ∂ballMeasure 2, x ≠ 0 := ae_mono Measure.restrict_le_self h0'
  filter_upwards [h0, ae_restrict_mem (μ := (volume : Measure (E 2))) isClosed_closedBall.measurableSet] with x hx hxD
  have hd := planarIso.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
    ((quadAt (planarIso.symm x)).comp x planarIso.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)
  change HasFDerivAt quadDisk _ x at hd
  rw [jacobian, ballDeriv, hd.hasFDerivWithinAt.fderivWithin (ball_unique x hxD), detTransport, jacMat]
  have hz : planarIso.symm x ≠ 0 := by simpa using hx
  have hp := Complex.normSq_pos.mpr hz
  rw [Complex.normSq_apply] at hp
  simp [Complex.mul_re, Complex.mul_im]
  nlinarith

noncomputable def wir (L : ℂ →L[ℝ] ℂ) : ℂ := L 1 - I * L I

lemma wir_ne (L : ℂ →L[ℝ] ℂ) (h : 0 < L.det) : wir L ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp [wir, Complex.mul_re, Complex.mul_im] at hre him
  rw [jacMat, eq_neg_of_add_eq_zero_left hre, sub_eq_zero.mp him] at h
  nlinarith [sq_nonneg (L I).im, sq_nonneg (L I).re]

lemma wir_analytic {g : ℂ → ℂ} {x : ℂ} (h : HarmonicAt g x) :
    AnalyticAt ℂ (fun z => wir (fderiv ℝ g z)) x := by
  have hr := HarmonicAt.analyticAt_complex_partial (h.comp_CLM Complex.reCLM)
  have hi := HarmonicAt.analyticAt_complex_partial (h.comp_CLM Complex.imCLM)
  have hh := hr.add ((analyticAt_const (v := I)).mul hi)
  refine hh.congr ?_
  filter_upwards [h.eventually] with z hz
  have hd := hz.1.differentiableAt (by decide)
  dsimp only [Pi.add_apply, Pi.mul_apply]
  rw [(Complex.reCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv,
    (Complex.imCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv, wir]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

noncomputable def wirE (L : E 2 →L[ℝ] E 2) : ℂ :=
  wir (planarIso.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (L.comp planarIso.toContinuousLinearEquiv.toContinuousLinearMap))

lemma wirE_sub (L M : E 2 →L[ℝ] E 2) : wirE (L - M) = wirE L - wirE M := by
  change planarIso.symm ((L - M) (planarIso 1)) - I * planarIso.symm ((L - M) (planarIso I)) =
    (planarIso.symm (L (planarIso 1)) - I * planarIso.symm (L (planarIso I))) -
    (planarIso.symm (M (planarIso 1)) - I * planarIso.symm (M (planarIso I)))
  simp only [sub_apply, map_sub]
  ring

lemma wirE_bound (L : E 2 →L[ℝ] E 2) : ‖wirE L‖ ≤ 2 * ‖L‖ := by
  change ‖planarIso.symm (L (planarIso 1)) - I * planarIso.symm (L (planarIso I))‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  simpa only [norm_mul, norm_I, norm_one, one_mul, mul_one, LinearIsometryEquiv.norm_map, two_mul] using
    add_le_add (L.le_opNorm (planarIso 1)) (L.le_opNorm (planarIso I))

lemma iso_mem (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : planarIso z ∈ interior (D 2) := by
  apply interior_mono ball_subset_closedBall
  rw [isOpen_ball.interior_eq]
  simpa only [mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hz

lemma inCoords (w : E 2 → E 2) (hw : SmoothHarmonic w) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    fderiv ℝ (fun z => planarIso.symm (w (planarIso z))) z =
      planarIso.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ballDeriv w (planarIso z)).comp planarIso.toContinuousLinearEquiv.toContinuousLinearMap) := by
  have hm := iso_mem z hz
  have hd := (hw.2.1 _ hm).differentiableAt.hasFDerivAt
  have he := planarIso.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
    (hd.comp z planarIso.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)
  rw [ballDeriv, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hm)]
  exact he.fderiv

lemma mapDiskMeasure (r : ℝ) :
    Measure.map planarIso (volume.restrict (closedBall (0 : ℂ) r)) =
      volume.restrict (closedBall (0 : E 2) r) := by
  have hp : planarIso ⁻¹' closedBall (0 : E 2) r = closedBall (0 : ℂ) r := by
    ext z
    simp only [mem_preimage, mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
  exact hp ▸ (planarIso.measurePreserving.restrict_preimage measurableSet_closedBall).map_eq

lemma wirLp (v : E 2 → (E 2 →L[ℝ] E 2)) :
    eLpNorm (fun z => wirE (v (planarIso z))) 2 (volume.restrict (closedBall (0 : ℂ) (3 / 4))) ≤
      2 * eLpNorm v 2 (ballMeasure 2) := by
  have hm := planarIso.toMeasurableEquiv.measurableEmbedding.eLpNorm_map_measure
    (g := fun x : E 2 => wirE (v x)) (p := 2) (μ := volume.restrict (closedBall (0 : ℂ) (3 / 4)))
  change eLpNorm _ _ (Measure.map planarIso _) = eLpNorm (fun z => wirE (v (planarIso z))) _ _ at hm
  rw [← hm, mapDiskMeasure]
  have hl : volume.restrict (closedBall (0 : E 2) (3 / 4)) ≤ ballMeasure 2 :=
    Measure.restrict_mono (closedBall_subset_closedBall (by norm_num)) le_rfl
  refine (eLpNorm_mono_measure _ hl).trans ?_
  calc
    _ ≤ eLpNorm ((2 : ℝ) • v) 2 (ballMeasure 2) := by
      apply eLpNorm_mono
      intro x
      simpa [norm_smul] using wirE_bound (v x)
    _ = _ := by
      have h₂ : ‖(2 : ℝ)‖ₑ = (2 : ENNReal) := by
        rw [← ofReal_norm]
        norm_num
      simpa only [h₂] using eLpNorm_const_smul (2 : ℝ) v 2 (ballMeasure 2)

lemma quadW (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    wirE (ballDeriv quadDisk (planarIso z)) = 4 * z := by
  have he := inCoords quadDisk quadDisk_smooth z hz
  have hf : (fun z => planarIso.symm (quadDisk (planarIso z))) = fun z : ℂ => z ^ 2 := by
    funext u
    simp [quadDisk]
  rw [hf, (quadAt z).fderiv] at he
  rw [wirE, ← he]
  change (2 * z) * 1 - I * ((2 * z) * I) = 4 * z
  calc
    _ = 2 * z - (2 * z) * (I * I) := by ring
    _ = _ := by rw [I_mul_I]; ring

lemma extractApprox (w : ℕ → E 2 → E 2)
    (hw : ∀ k, SmoothHarmonic (w k) ∧ ∀ x ∈ D 2, 0 < jacobian (w k) x)
    (hlim : Tendsto (fun k => eLpNorm (fun x => ballDeriv (w k) x - ballDeriv quadDisk x) 2
      (ballMeasure 2)) atTop (𝓝 0)) :
    ∃ a : ℕ → ℂ → ℂ,
      (∀ k, AnalyticOnNhd ℂ (a k) (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, a k z ≠ 0) ∧
      Tendsto (fun k => eLpNorm (fun z => a k z - 4 * z) 2
        (volume.restrict (closedBall (0 : ℂ) (3 / 4)))) atTop (𝓝 0) := by
  let a : ℕ → ℂ → ℂ := fun k z => wirE (ballDeriv (w k) (planarIso z))
  refine ⟨a, ?_, ?_⟩
  · intro k
    refine ⟨?_, ?_⟩
    · have he : EqOn (fun z => wir (fderiv ℝ (fun u => planarIso.symm (w k (planarIso u))) z))
          (a k) (ball 0 1) := by
        intro z hz
        dsimp only
        rw [inCoords _ (hw k).1 z hz]
        rfl
      intro z hz
      apply (wir_analytic ((isoHarmonic planarIso (w k) z ((hw k).1.2.2 _ (iso_mem z hz))).comp_CLM
        planarIso.symm.toContinuousLinearEquiv.toContinuousLinearMap)).congr
      have hh : ∀ᶠ y in 𝓝 z, y ∈ ball (0 : ℂ) 1 := isOpen_ball.mem_nhds hz
      exact hh.mono (fun _ hy => he hy)
    · intro z hz
      apply wir_ne
      have hh := (hw k).2 _ (interior_subset (iso_mem z hz))
      unfold jacobian at hh
      have he : (planarIso.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((ballDeriv (w k) (planarIso z)).comp planarIso.toContinuousLinearEquiv.toContinuousLinearMap)).det =
          (ballDeriv (w k) (planarIso z)).det :=
        LinearMap.det_conj (ballDeriv (w k) (planarIso z)).toLinearMap planarIso.symm.toLinearEquiv
      rwa [he]
  · have hlim' := (ENNReal.continuous_const_mul (a := (2 : ENNReal)) (by norm_num)).continuousAt.tendsto.comp hlim
    simp only [mul_zero, Function.comp_def] at hlim'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim' (fun _ => bot_le) fun k => ?_
    let v := fun x => ballDeriv (w k) x - ballDeriv quadDisk x
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (wirLp v)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℂ)) measurableSet_closedBall] with z hz
    have hz' : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num : (3 / 4 : ℝ) < 1) hz
    change a k z - 4 * z = wirE (ballDeriv (w k) (planarIso z) - ballDeriv quadDisk (planarIso z))
    rw [wirE_sub, quadW z hz']

lemma circleMeanShift {g : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 r)) :
    (∫ t in Ioo (-Real.pi) Real.pi, g (Complex.polarCoord.symm (r, t))) = (2 * Real.pi) • g 0 := by
  have hav := InnerProductSpace.HarmonicOnNhd.circleAverage_eq (R := r) (c := 0)
    (fun z hz => (hg z (by simpa [abs_of_nonneg hr] using hz)).harmonicAt)
  rw [Real.circleAverage_def] at hav
  have hπ : 0 < 2 * Real.pi := by positivity
  have hπ' : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hav' : (∫ θ : ℝ in 0..2 * Real.pi, g (circleMap 0 r θ)) = (2 * Real.pi) • g 0 := by
    rw [← hav, smul_smul, mul_inv_cancel₀ hπ.ne', one_smul]
  have hp : Function.Periodic (fun θ => g (circleMap 0 r θ)) (2 * Real.pi) :=
    fun θ => congrArg g (periodic_circleMap 0 r θ)
  have he := hp.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add, hav'] at he
  rw [intervalIntegral.integral_of_le hπ', integral_Ioc_eq_integral_Ioo] at he
  have hp' (t : ℝ) : (Complex.polarCoord.symm (r, t) : ℂ) = circleMap 0 r t := by
    simp [circleMap, Complex.exp_mul_I]
  simp only [hp']
  exact he

lemma polarMean {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (closedBall 0 (1 / 4))) :
    (∫ p in ball (0 : ℂ) (1 / 4), g p) = (Real.pi / 16) • g 0 := by
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
  let H : ℝ × ℝ → ℂ := fun p => p.1 • g (Complex.polarCoord.symm p)
  let S := Ioo (0 : ℝ) (1 / 4) ×ˢ Ioo (-Real.pi) Real.pi
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have ht : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hs : S ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact Set.prod_mono (fun _ hp => hp.1) Subset.rfl
  have heq : EqOn (fun p : ℝ × ℝ => p.1 • (ball (0 : ℂ) (1 / 4)).indicator g (Complex.polarCoord.symm p))
      (S.indicator H) polarCoord.target := by
    intro p hp
    rw [polarCoord_target] at hp
    have hp0 : 0 < p.1 := hp.1
    have hm : Complex.polarCoord.symm p ∈ ball (0 : ℂ) (1 / 4) ↔ p ∈ S := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp0]
      change p.1 < 1 / 4 ↔ (0 < p.1 ∧ p.1 < 1 / 4) ∧ p.2 ∈ Ioo (-Real.pi) Real.pi
      simp only [hp0, hp.2, true_and, and_true]
    dsimp only
    by_cases h : p ∈ S
    · rw [indicator_of_mem (hm.mpr h), indicator_of_mem h]
    · rw [indicator_of_notMem (mt hm.mp h), indicator_of_notMem h, smul_zero]
  rw [setIntegral_congr_fun ht heq, setIntegral_indicator hS, inter_eq_right.mpr hs]
  have hcont : ContinuousOn H (Icc (0 : ℝ) (1 / 4) ×ˢ Icc (-Real.pi) Real.pi) := by
    have hp : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
      simp only [Complex.polarCoord_symm_apply]
      fun_prop
    exact continuous_fst.continuousOn.smul (hg.continuousOn.comp hp.continuousOn (by
      intro p hp'
      have hp0 : 0 ≤ p.1 := hp'.1.1
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_nonneg hp0]
      exact hp'.1.2))
  have hi : IntegrableOn H S (volume.prod volume) :=
    (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  change (∫ x in Ioo (0 : ℝ) (1 / 4) ×ˢ Ioo (-Real.pi) Real.pi, H x ∂volume.prod volume) = _
  rw [setIntegral_prod H hi]
  calc
    _ = ∫ r in Ioo (0 : ℝ) (1 / 4), r • ((2 * Real.pi) • g 0) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      simp only [H, integral_smul]
      rw [circleMeanShift hr.1.le (hg.mono (closedBall_subset_closedBall hr.2.le))]
    _ = _ := by
      rw [integral_smul_const, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4), integral_id, smul_smul]
      congr 1
      ring

lemma smallErrorRoot {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a (closedBall 0 (1 / 4)))
    (hn : ∀ z ∈ closedBall (0 : ℂ) (1 / 4), a z ≠ 0)
    (he : ∀ z ∈ closedBall (0 : ℂ) (1 / 4), ‖a z - 4 * z‖ < 1 / 2) : False := by
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  have hc : closure (ball (0 : ℂ) (1 / 4)) = closedBall 0 (1 / 4) := closure_ball _ hr.ne'
  have hi : AnalyticOnNhd ℂ (fun z => (a z)⁻¹) (closedBall 0 (1 / 4)) :=
    fun z hz => (ha z hz).inv (hn z hz)
  have hd : DiffContOnCl ℂ (fun z => (a z)⁻¹) (ball 0 (1 / 4)) :=
    ⟨(hi.mono ball_subset_closedBall).differentiableOn, by rw [hc]; exact hi.continuousOn⟩
  have hb : ∀ z ∈ frontier (ball (0 : ℂ) (1 / 4)), ‖(a z)⁻¹‖ ≤ 2 := by
    intro z hz
    rw [frontier_ball _ hr.ne'] at hz
    have hzn : ‖z‖ = 1 / 4 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have ha' := he z (sphere_subset_closedBall hz)
    have h4 : ‖(4 : ℂ) * z‖ = 1 := by
      rw [norm_mul, hzn]
      norm_num
    have ht := norm_sub_le (4 * z - a z) (-(a z))
    rw [sub_neg_eq_add, sub_add_cancel, h4, norm_neg, norm_sub_rev (4 * z)] at ht
    have hp : (1 / 2 : ℝ) ≤ ‖a z‖ := by linarith
    rw [norm_inv, inv_eq_one_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hp)]
    linarith
  have hm := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hb
    (z := 0) (subset_closure (mem_ball_self hr))
  have hz := he 0 (mem_closedBall_self hr.le)
  simp only [mul_zero, sub_zero] at hz
  have hz' : 0 < ‖a 0‖ := norm_pos_iff.mpr (hn 0 (mem_closedBall_self hr.le))
  rw [norm_inv, inv_eq_one_div, div_le_iff₀ hz'] at hm
  linarith

lemma centeredBound {h : ℂ → ℂ}
    (hmean : ∀ z ∈ closedBall (0 : ℂ) (1 / 4),
      (∫ p in ball (0 : ℂ) (1 / 4), h (p + z)) = (Real.pi / 16) • h z)
    (hi : IntegrableOn h (closedBall (0 : ℂ) (3 / 4)))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (1 / 4)) :
    Real.pi / 16 * ‖h z‖ ≤ ∫ p in closedBall (0 : ℂ) (3 / 4), ‖h p‖ := by
  let S := closedBall (0 : ℂ) (3 / 4)
  let H : ℂ → ℝ := S.indicator (fun p => ‖h p‖)
  have hS : MeasurableSet S := isClosed_closedBall.measurableSet
  have hHI : Integrable H := (integrable_indicator_iff hS).mpr hi.norm
  have hb : ∀ p ∈ ball (0 : ℂ) (1 / 4), p + z ∈ S := by
    intro p hp
    rw [mem_ball, dist_zero_right] at hp
    rw [mem_closedBall, dist_zero_right] at hz
    change p + z ∈ closedBall (0 : ℂ) (3 / 4)
    rw [mem_closedBall, dist_zero_right]
    linarith [norm_add_le p z]
  calc
    _ = ‖∫ p in ball (0 : ℂ) (1 / 4), h (p + z)‖ := by
      rw [hmean z hz, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < Real.pi / 16)]
    _ ≤ ∫ p in ball (0 : ℂ) (1 / 4), ‖h (p + z)‖ := norm_integral_le_integral_norm _
    _ = ∫ p in ball (0 : ℂ) (1 / 4), H (p + z) := by
      apply setIntegral_congr_fun measurableSet_ball
      intro p hp
      exact (indicator_of_mem (hb p hp) (fun p => ‖h p‖)).symm
    _ ≤ ∫ p : ℂ, H (p + z) := by
      exact setIntegral_le_integral (hHI.comp_add_right z) (ae_of_all _ fun p =>
        indicator_nonneg (fun _ _ => norm_nonneg _) _)
    _ = _ := by rw [integral_add_right_eq_self]; exact integral_indicator hS

lemma complexObstruction (a : ℕ → ℂ → ℂ)
    (ha : ∀ k, AnalyticOnNhd ℂ (a k) (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, a k z ≠ 0)
    (ht : Tendsto (fun k => eLpNorm (fun z => a k z - 4 * z) 2
        (volume.restrict (closedBall (0 : ℂ) (3 / 4)))) atTop (𝓝 0)) : False := by
  let S := closedBall (0 : ℂ) (3 / 4)
  let μ := volume.restrict S
  let d : ℕ → ℂ → ℂ := fun k z => a k z - 4 * z
  have hda (k : ℕ) : AnalyticOnNhd ℂ (d k) (ball 0 1) :=
    fun z hz => (ha k).1 z hz |>.sub (analyticAt_const.mul analyticAt_id)
  have hs : IsCompact S := isCompact_closedBall _ _
  have hdi (k : ℕ) : Integrable (d k) μ :=
    ((hda k).mono (closedBall_subset_ball (by norm_num : (3 / 4 : ℝ) < 1))).continuousOn.integrableOn_compact hs
  let C := μ univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal)
  have hμ : μ univ ≠ ⊤ := by rw [Measure.restrict_apply_univ]; exact hs.measure_lt_top.ne
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hμ
  have hlt : Tendsto (fun k => eLpNorm (d k) 2 μ * C) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using (ENNReal.continuous_mul_const hC).continuousAt.tendsto.comp ht
  have hle (k : ℕ) : eLpNorm (d k) 1 μ ≤ eLpNorm (d k) 2 μ * C :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) (hdi k).aestronglyMeasurable
  have hlt' : Tendsto (fun k => eLpNorm (d k) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlt (fun _ => bot_le) hle
  have hlim : Tendsto (fun k => ∫ p, ‖d k p‖ ∂μ) atTop (𝓝 0) := by
    have he : (fun k => ∫ p, ‖d k p‖ ∂μ) = fun k => (eLpNorm (d k) 1 μ).toReal := by
      funext k
      rw [eLpNorm_one_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm (hdi k).aestronglyMeasurable]
    rw [he]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlt'
  have hpos : 0 < Real.pi / 16 / 2 := by positivity
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hlim).2 _ hpos).exists
  have hsub : closedBall (0 : ℂ) (1 / 4) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  refine smallErrorRoot ((ha k).1.mono hsub) (fun z hz => (ha k).2 z (hsub hz)) fun z hz => ?_
  have hmean (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) (1 / 4)) :
      (∫ p in ball (0 : ℂ) (1 / 4), d k (p + u)) = (Real.pi / 16) • d k u := by
    have haa : AnalyticOnNhd ℂ (fun p => d k (p + u)) (closedBall 0 (1 / 4)) := by
      intro p hp
      have hm : p + u ∈ ball (0 : ℂ) 1 := by
        simp only [mem_closedBall, mem_ball, dist_zero_right] at hp hu ⊢
        linarith [norm_add_le p u]
      have hp' : AnalyticAt ℂ (fun q : ℂ => q + u) p := analyticAt_id.add analyticAt_const
      exact AnalyticAt.comp (g := d k) (f := fun q : ℂ => q + u) (x := p) (hda k (p + u) hm) hp'
    simpa only [zero_add] using polarMean haa
  have hb := centeredBound hmean (hdi k) hz
  change Real.pi / 16 * ‖d k z‖ ≤ ∫ p, ‖d k p‖ ∂μ at hb
  change ‖d k z‖ < 1 / 2
  apply lt_of_mul_lt_mul_left _ (le_of_lt (by positivity : 0 < Real.pi / 16))
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330947.main) := by
  intro h
  obtain ⟨w, hw, _, hlim⟩ := h 2 (by norm_num) quadDisk quadDisk_smooth quadDisk_ae
  obtain ⟨a, ha, ht⟩ := extractApprox w hw hlim
  exact complexObstruction a ha ht