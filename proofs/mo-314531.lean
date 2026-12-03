import OMAStatements.S_mo_314531

open scoped Manifold ContDiff
open OMA.S_mo_314531

lemma oma_unit_inner {n : ℕ} (p : UnitSphere n) : inner ℝ (p : Ambient n) (p : Ambient n) = 1 := by
  have hp : ‖(p : Ambient n)‖ = 1 := by simpa using p.property
  simp [hp]

lemma oma_upper (n k : ℕ) (h : k ∈ admissibleSizes n) : k ≤ 1 := by
  classical
  haveI : Fact (Module.finrank ℝ (Ambient n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨X, _, hli, hcurv⟩ := h
  by_contra! hk
  let p : UnitSphere n := ⟨EuclideanSpace.single (0 : Fin (n+1)) (1 : ℝ), by simp⟩
  let e : Fin 2 → Fin k := Fin.castLE (by omega)
  have he : Function.Injective e := fun i j h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
  let D := mfderiv (𝓡 n) (𝓘(ℝ, Ambient n)) (fun x : UnitSphere n => (x : Ambient n)) p
  have hD : Function.Injective D := injective_mvfderiv_subtypeVal_sphere p
  let Y : Fin 2 → Ambient n := fun i => D (X (e i) p)
  have hY : LinearIndependent ℝ Y := ((hli p).comp e he).map' D.toLinearMap (LinearMap.ker_eq_bot.mpr hD)
  have hd := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hY
  have hc := hcurv p (e 0) (e 1) (fun h => (by decide : (0 : Fin 2) ≠ 1) (he h))
  unfold roundSectionalCurvature at hc
  dsimp only at hc
  simp only [real_inner_smul_left, real_inner_smul_right, oma_unit_inner p,
    mul_one, neg_mul_neg, ← pow_two, neg_sq] at hc
  rw [mul_comm (inner ℝ (Y 1) (Y 1)) (inner ℝ (Y 0) (Y 0))] at hc
  have hd' : inner ℝ (Y 0) (Y 0) * inner ℝ (Y 1) (Y 1) - inner ℝ (Y 0) (Y 1) ^ 2 ≠ 0 := by
    simpa [Matrix.det_fin_two, Matrix.gram, pow_two, real_inner_comm (Y 1) (Y 0)] using hd
  rw [div_self hd'] at hc
  norm_num at hc

lemma oma_quarter (n m : ℕ) (h : n + 1 = m + m) :
    ∃ J : Ambient n →L[ℝ] Ambient n,
      (∀ x, inner ℝ x (J x) = 0) ∧ (∀ x, inner ℝ (J x) (J x) = inner ℝ x x) := by
  let E := EuclideanSpace ℝ (Fin m)
  let P : Ambient n ≃ₗᵢ[ℝ] WithLp 2 (E × E) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ((finCongr h).trans finSumFinEquiv.symm)).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin m ⊕ Fin m => ℝ))
  let L := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  let Q : E × E →L[ℝ] E × E := (-(ContinuousLinearMap.snd ℝ E E)).prod (ContinuousLinearMap.fst ℝ E E)
  let J := P.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (L.symm.toContinuousLinearMap.comp (Q.comp (L.toContinuousLinearMap.comp P.toContinuousLinearEquiv.toContinuousLinearMap)))
  have hJ (x : Ambient n) : P (J x) = WithLp.toLp 2 (-(P x).ofLp.2, (P x).ofLp.1) := by
    change P (P.symm (L.symm (Q (L (P x))))) = _
    rw [P.apply_symm_apply]
    rfl
  refine ⟨J, fun x => ?_, fun x => ?_⟩
  · rw [← P.inner_map_map, hJ, WithLp.prod_inner_apply]
    change inner ℝ (P x).ofLp.1 (-(P x).ofLp.2) + inner ℝ (P x).ofLp.2 (P x).ofLp.1 = 0
    rw [inner_neg_right, real_inner_comm (P x).ofLp.2 (P x).ofLp.1, neg_add_cancel]
  · rw [← P.inner_map_map (J x) (J x), hJ, ← P.inner_map_map x x,
      WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change inner ℝ (-(P x).ofLp.2) (-(P x).ofLp.2) + inner ℝ (P x).ofLp.1 (P x).ofLp.1 = _
    simp only [inner_neg_left, inner_neg_right, neg_neg, add_comm]

lemma oma_flow (n : ℕ) (J : Ambient n →L[ℝ] Ambient n)
    (hJ : ∀ x, inner ℝ x (J x) = 0)
    (hJJ : ∀ x, inner ℝ (J x) (J x) = inner ℝ x x) :
    ∃ G : ℝ × UnitSphere n → UnitSphere n,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ G ∧
      ∀ z, (G z : Ambient n) = Real.cos z.1 • (z.2 : Ambient n) + Real.sin z.1 • J z.2 := by
  haveI : Fact (Module.finrank ℝ (Ambient n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  let R := 𝓘(ℝ, ℝ)
  let I := 𝓡 n
  let A := 𝓘(ℝ, Ambient n)
  let coeS : UnitSphere n → Ambient n := Subtype.val
  have hcoe : ContMDiff I A ∞ coeS := contMDiff_coe_sphere
  have hn (p : UnitSphere n) : inner ℝ (coeS p) (coeS p) = 1 := oma_unit_inner p
  have hJ' (x : Ambient n) : inner ℝ (J x) x = 0 := (real_inner_comm _ _).trans (hJ x)
  let F (z : ℝ × UnitSphere n) := Real.cos z.1 • coeS z.2 + Real.sin z.1 • J (coeS z.2)
  have hF : ContMDiff (R.prod I) A ∞ F := by
    exact ((Real.contDiff_cos.contMDiff.comp contMDiff_fst).smul (hcoe.comp contMDiff_snd)).add
      ((Real.contDiff_sin.contMDiff.comp contMDiff_fst).smul ((J.contDiff.contMDiff.comp hcoe).comp contMDiff_snd))
  have hmem (z : ℝ × UnitSphere n) : F z ∈ Metric.sphere (0 : Ambient n) 1 := by
    have hh : inner ℝ (F z) (F z) = 1 := by
      dsimp only [F]
      rw [inner_add_left, inner_add_right, inner_add_right]
      simp only [real_inner_smul_left, real_inner_smul_right, hJ, hJ', hJJ, hn, mul_one, mul_zero, add_zero, zero_add]
      nlinarith [Real.sin_sq_add_cos_sq z.1]
    have hsq : ‖F z‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq _).symm.trans hh
    rw [Metric.mem_sphere, dist_zero_right]
    nlinarith [norm_nonneg (F z)]
  exact ⟨Set.codRestrict F _ hmem, hF.codRestrict_sphere hmem, fun _ => rfl⟩

lemma oma_smooth (n : ℕ) (G : ℝ × UnitSphere n → UnitSphere n)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ G)
    (hG0 : ∀ p, G (0,p) = p) :
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun p : UnitSphere n =>
      (⟨p, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) G (0,p) (1,0)⟩ : TangentBundle (𝓡 n) (UnitSphere n))) := by
  let R := 𝓘(ℝ, ℝ)
  let I := 𝓡 n
  have hz : ContMDiff I I.tangent ∞ (fun p : UnitSphere n => (⟨p, 0⟩ : TangentBundle I (UnitSphere n))) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace I)
  have ha : ContMDiff I R.tangent ∞ (fun _ : UnitSphere n => (⟨0, 1⟩ : TangentBundle R ℝ)) := contMDiff_const
  have hb : ContMDiff I (R.prod I).tangent ∞ (fun p : UnitSphere n =>
      (⟨(0,p), (1,0)⟩ : TangentBundle (R.prod I) (ℝ × UnitSphere n))) := by
    exact (contMDiff_equivTangentBundleProd_symm (I := R) (I' := I)).comp (ha.prodMk hz)
  have hc := (hG.contMDiff_tangentMap (m := ∞) (by simp)).comp hb
  refine hc.congr (fun p => ?_)
  exact congrArg (fun q : UnitSphere n => (⟨q, mfderiv (R.prod I) I G (0,p) (1,0)⟩ : TangentBundle I (UnitSphere n))) (hG0 p).symm

lemma oma_velocity (n : ℕ) (J : Ambient n →L[ℝ] Ambient n)
    (G : ℝ × UnitSphere n → UnitSphere n)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ G)
    (hform : ∀ z, (G z : Ambient n) = Real.cos z.1 • (z.2 : Ambient n) + Real.sin z.1 • J z.2)
    (p : UnitSphere n) :
    (mvfderiv (𝓡 n) (Subtype.val : UnitSphere n → Ambient n) (G (0,p)))
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) G (0,p) (1,0)) = J p := by
  haveI : Fact (Module.finrank ℝ (Ambient n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  let R := 𝓘(ℝ, ℝ)
  let I := 𝓡 n
  let A := 𝓘(ℝ, Ambient n)
  let coeS : UnitSphere n → Ambient n := Subtype.val
  have hcoe : ContMDiff I A ∞ coeS := contMDiff_coe_sphere
  let C : ℝ → ℝ × UnitSphere n := fun t => (t,p)
  have hC : ContMDiff R (R.prod I) ∞ C := contMDiff_id.prodMk contMDiff_const
  have hGd := hG.mdifferentiableAt (x := C 0) (by simp)
  have hCd := hC.mdifferentiableAt (x := 0) (by simp)
  have hcod := hcoe.mdifferentiableAt (x := G (C 0)) (by simp)
  let v : TangentSpace R (0 : ℝ) := (1 : ℝ)
  let w : TangentSpace (R.prod I) (C 0) := ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))
  have hv : mfderiv R (R.prod I) C 0 v = w := by
    have he : mfderiv R (R.prod I) C 0 = ContinuousLinearMap.inl ℝ (TangentSpace R 0) (TangentSpace I p) :=
      mfderiv_prod_left
    exact congrArg (fun L : TangentSpace R (0 : ℝ) →L[ℝ] TangentSpace (R.prod I) (C 0) => L v) he
  have hh : MDifferentiableAt (R.prod I) A (coeS ∘ G) (C 0) := hcod.comp _ hGd
  have h1 := mfderiv_comp_apply (f := C) (g := coeS ∘ G) 0 hh hCd v
  have h2 := mfderiv_comp_apply (f := G) (g := coeS) (C 0) hcod hGd w
  rw [hv, h2] at h1
  have hd : HasDerivAt ((coeS ∘ G) ∘ C) (J p) 0 := by
    have hfun : (coeS ∘ G) ∘ C = (fun t : ℝ => Real.cos t • coeS p) + (fun t : ℝ => Real.sin t • J (coeS p)) :=
      funext (fun t => hform (t,p))
    rw [hfun]
    change HasDerivAt ((fun t : ℝ => Real.cos t • coeS p) + (fun t : ℝ => Real.sin t • J (coeS p))) (J (coeS p)) 0
    simpa only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] using
      (((Real.hasDerivAt_cos 0).smul_const (coeS p)).add ((Real.hasDerivAt_sin 0).smul_const (J (coeS p))))
  change (mfderiv I A coeS (G (C 0))) (mfderiv (R.prod I) I G (C 0) w) = J p
  rw [← h1, mfderiv_eq_fderiv]
  change fderiv ℝ ((coeS ∘ G) ∘ C) 0 1 = J p
  rw [hd.hasFDerivAt.fderiv]
  change (1 : ℝ) • J p = J p
  exact one_smul _ _

lemma oma_lower (n m : ℕ) (h : n + 1 = m + m) : 1 ∈ admissibleSizes n := by
  obtain ⟨J, hJ, hJJ⟩ := oma_quarter n m h
  obtain ⟨G, hG, hform⟩ := oma_flow n J hJ hJJ
  have hG0 (p : UnitSphere n) : G (0,p) = p := by
    apply Subtype.ext
    simpa using hform (0,p)
  let V (p : UnitSphere n) : TangentSpace (𝓡 n) p := mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) G (0,p) (1,0)
  have hv (p : UnitSphere n) : V p ≠ 0 := by
    have he : (mvfderiv (𝓡 n) (Subtype.val : UnitSphere n → Ambient n) (G (0,p))) (V p) = J p :=
      oma_velocity n J G hG hform p
    intro hv0
    have he0 : (0 : TangentSpace (𝓡 n) (G (0,p))) = V p := hv0.symm
    rw [← he0, map_zero] at he
    have habs := (hJJ (p : Ambient n)).trans (oma_unit_inner p)
    rw [← he, inner_zero_left] at habs
    norm_num at habs
  refine ⟨fun _ => V, fun _ => oma_smooth n G hG hG0, fun p => ?_, fun p i j hij => ?_⟩
  · exact linearIndependent_unique_iff.mpr (hv p)
  · exact (hij (Subsingleton.elim i j)).elim

theorem OMA.solution : type_of% @OMA.S_mo_314531.main := by
  exact ⟨⟨oma_lower 3 2 (by norm_num), fun _ hk => oma_upper 3 _ hk⟩,
    ⟨oma_lower 7 4 (by norm_num), fun _ hk => oma_upper 7 _ hk⟩⟩
