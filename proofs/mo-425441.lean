import OMAStatements.S_mo_425441

open MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal BigOperators Topology Manifold
open OMA.S_mo_425441
namespace OMA

lemma basis_sum {n : ℕ} (h : Rn n) : (∑ i : Fin n, h i • EuclideanSpace.single i (1 : ℝ)) = h := by
  classical
  simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr h

lemma coord_le {n : ℕ} (h : Rn n) (i : Fin n) : ‖h i‖ ≤ ‖h‖ := by
  simpa [Real.norm_eq_abs, EuclideanSpace.inner_single_left] using abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ)) h

lemma tv_dir {n : ℕ} (hn : 0 < n) (g : Rn n → Rn n) (hg : totalVariation g < ⊤)
    (a : Fin n) (h : Rn n) (ψ : Rn n → ℝ) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hb : ∀ x, ‖ψ x‖ ≤ 1) :
    (∫ x, g x a * fderiv ℝ ψ x h) ≤ (n : ℝ) * ‖h‖ * (totalVariation g).toReal := by
  classical
  by_cases hh : h = 0
  · simp [hh]
  let d : ℝ := n * ‖h‖
  have hd : 0 < d := mul_pos (by exact_mod_cast hn) (norm_pos_iff.mpr hh)
  let v : EuclideanSpace ℝ (Fin n × Fin n) := ∑ i : Fin n, h i • EuclideanSpace.single (a,i) (1 : ℝ)
  have hv (b i : Fin n) : v (b,i) = if a = b then h i else 0 := by
    let L := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n × Fin n => ℝ) (b,i)
    change L v = _
    rw [show v = _ from rfl, map_sum]
    by_cases hab : a = b
    · subst b
      simp [L, PiLp.single_apply, mul_ite]
    · have hba := Ne.symm hab
      simp [L, hab, hba]
  have hvn : ‖v‖ ≤ d := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul, PiLp.norm_single, norm_one, mul_one]
    calc
      (∑ i, ‖h i‖) ≤ ∑ _ : Fin n, ‖h‖ := Finset.sum_le_sum fun i _ => coord_le h i
      _ = d := by simp [d, nsmul_eq_mul]
  let Φ : Rn n → EuclideanSpace ℝ (Fin n × Fin n) := fun x => ψ x • (d⁻¹ • v)
  have hΦ : ContDiff ℝ ∞ Φ := hs.smul contDiff_const
  have hcΦ : HasCompactSupport Φ := hc.smul_right
  have hbΦ (x : Rn n) : ‖Φ x‖ ≤ 1 := by
    change ‖ψ x • (d⁻¹ • v)‖ ≤ 1
    rw [norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvn (by positivity)) (norm_nonneg _)).trans (by simpa [hd.ne'] using hb x)
  have hf (x : Rn n) (i : Fin n) :
      fderiv ℝ Φ x (EuclideanSpace.single i (1 : ℝ)) =
        (fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ)) * d⁻¹) • v := by
    have H : HasFDerivAt ψ (fderiv ℝ ψ x) x := (hs.differentiable (by simp) x).hasFDerivAt
    rw [show fderiv ℝ Φ x = _ from (H.smul_const (d⁻¹ • v)).fderiv]
    simp [smul_smul]
  have hex (x : Rn n) : (∑ b : Fin n, g x b * (∑ i : Fin n, (fderiv ℝ Φ x (EuclideanSpace.single i (1 : ℝ))) (b,i))) = (g x a * fderiv ℝ ψ x h) / d := by
    have hrow (b : Fin n) : (∑ i : Fin n, (fderiv ℝ Φ x (EuclideanSpace.single i (1 : ℝ))) (b,i)) =
        if a = b then fderiv ℝ ψ x h * d⁻¹ else 0 := by
      by_cases hab : a = b
      · simp only [hf, PiLp.smul_apply, smul_eq_mul, hv, hab, if_true]
        conv_rhs => rw [← basis_sum h, map_sum]
        simp only [map_smul, smul_eq_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      · simp [hf, PiLp.smul_apply, hv, hab]
    simp [hrow, mul_ite, div_eq_mul_inv, mul_assoc]
  have H : ENNReal.ofReal (∫ x, (g x a * fderiv ℝ ψ x h) / d) ≤ totalVariation g := by
    apply le_sSup
    exact ⟨Φ, hΦ, hcΦ, hbΦ, by simp only [hex]⟩
  have H' := ENNReal.toReal_mono hg.ne H
  rw [integral_div] at H'
  have Hl : ∀ r : ℝ, r ≤ (ENNReal.ofReal r).toReal := fun r => by
    by_cases hr : 0 ≤ r
    · rw [ENNReal.toReal_ofReal hr]
    · exact (le_of_not_ge hr).trans ENNReal.toReal_nonneg
  exact (div_le_iff₀ hd).mp ((Hl _).trans H') |>.trans_eq (mul_comm _ _)

lemma shift_test {n : ℕ} (u ψ : Rn n → ℝ) (hu : Integrable u volume) (h : Rn n)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hb : ∀ x, ‖ψ x‖ ≤ 1) (K : ℝ)
    (hv : ∀ φ : Rn n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, ‖φ x‖ ≤ 1) →
      (∫ x, u x * fderiv ℝ φ x (-h)) ≤ K)
    (hv' : ∀ φ : Rn n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, ‖φ x‖ ≤ 1) →
      (∫ x, -(u x * fderiv ℝ φ x (-h))) ≤ K) :
    (∫ x, (u (x + h) - u x) * ψ x) ≤ K := by
  let F (t : ℝ) (x : Rn n) := u x * ψ (x - t • h)
  let D (t : ℝ) (x : Rn n) := u x * fderiv ℝ ψ (x - t • h) (-h)
  have hcont : Continuous (fderiv ℝ ψ) := hs.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := (((hc.fderiv ℝ).image hcont.norm).bddAbove)
  let C := max M 0
  have hC (x : Rn n) : ‖fderiv ℝ ψ x‖ ≤ C := by
    by_cases hx : x ∈ tsupport (fderiv ℝ ψ)
    · exact (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right _ _
  have hi (t : ℝ) : Integrable (F t) volume := by
    have hm : Continuous (fun x : Rn n => ψ (x - t • h)) := hs.continuous.comp (continuous_id.sub continuous_const)
    simpa [F, mul_comm] using hu.bdd_mul hm.aestronglyMeasurable (ae_of_all _ fun x => hb (x - t • h))
  have hd (x : Rn n) (t : ℝ) : HasDerivAt (fun s => F s x) (D t x) t := by
    have H : HasDerivAt (fun s : ℝ => x - s • h) (-h) t := by
      simpa only [Pi.sub_def, id_eq, zero_sub, one_smul] using (hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const h)
    exact (((hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t H)).const_mul _
  have hD (t : ℝ) : HasDerivAt (fun s => ∫ x, F s x) (∫ x, D t x) t := by
    have hm : Continuous (fun x : Rn n => fderiv ℝ ψ (x - t • h) (-h)) :=
      (hcont.comp (continuous_id.sub continuous_const)).clm_apply continuous_const
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := D) (s := univ) (bound := fun x => ‖u x‖ * (C * ‖h‖))
      univ_mem (Eventually.of_forall fun s => (hi s).aestronglyMeasurable) (hi t)
      (hu.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_ (hu.norm.mul_const _) ?_).2
    · apply ae_of_all
      intro x s _
      rw [show D s x = u x * fderiv ℝ ψ (x - s • h) (-h) from rfl, norm_mul]
      refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans ?_) (norm_nonneg _)
      simpa using mul_le_mul_of_nonneg_right (hC (x - s • h)) (norm_nonneg h)
    · exact ae_of_all _ fun x s _ => hd x s
  have hDb (t : ℝ) : ‖∫ x, D t x‖ ≤ K := by
    let φ : Rn n → ℝ := fun x => ψ (x - t • h)
    have hsφ : ContDiff ℝ ∞ φ := hs.comp (contDiff_id.sub contDiff_const)
    have hcφ : HasCompactSupport φ := by
      simpa [φ, sub_eq_add_neg, Function.comp_def] using hc.comp_homeomorph (Homeomorph.addRight (-(t • h)))
    have he (x : Rn n) : fderiv ℝ φ x (-h) = fderiv ℝ ψ (x - t • h) (-h) := by
      have H : HasFDerivAt (fun x : Rn n => x - t • h) (ContinuousLinearMap.id ℝ _) x := by
        simpa only [Pi.sub_def, id_eq, sub_zero] using (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (t • h) x)
      rw [show fderiv ℝ φ x = _ from ((hs.differentiable (by simp) _).hasFDerivAt.comp x H).fderiv]
      rfl
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have H := hv' φ hsφ hcφ (fun x => hb _)
      simp only [he, integral_neg] at H
      linarith
    · simpa only [D, he] using hv φ hsφ hcφ (fun x => hb _)
  have hL := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s : ℝ => ∫ x, F s x)
    (fun t _ => (hD t).differentiableAt) (fun t _ => (hD t).deriv.symm ▸ hDb t)
    (convex_univ (𝕜 := ℝ)) (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
  have hi' : Integrable (fun x => u (x + h) * ψ x) volume := by
    have I := (measurePreserving_add_right volume h).integrable_comp_of_integrable (hi 1)
    simpa [Function.comp_def, F] using I
  simp_rw [sub_mul]
  rw [integral_sub hi' (by simpa [F] using hi 0)]
  have h1 : (∫ x, u (x + h) * ψ x) = ∫ x, F 1 x := by
    simpa [F] using integral_add_right_eq_self (μ := (volume : Measure (Rn n))) (F 1) h
  have h0 : (∫ x, u x * ψ x) = ∫ x, F 0 x := by simp [F]
  rw [h1, h0]
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hL)

lemma smoothsep {n : ℕ} {P Q : Set (Rn n)} (hP : IsCompact P) (hQ : IsCompact Q)
    (hd : Disjoint P Q) : ∃ ψ : Rn n → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ x, ψ x ∈ Icc 0 1) ∧ (∀ x ∈ P, ψ x = 1) ∧ (∀ x ∈ Q, ψ x = 0) := by
  obtain ⟨R, hR⟩ := hP.isBounded.subset_ball (0 : Rn n)
  let S := (ball (0 : Rn n) R)ᶜ ∪ Q
  have hS : IsClosed S := isOpen_ball.isClosed_compl.union hQ.isClosed
  have hSP : Disjoint S P := Set.disjoint_left.mpr (fun x hx hp => hx.elim (fun h => h (hR hp)) (fun h => Set.disjoint_left.mp hd hp h))
  obtain ⟨ψ, h0, h1, hr⟩ := exists_contMDiffMap_zero_one_of_isClosed (I := 𝓘(ℝ, Rn n)) (n := ⊤) hS hP.isClosed hSP
  refine ⟨ψ, contMDiff_iff_contDiff.mp ψ.contMDiff, ?_, hr, h1, fun x hx => h0 (Or.inr hx)⟩
  have H : tsupport (⇑ψ) ⊆ closedBall 0 R := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    apply ball_subset_closedBall
    by_contra h
    exact hx (h0 (Or.inl h))
  exact (isCompact_closedBall (x := (0 : Rn n)) (r := R)).of_isClosed_subset isClosed_closure H

lemma dual_bound_meas {n : ℕ} (u : Rn n → ℝ) (hm : Measurable u) (hu : Integrable u volume) (K : ℝ)
    (hK : ∀ ψ : Rn n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ x, ‖ψ x‖ ≤ 1) →
      (∫ x, u x * ψ x) ≤ K) : (∫ x, ‖u x‖) ≤ K := by
  let μ : Measure (Rn n) := volume
  let ν := μ.withDensity (fun x => ‖u x‖ₑ)
  have hν (s : Set (Rn n)) (hs : MeasurableSet s) : ν s = ENNReal.ofReal (∫ x in s, ‖u x‖ ∂μ) := by
    rw [withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal hu.norm.restrict (ae_of_all _ fun _ => norm_nonneg _)]
    congr 1
    funext x
    exact (ofReal_norm (u x)).symm
  have : IsFiniteMeasure ν := ⟨by rw [hν _ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  by_contra! H
  let δ := ((∫ x, ‖u x‖) - K) / 8
  have hδ : 0 < δ := div_pos (sub_pos.mpr H) (by norm_num)
  let A := {x | 0 ≤ u x}
  have hA : MeasurableSet A := measurableSet_le measurable_const hm
  obtain ⟨P, hPA, hP, hPe⟩ := hA.exists_isCompact_sdiff_lt (μ := ν) (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨Q, hQA, hQ, hQe⟩ := hA.compl.exists_isCompact_sdiff_lt (μ := ν) (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hδ).ne'
  have hpq : Disjoint P Q := Set.disjoint_left.mpr fun x hp hq => hQA hq (hPA hp)
  obtain ⟨p, hps, hpc, hp01, hp1, hp0⟩ := smoothsep hP hQ hpq
  obtain ⟨q, hqs, hqc, hq01, hq1, hq0⟩ := smoothsep hQ hP hpq.symm
  let ψ := fun x => p x - q x
  have ψb (x : Rn n) : ‖ψ x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    have hp := hp01 x
    have hq := hq01 x
    change 0 ≤ p x ∧ p x ≤ 1 at hp
    change 0 ≤ q x ∧ q x ≤ 1 at hq
    dsimp [ψ]
    constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
  have ψi : Integrable (fun x => u x * ψ x) volume := by
    simpa [mul_comm] using hu.bdd_mul (hps.sub hqs).continuous.aestronglyMeasurable (ae_of_all _ ψb)
  let S := (P ∪ Q)ᶜ
  have hS : MeasurableSet S := (hP.measurableSet.union hQ.measurableSet).compl
  have hSe : ν S < ENNReal.ofReal (2 * δ) := by
    rw [show 2 * δ = δ + δ by ring, ENNReal.ofReal_add hδ.le hδ.le]
    apply lt_of_le_of_lt (measure_mono (t := (A \ P) ∪ (Aᶜ \ Q)) ?_)
    · exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_add hPe hQe)
    · intro x hx
      have hxp : x ∉ P := fun hh => hx (Or.inl hh)
      have hxq : x ∉ Q := fun hh => hx (Or.inr hh)
      by_cases ha : x ∈ A
      · exact Or.inl ⟨ha, hxp⟩
      · exact Or.inr ⟨ha, hxq⟩
  have hSI : (∫ x in S, ‖u x‖ ∂μ) < 2 * δ := by
    rw [hν _ hS] at hSe
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num) hδ)).mp hSe
  have Hpoint (x : Rn n) : ‖u x‖ - u x * ψ x ≤ S.indicator (fun x => 2 * ‖u x‖) x := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      have HH : -(‖u x‖) ≤ u x * ψ x := by
        have hN : ‖u x * ψ x‖ ≤ ‖u x‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (ψb x)
        exact (neg_le_neg hN).trans (neg_abs_le _)
      linarith
    · rw [indicator_of_notMem hx]
      have HH : x ∈ P ∪ Q := not_not.mp hx
      rcases HH with hp | hq
      · have hh : 0 ≤ u x := hPA hp
        simp [ψ, hp1 x hp, hq0 x hp, Real.norm_of_nonneg hh]
      · have hh : u x ≤ 0 := le_of_not_ge (hQA hq)
        simp [ψ, hp0 x hq, hq1 x hq, Real.norm_of_nonpos hh]
  have HI := integral_mono (hu.norm.sub ψi) ((hu.norm.const_mul 2).indicator hS) Hpoint
  simp only [Pi.sub_apply] at HI
  rw [integral_sub hu.norm ψi, integral_indicator hS, integral_const_mul] at HI
  have HK := hK ψ (hps.sub hqs) (hpc.sub hqc) ψb
  change (∫ x in S, ‖u x‖ ∂volume) < 2 * (((∫ x, ‖u x‖) - K) / 8) at hSI
  linarith only [HI, hSI, HK, H]

lemma dual_bound {n : ℕ} (u : Rn n → ℝ) (hu : Integrable u volume) (K : ℝ)
    (hK : ∀ ψ : Rn n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ x, ‖ψ x‖ ≤ 1) →
      (∫ x, u x * ψ x) ≤ K) : (∫ x, ‖u x‖) ≤ K := by
  let u' := hu.aestronglyMeasurable.mk u
  have he : u =ᵐ[volume] u' := hu.aestronglyMeasurable.ae_eq_mk
  rw [integral_congr_ae (he.mono fun x hx => congrArg norm hx)]
  apply dual_bound_meas u' hu.aestronglyMeasurable.measurable_mk (hu.congr he) K
  intro ψ hs hc hb
  rw [← integral_congr_ae (he.mono fun x hx => congrArg (fun r => r * ψ x) hx)]
  exact hK ψ hs hc hb

lemma norm_le_sum_coords {n : ℕ} (z : Rn n) : ‖z‖ ≤ ∑ i : Fin n, ‖z i‖ := by
  conv_lhs => rw [← basis_sum z]
  exact (norm_sum_le _ _).trans_eq (by simp [norm_smul, PiLp.norm_single])

lemma tv_translate {n : ℕ} (hn : 0 < n) (g : Rn n → Rn n) (gi : Integrable g volume) (hg : totalVariation g < ⊤)
    (h : Rn n) : (∫ y, ‖g (y + h) - g y‖) ≤ ((n : ℝ)^2 * (totalVariation g).toReal) * ‖h‖ := by
  let μ : Measure (Rn n) := volume
  let d : Rn n → Rn n := fun x => g (x + h) - g x
  have di : Integrable d μ := ((measurePreserving_add_right μ h).integrable_comp_of_integrable gi).sub gi
  let L (a : Fin n) := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n => ℝ) a
  have dci (a : Fin n) : Integrable (fun x => d x a) μ := (L a).integrable_comp di
  have gci (a : Fin n) : Integrable (fun x => g x a) μ := (L a).integrable_comp gi
  let K := (n : ℝ) * ‖h‖ * (totalVariation g).toReal
  have hd (a : Fin n) : (∫ x, ‖d x a‖) ≤ K := by
    apply dual_bound _ (dci a) K
    intro ψ hs hc hb
    change (∫ x, (g (x + h) a - g x a) * ψ x) ≤ K
    apply shift_test (fun x => g x a) ψ (gci a) h hs hc hb K
    · intro φ hφs hφc hφb
      simpa [K] using tv_dir hn g hg a (-h) φ hφs hφc hφb
    · intro φ hφs hφc hφb
      simpa [map_neg, mul_neg, K] using tv_dir hn g hg a h φ hφs hφc hφb
  change (∫ x, ‖d x‖ ∂μ) ≤ _
  calc
    _ ≤ ∫ x, ∑ i : Fin n, ‖d x i‖ ∂μ := integral_mono di.norm (integrable_finsetSum _ fun i _ => (dci i).norm) (fun x => norm_le_sum_coords (d x))
    _ ≤ ∑ _ : Fin n, K := by
      rw [integral_finsetSum _ (fun i _ => (dci i).norm)]
      exact Finset.sum_le_sum fun i _ => hd i
    _ = _ := by simp [K, nsmul_eq_mul]; ring

noncomputable def weight (n : ℕ) (e : ℝ) : ℝ → ℝ :=
  (Icc e (1/2)).indicator (fun r => (r ^ n)⁻¹)

lemma radial {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0 < e) (he' : e ≤ 1/2) :
    (∫ z : Rn n, weight n e ‖z‖) =
      (n * (volume : Measure (Rn n)).real (ball 0 1)) * Real.log (1 / (2 * e)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [integral_fun_norm_addHaar, finrank_euclideanSpace_fin]
  simp only [nsmul_eq_mul, smul_eq_mul, mul_assoc]
  congr 2
  have H : (fun r : ℝ => r ^ (n - 1) * weight n e r) = (Icc e (1/2)).indicator (fun r => r⁻¹) := by
    funext r
    by_cases hr : r ∈ Icc e (1/2)
    · simp only [weight, indicator_of_mem hr]
      have hr0 : r ≠ 0 := (he.trans_le hr.1).ne'
      have hN : r ^ n = r ^ (n - 1) * r := by conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
      rw [hN]
      field_simp
    · rw [weight, indicator_of_notMem hr, indicator_of_notMem hr, mul_zero]
  have hs : Ioi (0 : ℝ) ∩ Icc e (1/2) = Icc e (1/2) :=
    inter_eq_right.mpr (fun _ hx => he.trans_le hx.1)
  rw [H, setIntegral_indicator measurableSet_Icc, hs, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le he', integral_inv_of_pos he (by norm_num)]
  congr 1
  ring

lemma weight_nn {n : ℕ} {e : ℝ} (r : ℝ) (hr : 0 ≤ r) : 0 ≤ weight n e r := by
  unfold weight
  by_cases h : r ∈ Icc e (1/2)
  · rw [indicator_of_mem h]; positivity
  · rw [indicator_of_notMem h]

lemma weight_int {n : ℕ} {e : ℝ} (he : 0 < e) : Integrable (fun z : Rn n => weight n e ‖z‖) volume := by
  let B : Set (Rn n) := closedBall 0 (1/2)
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hvol : (volume : Measure (Rn n)) B < ⊤ := (isCompact_closedBall (x := (0 : Rn n)) (r := (1/2))).measure_lt_top
  have hi : Integrable (B.indicator (fun _ => (e ^ n)⁻¹)) (volume : Measure (Rn n)) :=
    (integrable_indicator_iff hB).mpr (integrableOn_const hvol.ne)
  have hm : Measurable (weight n e) := ((measurable_id.pow_const n).inv).indicator measurableSet_Icc
  refine hi.mono (hm.comp continuous_norm.measurable).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  by_cases hz : ‖z‖ ∈ Icc e (1/2)
  · have hzB : z ∈ B := by simpa [B, mem_closedBall, dist_zero_right] using hz.2
    rw [weight, indicator_of_mem hz, indicator_of_mem hzB, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (pow_pos he _) (pow_le_pow_left₀ he.le hz.1 _)
  · rw [weight, indicator_of_notMem hz, norm_zero]
    exact norm_nonneg _

lemma calc_bound {n : ℕ} (e : ℝ) (he : 0 < e) (f : Rn n → ℝ) (g : Rn n → Rn n)
    (hf : MemLp f ⊤ volume) (hg : Integrable g volume) (K : ℝ) (hK : 0 ≤ K)
    (ht : ∀ z : Rn n, (∫ y, ‖g (y + z) - g y‖) ≤ K * ‖z‖)
    (hw : Integrable (fun z : Rn n => weight n e ‖z‖) volume) :
    truncatedIntegral e f g ≤ (eLpNorm f ⊤ volume).toReal ^ 2 * K * ∫ z : Rn n, weight n e ‖z‖ := by
  let μ : Measure (Rn n) := volume
  let A : Set (Rn n × Rn n) := {p | ‖p.1 - p.2‖ ∈ Icc e (1/2)}
  have hA : MeasurableSet A := measurableSet_Icc.preimage ((continuous_fst.sub continuous_snd).norm.measurable)
  let F : Rn n × Rn n → ℝ := A.indicator fun p => f p.1 * f p.2 *
    (inner ℝ (g p.1 - g p.2) (p.1 - p.2) / ‖p.1 - p.2‖ ^ (n + 2))
  change (∫ p in A, _) ≤ _
  rw [← integral_indicator hA]
  change (∫ p, F p ∂μ.prod μ) ≤ _
  let E := (eLpNorm f ⊤ μ).toReal
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  have hfb : ∀ᵐ x ∂μ, ‖f x‖ ≤ E := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
    rw [← eLpNorm_exponent_top] at hx
    simpa [E] using ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hx
  let T : MeasurableEquiv (Rn n × Rn n) (Rn n × Rn n) :=
    { toFun := fun p => (p.1 + p.2, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_snd
      measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd }
  have hT : MeasurePreserving T (μ.prod μ) (μ.prod μ) := measurePreserving_add_prod μ μ
  have hfirst := QuasiMeasurePreserving.fst hT.quasiMeasurePreserving
  have hsecond := QuasiMeasurePreserving.snd hT.quasiMeasurePreserving
  let W (p : Rn n × Rn n) := weight (n + 1) e ‖p.1‖
  have hW (p) : 0 ≤ W p := weight_nn _ (norm_nonneg _)
  have hWm : Measurable W := (((measurable_id.pow_const (n + 1)).inv).indicator measurableSet_Icc).comp continuous_fst.norm.measurable
  have heq (z : Rn n) : W (z, 0) * ‖z‖ = weight n e ‖z‖ := by
    change weight (n+1) e ‖z‖ * ‖z‖ = _
    unfold weight
    by_cases hx : ‖z‖ ∈ Icc e (1/2)
    · have h0 : ‖z‖ ≠ 0 := (he.trans_le hx.1).ne'
      rw [indicator_of_mem hx, indicator_of_mem hx, pow_succ]
      field_simp
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  let U (p : Rn n × Rn n) := ‖g (p.2 + p.1) - g p.2‖
  let D (p : Rn n × Rn n) := (E ^ 2 * W p) * U p
  have hUm : AEMeasurable U (μ.prod μ) := by
    have hm₁ := hg.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving hfirst
    have hm₂ := hg.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving hsecond
    simpa [U, T, add_comm, Function.comp_def] using (hm₁.sub hm₂).norm
  have hDm : AEMeasurable D (μ.prod μ) := ((aemeasurable_const.mul hWm.aemeasurable).mul hUm)
  have hpoint : ∀ᵐ p ∂μ.prod μ, ‖F (T p)‖ ≤ D p := by
    filter_upwards [hfirst.ae hfb, hsecond.ae hfb] with p h₁ h₂
    change ‖f (p.1 + p.2)‖ ≤ E at h₁
    change ‖f p.2‖ ≤ E at h₂
    have hsub : p.1 + p.2 - p.2 = p.1 := add_sub_cancel_right _ _
    by_cases hp : ‖p.1‖ ∈ Icc e (1/2)
    · have hp' : T p ∈ A := by change ‖p.1 + p.2 - p.2‖ ∈ Icc e (1/2); rwa [hsub]
      have hpos : 0 < ‖p.1‖ := he.trans_le hp.1
      simp only [F, indicator_of_mem hp']
      change ‖f (p.1 + p.2) * f p.2 * (inner ℝ (g (p.1 + p.2) - g p.2) (p.1 + p.2 - p.2) / ‖p.1 + p.2 - p.2‖ ^ (n+2))‖ ≤ (E^2 * weight (n+1) e ‖p.1‖) * U p
      rw [hsub, norm_mul, norm_mul, norm_div, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), weight, indicator_of_mem hp]
      have hi : ‖inner ℝ (g (p.1 + p.2) - g p.2) p.1‖ ≤ U p * ‖p.1‖ := by
        simpa [Real.norm_eq_abs, U, add_comm] using abs_real_inner_le_norm (g (p.1 + p.2) - g p.2) p.1
      calc
        _ ≤ (E * E) * ((U p * ‖p.1‖) / ‖p.1‖ ^ (n + 2)) :=
          mul_le_mul (mul_le_mul h₁ h₂ (norm_nonneg _) hE) (div_le_div_of_nonneg_right hi (by positivity)) (by positivity) (by positivity)
        _ = _ := by rw [show n + 2 = n + 1 + 1 by omega, pow_succ]; field_simp <;> ring
    · have hp' : T p ∉ A := by change ¬ ‖p.1 + p.2 - p.2‖ ∈ Icc e (1/2); rwa [hsub]
      simp only [F, indicator_of_notMem hp', norm_zero]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (hW p)) (norm_nonneg _)
  have hgsh (z : Rn n) : Integrable (fun y => g (y + z) - g y) μ :=
    ((measurePreserving_add_right μ z).integrable_comp_of_integrable hg).sub hg
  have hinner (z : Rn n) : (∫⁻ y, ENNReal.ofReal (D (z,y)) ∂μ) ≤ ENNReal.ofReal (E ^ 2 * K * weight n e ‖z‖) := by
    change (∫⁻ y, ENNReal.ofReal ((E^2 * W (z,0)) * ‖g (y + z) - g y‖) ∂μ) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal ((hgsh z).norm.const_mul _) (ae_of_all _ (fun y => mul_nonneg (mul_nonneg (sq_nonneg _) (hW (z,0))) (norm_nonneg _))), integral_const_mul]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (E ^ 2 * W (z,0)) * (K * ‖z‖) := mul_le_mul_of_nonneg_left (ht z) (mul_nonneg (sq_nonneg _) (hW _))
      _ = _ := by rw [← heq z]; ring
  have hw₀ : ∀ z : Rn n, 0 ≤ weight n e ‖z‖ := fun z => weight_nn _ (norm_nonneg _)
  have hbound : (∫⁻ p, ENNReal.ofReal ‖F (T p)‖ ∂μ.prod μ) ≤ ENNReal.ofReal (E ^ 2 * K * ∫ z, weight n e ‖z‖ ∂μ) := by
    apply (lintegral_mono_ae (hpoint.mono fun _ hp => ENNReal.ofReal_le_ofReal hp)).trans
    rw [lintegral_prod _ hDm.ennreal_ofReal]
    apply (lintegral_mono hinner).trans
    rw [← ofReal_integral_eq_lintegral_ofReal (hw.const_mul (E ^ 2 * K)) (ae_of_all _ fun z => mul_nonneg (mul_nonneg (sq_nonneg _) hK) (hw₀ z)), integral_const_mul]
  have hmF : AEStronglyMeasurable F (μ.prod μ) := by
    have qf := QuasiMeasurePreserving.fst (MeasurePreserving.id (μ.prod μ)).quasiMeasurePreserving
    have qs := QuasiMeasurePreserving.snd (MeasurePreserving.id (μ.prod μ)).quasiMeasurePreserving
    have h₁ := hf.aestronglyMeasurable.comp_quasiMeasurePreserving qf
    have h₂ := hf.aestronglyMeasurable.comp_quasiMeasurePreserving qs
    have h₃ := hg.aestronglyMeasurable.comp_quasiMeasurePreserving qf
    have h₄ := hg.aestronglyMeasurable.comp_quasiMeasurePreserving qs
    have hc : Continuous (fun p : Rn n × Rn n => p.1 - p.2) := continuous_fst.sub continuous_snd
    have hi := (h₃.sub h₄).inner (𝕜 := ℝ) hc.aestronglyMeasurable
    have hd : AEStronglyMeasurable (fun p : Rn n × Rn n => (‖p.1 - p.2‖ ^ (n+2))⁻¹) (μ.prod μ) :=
      ((hc.norm.measurable.pow_const _).inv).aestronglyMeasurable
    simpa only [F, div_eq_mul_inv, Function.comp_def, id_eq, Pi.mul_def, Pi.sub_def] using ((h₁.mul h₂).mul (hi.mul hd)).indicator hA
  have hI : Integrable (fun p => F (T p)) (μ.prod μ) :=
    ⟨hmF.comp_measurePreserving hT, (hasFiniteIntegral_iff_norm _).mpr (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← hT.integral_comp T.measurableEmbedding F]
  have Hb := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound)
  rw [← ofReal_integral_eq_lintegral_ofReal hI.norm (ae_of_all _ fun _ => norm_nonneg _), ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _), ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (sq_nonneg _) hK) (integral_nonneg hw₀))] at Hb
  exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans Hb)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_425441.main := by
  intro n hn
  let V := (n : ℝ) * (volume : Measure (Rn n)).real (ball 0 1)
  have hV : 0 ≤ V := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  let C := (n : ℝ)^2 * V + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro ε f g he hf _ hg ht
  let L := Real.log (1 / (2 * ε))
  let B := (eLpNorm f ⊤ volume).toReal ^ 2 * (totalVariation g).toReal
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  by_cases he' : ε ≤ 1 / 2
  · have hk : 0 ≤ (n : ℝ)^2 * (totalVariation g).toReal := mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
    have H := OMA.calc_bound ε he f g hf hg _ hk (OMA.tv_translate hn g hg ht) (OMA.weight_int (n := n) he)
    rw [OMA.radial hn he he'] at H
    calc
      _ ≤ ((n : ℝ)^2 * V) * B * L := H.trans_eq (by dsimp only [V, B, L]; ring)
      _ ≤ ((n : ℝ)^2 * V) * B * max 0 L := mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg (mul_nonneg (sq_nonneg _) hV) hB)
      _ ≤ C * B * max 0 L := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hB) (le_max_left _ _)
      _ = _ := by dsimp only [B, L]; ring
  · have H : {p : Rn n × Rn n | ε ≤ ‖p.1 - p.2‖ ∧ ‖p.1 - p.2‖ ≤ (1 / 2 : ℝ)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun p hp => he' (hp.1.trans hp.2)
    rw [truncatedIntegral, H, setIntegral_empty]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) ENNReal.toReal_nonneg) (le_max_left _ _)
