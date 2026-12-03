import OMAStatements.S_mo_403352

open OMA.S_mo_403352 MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ContDiff ENNReal Topology

namespace SphereLimit

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def proj (n : ℕ) (x : Ambient n) : ℝ × ℝ := (x 0, x 1)
lemma contProj (n : ℕ) : Continuous (proj n) :=
  (EuclideanSpace.proj (0 : Fin (n+2))).continuous.prodMk (EuclideanSpace.proj (1 : Fin (n+2))).continuous
noncomputable def iso (n : ℕ) : Ambient n ≃ₗᵢ[ℝ] WithLp 2 (E 2 × E n) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm)).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 2 ⊕ Fin n => ℝ))
noncomputable def split (n : ℕ) : MeasurableEquiv (Ambient n) ((ℝ × ℝ) × E n) :=
  (iso n).toHomeomorph.toMeasurableEquiv.trans <|
    (MeasurableEquiv.toLp 2 (E 2 × E n)).symm.trans <|
    ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow).prodCongr (MeasurableEquiv.refl (E n))
lemma split_mp (n : ℕ) : MeasurePreserving (split n) volume volume := by
  have h : MeasurePreserving (fun x : E 2 => MeasurableEquiv.finTwoArrow (WithLp.ofLp x)) volume volume :=
    (volume_preserving_piFinTwo (fun _ => ℝ)).comp (PiLp.volume_preserving_ofLp (Fin 2))
  exact (h.prod (MeasurePreserving.id (volume : Measure (E n)))).comp
    ((WithLp.volume_preserving_ofLp (E 2) (E n)).comp (iso n).measurePreserving)
lemma split_fst (n : ℕ) (x : Ambient n) : (split n x).1 = proj n x := rfl
noncomputable def sq (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + z.2 ^ 2
lemma split_norm (n : ℕ) (x : Ambient n) : ‖x‖ ^ 2 = sq (split n x).1 + ‖(split n x).2‖ ^ 2 := by
  rw [← (iso n).norm_map, WithLp.prod_norm_sq_eq_of_L2]
  congr 1
  change ‖(WithLp.ofLp (iso n x)).1‖ ^ 2 = _
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

noncomputable def ppow (s p : ℝ) : ℝ := (max s 0) ^ p
lemma ppow_zero (s p : ℝ) (hs : s ≤ 0) (hp : p ≠ 0) : ppow s p = 0 := by
  simp [ppow, max_eq_right hs, Real.zero_rpow hp]
lemma ppow_cont (p : ℝ) (hp : 0 ≤ p) : Continuous (fun s => ppow s p) :=
  (continuous_id.max continuous_const).rpow_const (fun _ => Or.inr hp)
lemma ppow_deriv (s p : ℝ) (hp : 1 < p) : HasDerivAt (fun t => ppow t p) (p * ppow s (p - 1)) s := by
  rcases lt_trichotomy s 0 with h | h | h
  · have he : (fun t => ppow t p) =ᶠ[nhds s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with t ht
      exact ppow_zero t p (le_of_lt (mem_Iio.mp ht)) (by linarith)
    simpa [ppow_zero s (p-1) h.le (by linarith)] using (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq he
  · subst s
    have hd : HasDerivAt (fun x : ℝ => x ^ p) 0 0 := by
      simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using Real.hasDerivAt_rpow_const (x := (0 : ℝ)) (p := p) (Or.inr hp.le)
    have h₁ : HasDerivWithinAt (fun t => ppow t p) 0 (Ici 0) 0 := by
      apply hd.hasDerivWithinAt.congr
      · intro x hx
        simp [ppow, max_eq_left (mem_Ici.mp hx)]
      · simp [ppow]
    have h₂ : HasDerivWithinAt (fun t => ppow t p) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      · intro x hx
        exact ppow_zero x p (mem_Iic.mp hx) (by linarith)
      · exact ppow_zero 0 p le_rfl (by linarith)
    have hu := h₁.union h₂
    rw [Ici_union_Iic, hasDerivWithinAt_univ] at hu
    simpa [ppow_zero 0 (p-1) le_rfl (by linarith)] using hu
  · have he : (fun t => ppow t p) =ᶠ[nhds s] fun t => t ^ p := by
      filter_upwards [Ioi_mem_nhds h] with t ht
      simp [ppow, max_eq_left (le_of_lt (mem_Ioi.mp ht))]
    simpa [ppow, max_eq_left h.le, mul_comm] using (Real.hasDerivAt_rpow_const (Or.inl h.ne')).congr_of_eventuallyEq he

noncomputable def B (n : ℕ) : ℝ := (volume : Measure (E n)).real (ball 0 1)
lemma slice_real (n : ℕ) (hn : 0 < n) (s : ℝ) :
    (volume : Measure (E n)).real {y | ‖y‖ ^ 2 < s} = B n * ppow s ((n : ℝ) / 2) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  by_cases hs : 0 < s
  · have he : {y : E n | ‖y‖ ^ 2 < s} = ball 0 (Real.sqrt s) := by
      ext y
      rw [mem_ofPred_eq, mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _)]
    rw [he, B, Measure.real, Measure.real, EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.ofReal_one, one_pow, one_mul]
    have hpow : (Real.sqrt s)^n = s ^ ((n:ℝ)/2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
      congr 1
      ring
    rw [ppow, max_eq_left hs.le, hpow, mul_comm]
  · have he : {y : E n | ‖y‖ ^ 2 < s} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact not_lt_of_ge ((le_of_not_gt hs).trans (sq_nonneg _))
    have hp : (n : ℝ) / 2 ≠ 0 := by positivity
    simp [he, ppow_zero s _ (le_of_not_gt hs) hp]

lemma ball_slice (n : ℕ) (hn : 0 < n) (F : ℝ × ℝ → ℝ) (hF : Continuous F) (R : ℝ) (hR : 0 < R) :
    (∫ x in ball (0 : Ambient n) R, F (proj n x)) =
      B n * (∫ z : ℝ × ℝ, ppow (R ^ 2 - sq z) ((n : ℝ) / 2) * F z) := by
  let A : Set ((ℝ × ℝ) × E n) := {p | sq p.1 + ‖p.2‖ ^ 2 < R ^ 2}
  let G : (ℝ × ℝ) × E n → ℝ := A.indicator fun p => F p.1
  have he (x : Ambient n) : G (split n x) = (ball (0 : Ambient n) R).indicator (F ∘ proj n) x := by
    have hmem : split n x ∈ A ↔ x ∈ ball (0 : Ambient n) R := by
      rw [show (split n x ∈ A) = (_ < R ^ 2) from rfl, ← split_norm, mem_ball_zero_iff]
      exact sq_lt_sq₀ (norm_nonneg _) hR.le
    by_cases hx : x ∈ ball (0 : Ambient n) R
    · simp [G, hx, hmem.mpr hx, split_fst]
    · simp [G, hx, mt hmem.mp hx]
  have hI : Integrable ((ball (0 : Ambient n) R).indicator (F ∘ proj n)) volume :=
    (integrable_indicator_iff measurableSet_ball).2 <|
      (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 R) (hF.comp (contProj n)).continuousOn).mono_set ball_subset_closedBall
  have hG : Integrable G volume := by
    rw [← (split_mp n).integrable_comp_emb (split n).measurableEmbedding]
    simpa only [Function.comp_def, he] using hI
  calc
    _ = ∫ x, G (split n x) := by simp_rw [he, integral_indicator measurableSet_ball]; rfl
    _ = ∫ p, G p := (split_mp n).integral_comp' G
    _ = ∫ z : ℝ × ℝ, ∫ y : E n, G (z,y) := integral_prod G hG
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      have hz : (fun y : E n => G (z,y)) = {y | ‖y‖ ^ 2 < R^2 - sq z}.indicator (fun _ => F z) := by
        funext y
        have hm : (z,y) ∈ A ↔ ‖y‖ ^ 2 < R^2 - sq z := by
          change sq z + ‖y‖ ^ 2 < R ^ 2 ↔ _
          constructor <;> intro h <;> linarith
        by_cases hy : ‖y‖ ^ 2 < R^2 - sq z <;> simp [G, hm, hy]
      rw [hz, integral_indicator (measurableSet_lt (by fun_prop) measurable_const), setIntegral_const,
        smul_eq_mul, slice_real n hn]
      ring

lemma polar_ball {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasureSpace X] [BorelSpace X] [(volume : Measure X).IsAddHaarMeasure]
    [Nontrivial X] (F : X → ℝ) (hF : Continuous F) (R : ℝ) (hR : 0 < R) :
    (∫ x in ball (0 : X) R, F x) =
      ∫ r in (0 : ℝ)..R, r ^ (Module.finrank ℝ X - 1) *
        (∫ u : sphere (0 : X) 1, F (r • (u : X)) ∂(volume : Measure X).toSphere) := by
  let σ := (volume : Measure X).toSphere
  let k := Module.finrank ℝ X - 1
  let S := sphere (0 : X) 1
  let U := ({(0 : X)} : Set X)ᶜ
  let e := (homeomorphUnitSphereProd X).toMeasurableEquiv
  let G : S × Ioi (0 : ℝ) → ℝ := fun p => (Iio R).indicator (fun r : ℝ => F (r • (p.1 : X))) p.2
  have hmp : MeasurePreserving e (Measure.comap Subtype.val volume) (σ.prod (Measure.volumeIoiPow k)) :=
    (volume : Measure X).measurePreserving_homeomorphUnitSphereProd
  have he (x : U) : G (e x) = (ball (0 : X) R).indicator F x := by
    have h₁ : ((e x).2 : ℝ) = ‖(x : X)‖ := homeomorphUnitSphereProd_apply_snd_coe _ _
    have h₂ : ((e x).2 : ℝ) • ((e x).1 : X) = (x : X) := by
      rw [← homeomorphUnitSphereProd_symm_apply_coe]
      exact congrArg Subtype.val (e.symm_apply_apply x)
    by_cases hx : ‖(x : X)‖ < R
    · rw [show G (e x) = _ from indicator_of_mem (show ((e x).2 : ℝ) ∈ Iio R by rwa [mem_Iio, h₁]) _]
      rw [h₂, indicator_of_mem (mem_ball_zero_iff.mpr hx)]
    · simp [G, h₁, hx]
  have hI : Integrable ((ball (0 : X) R).indicator F) (volume : Measure X) :=
    (integrable_indicator_iff measurableSet_ball).2 <|
      (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 R) hF.continuousOn).mono_set ball_subset_closedBall
  have hG : Integrable G (σ.prod (Measure.volumeIoiPow k)) := by
    rw [← hmp.integrable_comp_emb e.measurableEmbedding]
    simp only [Function.comp_def, he]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : X)).compl).1 hI.integrableOn
  let J (r : ℝ) := ∫ u : S, F (r • (u : X)) ∂σ
  calc
    _ = ∫ x : U, (ball (0 : X) R).indicator F x ∂Measure.comap Subtype.val volume := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton, integral_indicator measurableSet_ball]
    _ = ∫ p, G p ∂σ.prod (Measure.volumeIoiPow k) := by
      simpa only [he] using hmp.integral_comp' G
    _ = ∫ r : Ioi (0 : ℝ), ∫ u : S, G (u,r) ∂σ ∂Measure.volumeIoiPow k := integral_prod_symm G hG
    _ = ∫ r : Ioi (0 : ℝ), (Iio R).indicator J r ∂Measure.volumeIoiPow k := by
      congr 1
      funext r
      by_cases hr : (r : ℝ) < R <;> simp [G, J, hr]
      exact integral_zero _ _
    _ = ∫ r in Ioi (0 : ℝ), r ^ k * (Iio R).indicator J r := by
      simp only [Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul ((measurable_subtype_coe.pow_const _).real_toNNReal),
        integral_subtype_comap measurableSet_Ioi (fun r => Real.toNNReal (r^k) • (Iio R).indicator J r)]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (mem_Ioi.mp hr).le _), smul_eq_mul]
    _ = _ := by
      rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
      have heq : (fun r => r ^ k * (Iio R).indicator J r) = (Iio R).indicator (fun r => r^k * J r) := by
        funext r
        by_cases hr : r < R <;> simp [hr]
      rw [heq, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]

lemma polar_ball_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasureSpace X] [BorelSpace X] [(volume : Measure X).IsAddHaarMeasure]
    [Nontrivial X] (F : X → ℝ) (hF : Continuous F) (R : ℝ) (hR : 0 < R) :
    HasDerivAt (fun R => ∫ x in ball (0 : X) R, F x)
      (R ^ (Module.finrank ℝ X - 1) *
        (∫ u : sphere (0 : X) 1, F (R • (u : X)) ∂(volume : Measure X).toSphere)) R := by
  let σ := (volume : Measure X).toSphere
  let S := sphere (0 : X) 1
  let J (r : ℝ) := ∫ u : S, F (r • (u : X)) ∂σ
  let f (r : ℝ) := r ^ (Module.finrank ℝ X - 1) * J r
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hJ : Continuous J := by
    rw [continuous_iff_continuousAt]
    intro r
    have hc : Continuous (fun (p : ℝ × S) => F (p.1 • (p.2 : X))) := by fun_prop
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_univ :
      IsCompact (Icc (r-1) (r+1) ×ˢ (univ : Set S))).exists_bound_of_continuousOn hc.continuousOn
    apply continuousAt_of_dominated (bound := fun _ => C)
    · exact Eventually.of_forall fun s => (show Continuous (fun u : S => F (s • (u : X))) by fun_prop).aestronglyMeasurable
    · filter_upwards [Icc_mem_nhds (by linarith : r-1 < r) (by linarith : r < r+1)] with s hs
      exact Eventually.of_forall fun u => hC (s,u) ⟨hs, mem_univ _⟩
    · exact integrable_const C
    · exact Eventually.of_forall fun u => (show Continuous (fun s : ℝ => F (s • (u : X))) by fun_prop).continuousAt
  have hf : Continuous f := (continuous_id.pow _).mul hJ
  apply (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _) hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hR] with s hs
  exact polar_ball F hF s hs

lemma integral_compact_deriv {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {F G : ℝ → X → ℝ} {t : ℝ} {r : ℝ} (hr : 0 < r)
    (hF : ∀ s, Continuous (F s)) (hG : ContinuousOn (Function.uncurry G) (Icc (t-r) (t+r) ×ˢ univ))
    (hder : ∀ x : X, ∀ s ∈ Ioo (t-r) (t+r), HasDerivAt (fun u => F u x) (G s x) s) :
    HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, G t x ∂μ) t := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ : IsCompact (Icc (t-r) (t+r) ×ˢ (univ : Set X))).exists_bound_of_continuousOn hG
  have hg : Continuous (G t) := by
    apply continuousOn_univ.mp
    exact hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨⟨by linarith,by linarith⟩, mem_univ _⟩)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (Ioo_mem_nhds (by linarith) (by linarith)) (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hg.aestronglyMeasurable
    (Eventually.of_forall fun x s hs => hC (s,x) ⟨⟨hs.1.le,hs.2.le⟩,mem_univ _⟩)
    (integrable_const _) (Eventually.of_forall hder)).2

lemma sq_norm (z : ℝ × ℝ) : ‖z‖ ^ 2 ≤ sq z := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_def]
  split_ifs <;> unfold sq <;> nlinarith [sq_abs z.1, sq_abs z.2, sq_nonneg z.1, sq_nonneg z.2]

lemma slice_deriv (n : ℕ) (hn : 2 < n) (F : ℝ × ℝ → ℝ) (hF : Continuous F) (R : ℝ) (hR : 0 < R) :
    HasDerivAt (fun t => ∫ z : ℝ × ℝ, ppow (t^2 - sq z) ((n:ℝ)/2) * F z)
      ((2*R*((n:ℝ)/2)) * ∫ z : ℝ × ℝ, ppow (R^2 - sq z) ((n:ℝ)/2-1) * F z) R := by
  let p : ℝ := (n:ℝ)/2
  have hp : 1 < p := by dsimp [p]; linarith [show (2:ℝ) < n by exact_mod_cast hn]
  let K := closedBall (0 : ℝ × ℝ) (R+1)
  let M : Measure K := Measure.comap Subtype.val volume
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : IsFiniteMeasure M := by
    constructor
    rw [(MeasurableEmbedding.subtype_coe measurableSet_closedBall).comap_apply]
    exact lt_of_le_of_lt (measure_mono (by rintro _ ⟨z,_,rfl⟩; exact z.property : Subtype.val '' (univ : Set K) ⊆ K))
      ((isCompact_closedBall _ _).measure_lt_top)
  let A (t : ℝ) (z : ℝ × ℝ) := ppow (t^2 - sq z) p * F z
  let D (t : ℝ) (z : ℝ × ℝ) := (2*t*p) * (ppow (t^2 - sq z) (p-1) * F z)
  have hA (t : ℝ) : Continuous (A t) := (ppow_cont p (by linarith) |>.comp (by unfold sq; fun_prop)).mul hF
  have hD : Continuous (Function.uncurry D) := by
    change Continuous (fun w : ℝ × (ℝ × ℝ) => (2*w.1*p) * (ppow (w.1^2 - sq w.2) (p-1) * F w.2))
    exact (by fun_prop : Continuous fun w : ℝ × (ℝ × ℝ) => 2*w.1*p).mul
      (((ppow_cont (p-1) (by linarith)).comp (by unfold sq; fun_prop)).mul (hF.comp continuous_snd))
  have hd (z : ℝ × ℝ) (t : ℝ) : HasDerivAt (fun t => A t z) (D t z) t := by
    have h := ((ppow_deriv (t^2 - sq z) p hp).comp t ((hasDerivAt_pow 2 t).sub_const (sq z))).mul_const (F z)
    have H : HasDerivAt (fun t => A t z) ((p*ppow (t^2-sq z) (p-1))*(2*t)*F z) t := by
      simpa only [Function.comp_def, Nat.cast_ofNat, show (2:ℕ)-1=1 by omega, pow_one] using h
    convert H using 1
    unfold D
    ring
  have hK (t : ℝ) (ht : |t| ≤ R+1) (a : ℝ) (ha : a ≠ 0) (z : ℝ × ℝ) (hz : z ∉ K) : ppow (t^2 - sq z) a = 0 := by
    have hnorm : R+1 < ‖z‖ := lt_of_not_ge (by simpa [K, mem_closedBall_zero_iff] using hz)
    have hh := (sq_le_sq₀ (abs_nonneg t) (norm_nonneg z)).2 (ht.trans hnorm.le)
    exact ppow_zero _ a (by nlinarith [sq_abs t, sq_norm z]) ha
  have H := integral_compact_deriv (μ := M) (F := fun t (z : K) => A t z) (G := fun t (z : K) => D t z)
    (t := R) (r := 1) one_pos (fun t => (hA t).comp continuous_subtype_val)
    ((hD.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).continuousOn) (fun z t _ => hd z t)
  have hval : (∫ z : K, D R z ∂M) = (2*R*p) * ∫ z : ℝ × ℝ, ppow (R^2 - sq z) (p-1) * F z := by
    rw [show (∫ z : K, D R z ∂M) = ∫ z in K, D R z from integral_subtype_comap measurableSet_closedBall (D R)]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [D, hK R (by rw [abs_of_pos hR]; linarith) (p-1) (by linarith) z hz])]
    exact integral_const_mul _ _
  rw [hval] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (by linarith : R-1 < R) (by linarith : R < R+1)] with t ht
  have hat : |t| ≤ R+1 := abs_le.mpr ⟨by linarith [ht.1],ht.2.le⟩
  rw [show (∫ z : K, A t z ∂M) = ∫ z in K, A t z from integral_subtype_comap measurableSet_closedBall (A t)]
  have hA0 : ∀ z ∉ K, A t z = 0 := fun z hz => by dsimp [A]; rw [hK t hat p (by linarith) z hz, zero_mul]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hA0).symm

noncomputable def d (n : ℕ) : ℝ := (n : ℝ) + 2
noncomputable def ker (n : ℕ) (c : ℝ) (z : ℝ × ℝ) : ℝ := ppow (1 - sq z / d n) (d n / 2 - c)
lemma dpos (n : ℕ) : 0 < d n := by unfold d; positivity
lemma dim (n : ℕ) : Module.finrank ℝ (Ambient n) = n + 2 := by simp
lemma onearg (n : ℕ) : 0 < (volume : Measure (Ambient n)).toSphere.real univ := by
  rw [Measure.toSphere_real_apply_univ, dim]
  exact mul_pos (by positivity) (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne'
    (lt_of_le_of_lt (measure_mono ball_subset_closedBall) (isCompact_closedBall (0 : Ambient n) 1).measure_lt_top).ne)
lemma lip_unit (n : ℕ) (F : ℝ × ℝ → ℝ) (hf : Continuous F) (R : ℝ) (hR : R = Real.sqrt (d n)) :
    (∫ x : Ambient n, F (proj n x) ∂sphereLaw n) =
    ((volume : Measure (Ambient n)).toSphere.real univ)⁻¹ *
      ∫ z : sphere (0 : Ambient n) 1, F (proj n (R • (z : Ambient n))) ∂(volume : Measure (Ambient n)).toSphere := by
  unfold sphereLaw
  rw [hR, integral_map, integral_smul_measure, ENNReal.toReal_inv, Measure.real, smul_eq_mul]
  · simp only [d, Nat.cast_add, Nat.cast_ofNat]
  · fun_prop
  · exact (hf.comp (contProj n)).aestronglyMeasurable

lemma plane_ker (n : ℕ) (hn : 4 < n) (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    (∫ x : Ambient n, F (proj n x) ∂sphereLaw n) = (∫ z, ker n 2 z * F z) / (∫ z, ker n 2 z) := by
  have hd := dpos n
  let R := Real.sqrt (d n)
  have hR : 0 < R := Real.sqrt_pos.2 hd
  have hR2 : R^2 = d n := Real.sq_sqrt hd.le
  let σ := (volume : Measure (Ambient n)).toSphere
  let K := (σ.real univ)⁻¹ * (R^(n+1))⁻¹ * (B n * ((2*R*((n:ℝ)/2)) * (d n)^((n:ℝ)/2-1)))
  have hker (z : ℝ × ℝ) : ppow (R^2 - sq z) ((n:ℝ)/2-1) = (d n)^((n:ℝ)/2-1) * ker n 2 z := by
    rw [hR2, ker, show d n / 2 - 2 = (n:ℝ)/2-1 by unfold d; ring]
    unfold ppow
    have he : d n - sq z = d n * (1 - sq z / d n) := by field_simp
    rw [he, ← mul_zero (d n), ← mul_max_of_nonneg _ _ hd.le, Real.mul_rpow hd.le (le_max_right _ _), mul_zero]
  have hlin (F : ℝ × ℝ → ℝ) (hc : Continuous F) :
      (∫ x : Ambient n, F (proj n x) ∂sphereLaw n) = K * (∫ z, ker n 2 z * F z) := by
    have H := (slice_deriv n (by omega) F hc R hR).const_mul (B n)
    have H' := polar_ball_deriv (F ∘ proj n) (hc.comp (contProj n)) R hR
    have he := H'.unique (H.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hR] with s hs
      exact ball_slice n (by omega) F hc s hs))
    rw [dim, show n+2-1 = n+1 by omega] at he
    change R^(n+1) * (∫ z : sphere (0 : Ambient n) 1, F (proj n (R • (z : Ambient n))) ∂σ) =
      B n * ((2*R*((n:ℝ)/2)) * ∫ z, ppow (R^2 - sq z) ((n:ℝ)/2-1) * F z) at he
    simp_rw [hker, mul_assoc, integral_const_mul] at he
    rw [lip_unit n F hc R rfl]
    have hp : R ^ (n+1) ≠ 0 := by positivity
    dsimp only [K]
    have he' := congrArg (fun x : ℝ => (σ.real univ)⁻¹ * (R ^ (n+1))⁻¹ * x) he
    simp only [mul_assoc, inv_mul_cancel_left₀ hp] at he' ⊢
    exact he'
  have h1 := hlin (fun _ => 1) continuous_const
  have hnorm : ∫ _ : Ambient n, (1:ℝ) ∂sphereLaw n = 1 := by
    rw [lip_unit n (fun _ => 1) continuous_const R rfl]
    simpa only [integral_const, smul_eq_mul, mul_one] using inv_mul_cancel₀ (onearg n).ne'
  simp only [hnorm, mul_one] at h1
  rw [hlin _ hF]
  apply (eq_div_iff (show (∫ z, ker n 2 z) ≠ 0 by intro hz; rw [hz,mul_zero] at h1; norm_num at h1)).2
  rw [mul_right_comm, ← h1, one_mul]

noncomputable def rot (q x y : ℝ) := q * x + Real.sqrt (1 - q^2) * y
noncomputable def rot' (q x y : ℝ) := x + (-q / Real.sqrt (1 - q^2)) * y
lemma rotDeriv (q x y : ℝ) (hq : q ∈ Ioo (-1 : ℝ) 1) : HasDerivAt (fun q => rot q x y) (rot' q x y) q := by
  have hpos : 0 < 1 - q^2 := sub_pos.mpr (by nlinarith [mul_pos (show 0 < 1-q by linarith [hq.2]) (show 0 < 1+q by linarith [hq.1])])
  have h := ((hasDerivAt_id q).mul_const x).fun_add
    ((((hasDerivAt_const q (1 : ℝ)).fun_sub (hasDerivAt_pow 2 q)).sqrt hpos.ne').mul_const y)
  have H : HasDerivAt (fun q => rot q x y) (x + (-(2*q))/(2*Real.sqrt (1-q^2))*y) q := by
    simpa only [rot, id, Nat.cast_ofNat, show (2:ℕ)-1=1 by omega, pow_one, one_mul, zero_sub] using h
  convert H using 1
  unfold rot'
  have hne := (Real.sqrt_pos.2 hpos).ne'
  field_simp

lemma sphereDeriv (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (n : ℕ) :
    deriv (correlation h n) 0 = ∫ x : Ambient n, h (x 0) * deriv h (x 1) * x 0 ∂sphereLaw n := by
  let X := sphere (0 : Ambient n) 1
  let σ := (volume : Measure (Ambient n)).toSphere
  let M := (σ univ)⁻¹ • σ
  let R := Real.sqrt ((n + 2 : ℕ) : ℝ)
  let T : X → Ambient n := fun z => R • (z : Ambient n)
  let P (z : X) := T z 0
  let Q (z : X) := T z 1
  have hT : Continuous T := by unfold T; fun_prop
  have hP : Continuous P := (EuclideanSpace.proj _).continuous.comp hT
  have hQ : Continuous Q := (EuclideanSpace.proj _).continuous.comp hT
  have : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : IsFiniteMeasure M := by
    dsimp [M]
    infer_instance
  let F (q : ℝ) (z : X) := h (P z) * h (rot q (P z) (Q z))
  let G (q : ℝ) (z : X) := h (P z) * (deriv h (rot q (P z) (Q z)) * rot' q (P z) (Q z))
  have hc := hh.continuous
  have hd : Continuous (deriv h) := hh.continuous_deriv (by norm_num)
  have hF (q : ℝ) : Continuous (F q) := by unfold F rot; fun_prop
  have hG : ContinuousOn (Function.uncurry G) (Icc (0-(1/2)) (0+(1/2)) ×ˢ (univ : Set X)) := by
    apply ContinuousOn.mul (hc.comp (hP.comp continuous_snd)).continuousOn
    apply ContinuousOn.mul
    · apply Continuous.continuousOn
      dsimp [rot]
      fun_prop
    · dsimp [rot']
      apply ContinuousOn.add (hP.comp continuous_snd).continuousOn
      apply ContinuousOn.mul _ (hQ.comp continuous_snd).continuousOn
      apply ContinuousOn.div (continuous_neg.comp continuous_fst).continuousOn (by fun_prop)
      intro w hw
      have hab : |w.1| ≤ 1/2 := abs_le.mpr (by simpa using hw.1)
      have hsq := (sq_le_sq₀ (abs_nonneg w.1) (by norm_num : 0 ≤ (1/2:ℝ))).2 hab
      exact (Real.sqrt_pos.2 (by nlinarith [sq_abs w.1])).ne'
  have hder (z : X) (s : ℝ) (hs : s ∈ Ioo (0-(1/2)) (0+(1/2))) : HasDerivAt (fun q => F q z) (G s z) s := by
    have hs' : s ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    exact (((hh.differentiable (by norm_num) _).hasDerivAt).comp s (rotDeriv s (P z) (Q z) hs')).const_mul _
  have H := integral_compact_deriv (μ := M) (by norm_num) hF hG hder
  have hmap : correlation h n = fun q => ∫ z, F q z ∂M := by
    funext q
    unfold correlation sphereLaw
    apply integral_map hT.measurable.aemeasurable
    exact (show Continuous (fun x : Ambient n => h (x 0) * h (rot q (x 0) (x 1))) from by unfold rot; fun_prop).aestronglyMeasurable
  rw [hmap, H.deriv, show sphereLaw n = Measure.map T M from rfl, integral_map hT.measurable.aemeasurable]
  · apply integral_congr_ae
    exact Eventually.of_forall fun z => by simp [G, rot, rot', P, Q, mul_assoc]
  · exact (show Continuous (fun x : Ambient n => h (x 0) * deriv h (x 1) * x 0) from by fun_prop).aestronglyMeasurable

lemma ker_cont (n : ℕ) (c : ℝ) (h : c ≤ d n / 2) : Continuous (ker n c) :=
  (ppow_cont _ (sub_nonneg.mpr h)).comp (by unfold sq; fun_prop)
lemma ker_zero (n : ℕ) (c : ℝ) (hc : c < d n / 2) (z : ℝ × ℝ) (hz : d n ≤ sq z) : ker n c z = 0 :=
  ppow_zero _ _ (sub_nonpos.mpr ((le_div_iff₀ (dpos n)).2 (by linarith))) (sub_ne_zero.mpr hc.ne')
lemma volprod : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume := rfl

lemma ibp (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (n : ℕ) (hn : 4 < n) :
    (∫ z : ℝ × ℝ, ker n 2 z * (h z.1 * deriv h z.2 * z.1)) =
      ((d n - 4) / d n) * (∫ z : ℝ × ℝ, ker n 3 z * ((z.1 * h z.1) * (z.2 * h z.2))) := by
  have hd := dpos n
  let p := d n / 2 - 2
  let k := (d n - 4)/d n
  have hp : 1 < p := by dsimp [p,d]; linarith [show (4:ℝ) < n by exact_mod_cast hn]
  have h2 : 2 < d n / 2 := by dsimp [p] at hp; linarith
  have h3 : 3 < d n / 2 := by dsimp [p] at hp; linarith
  have hder (x y : ℝ) : HasDerivAt (fun y => ker n 2 (x,y)) ((-k*y) * ker n 3 (x,y)) y := by
    have he : p - 1 = d n / 2 - 3 := by dsimp [p]; ring
    have hbase := (hasDerivAt_const y (1:ℝ)).fun_sub (((hasDerivAt_pow 2 y).const_add (x^2)).div_const (d n))
    have H := (ppow_deriv (1 - sq (x,y) / d n) p hp).comp y hbase
    have HH : HasDerivAt (fun y => ker n 2 (x,y)) ((p * ker n 3 (x,y)) * (-(2*y/d n))) y := by
      simpa only [Function.comp_def, ker, sq, he, Nat.cast_ofNat, show (2:ℕ)-1=1 by omega, pow_one, zero_sub] using H
    convert HH using 1
    dsimp [p,k]
    ring
  let L (z : ℝ × ℝ) := ker n 2 z * (h z.1 * deriv h z.2 * z.1)
  let V (z : ℝ × ℝ) := k * (ker n 3 z * ((z.1 * h z.1) * (z.2 * h z.2)))
  have hh0 := hh.continuous
  have hdh : Continuous (deriv h) := hh.continuous_deriv (by norm_num)
  have hL : Continuous L := (ker_cont n 2 h2.le).mul (by fun_prop)
  have hV : Continuous V := continuous_const.mul ((ker_cont n 3 h3.le).mul (by fun_prop))
  let R := Real.sqrt (d n)
  have hR : 0 < R := Real.sqrt_pos.2 hd
  have hR2 : R^2 = d n := Real.sq_sqrt hd.le
  have hK (z : ℝ × ℝ) (hz : z ∉ closedBall 0 R) : d n ≤ sq z := by
    have hnorm : R < ‖z‖ := lt_of_not_ge (by simpa [mem_closedBall_zero_iff] using hz)
    rw [← hR2]
    exact ((sq_le_sq₀ hR.le (norm_nonneg z)).2 hnorm.le).trans (sq_norm z)
  have hiL : Integrable L volume := hL.integrable_of_hasCompactSupport <|
    HasCompactSupport.intro (isCompact_closedBall 0 R) (fun z hz => by simp [L, ker_zero n 2 h2 z (hK z hz)])
  have hiV : Integrable V volume := hV.integrable_of_hasCompactSupport <|
    HasCompactSupport.intro (isCompact_closedBall 0 R) (fun z hz => by simp [V, ker_zero n 3 h3 z (hK z hz)])
  rw [← integral_const_mul]
  change (∫ z, L z) = ∫ z, V z
  rw [volprod] at hiL hiV ⊢
  rw [integral_prod L hiL, integral_prod V hiV]
  apply integral_congr_ae
  filter_upwards with x
  have hslice (y : ℝ) (hy : |y| ≥ R) : d n ≤ sq (x,y) := by
    have h := (sq_le_sq₀ hR.le (abs_nonneg y)).2 hy
    unfold sq
    nlinarith [sq_abs y, sq_nonneg x]
  have hh1 (y : ℝ) : HasDerivAt h (deriv h y) y := (hh.differentiable (by norm_num) y).hasDerivAt
  let U (y : ℝ) := ker n 2 (x,y)
  let U' (y : ℝ) := (-k*y) * ker n 3 (x,y)
  have hu' : Continuous U' := (by fun_prop : Continuous (fun y : ℝ => -k*y)).mul ((ker_cont n 3 h3.le).comp (by fun_prop))
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R) (b := R)
    (fun y _ => hder x y) (fun y _ => hh1 y) (hu'.intervalIntegrable _ _) (hdh.intervalIntegrable _ _)
  have hUa : U (-R) = 0 := ker_zero n 2 h2 _ (hslice _ (by simp [abs_of_pos hR]))
  have hUb : U R = 0 := ker_zero n 2 h2 _ (hslice _ (by simp [abs_of_pos hR]))
  change (∫ y in -R..R, U y * deriv h y) = U R * h R - U (-R) * h (-R) - (∫ y in -R..R, U' y * h y) at H
  rw [hUa,hUb,zero_mul,zero_mul,sub_zero,zero_sub] at H
  have hab (y : ℝ) (hy : y ∉ Ioc (-R) R) : R ≤ |y| := by
    by_contra! hlt
    exact hy ⟨by linarith [neg_le_abs y], by linarith [le_abs_self y]⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-R) R) (f := fun y => L (x,y))
    (fun y hy => by simp [L, ker_zero n 2 h2 _ (hslice _ (hab y hy))])]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-R) R) (f := fun y => V (x,y))
    (fun y hy => by simp [V, ker_zero n 3 h3 _ (hslice _ (hab y hy))])]
  simp only [intervalIntegral.integral_of_le (show -R ≤ R by linarith)] at H
  calc
    _ = (x*h x) * (∫ y in Ioc (-R) R, U y * deriv h y) := by
      rw [← integral_const_mul]; congr 1; funext y; dsimp [L,U]; ring
    _ = (x*h x) * (-(∫ y in Ioc (-R) R, U' y * h y)) := by rw [H]
    _ = _ := by
      rw [← integral_neg, ← integral_const_mul]; congr 1; funext y; dsimp [V,U']; ring

noncomputable def W (z : ℝ × ℝ) : ℝ := Real.exp (-(sq z)/2)
lemma d_top : Tendsto d atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) _ tendsto_natCast_atTop_atTop
  intro n
  dsimp [d]
  linarith
lemma d_gt (s : ℝ) : ∀ᶠ n : ℕ in atTop, s < d n := d_top.eventually (eventually_gt_atTop s)
lemma dfac : Tendsto (fun n => (d n - 4) / d n) atTop (nhds 1) := by
  have h := tendsto_const_nhds (x := (1:ℝ)) |>.sub (tendsto_const_nhds (x := (4:ℝ)) |>.div_atTop d_top)
  simp only [sub_zero] at h
  apply h.congr
  intro n
  have hd := (dpos n).ne'
  field_simp
lemma ker_lim (c : ℝ) (z : ℝ × ℝ) : Tendsto (fun n => ker n c z) atTop (nhds (W z)) := by
  have h₁ := (Real.tendsto_one_add_div_rpow_exp (-sq z)).comp d_top
  have h₂ : Tendsto (fun n => (1/2 : ℝ) - c / d n) atTop (nhds (1/2)) := by
    have h := tendsto_const_nhds (x := (1/2 : ℝ)) |>.sub (tendsto_const_nhds (x := c) |>.div_atTop d_top)
    simpa using h
  have h₃ := h₁.rpow h₂ (Or.inl (Real.exp_pos _).ne')
  rw [← Real.exp_mul, show -sq z * (1/2) = -(sq z)/2 by ring] at h₃
  apply h₃.congr'
  filter_upwards [d_gt (sq z)] with n hn
  dsimp only [Function.comp_def]
  have hb : 0 ≤ 1 - sq z / d n := sub_nonneg.mpr ((div_le_iff₀ (dpos n)).2 (by linarith))
  rw [neg_div, ← sub_eq_add_neg, ← Real.rpow_mul hb, ker, ppow, max_eq_left hb]
  congr 1
  have hd := (dpos n).ne'
  field_simp
lemma ker_bd (n : ℕ) (c : ℝ) (hc : 0 ≤ c) (hn : c < d n / 2) (z : ℝ × ℝ) :
    ‖ker n c z‖ ≤ Real.exp c * W z := by
  have hd := dpos n
  have hpos : 0 < d n / 2 - c := sub_pos.mpr hn
  by_cases hs : sq z < d n
  · have hb : 0 ≤ 1 - sq z / d n := sub_nonneg.mpr ((div_le_iff₀ hd).2 (by linarith))
    rw [ker, ppow, max_eq_left hb, Real.norm_of_nonneg (Real.rpow_nonneg hb _), W, ← Real.exp_add]
    calc
      _ ≤ (Real.exp (-(sq z / d n))) ^ (d n / 2 - c) :=
        Real.rpow_le_rpow hb (Real.one_sub_le_exp_neg _) hpos.le
      _ ≤ _ := by
        rw [← Real.exp_mul]
        apply Real.exp_le_exp.mpr
        have h : sq z / d n ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
        have he : -(sq z / d n) * (d n / 2 - c) = -(sq z)/2 + (sq z / d n) * c := by field_simp; ring
        rw [he]
        linarith [mul_le_mul_of_nonneg_right h hc]
  · rw [ker_zero n c hn z (le_of_not_gt hs), norm_zero]
    unfold W
    positivity

lemma ker_dct (c : ℝ) (hc : 0 ≤ c) (F : ℝ × ℝ → ℝ) (hF : Continuous F)
    (hi : Integrable (fun z => W z * F z) volume) :
    Tendsto (fun n => ∫ z, ker n c z * F z) atTop (nhds (∫ z, W z * F z)) := by
  have hlarge : ∀ᶠ n in atTop, c < d n / 2 := by
    filter_upwards [d_gt (2*c)] with n hn
    linarith
  apply tendsto_integral_filter_of_dominated_convergence (fun z => Real.exp c * ‖W z * F z‖)
  · filter_upwards [hlarge] with n hn
    exact ((ker_cont n c hn.le).mul hF).aestronglyMeasurable
  · filter_upwards [hlarge] with n hn
    exact Eventually.of_forall fun z => by
      rw [norm_mul, norm_mul, show ‖W z‖ = W z from Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ker_bd n c hc hn z) (norm_nonneg _)
  · exact hi.norm.const_mul _
  · exact Eventually.of_forall fun z => (ker_lim c z).mul tendsto_const_nhds

noncomputable abbrev μ := gaussianReal 0 1
lemma gden : μ.prod μ = (volume : Measure (ℝ × ℝ)).withDensity (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * W z)) := by
  unfold μ
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _), ← volprod]
  congr 1
  funext z
  simp only [gaussianPDF_def, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity), mul_mul_mul_comm, ← mul_inv, ← pow_two, Real.sq_sqrt (by positivity), ← Real.exp_add]
  have he : -z.1^2/2 + -z.2^2/2 = -(sq z)/2 := by unfold sq; ring
  unfold W
  rw [he]
lemma gint (F : ℝ × ℝ → ℝ) : (∫ z, F z ∂μ.prod μ) = (2 * Real.pi)⁻¹ * ∫ z, W z * F z := by
  rw [gden, integral_withDensity_eq_integral_toReal_smul (by unfold W sq; fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (by unfold W; positivity), smul_eq_mul, mul_assoc]
lemma gwint (F : ℝ × ℝ → ℝ) (hi : Integrable F (μ.prod μ)) : Integrable (fun z => W z * F z) volume := by
  rw [gden, integrable_withDensity_iff_integrable_smul' (by unfold W sq; fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  have h := hi.const_mul (2 * Real.pi)
  refine h.congr (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by unfold W; positivity), smul_eq_mul]
  field_simp [Real.pi_ne_zero]
lemma intW : (∫ z, W z) = 2 * Real.pi := by
  have h := gint (fun _ => 1)
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one] at h
  have hp : 2 * Real.pi ≠ 0 := by positivity
  have h' := congrArg (fun x : ℝ => (2*Real.pi)*x) h
  simpa only [mul_one, mul_inv_cancel_left₀ hp] using h'.symm
lemma integrabilities (h : ℝ → ℝ) (hc : Continuous h) (hi : Integrable (fun x => (h x)^2) μ) :
    Integrable h μ ∧ Integrable (fun x => x * h x) μ := by
  constructor
  · apply ((integrable_const (1:ℝ)).add hi).mono' hc.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      change ‖h x‖ ≤ 1 + h x ^ 2
      rw [Real.norm_eq_abs]
      nlinarith [sq_abs (h x), sq_nonneg (|h x| - 1)]
  · have hx := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)
    have hi₂ : MemLp h 2 μ := (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 hi
    exact hx.integrable_mul hi₂

lemma ratio_lim (c : ℝ) (hc : 0 ≤ c) (F : ℝ × ℝ → ℝ) (hF : Continuous F) (hi : Integrable F (μ.prod μ)) :
    Tendsto (fun n => (∫ z, ker n c z * F z) / (∫ z, ker n 2 z)) atTop (nhds (∫ z, F z ∂μ.prod μ)) := by
  have h1 := ker_dct c hc F hF (gwint F hi)
  have h2 := ker_dct 2 (by norm_num) (fun _ => 1) continuous_const (gwint _ (integrable_const 1))
  simp only [mul_one, intW] at h2
  rw [gint F, mul_comm ((2 * Real.pi)⁻¹), ← div_eq_mul_inv]
  exact h1.div h2 (by positivity)

end SphereLimit

open SphereLimit

theorem OMA.solution : type_of% @OMA.S_mo_403352.main := by
  intro h hh hi _
  dsimp only
  have hc := hh.continuous
  have hd : Continuous (deriv h) := hh.continuous_deriv (by norm_num)
  obtain ⟨hhI,hxI⟩ := integrabilities h hc hi
  let A (z : ℝ × ℝ) := h z.1 * h z.2
  let C (z : ℝ × ℝ) := (h z.1)^2 * 1
  let j (x : ℝ) := x * h x
  let J (z : ℝ × ℝ) := j z.1 * j z.2
  have hA : Continuous A := by unfold A; fun_prop
  have hC : Continuous C := by unfold C; fun_prop
  have hJ : Continuous J := by unfold J j; fun_prop
  have H_A := ratio_lim 2 (by norm_num) A hA (hhI.mul_prod hhI)
  have H_C := ratio_lim 2 (by norm_num) C hC (hi.mul_prod (integrable_const 1))
  have H_J := ratio_lim 3 (by norm_num) J hJ (hxI.mul_prod hxI)
  have hn : ∀ᶠ n : ℕ in atTop, 4 < n := eventually_gt_atTop 4
  constructor
  · rw [show (∫ z, A z ∂μ.prod μ) = (∫ x, h x ∂μ)^2 by
      simpa only [pow_two] using integral_prod_mul (μ := μ) (ν := μ) h h] at H_A
    apply H_A.congr'
    filter_upwards [hn] with n hn
    rw [← plane_ker n hn A hA]
    simp [correlation, A, proj]
  constructor
  · rw [show (∫ z, J z ∂μ.prod μ) = (∫ x, x*h x ∂μ)^2 by
      simpa only [pow_two] using integral_prod_mul (μ := μ) (ν := μ) j j] at H_J
    have H := dfac.mul H_J
    simp only [one_mul] at H
    apply H.congr'
    filter_upwards [hn] with n hn
    let L (z : ℝ × ℝ) := h z.1 * deriv h z.2 * z.1
    have hL : Continuous L := by unfold L; fun_prop
    rw [sphereDeriv h hh n]
    change _ = ∫ x : Ambient n, L (proj n x) ∂sphereLaw n
    rw [plane_ker n hn L hL, show (∫ z, SphereLimit.ker n 2 z * L z) =
      ((d n - 4) / d n) * (∫ z, SphereLimit.ker n 3 z * J z) from ibp h hh n hn, mul_div_assoc]
  · rw [show (∫ z, C z ∂μ.prod μ) = (∫ x, (h x)^2 ∂μ) by
      simpa [C, Measure.real] using integral_prod_mul (μ := μ) (ν := μ) (fun x => (h x)^2) (fun _ => (1:ℝ))] at H_C
    apply H_C.congr'
    filter_upwards [hn] with n hn
    rw [← plane_ker n hn C hC]
    simp [correlation, C, proj, pow_two]
