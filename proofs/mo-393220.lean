import OMAStatements.S_mo_393220

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal Topology
open OMA.S_mo_393220

namespace EndpointCounter

noncomputable def coord : E 1 ≃ₗᵢ[ℝ] ℝ :=
  { PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ) with
    norm_map' := by
      intro x
      rw [EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] }

@[simp] lemma coord_apply (x : E 1) : coord x = x.ofLp 0 := rfl

noncomputable def base : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance baseProb : IsProbabilityMeasure base := by
  constructor
  simp [base]

noncomputable def ref : Measure (E 1) := base.map coord.symm

instance refProb : IsProbabilityMeasure ref := by
  constructor
  rw [ref, Measure.map_apply coord.symm.continuous.measurable MeasurableSet.univ]
  simp

lemma ref_ac : ref ≪ volume := by
  rw [← coord.symm.measurePreserving.map_eq]
  exact Measure.AbsolutelyContinuous.map Measure.restrict_le_self.absolutelyContinuous coord.symm.continuous.measurable

noncomputable def d : ℝ := (2 ^ 24)⁻¹
lemma d_pos : 0 < d := by norm_num [d]
lemma d_small : d ≤ 1/4 := by norm_num [d]

noncomputable def w (t : ℝ) : ℝ := if t ≤ d then d else 1

lemma w_pos (t : ℝ) : 0 < w t := by
  unfold w
  split <;> first | exact d_pos | norm_num

lemma w_le (t : ℝ) : w t ≤ 1 := by
  unfold w
  split <;> linarith [d_small]

lemma w_meas : Measurable w := measurable_const.ite measurableSet_Iic measurable_const

noncomputable def mat (x : E 1) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => w (coord x)

lemma mat_meas (i j : Fin 1) : Measurable (fun x => mat x i j) :=
  w_meas.comp coord.continuous.measurable

lemma mat_pos (x : E 1) : (mat x).PosDef := by
  have h : mat x = Matrix.diagonal (fun _ : Fin 1 => w (coord x)) := by
    ext i j
    rw [Subsingleton.elim j i, Matrix.diagonal_apply_eq]
    rfl
  rw [h]
  exact Matrix.PosDef.diagonal fun _ => w_pos _

lemma sq_mat (x v : E 1) : weightedSq (mat x) v = w (coord x) * (coord v)^2 := by
  simp [weightedSq, Matrix.mulVec, dotProduct, mat]
  ring

lemma inv_sq (x y : E 1) : weightedSq (mat x)⁻¹ (x-y) = (w (coord x))⁻¹ * (coord x - coord y)^2 := by
  rw [← map_sub]
  simp [weightedSq, Matrix.mulVec, dotProduct, mat, Ring.inverse_eq_inv]
  ring

lemma derv (u : E 1 → ℝ) (hu : ContDiff ℝ 1 u) (t : ℝ) :
    deriv (u ∘ coord.symm) t = coord (gradient u (coord.symm t)) := by
  have h := (hu.differentiable (by norm_num) (coord.symm t)).hasGradientAt
  have h' := h.hasFDerivAt.comp_hasDerivAt t coord.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasDerivAt
  rw [h'.deriv]
  change inner ℝ (gradient u (coord.symm t)) (coord.symm 1) = _
  rw [← coord.inner_map_map]
  simp

lemma base_ae : ∀ᵐ t ∂base, t ∈ Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

lemma base_low : base (Iic d) = ENNReal.ofReal d := by
  rw [base, Measure.restrict_apply measurableSet_Iic]
  have h : Iic d ∩ Icc (0 : ℝ) 1 = Icc 0 d := by
    ext t
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨h₁,h₂,_⟩
      exact ⟨h₂,h₁⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₂,h₁, by linarith [d_small]⟩
  simp [h]

lemma inverse_w : Integrable (fun t => (w t)⁻¹) base ∧ (∫ t, (w t)⁻¹ ∂base) ≤ 2 := by
  have heq : (fun t => (w t)⁻¹) = (fun t => 1 + (Iic d).indicator (fun _ => d⁻¹ - 1) t) := by
    funext t
    by_cases ht : t ≤ d
    · simp [w, ht, indicator_of_mem, show t ∈ Iic d from ht]
    · simp [w, ht, indicator_of_notMem, show t ∉ Iic d from ht]
  have hi : Integrable ((Iic d).indicator (fun _ : ℝ => d⁻¹ - 1)) base :=
    (integrable_const _).indicator measurableSet_Iic
  rw [heq]
  refine ⟨(integrable_const _).add hi, ?_⟩
  rw [integral_add (integrable_const _) hi, integral_indicator measurableSet_Iic]
  simp [measureReal_def, base_low, ENNReal.toReal_ofReal d_pos.le, smul_eq_mul]
  field_simp [d_pos.ne']
  linarith [d_pos]

lemma integrableEnergy {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Integrable (fun t => w t * (deriv f t)^2) base := by
  have hd := hf.continuous_deriv (by norm_num)
  apply ((hd.pow 2).integrableOn_Icc : Integrable (fun t => (deriv f t)^2) base).mono'
  · exact (w_meas.mul (hd.measurable.pow_const 2)).aestronglyMeasurable
  · exact ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (w_pos t).le (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (w_le t)

lemma oscillation {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    (f x - f y)^2 ≤ 2 * ∫ t, w t * (deriv f t)^2 ∂base := by
  have hder : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have habs : Integrable (fun t => |deriv f t|) base := hder.abs.integrableOn_Icc
  have hs := integrableEnergy hf
  let A : ℝ := ∫ t, |deriv f t| ∂base
  have hsq : A^2 ≤ 2 * ∫ t, w t * (deriv f t)^2 ∂base := by
    let c : ℝ := A / 2
    have hpoint (t : ℝ) : (2*c) * |deriv f t| ≤ w t * (deriv f t)^2 + c^2 * (w t)⁻¹ := by
      apply le_of_mul_le_mul_left _ (w_pos t)
      rw [mul_add]
      have hin : w t * (c^2 * (w t)⁻¹) = c^2 := by field_simp [(w_pos t).ne']
      rw [hin]
      have he : w t * (w t * deriv f t ^ 2) = (w t * |deriv f t|)^2 := by rw [mul_pow, sq_abs]; ring
      rw [he]
      nlinarith only [sq_nonneg (w t * |deriv f t| - c)]
    have hh : (∫ t, (2*c) * |deriv f t| ∂base) ≤ ∫ t, w t * (deriv f t)^2 + c^2 * (w t)⁻¹ ∂base :=
      integral_mono (habs.const_mul (2*c)) (hs.add (inverse_w.1.const_mul (c^2))) hpoint
    rw [integral_const_mul, integral_add hs (inverse_w.1.const_mul (c^2)), integral_const_mul] at hh
    change (2*c) * A ≤ _ at hh
    have hbound := mul_le_mul_of_nonneg_left inverse_w.2 (sq_nonneg c)
    dsimp [c] at hh hbound
    nlinarith only [hh, hbound]
  have hord (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) : |f b - f a| ≤ A := by
    have h := intervalIntegral.norm_integral_le_integral_norm (f := deriv f) (μ := volume) hab
    rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => hf.differentiable (by norm_num) t) (hder.intervalIntegrable a b), Real.norm_eq_abs] at h
    apply h.trans
    rw [intervalIntegral.integral_of_le hab]
    have hsub : Ioc a b ⊆ Icc (0 : ℝ) 1 := fun _ ht => ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩
    simp only [Real.norm_eq_abs]
    exact integral_mono_measure (Measure.restrict_mono hsub le_rfl) (ae_of_all _ fun _ => abs_nonneg _) habs
  have hxy : |f x - f y| ≤ A := by
    rcases le_total y x with h | h
    · exact hord y x hy hx h
    · rw [abs_sub_comm]
      exact hord x y hx hy h
  calc
    (f x - f y)^2 = |f x - f y|^2 := (sq_abs _).symm
    _ ≤ A^2 := pow_le_pow_left₀ (abs_nonneg _) hxy 2
    _ ≤ _ := hsq

lemma normalized {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (hi : (∫⁻ t, ENNReal.ofReal (f t ^ 2) ∂base) = 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, f s = 1 := by
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by simp⟩
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf.continuousOn
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hf.continuousOn
  have ha' : ENNReal.ofReal (f a ^ 2) ≤ 1 := by
    rw [← hi]
    calc
      ENNReal.ofReal (f a ^ 2) = ∫⁻ _ : ℝ, ENNReal.ofReal (f a ^ 2) ∂base := by simp
      _ ≤ _ := lintegral_mono_ae (base_ae.mono fun t ht => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hn _) (hmin ht) 2))
  have hb' : 1 ≤ ENNReal.ofReal (f b ^ 2) := by
    rw [← hi]
    calc
      _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (f b ^ 2) ∂base := lintegral_mono_ae (base_ae.mono fun t ht => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hn _) (hmax ht) 2))
      _ = _ := by simp
  have h1 : f a ≤ 1 := by
    have hh : f a ^ 2 ≤ 1 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (by simpa using ha')
    nlinarith [hn a]
  have h2 : 1 ≤ f b := by
    have hh := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg (f b))).mp (by simpa using hb' : ENNReal.ofReal (1 : ℝ) ≤ _)
    nlinarith [hn b]
  have hcon := (convex_Icc (0 : ℝ) 1).isPreconnected.image f hf.continuousOn
  obtain ⟨s, hs, he⟩ := hcon.ordConnected.out (show f a ∈ f '' Icc (0 : ℝ) 1 from ⟨a,ha,rfl⟩) (show f b ∈ f '' Icc (0 : ℝ) 1 from ⟨b,hb,rfl⟩) (show (1 : ℝ) ∈ Icc (f a) (f b) from ⟨h1,h2⟩)
  exact ⟨s,hs,he⟩

lemma smoothBound (u : E 1 → ℝ) (hu : ContDiff ℝ 1 u) (hn : ∀ x, 0 ≤ u x)
    (hi : (∫⁻ x, ENNReal.ofReal (u x ^ 2) ∂ref) = 1) (C : ℝ) (hC : 0 ≤ C)
    (hE : (∫⁻ x, ENNReal.ofReal (weightedSq (mat x) (gradient u x)) ∂ref) ≤ ENNReal.ofReal C) :
    ∀ᵐ x ∂ref, (u x-1)^2 ≤ 2*C := by
  let f := u ∘ coord.symm
  have hf : ContDiff ℝ 1 f := hu.comp coord.symm.toContinuousLinearEquiv.contDiff
  have hg (x : E 1) : coord (gradient u x) = deriv f (coord x) := by
    simpa only [f, LinearIsometryEquiv.symm_apply_apply] using (derv u hu (coord x)).symm
  have hmeas : Measurable (fun x => ENNReal.ofReal (weightedSq (mat x) (gradient u x))) := by
    simp only [sq_mat, hg]
    exact ((w_meas.comp coord.continuous.measurable).mul (((hf.continuous_deriv (by norm_num)).measurable.comp coord.continuous.measurable).pow_const 2)).ennreal_ofReal
  have hE' : ENNReal.ofReal (∫ t, w t * (deriv f t)^2 ∂base) ≤ ENNReal.ofReal C := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrableEnergy hf) (ae_of_all _ fun t => mul_nonneg (w_pos t).le (sq_nonneg _))]
    rw [ref, lintegral_map hmeas coord.symm.continuous.measurable] at hE
    convert hE using 2 with t
    simp [sq_mat, derv u hu, f]
  have hE'' := (ENNReal.ofReal_le_ofReal_iff hC).mp hE'
  have hj : (∫⁻ t, ENNReal.ofReal (f t ^ 2) ∂base) = 1 := by
    rw [ref, lintegral_map (hu.continuous.measurable.pow_const 2).ennreal_ofReal coord.symm.continuous.measurable] at hi
    exact hi
  obtain ⟨s, hs, he⟩ := normalized hf.continuous (fun t => hn _) hj
  have ha : ∀ᵐ x ∂ref, coord x ∈ Icc (0 : ℝ) 1 := by
    rw [ref, ae_map_iff coord.symm.continuous.measurable.aemeasurable (coord.continuous.measurable measurableSet_Icc)]
    simpa only [LinearIsometryEquiv.apply_symm_apply] using base_ae
  filter_upwards [ha] with x hx
  have hh := (oscillation hf hx hs).trans (mul_le_mul_of_nonneg_left hE'' (by norm_num))
  rw [he] at hh
  simpa only [f, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using hh

lemma kl_scalar (t : ℝ) (ht : 0 ≤ t) : klFun (t^2) ≤ 9 * (t-1)^2 * (1+t^2) := by
  by_cases h : t ≤ 2
  · have hq : klFun (t^2) ≤ (t^2-1)^2 := by
      rcases eq_or_lt_of_le ht with rfl | hpos
      · norm_num [klFun]
      · have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (sq_pos_of_pos hpos)) (sq_nonneg t)
        unfold klFun
        nlinarith only [hh]
    have ha : (t+1)^2 ≤ 9 := by nlinarith [mul_nonneg (show 0 ≤ 2-t by linarith) (show 0 ≤ t+4 by linarith)]
    have hb := mul_le_mul_of_nonneg_left ha (sq_nonneg (t-1))
    have hc := mul_nonneg (sq_nonneg (t-1)) (sq_nonneg t)
    nlinarith only [hq, hb, hc]
  · have hp : 0 < t := by linarith [lt_of_not_ge h]
    have hh := Real.log_le_sub_one_of_pos hp
    have hlog : Real.log (t^2) ≤ 9*(t-1)^2 := by
      rw [Real.log_pow]
      norm_num
      nlinarith [mul_nonneg (show 0 ≤ t-2 by linarith [lt_of_not_ge h]) (show 0 ≤ t-1 by linarith [lt_of_not_ge h])]
    have hm := mul_le_mul_of_nonneg_left hlog (sq_nonneg t)
    have h1 : 1 ≤ t^2 := by nlinarith [lt_of_not_ge h, sq_nonneg (t-1)]
    unfold klFun
    nlinarith only [hm, h1, sq_nonneg (t-1)]

lemma entropyBound (ρ π : Measure (E 1)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure π]
    (hρ : ρ ≪ π) (C : ℝ) (hC : 0 ≤ C)
    (H : ∀ᵐ x ∂π, (Real.sqrt ((ρ.rnDeriv π x).toReal)-1)^2 ≤ 2*C) :
    klDiv ρ π ≤ ENNReal.ofReal (36*C) := by
  haveI : ρ.HaveLebesgueDecomposition π := Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hn := Measure.rnDeriv_lt_top ρ π
  have hm := Measure.measurable_rnDeriv ρ π
  have hi : (∫⁻ x, ρ.rnDeriv π x ∂π) = 1 := by rw [Measure.lintegral_rnDeriv hρ, measure_univ]
  rw [klDiv_eq_lintegral_klFun_of_ac hρ]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (18*C) * (1+ρ.rnDeriv π x) ∂π := by
      apply lintegral_mono_ae
      filter_upwards [H, hn] with x hx hx'
      have hs := Real.sq_sqrt (ENNReal.toReal_nonneg (a := ρ.rnDeriv π x))
      have he := (kl_scalar _ (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num)) (by positivity : 0 ≤ 1 + (Real.sqrt (ρ.rnDeriv π x).toReal)^2))
      rw [hs] at he
      have h := ENNReal.ofReal_le_ofReal he
      rw [show (9*(2*C)) = 18*C by ring, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal hx'.ne] at h
      exact h
    _ = _ := by
      have hsum : Measurable (fun x => (1 : ℝ≥0∞) + ρ.rnDeriv π x) := measurable_const.add hm
      rw [lintegral_const_mul _ hsum, lintegral_add_left measurable_const, lintegral_const, hi]
      simp only [measure_univ, mul_one]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 18*C)]
      congr 1
      ring

lemma approxBound (ρ π : Measure (E 1)) [IsProbabilityMeasure π] (C : ℝ)
    (H : ∀ ε : ℝ≥0∞, 0 < ε → ∃ u : E 1 → ℝ, Continuous u ∧
      eLpNorm (fun x => u x - Real.sqrt ((ρ.rnDeriv π x).toReal)) 2 π < ε ∧
      ∀ᵐ x ∂π, (u x-1)^2 ≤ 2*C) :
    ∀ᵐ x ∂π, (Real.sqrt ((ρ.rnDeriv π x).toReal)-1)^2 ≤ 2*C := by
  let r : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((↑n + 1 : ℝ)⁻¹)
  have hr (n : ℕ) : 0 < r n := ENNReal.ofReal_pos.mpr (by positivity)
  choose u hcont hu hbound using fun n => H (r n) (hr n)
  have hlim : Tendsto r atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (↑n : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    simpa [r, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hn)
  let g : E 1 → ℝ := fun x => Real.sqrt ((ρ.rnDeriv π x).toReal)
  have he : Tendsto (fun n => eLpNorm (u n - g) 2 π) atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) (fun n => (hu n).le)
  have hg : Measurable g := Real.continuous_sqrt.measurable.comp (Measure.measurable_rnDeriv ρ π).ennreal_toReal
  have hc : TendstoInMeasure π u atTop g := by
    apply tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)
    · exact fun n => (hcont n).aestronglyMeasurable
    · exact hg.aestronglyMeasurable
    · exact he
  obtain ⟨s, -, hs⟩ := hc.exists_seq_tendsto_ae
  have hb := ae_all_iff.mpr hbound
  filter_upwards [hs, hb] with x hx hb'
  exact le_of_tendsto ((hx.sub_const 1).pow 2) (Eventually.of_forall fun i => hb' (s i))

lemma relaxedBound (ρ : Measure (E 1)) [IsProbabilityMeasure ρ] (hρ : ρ ≪ ref)
    (C : ℝ) (hC : 0 ≤ C) (hF : weightedFisher mat ρ ref < ENNReal.ofReal C) :
    klDiv ρ ref ≤ ENNReal.ofReal (36*C) := by
  apply entropyBound ρ ref hρ C hC
  apply approxBound
  intro ε hε
  have hi : ∃ u : {u : E 1 → ℝ //
      ρ ≪ ref ∧ ContDiff ℝ 1 u ∧ (∀ x, 0 ≤ u x) ∧
        (∫⁻ x, ENNReal.ofReal ((u x) ^ 2) ∂ref) = 1 ∧
        eLpNorm (fun x => u x - Real.sqrt ((ρ.rnDeriv ref x).toReal)) 2 ref < ε},
      4 * (∫⁻ x, ENNReal.ofReal (weightedSq (mat x) (gradient u.1 x)) ∂ref) < ENNReal.ofReal C := by
    apply iInf_lt_iff.mp
    exact (le_iSup (fun r : {r : ℝ≥0∞ // 0 < r} => ⨅ (u : {u : E 1 → ℝ //
      ρ ≪ ref ∧ ContDiff ℝ 1 u ∧ (∀ x, 0 ≤ u x) ∧
        (∫⁻ x, ENNReal.ofReal ((u x) ^ 2) ∂ref) = 1 ∧
        eLpNorm (fun x => u x - Real.sqrt ((ρ.rnDeriv ref x).toReal)) 2 ref < r.1}),
      4 * (∫⁻ x, ENNReal.ofReal (weightedSq (mat x) (gradient u.1 x)) ∂ref)) ⟨ε,hε⟩).trans_lt hF
  obtain ⟨⟨u, _, hu, hn, hnorm, hdist⟩, huE⟩ := hi
  refine ⟨u, hu.continuous, hdist, smoothBound u hu hn hnorm C hC ?_⟩
  apply le_trans _ huE.le
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ≥0∞) ≤ 4) (bot_le : 0 ≤ ∫⁻ x, ENNReal.ofReal (weightedSq (mat x) (gradient u x)) ∂ref)

lemma lsi (ρ : Measure (E 1)) (hprob : IsProbabilityMeasure ρ) (_ : ρ ≪ volume) :
    klDiv ρ ref ≤ ENNReal.ofReal (1 / (2 * (1/128 : ℝ))) * weightedFisher mat ρ ref := by
  haveI := hprob
  have hcoef : ENNReal.ofReal (1 / (2 * (1/128 : ℝ))) = 64 := by norm_num
  rw [hcoef]
  by_cases ha : ρ ≪ ref
  · by_contra! h
    obtain ⟨z, hz, hz'⟩ := exists_between h
    have hzt : z ≠ ⊤ := hz'.ne_top
    have hFt : weightedFisher mat ρ ref ≠ ⊤ := by
      intro hh
      simp [hh] at hz
    have hlt := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top (by norm_num) hFt) hzt).mpr hz
    rw [ENNReal.toReal_mul] at hlt
    norm_num at hlt
    let C : ℝ := z.toReal / 64
    have hCp : 0 < C := by
      dsimp [C]
      linarith [ENNReal.toReal_nonneg (a := weightedFisher mat ρ ref)]
    have hF : weightedFisher mat ρ ref < ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_toReal hFt]
      exact (ENNReal.ofReal_lt_ofReal_iff hCp).mpr (by dsimp [C]; linarith)
    apply hz'.not_ge
    apply (relaxedBound ρ ha C hCp.le hF).trans
    rw [← ENNReal.ofReal_toReal hzt]
    apply ENNReal.ofReal_le_ofReal
    dsimp [C]
    linarith [ENNReal.toReal_nonneg (a := z)]
  · have hf : weightedFisher mat ρ ref = ⊤ := by
      unfold weightedFisher
      apply top_unique
      apply le_trans _ (le_iSup _ ⟨1, by norm_num⟩)
      apply le_iInf
      intro u
      exact (ha u.2.1).elim
    simp [hf]

lemma ref_coord (s : Set ℝ) (hs : MeasurableSet s) : ref (coord ⁻¹' s) = base s := by
  rw [ref, Measure.map_apply coord.symm.continuous.measurable (coord.continuous.measurable hs)]
  simp [preimage_preimage]

noncomputable def low : Set (E 1) := coord ⁻¹' Iic d
noncomputable def high : Set (E 1) := coord ⁻¹' Ici (1/2 : ℝ)

lemma low_meas : MeasurableSet low := coord.continuous.measurable measurableSet_Iic
lemma high_meas : MeasurableSet high := coord.continuous.measurable measurableSet_Ici

lemma ref_low : ref low = ENNReal.ofReal d :=
  (ref_coord _ measurableSet_Iic).trans base_low

lemma ref_high : ref high = ENNReal.ofReal (1/2) := by
  rw [high, ref_coord _ measurableSet_Ici, base, Measure.restrict_apply measurableSet_Ici]
  have h : Ici (1/2 : ℝ) ∩ Icc 0 1 = Icc (1/2) 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨h₁,_,h₂⟩
      exact ⟨h₁,h₂⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₁,by linarith,h₂⟩
  rw [h, Real.volume_Icc]
  norm_num

noncomputable def dens : E 1 → ℝ≥0∞ := low.indicator (fun _ => ENNReal.ofReal d⁻¹)
noncomputable def target : Measure (E 1) := ref.withDensity dens

lemma target_eq : target = ENNReal.ofReal d⁻¹ • ref.restrict low := by
  rw [target, dens, withDensity_indicator low_meas, withDensity_const]

lemma target_ac : target ≪ ref := withDensity_absolutelyContinuous _ _

instance targetProb : IsProbabilityMeasure target := by
  constructor
  rw [target_eq, Measure.smul_apply, Measure.restrict_apply_univ, ref_low, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr d_pos.le), inv_mul_cancel₀ d_pos.ne', ENNReal.ofReal_one]

lemma target_ae : ∀ᵐ x ∂target, x ∈ low := by
  rw [target_eq]
  exact (Measure.AbsolutelyContinuous.mk fun s hs h => by rw [Measure.smul_apply, h, smul_zero]).ae_le (ae_restrict_mem low_meas)

lemma target_kl : klDiv target ref ≤ 24 := by
  have hden : target.rnDeriv ref =ᵐ[ref] dens := ref.rnDeriv_withDensity (measurable_const.indicator low_meas)
  have hden' := target_ac.ae_le hden
  have hll : llr target ref =ᵐ[target] (fun _ => Real.log (d⁻¹)) := by
    filter_upwards [hden', target_ae] with t ht ht'
    simp [llr, ht, dens, ht', ENNReal.toReal_ofReal (inv_nonneg.mpr d_pos.le)]
  have hi := (integrable_const (Real.log (d⁻¹))).congr hll.symm
  rw [klDiv_of_ac_of_integrable target_ac hi, integral_congr_ae hll]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, add_sub_cancel_right]
  have hh : Real.log (d⁻¹) ≤ 24 := by
    rw [d, inv_inv, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  simpa using ENNReal.ofReal_le_ofReal hh

lemma transport_lower : ENNReal.ofReal (2^19) ≤ endpointTransportCost mat target ref := by
  unfold endpointTransportCost
  apply le_iInf
  intro γ
  have hf : ∀ᵐ z ∂γ.1, z.1 ∈ low := by
    have h := target_ae
    rw [← γ.2.2.1] at h
    exact (ae_map_iff measurable_fst.aemeasurable low_meas).mp h
  let S : Set (E 1 × E 1) := Prod.snd ⁻¹' high
  have hs : MeasurableSet S := measurable_snd high_meas
  have hm : γ.1 S = ENNReal.ofReal (1/2) := by
    rw [← Measure.map_apply measurable_snd high_meas, γ.2.2.2, ref_high]
  calc
    _ = ∫⁻ z, S.indicator (fun _ => ENNReal.ofReal (2^20)) z ∂γ.1 := by
      rw [lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ, hm, ← ENNReal.ofReal_mul (by positivity)]
      norm_num
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hf] with z hz
      by_cases hz' : z ∈ S
      · have h₁ : coord z.1 ≤ d := hz
        have h₂ : 1/2 ≤ coord z.2 := hz'
        rw [indicator_of_mem hz', inv_sq, w, if_pos h₁]
        apply ENNReal.ofReal_le_ofReal
        have hh : (1/4 : ℝ)^2 ≤ (coord z.2 - coord z.1)^2 := pow_le_pow_left₀ (by norm_num) (by linarith [d_small]) 2
        rw [show (coord z.2 - coord z.1)^2 = (coord z.1 - coord z.2)^2 by ring] at hh
        have hm' := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr d_pos.le)
        norm_num [d] at hm' ⊢
        exact hm'
      · simp [indicator_of_notMem hz']

end EndpointCounter

open EndpointCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393220.main) := by
  intro h
  have ht := h 1 (by norm_num) ref refProb ref_ac (1/128) (by norm_num) mat mat_meas mat_pos lsi target targetProb (target_ac.trans ref_ac)
  have hl := mul_le_mul_of_nonneg_left transport_lower (bot_le : 0 ≤ ENNReal.ofReal ((1/128 : ℝ)/2))
  have hf := (hl.trans ht).trans target_kl
  rw [← ENNReal.ofReal_mul (by positivity)] at hf
  norm_num at hf