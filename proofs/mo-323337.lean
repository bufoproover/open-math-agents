import OMAStatements.S_mo_323337

open MeasureTheory Set Function Filter FourierTransform TemperedDistribution
open scoped ContDiff Topology ENNReal SchwartzMap FourierTransform

namespace OMA
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable abbrev w (s : ℝ) (x : E) : ℂ := Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2))
lemma wtemp (s : ℝ) : (w (E := E) s).HasTemperateGrowth := by
  unfold w
  fun_prop
noncomputable abbrev wg (s : ℝ) (g : SchwartzMap E ℂ) := SchwartzMap.smulLeftCLM ℂ (w s) g
lemma wg_apply (s : ℝ) (g : SchwartzMap E ℂ) (x : E) : wg s g x = w s x * g x :=
  congrFun (SchwartzMap.smulLeftCLM_apply (wtemp (E := E) s) g) x
noncomputable abbrev j (g : SchwartzMap E ℂ) : TemperedDistribution E ℂ :=
  SchwartzMap.toTemperedDistributionCLM E ℂ volume g

lemma powNorm (h : SchwartzMap E ℂ) (n : ℕ) (hn : n ≠ 0) :
    ‖h.toLp (n : ENNReal) volume‖ ^ n = ∫ x, ‖h x‖ ^ n := by
  rw [SchwartzMap.norm_toLp' (by exact_mod_cast hn) (by simp)]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  rw [← Real.rpow_mul_natCast (integral_nonneg fun _ => by positivity), inv_mul_cancel₀ (by exact_mod_cast hn), Real.rpow_one]

lemma intPow (h : SchwartzMap E ℂ) (n : ℕ) (hn : n ≠ 0) :
    Integrable (fun x => ‖h x‖ ^ n) volume := by
  simpa using (integrable_norm_rpow_iff h.continuous.aestronglyMeasurable (p := (n : ENNReal))
    (by exact_mod_cast hn) (by simp)).2 (h.memLp (n : ENNReal) volume)

lemma fourierFour (h : SchwartzMap E ℂ)
    (hh : ‖h.toLp 1 volume‖ * ‖h.toLp 2 volume‖ ≤ 1) :
    ‖(𝓕⁻ h).toLp 4 volume‖ ≤ 1 := by
  let k : SchwartzMap E ℂ := 𝓕⁻ h
  have hb (x : E) : ‖k x‖ ≤ ‖h.toLp 1 volume‖ := by
    rw [SchwartzMap.norm_toLp_one]
    change ‖(⇑(𝓕⁻ h : SchwartzMap E ℂ)) x‖ ≤ _
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    simpa only [Circle.norm_smul] using norm_integral_le_integral_norm (fun v : E => 𝐞 (inner ℝ v x) • h v)
  have h2 : ‖k.toLp 2 volume‖ = ‖h.toLp 2 volume‖ := by
    simpa [k] using (SchwartzMap.norm_fourier_toL2_eq (𝓕⁻ h)).symm
  have h4 : ‖k.toLp 4 volume‖ ^ 4 ≤ 1 := calc
    _ = ∫ x, ‖k x‖ ^ 4 := powNorm _ 4 (by decide)
    _ ≤ ∫ x, ‖h.toLp 1 volume‖ ^ 2 * ‖k x‖ ^ 2 := by
      apply integral_mono (intPow _ 4 (by decide)) ((intPow _ 2 (by decide)).const_mul _)
      intro x
      change ‖k x‖ ^ 4 ≤ _
      calc
        _ = ‖k x‖ ^ 2 * ‖k x‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb x) _) (by positivity)
    _ = (‖h.toLp 1 volume‖ * ‖h.toLp 2 volume‖) ^ 2 := by
      have hh2 : ‖k.toLp 2 volume‖ ^ 2 = ∫ x, ‖k x‖ ^ 2 := powNorm _ 2 (by decide)
      rw [integral_const_mul, ← hh2, h2, mul_pow]
    _ ≤ 1 := by simpa using pow_le_pow_left₀ (by positivity) hh 2
  exact le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by norm_num) (by simpa using h4)

lemma smallOne (g : SchwartzMap E ℂ) (U : Set E)
    (hS : support (⇑g) ⊆ U) (D : ℝ) (hD : 0 ≤ D)
    (hV : volume U ≤ ENNReal.ofReal (D ^ 2)) (hg : ‖g.toLp 2 volume‖ = 1) :
    ‖g.toLp 1 volume‖ ≤ D := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (f := ⇑g) (μ := volume.restrict U)
    (p := 1) (q := 2) (by norm_num) g.continuous.aestronglyMeasurable
  rw [eLpNorm_restrict_eq_of_support_subset hS, eLpNorm_restrict_eq_of_support_subset hS,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h
  have h' : eLpNorm (⇑g) 1 volume ≤ eLpNorm (⇑g) 2 volume * (ENNReal.ofReal (D ^ 2)) ^ (1/2 : ℝ) := by
    norm_num at h ⊢
    refine h.trans ?_
    gcongr
  rw [SchwartzMap.norm_toLp] at hg ⊢
  have hh : (ENNReal.ofReal (D ^ 2)) ^ (1/2 : ℝ) = ENNReal.ofReal D := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_natCast_mul hD]
    norm_num
  rw [hh] at h'
  have hh' := ENNReal.toReal_mono (ENNReal.mul_ne_top (g.memLp 2 volume).eLpNorm_ne_top ENNReal.ofReal_ne_top) h'
  simpa [ENNReal.toReal_mul, hg, ENNReal.toReal_ofReal hD] using hh'

lemma positivePacket (U : Set E) (hU : IsOpen U) {y : E} (hy : y ∈ U) :
    ∃ g : SchwartzMap E ℂ, ‖g.toLp 2 volume‖ = 1 ∧ support (⇑g) ⊆ U ∧
      (∀ x, 0 ≤ (g x).re) ∧ (∀ x, (g x).im = 0) := by
  obtain ⟨b, hb, hc, hd, he, hf⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hU.mem_nhds hy)
  let k : SchwartzMap E ℂ := (hc.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hd)
  have hk (x : E) : k x = (b x : ℂ) := rfl
  have hne : k ≠ 0 := by
    intro h
    have h' : k y = 0 := by simp [h]
    simp [hk, hf] at h'
  have hK : 0 < ‖k.toLp 2 volume‖ := by
    apply norm_pos_iff.mpr
    intro h
    apply hne
    apply SchwartzMap.injective_toLp 2 volume
    change k.toLp 2 volume = SchwartzMap.toLpCLM ℂ ℂ 2 volume 0
    rwa [map_zero]
  let c : ℝ := ‖k.toLp 2 volume‖⁻¹
  have hc' : 0 < c := inv_pos.mpr hK
  let g := (c : ℂ) • k
  have hg (x : E) : g x = ((c * b x : ℝ) : ℂ) := by simp [g, hk]
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · change ‖SchwartzMap.toLpCLM ℂ ℂ 2 volume ((c : ℂ) • k)‖ = 1
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc'.le]
    exact inv_mul_cancel₀ hK.ne'
  · intro x hx
    apply hb (subset_tsupport b _)
    intro hz
    exact hx (by simp [hg, hz])
  · intro x
    simpa [hg] using mul_nonneg hc'.le (he (mem_range_self x)).1
  · intro x
    simp [hg]

lemma findSmall [Nontrivial E] (R : ℝ) : ∃ (B : ℝ) (U : Set E), 0 < B ∧ IsOpen U ∧ U.Nonempty ∧
    (∀ x ∈ U, R ≤ 1 + ‖x‖ ^ 2 ∧ 1 + ‖x‖ ^ 2 ≤ B) ∧ volume U ≤ ENNReal.ofReal (((B * B)⁻¹) ^ 2) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let y : E := ((max R 0 + 1) / ‖v‖) • v
  have hy : ‖y‖ = max R 0 + 1 := by
    simp only [y, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (max R 0 + 1) / ‖v‖)]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)
  have hr : R < 1 + ‖y‖ ^ 2 := by
    rw [hy]
    nlinarith [le_max_left R 0, le_max_right R 0, sq_nonneg (max R 0)]
  let B : ℝ := 1 + ‖y‖ ^ 2 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨V, hVy, hV, hvol⟩ := ({y} : Set E).exists_isOpen_lt_of_lt
    (μ := volume) (ENNReal.ofReal (((B * B)⁻¹) ^ 2)) (by rw [measure_singleton]; positivity)
  let U := V ∩ ({x : E | R < 1 + ‖x‖ ^ 2} ∩ {x : E | 1 + ‖x‖ ^ 2 < B})
  have hh : Continuous (fun x : E => 1 + ‖x‖ ^ 2) := by fun_prop
  refine ⟨B, U, hB, hV.inter ((isOpen_lt continuous_const hh).inter (isOpen_lt hh continuous_const)),
    ⟨y, hVy (mem_singleton y), hr, by dsimp [B]; linarith⟩, ?_, ?_⟩
  · exact fun x hx => ⟨hx.2.1.le, hx.2.2.le⟩
  · exact (measure_mono inter_subset_left).trans hvol.le

lemma packets [Nontrivial E] (R : ℝ) :
    ∃ g : SchwartzMap E ℂ, ‖g.toLp 2 volume‖ = 1 ∧ (∀ x ∈ support (⇑g), R ≤ 1 + ‖x‖ ^ 2) ∧
      (∀ x, 0 ≤ (g x).re) ∧ (∀ x, (g x).im = 0) ∧ ‖(𝓕⁻ (wg 2 g)).toLp 4 volume‖ ≤ 1 := by
  obtain ⟨B, U, hB, hU, ⟨y, hy⟩, hbounds, hvol⟩ := findSmall (E := E) R
  obtain ⟨g, hg, hS, hpos, him⟩ := positivePacket U hU hy
  refine ⟨g, hg, fun x hx => (hbounds x (hS hx)).1, hpos, him, fourierFour _ ?_⟩
  let D := (B * B)⁻¹
  have h1 : ‖g.toLp 1 volume‖ ≤ D := smallOne g U hS D (by dsimp [D]; positivity) hvol hg
  have hm (p : ENNReal) [Fact (1 ≤ p)] : ‖(wg 2 g).toLp p volume‖ ≤ B * ‖g.toLp p volume‖ := by
    let k : SchwartzMap E ℂ := (B : ℂ) • g
    have hk : eLpNorm (⇑(wg 2 g)) p volume ≤ eLpNorm (⇑k) p volume := by
      apply eLpNorm_mono
      intro x
      by_cases hx : x ∈ support (⇑g)
      · have hW : ‖w 2 x‖ = 1 + ‖x‖ ^ 2 := by
          unfold w
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          norm_num
        rw [wg_apply, norm_mul, hW]
        change _ ≤ ‖(B : ℂ) • g x‖
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hB.le]
        exact mul_le_mul_of_nonneg_right (hbounds x (hS hx)).2 (norm_nonneg (g x))
      · have hx' : g x = 0 := notMem_support.mp hx
        simp [wg_apply, k, hx']
    have hk' : ‖(wg 2 g).toLp p volume‖ ≤ ‖k.toLp p volume‖ := by
      simpa only [SchwartzMap.norm_toLp] using ENNReal.toReal_mono (k.memLp p volume).eLpNorm_ne_top hk
    refine hk'.trans_eq ?_
    change ‖SchwartzMap.toLpCLM ℂ ℂ p volume ((B : ℂ) • g)‖ = _
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB.le]
    rfl
  calc
    _ ≤ (B * D) * B := mul_le_mul ((hm 1).trans (mul_le_mul_of_nonneg_left h1 hB.le))
      (by simpa [hg] using hm 2) (norm_nonneg _) (by dsimp [D]; positivity)
    _ = 1 := by
      calc
        _ = (B * B)⁻¹ * (B * B) := by dsimp [D]; ring
        _ = _ := inv_mul_cancel₀ (by positivity)

lemma pair_integral (s : ℝ) (h g : SchwartzMap E ℂ) (hi : ∀ x, (g x).im = 0) :
    ((smulLeftCLM ℂ (w s) (j h)) g).re = (∫ x, (1 + ‖x‖ ^ 2) ^ (s / 2) * (g x).re * (h x).re) ∧
    Integrable (fun x => (1 + ‖x‖ ^ 2) ^ (s / 2) * (g x).re * (h x).re) volume := by
  have ht : Integrable (fun x => (wg s g) x • h x) volume :=
    ((wg s g).memLp 2 volume).integrable_mul (h.memLp 2 volume)
  have hh (x : E) : ((wg s g) x • h x).re = (1 + ‖x‖ ^ 2) ^ (s / 2) * (g x).re * (h x).re := by
    simp [wg_apply, w, smul_eq_mul, Complex.mul_re, Complex.mul_im, hi]
  constructor
  · simp only [TemperedDistribution.smulLeftCLM_apply_apply, j, SchwartzMap.toTemperedDistributionCLM_apply_apply]
    change (∫ x, (wg s g) x • h x).re = _
    calc
      _ = ∫ x, ((wg s g) x • h x).re := (integral_re (𝕜 := ℂ) ht).symm
      _ = _ := integral_congr_ae (Eventually.of_forall hh)
  · exact ht.re.congr (Eventually.of_forall hh)

lemma evalLp_le (g : SchwartzMap E ℂ) (hi : ∀ x, (g x).im = 0) (hn : ‖g.toLp 2 volume‖ = 1)
    (v : Lp ℂ 2 (volume : Measure E)) : (Lp.toTemperedDistribution v g).re ≤ ‖v‖ := by
  have he : Lp.toTemperedDistribution v g = inner ℂ (g.toLp 2 volume) v := by
    rw [Lp.toTemperedDistribution_apply, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [g.coeFn_toLp 2 volume] with x hx
    rw [RCLike.inner_apply, hx, smul_eq_mul, mul_comm]
    congr 1
    apply Complex.ext <;> simp [hi]
  rw [he]
  exact (Complex.re_le_norm _).trans (by simpa [hn] using norm_inner_le_norm (𝕜 := ℂ) (g.toLp 2 volume) v)

lemma pair_lower (g : SchwartzMap E ℂ) (hi : ∀ x, (g x).im = 0) (hn : ‖g.toLp 2 volume‖ = 1)
    (s R : ℝ) (hs : 0 < s) (hR : 0 ≤ R) (hb : ∀ x ∈ support (⇑g), R ≤ 1 + ‖x‖ ^ 2) :
    R ^ (s / 2) ≤ ((smulLeftCLM ℂ (w s) (j g)) g).re := by
  obtain ⟨h, hint⟩ := pair_integral s g g hi
  have he (x : E) : (g x).re ^ 2 = ‖g x‖ ^ 2 := by
    have hg : (↑(g x).re : ℂ) = g x := by apply Complex.ext <;> simp [hi]
    have hn' : ‖g x‖ = |(g x).re| := calc
      _ = ‖((g x).re : ℂ)‖ := congrArg norm hg.symm
      _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hn', sq_abs]
  have hN : (∫ x, (g x).re ^ 2) = 1 := by
    simp only [he]
    have ht : ‖g.toLp 2 volume‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := powNorm _ 2 (by decide)
    rw [← ht, hn, one_pow]
  rw [h]
  calc
    _ = ∫ x, R ^ (s / 2) * (g x).re ^ 2 := by rw [integral_const_mul, hN, mul_one]
    _ ≤ _ := by
      apply integral_mono (((intPow g 2 (by decide)).const_mul (R ^ (s / 2))).congr (Eventually.of_forall fun x => by simp [he])) hint
      intro x
      change R ^ (s / 2) * (g x).re ^ 2 ≤ (1 + ‖x‖ ^ 2) ^ (s / 2) * (g x).re * (g x).re
      by_cases hx : x ∈ support (⇑g)
      · rw [mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hR (hb x hx) (by positivity)) (sq_nonneg _)
      · have hx' : g x = 0 := notMem_support.mp hx
        simp [hx']

lemma bessel_what (s : ℝ) (g : SchwartzMap E ℂ) :
    besselPotential E ℂ s (𝓕⁻ (j g)) = j (𝓕⁻ (wg s g)) := by
  rw [besselPotential, TemperedDistribution.fourierMultiplierCLM_apply, fourier_fourierInv_eq]
  have h : smulLeftCLM ℂ (w s) (j g) = j (wg s g) := by
    apply DFunLike.ext
    intro t
    simp only [TemperedDistribution.smulLeftCLM_apply_apply, j, SchwartzMap.toTemperedDistributionCLM_apply_apply]
    simp only [wg, SchwartzMap.smulLeftCLM_apply (wtemp s), smul_eq_mul]
    congr 1
    funext x
    ring
  change 𝓕⁻ (smulLeftCLM ℂ (w s) (j g)) = _
  rw [h]
  exact TemperedDistribution.fourierInv_toTemperedDistributionCLM_eq _

lemma assemble [Fact (1 ≤ (4 : ENNReal))] (g : ℕ → SchwartzMap E ℂ) (a : ℕ → ℂ)
    (ha : Summable (fun n => ‖a n‖)) (hg : ∀ n, ‖(g n).toLp 2 volume‖ = 1)
    (h4 : ∀ n, ‖(𝓕⁻ (wg 2 (g n))).toLp 4 volume‖ ≤ 1)
    (bad : ∀ (u : Lp ℂ 2 (volume : Measure E)), HasSum (fun n => a n • j (g n)) (Lp.toTemperedDistribution u) →
      ∀ s : ℝ, 0 < s → ¬ MemSobolev s 2 (𝓕⁻ (Lp.toTemperedDistribution u))) :
    ∃ f : TemperedDistribution E ℂ, MemSobolev 2 4 f ∧ MemSobolev 0 2 f ∧ (∀ s : ℝ, 0 < s → ¬ MemSobolev s 2 f) := by
  have hs₂ : Summable (fun n => a n • (g n).toLp 2 volume) := by
    apply Summable.of_norm
    simpa [norm_smul, hg] using ha
  have hs₄ : Summable (fun n => a n • (𝓕⁻ (wg 2 (g n))).toLp 4 volume) := by
    apply Summable.of_norm
    refine ha.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    simpa only [norm_smul, mul_one] using mul_le_mul_of_nonneg_left (h4 n) (norm_nonneg (a n))
  let u : Lp ℂ 2 (volume : Measure E) := ∑' n, a n • (g n).toLp 2 volume
  let f : TemperedDistribution E ℂ := 𝓕⁻ (Lp.toTemperedDistribution u)
  have ht : HasSum (fun n => a n • j (g n)) (Lp.toTemperedDistribution u) := by
    simpa [j, u] using (Lp.toTemperedDistributionCLM ℂ volume 2).hasSum hs₂.hasSum
  refine ⟨f, ?_, memSobolev_zero_iff_exists_fourier.mpr ⟨u, fourier_fourierInv_eq _⟩, bad u ht⟩
  refine ⟨∑' n, a n • (𝓕⁻ (wg 2 (g n))).toLp 4 volume, ?_⟩
  have h₁ := ((besselPotential E ℂ 2).comp (fourierInvCLM ℂ (TemperedDistribution E ℂ))).hasSum ht
  have h₂ := (Lp.toTemperedDistributionCLM ℂ volume 4).hasSum hs₄.hasSum
  apply HasSum.unique _ h₂
  simpa only [ContinuousLinearMap.comp_apply, map_smul, fourierInvCLM_apply, bessel_what,
    Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_toLp_eq, f, j] using h₁

lemma badProof (g : ℕ → SchwartzMap E ℂ) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (pair_nonneg : ∀ (s : ℝ) n k, 0 ≤ ((smulLeftCLM ℂ (w s) (j (g k))) (g n)).re)
    (pair_large : ∀ (s : ℝ), 0 < s → ∀ C : ℝ, ∃ n, C < a n * ((smulLeftCLM ℂ (w s) (j (g n))) (g n)).re)
    (eval_le : ∀ n (v : Lp ℂ 2 (volume : Measure E)), (Lp.toTemperedDistribution v (g n)).re ≤ ‖v‖)
    (u : Lp ℂ 2 (volume : Measure E)) (hu : HasSum (fun n => (a n : ℂ) • j (g n)) (Lp.toTemperedDistribution u))
    (s : ℝ) (hs : 0 < s) : ¬ MemSobolev s 2 (𝓕⁻ (Lp.toTemperedDistribution u)) := by
  intro h
  obtain ⟨v, hv⟩ := memSobolev_iff_exists_smulLeftCLM_fourier.mp h
  rw [fourier_fourierInv_eq] at hv
  obtain ⟨n, hn⟩ := pair_large s hs ‖v‖
  let l := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ (g n)).comp (smulLeftCLM ℂ (w s))
  have hl (t : TemperedDistribution E ℂ) : l t = (smulLeftCLM ℂ (w s) t) (g n) := rfl
  have hm (k : ℕ) : l ((a k : ℂ) • j (g k)) = (a k : ℂ) * ((smulLeftCLM ℂ (w s) (j (g k))) (g n)) := by
    rw [map_smul, hl, smul_eq_mul]
  have ht : HasSum (fun k => a k * ((smulLeftCLM ℂ (w s) (j (g k))) (g n)).re)
    (Lp.toTemperedDistribution v (g n)).re := by
    have hh := Complex.reCLM.hasSum (l.hasSum hu)
    simpa only [hm, hl, hv, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using hh
  have hh := ht.summable.le_tsum n (fun k _ => mul_nonneg (ha k) (pair_nonneg s n k))
  rw [ht.tsum_eq] at hh
  exact (hn.trans_le (hh.trans (eval_le n v))).false

lemma high (s : ℝ) (hs : 0 < s) (C : ℝ) :
    ∃ n : ℕ, C < (1/2 : ℝ)^n * ((2 : ℝ)^(n*n))^(s/2) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max C (4 / s))
  have hsN : 4 / s < (N : ℝ) := (le_max_right _ _).trans_lt hN
  have hCN : C < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have h₁ : 2 * (N : ℝ) ≤ ((N : ℝ) * N) * (s / 2) := by
    have h := (div_lt_iff₀ hs).1 hsN
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (show 0 ≤ (N : ℝ) * s - 4 by linarith)]
  have hp (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Nat.cast_succ, pow_succ]; linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨N, hCN.trans_le ?_⟩
  rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ)), Nat.cast_mul]
  calc
    (N : ℝ) ≤ (2 : ℝ)^N := by linarith [hp N]
    _ = (1/2 : ℝ)^N * (2 : ℝ) ^ (2 * (N : ℝ)) := by
      rw [mul_comm (2 : ℝ), Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast]
      norm_num [pow_mul, div_pow]
      have hne : (2 : ℝ)^N ≠ 0 := by positivity
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) h₁) (by positivity)

lemma exampleSob [Nontrivial E] [Fact (1 ≤ (4 : ENNReal))] :
    ∃ f : TemperedDistribution E ℂ, MemSobolev 2 4 f ∧ MemSobolev 0 2 f ∧ (∀ s : ℝ, 0 < s → ¬ MemSobolev s 2 f) := by
  classical
  choose g hg hb hp hi h4 using fun n : ℕ => packets (E := E) ((2 : ℝ) ^ (n*n))
  let a (n : ℕ) : ℝ := (1/2 : ℝ)^n
  have ha (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
  refine assemble g (fun n => (a n : ℂ)) ?_ hg h4 ?_
  · simpa [a, Complex.norm_real, Real.norm_of_nonneg (ha _)] using
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1))
  · apply badProof g a ha _ _ (fun n => evalLp_le (g n) (hi n) (hg n))
    · intro s n k
      rw [(pair_integral s (g k) (g n) (hi n)).1]
      exact integral_nonneg (fun x => mul_nonneg (mul_nonneg (by positivity) (hp n x)) (hp k x))
    · intro s hs C
      obtain ⟨n, hn⟩ := high s hs C
      exact ⟨n, hn.trans_le (mul_le_mul_of_nonneg_left (pair_lower (g n) (hi n) (hg n) s _ hs (by positivity) (hb n)) (ha n))⟩
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_323337.main := by
  intro d hd
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  letI : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩
  obtain ⟨f, h4, h2, hn⟩ := OMA.exampleSob (E := EuclideanSpace ℝ (Fin d))
  have hp : (2 : ENNReal) < 4 := by norm_num
  have hf : (4 : ENNReal) < ⊤ := by simp
  exact ⟨⟨2, 4, hp, f, by norm_num, hf, h4, fun s hs _ => hn s hs⟩,
    ⟨2, 4, hp, f, by norm_num, hf, h4, h2, fun s hs _ => hn s hs⟩⟩