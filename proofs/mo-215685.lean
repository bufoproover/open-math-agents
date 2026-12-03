import OMAStatements.S_mo_215685

open Filter MeasureTheory
open scoped Topology ENNReal

namespace OMA.S_mo_215685

noncomputable def pointMass : Dist 1 := Distribution.delta 0

lemma dimOne : Module.finrank ℝ (Ambient 1) = 1 := by
  simp [Ambient, EuclideanSpace]

lemma pointMass_reg (φ : Tests 1) (t : Scale) (x : Ambient 1) :
    regularization pointMass φ t x = (t : ℝ)⁻¹ * φ ((t : ℝ)⁻¹ • x) := by
  unfold regularization pointMass
  rw [Distribution.delta_apply, pow_one]
  change (t : ℝ)⁻¹ * φ ((t : ℝ)⁻¹ • (x - 0)) = _
  rw [sub_zero]

lemma test_mem (φ : Tests 1) (q : ℝ≥0∞) : MemLp φ q volume := by
  exact φ.contDiff'.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport'

lemma pointMass_norm (φ : Tests 1) (t : Scale) :
    eLpNorm (regularization pointMass φ t) (ENNReal.ofReal (1 / 2)) volume =
    ENNReal.ofReal (t : ℝ) * eLpNorm φ (ENNReal.ofReal (1 / 2)) volume := by
  have ht : 0 < (t : ℝ) := t.property
  let f : Ambient 1 → Ambient 1 := fun x => (t : ℝ)⁻¹ • x
  have hf : Continuous f := continuous_id.const_smul ((t : ℝ)⁻¹)
  have hφ : Continuous (⇑φ : Ambient 1 → ℝ) := φ.contDiff'.continuous
  have hm : Measure.map f volume = ENNReal.ofReal (t : ℝ) • (volume : Measure (Ambient 1)) := by
    simpa only [f, dimOne, pow_one, inv_inv, abs_of_pos ht] using
      (volume : Measure (Ambient 1)).map_addHaar_smul (inv_ne_zero ht.ne')
  have he : regularization pointMass φ t = (t : ℝ)⁻¹ • ((⇑φ) ∘ f) := funext (pointMass_reg φ t)
  rw [he, eLpNorm_const_smul, ← eLpNorm_map_measure hφ.aestronglyMeasurable hf.aemeasurable,
    hm, eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr ht).ne',
    Real.enorm_eq_ofReal (inv_nonneg.mpr ht.le)]
  have htwo : (1 / ENNReal.ofReal (1 / 2 : ℝ)).toReal = 2 := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [htwo, ENNReal.rpow_two, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_pow ht.le,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le)]
  congr 2
  field_simp

lemma pointMass_limit (φ : Tests 1) :
    Tendsto (fun t : Scale => eLpNorm (regularization pointMass φ t)
      (ENNReal.ofReal (1 / 2)) volume) zeroFromAbove (𝓝 0) := by
  simp only [pointMass_norm]
  have hv : Tendsto (fun t : Scale => (t : ℝ)) zeroFromAbove (𝓝 0) :=
    tendsto_comap
  simpa only [ENNReal.ofReal_zero, zero_mul] using
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hv)
      (Or.inr (test_mem φ (ENNReal.ofReal (1 / 2))).eLpNorm_ne_top)

lemma pointMass_notHardy : ¬ InHardy (1 / 2 : ℝ) pointMass := by
  rintro ⟨_, ψ, hψ, _, hI⟩
  obtain ⟨y, hy⟩ : ∃ y : Ambient 1, ψ y ≠ 0 := by
    by_contra hn
    have hzero : (⇑ψ : Ambient 1 → ℝ) = 0 :=
      funext fun y => not_not.mp (fun hy => hn ⟨y, hy⟩)
    simp [Normalized, hzero] at hψ
  let c := Real.sqrt (|ψ y| / 2)
  have hp : 0 < |ψ y| / 2 := half_pos (abs_pos.mpr hy)
  have hc : 0 < c := Real.sqrt_pos.2 hp
  have hc_sq : c ^ 2 = |ψ y| / 2 := Real.sq_sqrt hp.le
  have hopen : IsOpen {x : Ambient 1 | |ψ y| / 2 < |ψ x|} :=
    isOpen_lt continuous_const ψ.contDiff'.continuous.abs
  obtain ⟨ε, hεpos, hε⟩ := Metric.isOpen_iff.mp hopen y (by
    change |ψ y| / 2 < |ψ y|
    linarith)
  let V := volume (Metric.ball (0 : Ambient 1) ε)
  have hV : 0 < V := by
    change 0 < volume (Metric.ball (0 : Ambient 1) ε)
    exact Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hεpos⟩
  have hVtop : V ≠ ⊤ := measure_ball_lt_top.ne
  let I := ∫⁻ x : Ambient 1, (radialMaximal pointMass ψ x) ^ (1 / 2 : ℝ) ∂volume
  have hbound (r : ℝ) (hr : 0 < r) : ENNReal.ofReal (c * r) * V ≤ I := by
    have hs : 0 < r ^ 2 := pow_pos hr 2
    let s := Metric.ball ((r ^ 2) • y) (r ^ 2 * ε)
    let t : Scale := ⟨r ^ 2, hs⟩
    have hvol : volume s = ENNReal.ofReal (r ^ 2) * V := by
      simpa only [s, V, dimOne, pow_one] using
        (volume : Measure (Ambient 1)).addHaar_ball_mul_of_pos ((r ^ 2) • y) hs ε
    have hpoint (x : Ambient 1) (hx : x ∈ s) :
        ENNReal.ofReal (c / r) ≤ (radialMaximal pointMass ψ x) ^ (1 / 2 : ℝ) := by
      have hx' : (r ^ 2)⁻¹ • x ∈ Metric.ball y ε := by
        rw [Metric.mem_ball, dist_eq_norm, ← inv_smul_smul₀ hs.ne' y, ← smul_sub,
          norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), ← div_eq_inv_mul,
          div_lt_iff₀ hs, mul_comm ε]
        simpa only [s, Metric.mem_ball, dist_eq_norm] using hx
      have hle : ENNReal.ofReal ((c / r) ^ 2) ≤ radialMaximal pointMass ψ x := by
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_iSup (fun t => ENNReal.ofReal |regularization pointMass ψ t x|) t)
        rw [pointMass_reg]
        change (c / r) ^ 2 ≤ |(r ^ 2)⁻¹ * ψ ((r ^ 2)⁻¹ • x)|
        rw [abs_mul, abs_of_pos (inv_pos.mpr hs), div_pow, ← div_eq_inv_mul, hc_sq]
        exact div_le_div_of_nonneg_right (hε hx').le hs.le
      have hpow : (ENNReal.ofReal ((c / r) ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal (c / r) := by
        rw [ENNReal.ofReal_pow (div_nonneg hc.le hr.le), ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
        norm_num
      rw [← hpow]
      exact ENNReal.rpow_le_rpow hle (by norm_num)
    calc
      ENNReal.ofReal (c * r) * V = ENNReal.ofReal (c / r) * volume s := by
        rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hc.le hr.le)]
        have hcalc : c / r * r ^ 2 = c * r := by field_simp
        rw [hcalc]
      _ = ∫⁻ x in s, ENNReal.ofReal (c / r) ∂volume := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in s, (radialMaximal pointMass ψ x) ^ (1 / 2 : ℝ) ∂volume :=
        setLIntegral_mono' measurableSet_ball hpoint
      _ ≤ I := setLIntegral_le_lintegral _ _
  have hv : 0 < V.toReal := ENNReal.toReal_pos hV.ne' hVtop
  let r := (I.toReal + 1) / (c * V.toReal)
  have hr : 0 < r := div_pos (by positivity) (mul_pos hc hv)
  have hh := ENNReal.toReal_mono hI.ne (hbound r hr)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hc.le hr.le)] at hh
  have heq : c * r * V.toReal = I.toReal + 1 := by
    calc
      c * r * V.toReal = (c * V.toReal) * r := by ring
      _ = I.toReal + 1 := mul_div_cancel₀ _ (mul_pos hc hv).ne'
  linarith

end OMA.S_mo_215685

open OMA.S_mo_215685

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215685.main) := by
  intro h
  apply pointMass_notHardy
  refine (h 1 (by norm_num) (1 / 2) (by norm_num) (by norm_num) pointMass 0 ?_ MemLp.zero ?_).1
  · intro φ
    rw [show regularization pointMass φ ⟨1, zero_lt_one⟩ = ⇑φ by
      funext x
      simpa using pointMass_reg φ ⟨1, zero_lt_one⟩ x]
    exact test_mem φ _
  · intro φ hφ
    simpa only [Pi.zero_apply, sub_zero] using pointMass_limit φ
