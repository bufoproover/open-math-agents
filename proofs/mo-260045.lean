import OMAStatements.S_mo_260045

open MeasureTheory Filter Set Metric OMA.S_mo_260045
open scoped FourierTransform InnerProductSpace SchwartzMap TemperedDistribution ContDiff

namespace OMA.BesselProof

abbrev cDisk (R : ℝ) : Set ℂ := closedBall 0 R
noncomputable abbrev LpP := Lp (α := Plane) ℂ 2 volume

lemma cos_moment (n : ℕ) :
    (∫ t in -Real.pi..Real.pi, Real.cos t ^ (2*n)) =
    (2 * Real.pi) * (Nat.factorial (2*n) : ℝ) /
      (4 ^ n * (Nat.factorial n : ℝ)^2) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega, integral_cos_pow, Real.sin_pi, Real.sin_neg,
      Real.sin_pi, neg_zero, mul_zero, mul_zero, sub_self, zero_div, zero_add, ih]
    rw [show 2*n+2 = (2*n+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ (2*n),
      Nat.factorial_succ n, pow_succ]
    push_cast
    have hn : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    field_simp
    ring

lemma disk_moment (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    (∫ z in cDisk R, z.re ^ (2*n)) =
    Real.pi * R ^ (2*n+2) * (Nat.factorial (2*n) : ℝ) /
      (4 ^ n * (Nat.factorial n : ℝ) * (Nat.factorial (n+1) : ℝ)) := by
  rw [← integral_indicator (s := cDisk R) isClosed_closedBall.measurableSet,
    ← Complex.integral_comp_polarCoord_symm]
  have hreg : (∫ p : ℝ × ℝ in polarCoord.target,
      p.1 • (cDisk R).indicator (fun z : ℂ => z.re ^ (2*n)) (Complex.polarCoord.symm p)) =
      ∫ p : ℝ × ℝ in Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 ^ (2*n+1) * Real.cos p.2 ^ (2*n) := by
    have hs : MeasurableSet (Ioc (0:ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) :=
      measurableSet_Ioc.prod measurableSet_Ioo
    rw [← integral_indicator polarCoord.open_target.measurableSet, ← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ polarCoord.target
    · have hp' : 0 < p.1 ∧ p.2 ∈ Ioo (-Real.pi) Real.pi := hp
      rw [indicator_of_mem hp]
      have hm : Complex.polarCoord.symm p ∈ cDisk R ↔ p.1 ≤ R := by simp [abs_of_pos hp'.1]
      by_cases hr : p.1 ≤ R
      · rw [indicator_of_mem (hm.mpr hr), indicator_of_mem (show p ∈ Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi from ⟨⟨hp'.1,hr⟩,hp'.2⟩)]
        simp [-Complex.ofReal_cos, Complex.mul_re, pow_succ, mul_pow, mul_assoc, mul_comm]
      · rw [indicator_of_notMem (mt hm.mp hr), indicator_of_notMem (show p ∉ Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi from fun h => hr h.1.2)]
        simp
    · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi from fun h => hp ⟨h.1.1,h.2⟩)]
  rw [hreg, Measure.volume_eq_prod, setIntegral_prod_mul (fun r : ℝ => r ^ (2*n+1))
    (fun t : ℝ => Real.cos t ^ (2*n))]
  rw [← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le), cos_moment,
    ← intervalIntegral.integral_of_le hR, integral_pow]
  rw [Nat.factorial_succ]
  push_cast
  have hn : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  simp only [zero_pow (by omega : 2*n+1+1 ≠ 0), sub_zero]
  field_simp
  ring

lemma disk_cos (R : ℝ) (hR : 0 ≤ R) (s : ℝ) :
    (∫ z in cDisk R, Real.cos (s * z.re)) =
      Real.pi * R^2 * ∑' n : ℕ, (-1 : ℝ)^n * (s*R/2)^(2*n) /
        ((n.factorial : ℝ) * ((n+1).factorial : ℝ)) := by
  let f (n : ℕ) (z : ℂ) := (-1 : ℝ)^n * (s*z.re)^(2*n) / ((2*n).factorial : ℝ)
  have hsum : ∀ z : ℂ, Real.cos (s*z.re) = ∑' n, f n z := fun z =>
    (Real.hasSum_cos (s*z.re)).tsum_eq.symm
  have hcont (n : ℕ) : Continuous (f n) := by dsimp [f]; fun_prop
  simp_rw [hsum]
  rw [← integral_tsum_of_summable_integral_norm (F := f)]
  · rw [← tsum_mul_left]
    congr 1
    funext n
    change (∫ z in cDisk R, (-1 : ℝ)^n * (s*z.re)^(2*n) / ((2*n).factorial : ℝ)) = _
    have he : (fun z : ℂ => (-1 : ℝ)^n * (s*z.re)^(2*n) / ((2*n).factorial : ℝ)) =
      fun z => ((-1 : ℝ)^n * s^(2*n) / ((2*n).factorial : ℝ)) * z.re ^ (2*n) := by
      funext z; rw [mul_pow]; ring
    rw [he, integral_const_mul, disk_moment R hR n]
    have h1 : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have h2 : (0 : ℝ) < ((n+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have h3 : (0 : ℝ) < ((2*n).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [div_pow, mul_pow, pow_mul (2:ℝ), show (2:ℝ)^2 = 4 by norm_num, pow_add]
    field_simp
  · exact fun n => (hcont n).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  · let M (n : ℕ) := (|s| * R)^(2*n) / ((2*n).factorial : ℝ)
    apply Summable.of_nonneg_of_le (f := fun n => volume.real (cDisk R) * M n)
    · exact fun n => integral_nonneg fun z => norm_nonneg _
    · intro n
      calc
        _ ≤ ∫ z in cDisk R, M n := by
          apply setIntegral_mono_on
          · exact (hcont n).norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
          · exact integrableOn_const (hs := measure_closedBall_lt_top.ne)
          · exact isClosed_closedBall.measurableSet
          · intro z hz
            have hz' : ‖z‖ ≤ R := by simpa using hz
            change |(-1 : ℝ)^n * (s*z.re)^(2*n) / ((2*n).factorial : ℝ)| ≤ M n
            dsimp [M]
            simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
            gcongr
            exact (Complex.abs_re_le_norm z).trans hz'
        _ = _ := by rw [setIntegral_const, smul_eq_mul]
    · apply Summable.mul_left
      have hi : Function.Injective (fun n : ℕ => 2*n) := by
        intro a b h
        change 2*a = 2*b at h
        omega
      exact (Real.summable_pow_div_factorial (|s| * R)).comp_injective hi

noncomputable def diskC (R : ℝ) : ℂ → ℂ := (cDisk R).indicator (fun _ => 1)
noncomputable def modDisk (s : Set Plane) (k : Plane) : Plane → ℂ := s.indicator (fun v => (𝐞 ⟪v,k⟫_ℝ : ℂ))

lemma disk_axis (R t : ℝ) : 𝓕 (diskC R) (t : ℂ) =
    ((∫ z in cDisk R, Real.cos (2 * Real.pi * t * z.re)) : ℝ) := by
  classical
  have hel (z : ℂ) : ⟪z, (t:ℂ)⟫_ℝ = t * z.re := by simp [Complex.inner, Complex.mul_re]
  rw [Real.fourier_eq']
  simp_rw [hel, show ∀ z : ℂ, -2 * Real.pi * (t * z.re) = -2 * Real.pi * t * z.re from fun z => by ring]
  have hp (z : ℂ) : Complex.exp (↑(-2 * Real.pi * t * z.re) * Complex.I) • diskC R z =
      (cDisk R).indicator (fun u : ℂ => Complex.exp (↑(-2 * Real.pi * t * u.re) * Complex.I)) z := by
    by_cases hz : z ∈ cDisk R <;> simp [diskC, hz, smul_eq_mul]
  simp_rw [hp]
  rw [integral_indicator isClosed_closedBall.measurableSet]
  have hi : IntegrableOn (fun z : ℂ => Complex.exp (↑(-2 * Real.pi * t * z.re) * Complex.I)) (cDisk R) :=
    (show Continuous (fun z : ℂ => Complex.exp (↑(-2 * Real.pi * t * z.re) * Complex.I)) by fun_prop).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  apply Complex.ext
  · change Complex.reCLM _ = _
    rw [← Complex.reCLM.integral_comp_comm hi]
    simp only [Complex.reCLM_apply, Complex.ofReal_re, Complex.exp_ofReal_mul_I_re, neg_mul, Real.cos_neg]
  · change Complex.imCLM _ = 0
    rw [← Complex.imCLM.integral_comp_comm hi]
    simp only [Complex.imCLM_apply, Complex.exp_ofReal_mul_I_im]
    rw [← integral_indicator isClosed_closedBall.measurableSet]
    let f := (cDisk R).indicator (fun z : ℂ => Real.sin (-2 * Real.pi * t * z.re))
    let e : ℂ ≃ₗᵢ[ℝ] ℂ := LinearIsometryEquiv.neg ℝ
    have H := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding f
    have he (z : ℂ) : f (e z) = - f z := by
      change f (-z) = _
      by_cases hz : z ∈ cDisk R
      · have hn : -z ∈ cDisk R := by simpa using hz
        simp [f, hz, hn, mul_neg, Real.sin_neg]
      · have hn : -z ∉ cDisk R := by simpa using hz
        simp [f, hz, hn]
    change (∫ z : ℂ, f (e z)) = ∫ z, f z at H
    simp_rw [he] at H
    rw [integral_neg] at H
    change (∫ z, f z) = 0
    linarith

lemma disk_rotate (R : ℝ) (z : ℂ) : 𝓕 (diskC R) z = 𝓕 (diskC R) (‖z‖ : ℂ) := by
  let e : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp z.arg)
  have he : e (‖z‖ : ℂ) = z := by
    change Complex.exp ((z.arg : ℂ) * Complex.I) * ↑‖z‖ = z
    rw [mul_comm, Complex.norm_mul_exp_arg_mul_I]
  have H := Real.fourier_comp_linearIsometry e (diskC R) (‖z‖ : ℂ)
  rw [he] at H
  have hcomp : (diskC R ∘ e) = diskC R := by
    ext v
    have : e v ∈ cDisk R ↔ v ∈ cDisk R := by simp
    simp [diskC, indicator, this]
  rw [hcomp] at H
  exact H.symm

lemma quotient_series (ρ r : ℝ) : besselQuotient ρ r = (ρ/2) * ∑' n : ℕ,
    (-1:ℝ)^n * (ρ*r/2)^(2*n) / ((n.factorial:ℝ) * ((n+1).factorial:ℝ)) := by
  by_cases hr : r = 0
  · subst r
    rw [besselQuotient, if_pos rfl, tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow (by omega : 2*n ≠ 0)]
  · rw [besselQuotient, if_neg hr, besselJOne, ← tsum_div_const, ← tsum_mul_left]
    congr 1
    funext n
    rw [pow_succ]
    field_simp

lemma kernel_ft (R : ℝ) (hR : 0 ≤ R) (x : Plane) :
    𝓕 (modDisk (closedBall 0 R) 0) x = ((R * besselQuotient (2 * Real.pi * R) ‖x‖ : ℝ) : ℂ) := by
  let e : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hc : diskC R ∘ e = modDisk (closedBall 0 R) 0 := by
    ext v
    have : e v ∈ cDisk R ↔ v ∈ closedBall 0 R := by simp
    simp [diskC, modDisk, indicator, this]
  rw [← hc, Real.fourier_comp_linearIsometry, disk_rotate, e.norm_map, disk_axis, disk_cos R hR,
    quotient_series]
  apply congrArg Complex.ofReal
  rw [show 2 * Real.pi * ‖x‖ * R / 2 = (2 * Real.pi * R) * ‖x‖ / 2 by ring]
  ring

lemma fourier_ae {f : Plane → ℂ} (hi : Integrable f) (h₂ : MemLp f 2 volume) :
    (𝓕 (h₂.toLp f) : LpP) =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hg hgc
  have hgc' : HasCompactSupport (fun x => (g x : ℂ)) := hgc.comp_left Complex.ofReal_zero
  let G : SchwartzMap Plane ℂ := hgc'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have hG (x : Plane) : G x = (g x : ℂ) := rfl
  have H := congrArg (fun T : TemperedDistribution Plane ℂ => T G)
    (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
  change (𝓕 (Lp.toTemperedDistribution (h₂.toLp f))) G =
    (Lp.toTemperedDistribution (𝓕 (h₂.toLp f))) G at H
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at H
  have hL : (innerₗ Plane).flip = innerₗ Plane := by
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    change ⟪y,x⟫_ℝ = ⟪x,y⟫_ℝ
    exact real_inner_comm _ _
  have swap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := (volume : Measure Plane)) (ν := (volume : Measure Plane))
    (L := innerₗ Plane) Real.continuous_fourierChar
    (show Continuous (fun p : Plane × Plane => ⟪p.1,p.2⟫_ℝ) by fun_prop) hi G.integrable
  rw [hL] at swap
  change (∫ x, 𝓕 f x • G x) = ∫ x, f x • 𝓕 (G : Plane → ℂ) x at swap
  have T : (∫ x, (𝓕 G : SchwartzMap Plane ℂ) x • (h₂.toLp f) x) =
      ∫ x, f x • 𝓕 (G : Plane → ℂ) x := by
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with x hx
    rw [hx, SchwartzMap.fourier_coe]
    exact mul_comm _ _
  rw [T, ← swap] at H
  simpa only [hG, smul_eq_mul, Complex.real_smul, mul_comm] using H.symm

lemma lp_energy {f : Plane → ℂ} (hf : MemLp f 2 volume) :
    (∫ x, ‖f x‖ ^ 2) = ‖hf.toLp f‖ ^ 2 := by
  let F := hf.toLp f
  change _ = ‖F‖ ^ 2
  have h : ∀ z : ℂ, (⟪z,z⟫_ℂ).re = ‖z‖ ^ 2 := by intro z; exact inner_self_eq_norm_sq (𝕜 := ℂ) z
  have hF : (⟪F,F⟫_ℂ).re = ‖F‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) F
  rw [← hF, L2.inner_def]
  change _ = Complex.reCLM (∫ x, ⟪F x,F x⟫_ℂ)
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner F F)]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  change ‖f x‖ ^ 2 = (⟪F x, F x⟫_ℂ).re
  rw [hx, h]

lemma fourier_mem_energy {f : Plane → ℂ} (hi : Integrable f) (hf : MemLp f 2 volume) :
    MemLp (𝓕 f) 2 volume ∧ (∫ x, ‖𝓕 f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  let F := (𝓕 (hf.toLp f) : LpP)
  have h := fourier_ae hi hf
  refine ⟨(Lp.memLp F).ae_eq h, ?_⟩
  calc
    _ = ∫ x, ‖F x‖ ^ 2 := integral_congr_ae (by filter_upwards [h] with x hx; rw [hx])
    _ = ‖F‖ ^ 2 := by rw [lp_energy (Lp.memLp F), Lp.toLp_coeFn]
    _ = _ := by rw [show ‖F‖ = ‖hf.toLp f‖ from Lp.norm_fourier_eq _, ← lp_energy hf]

lemma modDisk_mem (s : Set Plane) (hs : MeasurableSet s) (hfin : volume s ≠ ⊤) (k : Plane)
    (p : ENNReal) : MemLp (modDisk s k) p volume := by
  have h : MemLp (s.indicator (fun _ : Plane => (1 : ℂ))) p volume :=
    memLp_indicator_const p hs _ (Or.inr hfin)
  apply h.mono (((by fun_prop : Measurable (fun v : Plane => (𝐞 ⟪v,k⟫_ℝ : ℂ)))).indicator hs).aestronglyMeasurable
  filter_upwards with v
  by_cases hv : v ∈ s
  · simpa [modDisk, hv] using (Circle.norm_coe (𝐞 ⟪v,k⟫_ℝ)).le
  · simp [hv]

lemma modDisk_shift (s : Set Plane) (k a : Plane) :
    𝓕 (modDisk s k) a = 𝓕 (modDisk s 0) (a-k) := by
  simp only [Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : v ∈ s
  · simp only [modDisk, indicator_of_mem hv, inner_zero_right, AddChar.map_zero_eq_one,
      Circle.coe_one, Circle.smul_def, smul_eq_mul, mul_one, inner_sub_right]
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  · simp [modDisk, hv]

lemma projection {s : Set Plane} (hs : MeasurableSet s) (hfin : volume s ≠ ⊤)
    {f : Plane → ℂ} (hf : MemLp f 2 volume) {k : Plane} :
    (∫ a, ⟪𝓕 (modDisk s k) a, f a⟫_ℂ) =
      𝓕 (s.indicator ((𝓕⁻ (hf.toLp f) : LpP) : Plane → ℂ)) k := by
  let f₁ := modDisk s k
  have hi : Integrable f₁ := memLp_one_iff_integrable.mp (modDisk_mem s hs hfin k 1)
  have h₂ : MemLp f₁ 2 volume := modDisk_mem s hs hfin k 2
  let A : LpP := h₂.toLp f₁
  let B : LpP := hf.toLp f
  let C : LpP := 𝓕⁻ B
  have HA := fourier_ae hi h₂
  have Hk (x : Plane) : ⟪f₁ x, C x⟫_ℂ = 𝐞 (-⟪x,k⟫_ℝ) • (s.indicator (C : Plane → ℂ) x) := by
    by_cases hx : x ∈ s
    · simp only [f₁, modDisk, indicator_of_mem hx, Circle.smul_def, smul_eq_mul, RCLike.inner_apply]
      rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
      exact mul_comm _ _
    · simp [f₁, modDisk, hx]
  calc
    _ = ⟪(𝓕 A : LpP), B⟫_ℂ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [HA, hf.coeFn_toLp] with x hA hB
      change _ = ⟪(𝓕 A : LpP) x, B x⟫_ℂ
      rw [show (𝓕 A : LpP) x = 𝓕 (modDisk s k) x from hA, show B x = f x from hB]
    _ = ⟪A, C⟫_ℂ := by
      calc
        _ = ⟪(𝓕 A : LpP), (𝓕 C : LpP)⟫_ℂ := by
          congr 1
          exact ((Lp.fourierTransformₗᵢ Plane ℂ).apply_symm_apply B).symm
        _ = _ := Lp.inner_fourier_eq A C
    _ = _ := by
      rw [L2.inner_def, Real.fourier_eq]
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      change ⟪A x, C x⟫_ℂ = _
      rw [show A x = f₁ x from hx, Hk]

lemma indicator_energy {s : Set Plane} {f : Plane → ℂ} (hs : MeasurableSet s) (hf : MemLp f 2 volume) :
    (∫ x, ‖s.indicator f x‖ ^ 2) ≤ ∫ x, ‖f x‖ ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hj := hf.indicator hs
  apply integral_mono ((memLp_two_iff_integrable_sq_norm hj.aestronglyMeasurable).1 hj) hi
  intro x
  by_cases hx : x ∈ s <;> simp [hx]

lemma inv_indicator_energy {s : Set Plane} (hs : MeasurableSet s) {f : Plane → ℂ} (hf : MemLp f 2 volume) :
    (∫ x, ‖s.indicator ((𝓕⁻ (hf.toLp f) : LpP) : Plane → ℂ) x‖ ^ 2) ≤ ∫ x, ‖f x‖ ^ 2 := by
  let F : LpP := 𝓕⁻ (hf.toLp f)
  calc
    _ ≤ ∫ x, ‖F x‖ ^ 2 := indicator_energy hs (Lp.memLp F)
    _ = ‖F‖ ^ 2 := by rw [lp_energy (Lp.memLp F), Lp.toLp_coeFn]
    _ = _ := by
      rw [lp_energy hf, show ‖F‖ = ‖hf.toLp f‖ from
        (Lp.fourierTransformₗᵢ Plane ℂ).symm.norm_map _]

lemma product_alg (s : Set Plane) (ρ R : ℝ) (k a : Plane)
    (hk : 𝓕 (modDisk s k) a = ((R * besselQuotient ρ ‖k-a‖ : ℝ) : ℂ)) :
    ⟪𝓕 (modDisk s k) a, exterior.indicator (fun x : Plane => (besselQuotient ρ ‖x‖ : ℂ)) a⟫_ℂ =
      ((R * exterior.indicator (innerIntegrand ρ k) a : ℝ) : ℂ) := by
  by_cases ha : a ∈ exterior
  · rw [hk, indicator_of_mem ha, indicator_of_mem ha, RCLike.inner_apply]
    simp [innerIntegrand, Complex.conj_ofReal, mul_left_comm]
  · simp [ha]

lemma complex_scaled (ρ R : ℝ) (hR : R ≠ 0) {g : Plane → ℂ}
    (h : ∀ x, g x = ((R * besselQuotient ρ ‖x‖ : ℝ) : ℂ)) :
    (fun x : Plane => (besselQuotient ρ ‖x‖ : ℂ)) = (R⁻¹ : ℝ) • g := by
  funext x
  rw [Pi.smul_apply, h, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel_left₀ hR]

lemma square_scaled {f : Plane → ℝ} {g : Plane → ℂ} {R : ℝ}
    (h : ∀ x, g x = ((R * f x : ℝ) : ℂ)) (hR : 0 ≤ R) :
    (fun x => ‖g x‖ ^ 2) = fun x => R ^ 2 * f x ^ 2 := by
  funext x
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hR, mul_pow, sq_abs]

lemma ball_volume (R : ℝ) (hR : 0 ≤ R) :
    volume.real (closedBall (0 : Plane) R) = Real.pi * R^2 := by
  rw [Measure.real_def, EuclideanSpace.volume_closedBall]
  have h : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have h' : (1 : ℝ) + 1 = 2 := by norm_num
  simp [h, h', hR, Real.pi_pos.le, mul_comm]

lemma bound (ρ R : ℝ) (hR : 0 < R) (hρ : 2 * Real.pi * R = ρ) :
    ((∀ k ∈ exterior, IntegrableOn (innerIntegrand ρ k) exterior volume) ∧
      IntegrableOn (fun k => (innerIntegral ρ k) ^ 2) exterior volume) ∧
      (∫ k in exterior, (innerIntegral ρ k) ^ 2) ≤ Real.pi / R^2 := by
  let s := closedBall (0 : Plane) R
  have hs : MeasurableSet s := isClosed_closedBall.measurableSet
  have hfin : volume s ≠ ⊤ := measure_closedBall_lt_top.ne
  have he : MeasurableSet exterior := measurableSet_le measurable_const continuous_norm.measurable
  have hKer (k a : Plane) : 𝓕 (modDisk s k) a = ((R * besselQuotient ρ ‖k-a‖ : ℝ) : ℂ) := by
    rw [modDisk_shift, kernel_ft R hR.le, hρ, norm_sub_rev]
  let q : Plane → ℂ := fun x => (besselQuotient ρ ‖x‖ : ℂ)
  let f := exterior.indicator q
  have hD := fourier_mem_energy (memLp_one_iff_integrable.mp (modDisk_mem s hs hfin 0 1)) (modDisk_mem s hs hfin 0 2)
  have hQeq (x : Plane) : 𝓕 (modDisk s 0) x = ((R * besselQuotient ρ ‖x‖ : ℝ) : ℂ) := by
    simpa using hKer 0 x
  have hq : MemLp q 2 volume := by
    rw [show q = _ from complex_scaled ρ R hR.ne' hQeq]
    exact hD.1.const_smul _
  have hf : MemLp f 2 volume := hq.indicator he
  have hDint : (∫ x, ‖modDisk s 0 x‖ ^ 2) = Real.pi * R^2 := by
    have H : (fun x => ‖modDisk s 0 x‖ ^ 2) = s.indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hx : x ∈ s <;> simp [modDisk, hx]
    rw [H, integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one, ball_volume R hR.le]
  have hQint : (∫ x, ‖q x‖ ^ 2) = Real.pi := by
    have H := hD.2.trans hDint
    rw [square_scaled hQeq hR.le, integral_const_mul] at H
    have H' := mul_left_cancel₀ (pow_ne_zero 2 hR.ne') (H.trans (mul_comm _ _))
    simpa [q, Complex.norm_real, Real.norm_eq_abs, sq_abs] using H'
  let F : LpP := 𝓕⁻ (hf.toLp f)
  let g := s.indicator (F : Plane → ℂ)
  have hG := fourier_mem_energy (by
      change Integrable (s.indicator (F : Plane → ℂ))
      rw [integrable_indicator_iff hs]
      exact integrableOn_Lp_of_measure_ne_top F (by norm_num) hfin)
    ((Lp.memLp F).indicator hs)
  have hpoint (k a : Plane) : ⟪𝓕 (modDisk s k) a, f a⟫_ℂ =
      ((R * exterior.indicator (innerIntegrand ρ k) a : ℝ) : ℂ) :=
    product_alg s ρ R k a (hKer k a)
  have hx (k : Plane) : 𝓕 g k = ((R * innerIntegral ρ k : ℝ) : ℂ) := by
    change 𝓕 (s.indicator (F : Plane → ℂ)) k = _
    rw [← projection hs hfin hf]
    simp_rw [hpoint]
    rw [integral_complex_ofReal, integral_const_mul, integral_indicator he]
    rfl
  have hin (k : Plane) : IntegrableOn (innerIntegrand ρ k) exterior volume := by
    have h1 : MemLp (𝓕 (modDisk s k)) 2 volume :=
      (fourier_mem_energy (memLp_one_iff_integrable.mp (modDisk_mem s hs hfin k 1)) (modDisk_mem s hs hfin k 2)).1
    have h2 : Integrable (fun a => f a * 𝓕 (modDisk s k) a) volume := hf.integrable_mul h1
    have hh : (fun a => f a * 𝓕 (modDisk s k) a) = fun a => ⟪𝓕 (modDisk s k) a, f a⟫_ℂ := by
      funext a
      rw [RCLike.inner_apply, hKer k a, Complex.conj_ofReal]
    rw [hh] at h2
    have h3 := Complex.reCLM.integrable_comp h2
    simp_rw [hpoint, Complex.reCLM_apply, Complex.ofReal_re] at h3
    have h4 := h3.const_mul R⁻¹
    simp_rw [inv_mul_cancel_left₀ hR.ne'] at h4
    rwa [← integrable_indicator_iff he]
  have hout : Integrable (fun k => (innerIntegral ρ k) ^ 2) volume := by
    have H := (memLp_two_iff_integrable_sq_norm hG.1.aestronglyMeasurable).mp hG.1
    rw [square_scaled hx hR.le] at H
    have hi := H.const_mul (R^2)⁻¹
    simpa only [inv_mul_cancel_left₀ (pow_ne_zero 2 hR.ne')] using hi
  refine ⟨⟨fun k _ => hin k, hout.integrableOn⟩, ?_⟩
  have hb : (∫ k, ‖𝓕 g k‖^2) ≤ Real.pi := hG.2.le.trans
    ((inv_indicator_energy hs hf).trans ((indicator_energy he hq).trans_eq hQint))
  rw [square_scaled hx hR.le, integral_const_mul] at hb
  calc
    _ ≤ ∫ k, (innerIntegral ρ k)^2 := integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun k => sq_nonneg _) hout
    _ ≤ _ := (le_div_iff₀ (pow_pos hR 2)).mpr (by rwa [mul_comm])

end OMA.BesselProof

open OMA.BesselProof

theorem OMA.solution : type_of% @OMA.S_mo_260045.main := by
  have H (ρ : ℝ) (hp : 0 < ρ) := bound ρ (ρ / (2*Real.pi)) (by positivity)
    (mul_div_cancel₀ _ (show 2 * Real.pi ≠ 0 by positivity))
  constructor
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ
    exact (H ρ (by linarith)).1
  · rw [Asymptotics.isBigO_iff]
    refine ⟨4 * Real.pi^3, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ
    have hp : 0 < ρ := by linarith
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _), Real.norm_of_nonneg (by positivity)]
    refine (H ρ hp).2.trans_eq ?_
    field_simp [hp.ne', Real.pi_ne_zero]
    ring
