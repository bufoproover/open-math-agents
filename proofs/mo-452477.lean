import OMAStatements.S_mo_452477

open MeasureTheory Set Matrix Real Filter OMA.S_mo_452477
open scoped ENNReal Matrix
namespace OMA.Area477

abbrev P := ℝ × ℝ
abbrev V := Fin 2 → ℝ
abbrev M := Matrix (Fin 2) (Fin 2) ℝ

noncomputable def pch (x : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval x

lemma pch_succ (x : ℝ) (n : ℕ) : pch x (n+1) = pch x n * (x+n) := by
  simp [pch, ascPochhammer_succ_right, mul_comm]

lemma pch_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < pch x n := ascPochhammer_pos n x hx

lemma gamma_pch {x : ℝ} (hx : 0 < x) (n : ℕ) : Real.Gamma (x+n) = Real.Gamma x * pch x n := by
  induction n with
  | zero => simp [pch]
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), pch_succ, ih]
    ring

lemma beta_pch (n : ℕ) : ProbabilityTheory.beta (1/2+n) (2/3) =
    ProbabilityTheory.beta (1/2) (2/3) * (pch (1/2) n / pch (7/6) n) := by
  unfold ProbabilityTheory.beta
  rw [show (1/2+(n:ℝ)+2/3) = 7/6+n by ring,
      show (1/2+2/3:ℝ) = 7/6 by norm_num,
      gamma_pch (by norm_num : (0:ℝ)<1/2), gamma_pch (by norm_num : (0:ℝ)<7/6)]
  have h₁ := (pch_pos (by norm_num : (0:ℝ)<7/6) n).ne'
  have h₂ := (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<7/6)).ne'
  field_simp

lemma beta_lint {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ x : ℝ in Ioo 0 1, ENNReal.ofReal (x ^ (a-1) * (1-x) ^ (b-1))) =
    ENNReal.ofReal (ProbabilityTheory.beta a b) := by
  have h := ProbabilityTheory.lintegral_betaPDF_eq_one ha hb
  rw [ProbabilityTheory.lintegral_betaPDF] at h
  have hp := ProbabilityTheory.beta_pos ha hb
  simp_rw [mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / ProbabilityTheory.beta a b)] at h
  rw [lintegral_const_mul _ (by fun_prop), one_div, ENNReal.ofReal_inv_of_pos hp] at h
  have h' := congrArg (ENNReal.ofReal (ProbabilityTheory.beta a b) * ·) h
  rwa [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
    one_mul, mul_one] at h'

lemma binom_sum {y : ℝ} (hy : |y| < 1) : HasSum
    (fun n : ℕ => (↑n.factorial : ℝ)⁻¹ * pch (1/2) n * y ^ n)
    ((1-y) ^ (-(1/2):ℝ)) := by
  have h := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -(1/2))
  have he := binomialSeries_eq_ordinaryHypergeometricSeries (𝔸 := ℝ)
      (a := (-(1/2):ℝ)) (b := (1:ℝ)) (by intro k hk; have := Nat.cast_nonneg (α := ℝ) k; linarith)
  rw [he] at h
  have hn : -y ∈ Metric.eball (0:ℝ) (1:ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [Real.dist_eq] using hy
  have hs := h.hasSum hn
  have hf : (fun n : ℕ => ((ordinaryHypergeometricSeries ℝ (-( -(1/2)):ℝ) 1 1).compContinuousLinearMap
      (-ContinuousLinearMap.id ℝ ℝ)) n (fun _ => -y)) =
    (fun n : ℕ => (↑n.factorial : ℝ)⁻¹ * pch (1/2) n * y ^ n) := by
    funext n
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply]
    have hmap : (⇑(-ContinuousLinearMap.id ℝ ℝ) ∘ fun _ : Fin n => -y) = fun _ => y := by
      funext i
      simp
    rw [hmap]
    simp only [neg_neg, ordinaryHypergeometricSeries_apply_eq, pch, smul_eq_mul, ascPochhammer_eval_one]
    have hnz : (↑n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hf] at hs
  simpa only [zero_add, sub_eq_add_neg] using hs

noncomputable def coeff (z : ℝ) (n : ℕ) : ℝ := ordinaryHypergeometricCoefficient (1/2:ℝ) (1/2) (7/6) n * z ^ n

lemma coeff_nonneg {z : ℝ} (hz : 0 ≤ z) (n : ℕ) : 0 ≤ coeff z n := by
  have h1 := pch_pos (by norm_num : (0:ℝ)<1/2) n
  have h2 := pch_pos (by norm_num : (0:ℝ)<7/6) n
  change 0 ≤ (↑n.factorial : ℝ)⁻¹ * pch (1/2) n * pch (1/2) n * (pch (7/6) n)⁻¹ * z ^ n
  positivity

lemma coeff_sum {z : ℝ} (hz : z ∈ Ioo 0 1) : Summable (coeff z) := by
  have hrad : (ordinaryHypergeometricSeries ℝ (1/2:ℝ) (1/2) (7/6)).radius = 1 := by
    apply ordinaryHypergeometricSeries_radius_eq_one
    intro n
    have h := Nat.cast_nonneg (α := ℝ) n
    exact ⟨by linarith, by linarith, by linarith⟩
  have hh : z ∈ Metric.eball 0 (ordinaryHypergeometricSeries ℝ (1/2:ℝ) (1/2) (7/6)).radius := by
    rw [hrad, ← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [Real.dist_eq, abs_of_pos hz.1] using hz.2
  have h := (ordinaryHypergeometricSeries ℝ (1/2:ℝ) (1/2) (7/6)).summable hh
  have he : (fun n => ordinaryHypergeometricSeries ℝ (1/2:ℝ) (1/2) (7/6) n (fun _ => z)) = coeff z := by
    ext n
    rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]
    rfl
  rw [he] at h
  exact h

lemma hyp_term_nonneg {z : ℝ} (hz : z ∈ Ioo 0 1) : 0 ≤ hypergeometricTerm z := by
  unfold hypergeometricTerm
  rw [ordinaryHypergeometric_eq_tsum]
  exact mul_nonneg (Real.rpow_nonneg hz.1.le _) (tsum_nonneg (coeff_nonneg hz.1.le))

lemma hyp_euler {z : ℝ} (hz : z ∈ Ioo 0 1) :
    (∫⁻ x : ℝ in Ioo 0 1, ENNReal.ofReal (x ^ (-(1/2):ℝ) * (1-x) ^ (-(1/3):ℝ) *
      (1-z*x) ^ (-(1/2):ℝ))) = ENNReal.ofReal (ProbabilityTheory.beta (1/2) (2/3) *
        ordinaryHypergeometric (𝕂 := ℝ) (1/2) (1/2) (7/6) z) := by
  let g (n : ℕ) := (↑n.factorial : ℝ)⁻¹ * pch (1/2) n * z ^ n
  have hg (n : ℕ) : 0 ≤ g n := by unfold g; have := hz.1; have := pch_pos (by norm_num : (0:ℝ)<1/2) n; positivity
  let f (n : ℕ) (x : ℝ) := g n * (x ^ ((1/2:ℝ)+n-1) * (1-x) ^ ((2/3:ℝ)-1))
  have hfx (x : ℝ) (hx : x ∈ Ioo 0 1) (n : ℕ) : 0 ≤ f n x := by
    exact mul_nonneg (hg n) (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _))
  have hseries (x : ℝ) (hx : x ∈ Ioo 0 1) : HasSum (fun n => f n x)
      (x ^ (-(1/2):ℝ) * (1-x) ^ (-(1/3):ℝ) * (1-z*x) ^ (-(1/2):ℝ)) := by
    have hxz : |z*x| < 1 := by rw [abs_of_pos (mul_pos hz.1 hx.1)]; nlinarith [mul_lt_mul_of_pos_left hx.2 hz.1, hz.2]
    have h := (binom_sum hxz).mul_left (x ^ (-(1/2):ℝ) * (1-x) ^ (-(1/3):ℝ))
    have hf : (fun n : ℕ => (x ^ (-(1/2):ℝ) * (1-x) ^ (-(1/3):ℝ)) *
        ((↑n.factorial : ℝ)⁻¹ * pch (1/2) n * (z*x) ^ n)) = (fun n => f n x) := by
      funext n
      dsimp [f, g]
      rw [show (1/2:ℝ)+(n:ℝ)-1 = -(1/2)+n by ring, Real.rpow_add hx.1, Real.rpow_natCast,
        show (2/3:ℝ)-1 = -(1/3) by norm_num, mul_pow]
      ring
    rwa [hf] at h
  calc
    _ = ∫⁻ x : ℝ in Ioo 0 1, ∑' n, ENNReal.ofReal (f n x) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro x hx
      dsimp only
      rw [← ENNReal.ofReal_tsum_of_nonneg (hfx x hx) (hseries x hx).summable, (hseries x hx).tsum_eq]
    _ = ∑' n, ∫⁻ x : ℝ in Ioo 0 1, ENNReal.ofReal (f n x) :=
      lintegral_tsum (fun n => Measurable.aemeasurable (by dsimp [f]; fun_prop))
    _ = ∑' n, ENNReal.ofReal (ProbabilityTheory.beta (1/2) (2/3) * coeff z n) := by
      congr 1
      funext n
      dsimp [f]
      simp_rw [ENNReal.ofReal_mul (hg n)]
      rw [lintegral_const_mul _ (by fun_prop), beta_lint (by positivity) (by norm_num),
        ← ENNReal.ofReal_mul (hg n), beta_pch]
      congr 1
      dsimp [g, coeff, ordinaryHypergeometricCoefficient, pch]
      ring
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg
        (ProbabilityTheory.beta_pos (by norm_num) (by norm_num)).le (coeff_nonneg hz.1.le n)) ((coeff_sum hz).mul_left _), tsum_mul_left]
      rw [ordinaryHypergeometric_eq_tsum]
      rfl

lemma cv_aff (s : Set ℝ) (hs : MeasurableSet s) (c b : ℝ) (hc : c ≠ 0) (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in (fun x => c*x+b) '' s, g x) = ∫⁻ x in s, ENNReal.ofReal |c| * g (c*x+b) := by
  apply lintegral_image_eq_lintegral_abs_deriv_mul hs
  · intro x hx
    exact (((hasDerivAt_id x).const_mul c).add_const b).hasDerivWithinAt.congr_deriv (by simp)
  · intro x _ y _ h
    exact (mul_right_inj' hc).1 (add_right_cancel h)

lemma lint_even (g : ℝ → ℝ≥0∞) (hg : Function.Even g) :
    (∫⁻ x, g x) = 2 * ∫⁻ x in Ioi 0, g x := by
  have h := cv_aff (Ioi 0) measurableSet_Ioi (-1) 0 (by norm_num) g
  have himg : (fun x : ℝ => -1*x+0) '' Ioi 0 = Iio 0 := by
    ext x
    simp only [mem_image, mem_Ioi, mem_Iio, neg_mul, one_mul, add_zero]
    constructor
    · rintro ⟨a, ha, rfl⟩; linarith
    · intro hx; exact ⟨-x, by linarith, neg_neg x⟩
  have hv : (∫⁻ x in Iio 0, g x) = ∫⁻ x in Ioi 0, g x := by
    rw [himg] at h
    simpa [hg.eq] using h
  rw [← lintegral_add_compl g (measurableSet_Ioi (a := (0:ℝ))), compl_Ioi,
    ← restrict_Iio_eq_restrict_Iic, hv, two_mul]

lemma lint_split {a b c : ℝ} (hab : a < b) (hbc : b < c) (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioo a c, g x) = (∫⁻ x in Ioo a b, g x) + ∫⁻ x in Ioo b c, g x := by
  rw [← Ioc_union_Ioo_eq_Ioo hab.le hbc, lintegral_union measurableSet_Ioo,
    ← restrict_Ioo_eq_restrict_Ioc]
  exact disjoint_left.mpr (fun x hx hy => (lt_irrefl b (lt_of_lt_of_le hy.1 hx.2)))

lemma lint_left_scale {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioo 0 a, g x) = ∫⁻ x in Ioo 0 1, ENNReal.ofReal a * g (a*x) := by
  have h := cv_aff (Ioo 0 1) measurableSet_Ioo a 0 ha.ne' g
  simp only [add_zero, abs_of_pos ha] at h
  have he : (fun x => a*x) '' Ioo 0 1 = Ioo 0 a := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨mul_pos ha hx.1, by simpa using mul_lt_mul_of_pos_left hx.2 ha⟩
    · intro hy
      exact ⟨y/a, ⟨div_pos hy.1 ha, (div_lt_one ha).2 hy.2⟩, by field_simp⟩
  simpa only [he] using h

lemma lint_reflect (a : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioo a 1, g x) = ∫⁻ x in Ioo 0 (1-a), g (1-x) := by
  have h := cv_aff (Ioo 0 (1-a)) measurableSet_Ioo (-1) 1 (by norm_num) g
  simp only [neg_mul, one_mul, abs_neg, abs_one, ENNReal.ofReal_one, one_mul, ← sub_eq_add_neg,
    add_comm (_ : ℝ) 1] at h
  have he : (fun x : ℝ => 1-x) '' Ioo 0 (1-a) = Ioo a 1 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · intro hy
      exact ⟨1-y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, by ring⟩
  rw [he] at h
  exact h

lemma lint_cube (K : ℝ) (hK : 0 < K) (c : ℝ≥0∞) :
    (∫⁻ x : ℝ in Ioi 0, (if K*x^3 ≤ 1 then c else 0)) = c * ENNReal.ofReal (K ^ (-(1/3):ℝ)) := by
  let R := K ^ (-(1/3):ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos hK _
  have hR3 : R^3 = K⁻¹ := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK.le, show (-(1/3):ℝ) * (3:ℕ) = -1 by norm_num,
      Real.rpow_neg_one]
  have hcut (x : ℝ) (hx : 0 ≤ x) : K*x^3 ≤ 1 ↔ x ∈ Iic R := by
    change K*x^3 ≤ 1 ↔ x ≤ R
    rw [← le_div_iff₀' hK, one_div, ← hR3]
    exact (pow_le_pow_iff_left₀ hx hR.le (by norm_num))
  calc
    _ = ∫⁻ x in Ioi (0:ℝ), (Iic R).indicator (fun _ => c) x := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change 0 < x at hx
      simp [indicator, hcut x hx.le]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
      simp [Real.volume_Ioc, R]

noncomputable def core (a x : ℝ) : ℝ := |x-a| ^ (-(1/3):ℝ) * x ^ (-(1/2):ℝ) * (1-x) ^ (-(1/2):ℝ)

lemma core_left {a : ℝ} (ha : a ∈ Ioo 0 1) :
    (∫⁻ x in Ioo 0 a, ENNReal.ofReal (core a x)) = ENNReal.ofReal
      (ProbabilityTheory.beta (1/2) (2/3) * hypergeometricTerm a) := by
  rw [lint_left_scale ha.1]
  calc
    _ = ∫⁻ x : ℝ in Ioo 0 1, ENNReal.ofReal (a ^ (1/6:ℝ)) * ENNReal.ofReal
        (x ^ (-(1/2):ℝ) * (1-x) ^ (-(1/3):ℝ) * (1-a*x) ^ (-(1/2):ℝ)) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro x hx
      dsimp only
      have ha₀ := ha.1
      have hx₀ := hx.1
      rw [← ENNReal.ofReal_mul ha₀.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold core
      rw [abs_of_neg (by nlinarith [mul_lt_mul_of_pos_left hx.2 ha.1] : a*x-a < 0),
        show -(a*x-a) = a*(1-x) by ring,
        Real.mul_rpow ha₀.le (sub_nonneg.mpr hx.2.le), Real.mul_rpow ha₀.le hx₀.le]
      conv_lhs => rw [show a = a ^ (1:ℝ) by simp]
      calc
        _ = (a ^ (1:ℝ) * a ^ (-(1/3):ℝ) * a ^ (-(1/2):ℝ)) *
            (x ^ (-(1/2):ℝ) * (1-x) ^ (-(1/3):ℝ) * (1-a*x) ^ (-(1/2):ℝ)) := by simp only [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add ha₀, ← Real.rpow_add ha₀]; congr 2; norm_num
    _ = _ := by
      rw [lintegral_const_mul _ (by fun_prop), hyp_euler ha, ← ENNReal.ofReal_mul (by have := ha.1; positivity)]
      congr 1
      unfold hypergeometricTerm
      change a ^ (1/6:ℝ) * (_ * _) = _ * (a ^ (1/6:ℝ) * _)
      ring

lemma core_all {a : ℝ} (ha : a ∈ Ioo 0 1) :
    (∫⁻ x in Ioo 0 1, ENNReal.ofReal (core a x)) = ENNReal.ofReal
      (ProbabilityTheory.beta (1/2) (2/3) * (hypergeometricTerm a + hypergeometricTerm (1-a))) := by
  have hb : 1-a ∈ Ioo 0 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  rw [lint_split ha.1 ha.2, core_left ha, lint_reflect a]
  have he (x : ℝ) : core a (1-x) = core (1-a) x := by
    unfold core
    rw [show 1-x-a = -(x-(1-a)) by ring, abs_neg, sub_sub_cancel]
    ring
  simp_rw [he, core_left hb]
  rw [← ENNReal.ofReal_add (mul_nonneg (ProbabilityTheory.beta_pos (by norm_num) (by norm_num)).le (hyp_term_nonneg ha))
    (mul_nonneg (ProbabilityTheory.beta_pos (by norm_num) (by norm_num)).le (hyp_term_nonneg hb)), mul_add]

noncomputable def ml (A : M) : P →L[ℝ] P :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) A).toContinuousLinearMap

lemma ml_apply (A : M) (p : P) : ml A p = ((A.mulVec ![p.1,p.2]) 0,(A.mulVec ![p.1,p.2]) 1) := by
  have hh : A = !![A 0 0, A 0 1; A 1 0, A 1 1] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  nth_rw 1 [hh]
  simp [ml, Matrix.toLin_finTwoProd_toContinuousLinearMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul]

lemma ml_det (A : M) : (ml A).det = A.det := by
  simp [ml, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin]

lemma ml_components (a b c d : ℝ) (p : P) : ml !![a,b;c,d] p = (a*p.1+b*p.2,c*p.1+d*p.2) := by
  simp [ml_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma ml_volume {A : M} (hA : A.det ≠ 0) (s : Set P) (hs : MeasurableSet s) :
    volume ((ml A) ⁻¹' s) = volume s / ENNReal.ofReal |A.det| := by
  have hd : (ml A).det ≠ 0 := by rwa [ml_det]
  let e := LinearMap.equivOfIsUnitDet (f := (ml A).toLinearMap) (isUnit_iff_ne_zero.mpr hd)
  have he : (e : P → P) = ml A := by
    funext x
    exact LinearMap.equivOfIsUnitDet_apply _ x
  have hinj : Function.Injective (ml A) := he ▸ e.injective
  have hsurj : Function.Surjective (ml A) := he ▸ e.surjective
  have h := lintegral_abs_det_fderiv_eq_addHaar_image (f := ml A) (f' := fun _ => ml A) volume
    (hs.preimage (ml A).continuous.measurable) (fun x _ => (ml A).hasFDerivAt.hasFDerivWithinAt) hinj.injOn
  rw [ENNReal.eq_div_iff (ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr hA)) ENNReal.ofReal_ne_top]
  simpa [ml_det, hsurj.image_preimage s] using h

noncomputable def jacMap (p : P) : P := (sqrt p.1 * sqrt p.2, sqrt p.1 * sqrt (1-p.2))

noncomputable def jac (p : P) : M :=
  !![sqrt p.2 / (2 * sqrt p.1), sqrt p.1 / (2 * sqrt p.2);
     sqrt (1-p.2) / (2 * sqrt p.1), -(sqrt p.1 / (2 * sqrt (1-p.2)))]

lemma jac_deriv (p : P) (hs : 0 < p.1) (ht : 0 < p.2) (ht' : p.2 < 1) :
    HasFDerivAt jacMap (ml (jac p)) p := by
  have h₁ := (Real.hasDerivAt_sqrt hs.ne').comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have h₂ := (Real.hasDerivAt_sqrt ht.ne').comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have h₃ := (Real.hasDerivAt_sqrt (sub_pos.mpr ht').ne').comp_hasFDerivAt p
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_sub 1)
  refine ((h₁.mul h₂).prodMk (h₁.mul h₃)).congr_fderiv ?_
  ext <;> simp [jac, ml_components, div_eq_mul_inv, smul_eq_mul]

lemma jac_abs (p : P) (hs : 0 < p.1) (ht : 0 < p.2) (ht' : p.2 < 1) :
    |(ml (jac p)).det| = 1 / (4 * sqrt p.2 * sqrt (1-p.2)) := by
  have h₁ : 0 < sqrt p.1 := sqrt_pos.mpr hs
  have h₂ : 0 < sqrt p.2 := sqrt_pos.mpr ht
  have h₃ : 0 < sqrt (1-p.2) := sqrt_pos.mpr (sub_pos.mpr ht')
  have h₄ := sq_sqrt ht.le
  have h₅ := sq_sqrt (sub_nonneg.mpr ht'.le)
  rw [ml_det, jac, Matrix.det_fin_two_of]
  have h : sqrt p.2 / (2 * sqrt p.1) * -(sqrt p.1 / (2 * sqrt (1-p.2))) -
     sqrt p.1 / (2 * sqrt p.2) * (sqrt (1-p.2) / (2 * sqrt p.1)) = -(1 / (4 * sqrt p.2 * sqrt (1-p.2))) := by
    field_simp
    nlinarith
  rw [h, abs_neg, abs_of_nonneg (by positivity)]

lemma jac_sqs (p : P) (hs : 0 < p.1) (ht : 0 < p.2) (ht' : p.2 < 1) :
    (jacMap p).1 ^ 2 = p.1*p.2 ∧ (jacMap p).2 ^ 2 = p.1*(1-p.2) := by
  simp [jacMap, mul_pow, sq_sqrt hs.le, sq_sqrt ht.le, sq_sqrt (sub_nonneg.mpr ht'.le)]

lemma jac_inj : InjOn jacMap (Ioi 0 ×ˢ Ioo 0 1) := by
  intro p hp q hq h
  have h1 := congrArg (fun z : P => z.1^2) h
  have h2 := congrArg (fun z : P => z.2^2) h
  obtain ⟨hp1,hp2⟩ := jac_sqs p hp.1 hp.2.1 hp.2.2
  obtain ⟨hq1,hq2⟩ := jac_sqs q hq.1 hq.2.1 hq.2.2
  change (jacMap p).1 ^ 2 = (jacMap q).1 ^ 2 at h1
  change (jacMap p).2 ^ 2 = (jacMap q).2 ^ 2 at h2
  rw [hp1,hq1] at h1
  rw [hp2,hq2] at h2
  have h3 : p.1 = q.1 := by linarith [show p.1*p.2+p.1*(1-p.2)=p.1 by ring,
    show q.1*q.2+q.1*(1-q.2)=q.1 by ring]
  exact Prod.ext h3 ((mul_right_inj' (show q.1 ≠ 0 from ne_of_gt hq.1)).1 (by rwa [h3] at h1))

lemma jac_range : jacMap '' (Ioi 0 ×ˢ Ioo 0 1) = Ioi 0 ×ˢ Ioi 0 := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨mul_pos (sqrt_pos.mpr hq.1) (sqrt_pos.mpr hq.2.1),
      mul_pos (sqrt_pos.mpr hq.1) (sqrt_pos.mpr (sub_pos.mpr hq.2.2))⟩
  · intro hp
    have hp1 : 0 < p.1 := hp.1
    have hp2 : 0 < p.2 := hp.2
    let s := p.1^2+p.2^2
    have hs : 0 < s := by dsimp [s]; positivity
    have hsq : 0 < p.1^2 := by positivity
    have ht : p.1^2/s < 1 := (div_lt_one hs).2 (by dsimp [s]; nlinarith)
    refine ⟨(s,p.1^2/s), ⟨hs, div_pos hsq hs, ht⟩, ?_⟩
    obtain ⟨h₁,h₂⟩ := jac_sqs (s,p.1^2/s) hs (div_pos hsq hs) ht
    dsimp at h₁ h₂
    rw [show s*(p.1^2/s)=p.1^2 by field_simp] at h₁
    rw [show s*(1-p.1^2/s)=p.2^2 by field_simp; dsimp [s]; ring] at h₂
    apply Prod.ext
    · exact (pow_left_inj₀ (by dsimp [jacMap]; positivity) hp1.le (by decide)).1 h₁
    · exact (pow_left_inj₀ (by dsimp [jacMap]; positivity) hp2.le (by decide)).1 h₂

lemma plane_to_quadrant (g : P → ℝ≥0∞) (hg : Measurable g)
    (h1 : ∀ x y, g (-x,y) = g (x,y)) (h2 : ∀ x y, g (x,-y) = g (x,y)) :
    (∫⁻ p, g p) = 4 * ∫⁻ p in Ioi 0 ×ˢ Ioi 0, g p := by
  rw [Measure.volume_eq_prod, lintegral_prod g hg.aemeasurable,
    setLIntegral_prod g hg.aemeasurable]
  simp_rw [lint_even (fun y => g (_,y)) (h2 _)]
  rw [lintegral_const_mul _ hg.lintegral_prod_right', lint_even]
  · ring
  · intro x; simp_rw [h1]

noncomputable def region (a k : ℝ) : Set P := {p | |k*((1-a)*p.1^2-a*p.2^2)*(p.1^2+p.2^2)^2| ≤ 1}
lemma mregion (a k : ℝ) : MeasurableSet (region a k) := by unfold region; exact measurableSet_le (by fun_prop) (by fun_prop)

lemma area_reduced (a k : ℝ) (hk : 0 < k) :
    volume (region a k) = ENNReal.ofReal (k ^ (-(1/3):ℝ)) * ∫⁻ t in Ioo 0 1, ENNReal.ofReal (core a t) := by
  let g := (region a k).indicator (fun _ => (1:ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator (mregion a k)
  have he (x : ℝ) : (-x)^2 = x^2 := by ring
  have h₁ (x y : ℝ) : g (-x,y) = g (x,y) := by simp [g, indicator, region, he]
  have h₂ (x y : ℝ) : g (x,-y) = g (x,y) := by simp [g, indicator, region, he]
  have hvol : (∫⁻ p, g p) = volume (region a k) := by simp [g, lintegral_indicator (mregion a k)]
  rw [← hvol, plane_to_quadrant g hg h₁ h₂, ← jac_range,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_Ioi.prod measurableSet_Ioo)
      (fun p hp => (jac_deriv p hp.1 hp.2.1 hp.2.2).hasFDerivWithinAt) jac_inj g]
  let j (t : ℝ) := ENNReal.ofReal (1 / (4 * sqrt t * sqrt (1-t)))
  let K (t : ℝ) := k * |t-a|
  let f (p : P) := if K p.2 * p.1^3 ≤ 1 then j p.2 else 0
  have hf : Measurable f := by dsimp [f,j,K]; exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
  have hfun : (∫⁻ p in Ioi 0 ×ˢ Ioo 0 1, ENNReal.ofReal |(ml (jac p)).det| * g (jacMap p)) =
      ∫⁻ p in Ioi 0 ×ˢ Ioo 0 1, f p := by
    apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    obtain ⟨hA,hB⟩ := jac_sqs p hp.1 hp.2.1 hp.2.2
    have hC : k*((1-a)*(jacMap p).1^2-a*(jacMap p).2^2)*((jacMap p).1^2+(jacMap p).2^2)^2 = k * p.1^3 * (p.2-a) := by rw [hA,hB]; ring
    dsimp only
    rw [jac_abs p hp.1 hp.2.1 hp.2.2]
    have hD : |k * p.1^3 * (p.2-a)| = K p.2 * p.1^3 := by
      rw [abs_mul, abs_of_pos (mul_pos hk (pow_pos hp.1 _))]; unfold K; ring
    dsimp [g, f, j, region]
    simp only [indicator, mem_ofPred_eq, hC, hD]
    split <;> simp
  rw [hfun, Measure.volume_eq_prod, setLIntegral_prod_symm f hf.aemeasurable]
  have hae : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 1), t ∈ Ioo 0 1 ∧ t ≠ a := by
    have hne : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ a := by simp [ae_iff]
    exact (ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae hne)
  have hv : (∫⁻ t in Ioo 0 1, ∫⁻ s in Ioi 0, f (s,t)) =
      ∫⁻ t in Ioo 0 1, ENNReal.ofReal ((1/4) * k ^ (-(1/3):ℝ) * core a t) := by
    apply lintegral_congr_ae
    filter_upwards [hae] with t ht
    have ht₀ := ht.1.1
    have ht₁ := sub_pos.mpr ht.1.2
    have ht₂ : 0 < |t-a| := abs_pos.mpr (sub_ne_zero.mpr ht.2)
    have hK : 0 < K t := mul_pos hk ht₂
    dsimp only [f]
    rw [lint_cube _ hK, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (4 * sqrt t * sqrt (1-t)))]
    congr 1
    unfold core K
    rw [Real.mul_rpow hk.le ht₂.le, Real.rpow_neg ht₀.le, Real.rpow_neg ht₁.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    simp only [div_eq_mul_inv, one_mul, mul_inv]
    ring
  rw [hv]
  simp_rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/4) (Real.rpow_nonneg hk.le _))]
  rw [lintegral_const_mul _ (by unfold core; fun_prop), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/4), ← mul_assoc, ← mul_assoc]
  norm_num [ENNReal.ofReal_div_of_pos]
  rw [ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]

lemma area_norm (a k : ℝ) (ha : a ∈ Ioo 0 1) (hk : 0 < k) : volume (region a k) = ENNReal.ofReal
    (ProbabilityTheory.beta (1/2) (2/3) * k ^ (-(1/3):ℝ) * (hypergeometricTerm a + hypergeometricTerm (1-a))) := by
  rw [area_reduced a k hk, core_all ha, ← ENNReal.ofReal_mul (Real.rpow_nonneg hk.le _)]
  congr 1
  ring

noncomputable def B (R : M) (u v : V) : ℝ := u ⬝ᵥ R.mulVec v

lemma B_combo (R : M) (u v : V) (a b c d : ℝ) :
    B R (a • u + b • v) (c • u + d • v) =
      a*c*B R u u + a*d*B R u v + b*c*B R v u + b*d*B R v v := by
  simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul]
  ring

lemma B_smul (R : M) (u v : V) (a b : ℝ) : B R (a • u) (b • v) = a*b*B R u v := by
  simpa using B_combo R u v a 0 0 b

lemma B_comm {R : M} (hR : R.IsHermitian) (u v : V) : B R u v = B R v u := by
  have h := congrFun (congrFun hR.eq (0:Fin 2)) (1:Fin 2)
  simp only [conjTranspose_apply, star_trivial] at h
  simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]
  ring

lemma row_gram (T R : M) (i j : Fin 2) : (T * R * T.transpose) i j = B R (T i) (T j) := by
  simp [B, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma trans_gram {Q T : M} (hQ : Q.PosDef) (hT : T * Q⁻¹ * T.transpose = 1) :
    T.transpose * T = Q ∧ |T.det| = Real.sqrt Q.det := by
  have hdet := congrArg Matrix.det hT
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  have hne : T.det ≠ 0 := by intro h; simp [h] at hdet
  have hne' : T.transpose.det ≠ 0 := by simpa
  have hI : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hne)
  have hI' : T.transpose * T.transpose⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hne')
  have hR : Q⁻¹ = T⁻¹ * T.transpose⁻¹ := by
    calc
      _ = (T⁻¹ * T) * Q⁻¹ * (T.transpose * T.transpose⁻¹) := by simp [hI, hI']
      _ = T⁻¹ * (T * Q⁻¹ * T.transpose) * T.transpose⁻¹ := by simp only [mul_assoc]
      _ = _ := by simp [hT]
  have hE : T.transpose * T = Q := by
    have hJ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hQ.det_pos.ne')
    have hI₂ : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hne)
    calc
      _ = (T.transpose * T) * (Q⁻¹ * Q) := by simp [hJ]
      _ = T.transpose * (T * T⁻¹) * T.transpose⁻¹ * Q := by simp only [hR, mul_assoc]
      _ = _ := by simp [hI₂, hI']
  refine ⟨hE, ?_⟩
  have hD := congrArg Matrix.det hE
  simp only [Matrix.det_mul, Matrix.det_transpose, ← pow_two] at hD
  rw [← hD, Real.sqrt_sq_eq_abs]

lemma gram_region (u v : V) (Q : M) (hi : LinearIndependent ℝ ![u,v]) (hQ : Q.PosDef) :
    let m := B Q⁻¹ u v / 2
    let n := Real.sqrt (B Q⁻¹ u u * B Q⁻¹ v v) / 2
    ∃ T : M, |T.det| = Real.sqrt Q.det ∧ |m| < n ∧
      ∀ w : V, B Q w w = ((T.mulVec w) 0)^2 + ((T.mulVec w) 1)^2 ∧
        (u ⬝ᵥ w) * (v ⬝ᵥ w) = (n+m)*((T.mulVec w) 0)^2 - (n-m)*((T.mulVec w) 1)^2 := by
  dsimp only
  let R := Q⁻¹
  have hR : R.PosDef := hQ.inv
  have hu : u ≠ 0 := hi.ne_zero 0
  have hv : v ≠ 0 := hi.ne_zero 1
  have hBu : 0 < B R u u := by simpa [B] using hR.dotProduct_mulVec_pos hu
  have hBv : 0 < B R v v := by simpa [B] using hR.dotProduct_mulVec_pos hv
  let l := Real.sqrt (B R u u)
  let k := Real.sqrt (B R v v)
  have hl : 0 < l := Real.sqrt_pos.2 hBu
  have hk : 0 < k := Real.sqrt_pos.2 hBv
  have hl2 : l*l = B R u u := Real.mul_self_sqrt hBu.le
  have hk2 : k*k = B R v v := Real.mul_self_sqrt hBv.le
  let U : V := l⁻¹ • u
  let W : V := k⁻¹ • v
  let c := B R U W
  have hUU : B R U U = 1 := by
    dsimp [U]; rw [B_smul, ← hl2]; field_simp
  have hWW : B R W W = 1 := by
    dsimp [W]; rw [B_smul, ← hk2]; field_simp
  have hUW : B R U W = c := rfl
  have hWU : B R W U = c := B_comm hR.isHermitian W U
  have hp : U+W ≠ 0 := by
    intro h
    have hh := (LinearIndependent.pair_iff.mp hi) l⁻¹ k⁻¹ h
    exact (inv_ne_zero hl.ne') hh.1
  have hm : U-W ≠ 0 := by
    intro h
    have h' : l⁻¹ • u + (-k⁻¹) • v = 0 := by simpa [U,W, sub_eq_add_neg] using h
    have hh := (LinearIndependent.pair_iff.mp hi) l⁻¹ (-k⁻¹) h'
    exact (inv_ne_zero hl.ne') hh.1
  have hG (x y : ℝ) : B R (U+x • W) (U+y • W) = 1+(x+y)*c+x*y := by
    have hh := B_combo R U W 1 x 1 y
    simp only [one_smul, one_mul, hUU, hWW, hUW, hWU] at hh
    rw [hh]; ring
  have hpp' : B R (U+W) (U+W) = 2+2*c := by convert hG 1 1 using 1 <;> simp <;> ring
  have hmm' : B R (U-W) (U-W) = 2-2*c := by convert hG (-1) (-1) using 1 <;> simp [sub_eq_add_neg] <;> ring
  have hpm' : B R (U+W) (U-W) = 0 := by simpa [sub_eq_add_neg] using hG 1 (-1)
  have hmp' : B R (U-W) (U+W) = 0 := by rw [B_comm hR.isHermitian, hpm']
  have hpp : 0 < 2+2*c := by rw [← hpp']; simpa [B] using hR.dotProduct_mulVec_pos hp
  have hmm : 0 < 2-2*c := by rw [← hmm']; simpa [B] using hR.dotProduct_mulVec_pos hm
  let s := Real.sqrt (2+2*c)
  let t := Real.sqrt (2-2*c)
  have hs : 0 < s := Real.sqrt_pos.2 hpp
  have ht : 0 < t := Real.sqrt_pos.2 hmm
  have hs2 : s*s = 2+2*c := Real.mul_self_sqrt hpp.le
  have ht2 : t*t = 2-2*c := Real.mul_self_sqrt hmm.le
  let T : M := ![s⁻¹ • (U+W), t⁻¹ • (U-W)]
  have hT : T * Q⁻¹ * T.transpose = 1 := by
    ext i j
    change (T * R * T.transpose) i j = _
    rw [row_gram]
    fin_cases i <;> fin_cases j
    · change B R (s⁻¹ • (U+W)) (s⁻¹ • (U+W)) = 1
      rw [B_smul, hpp', ← hs2]
      field_simp
    · change B R (s⁻¹ • (U+W)) (t⁻¹ • (U-W)) = 0
      rw [B_smul, hpm', mul_zero]
    · change B R (t⁻¹ • (U-W)) (s⁻¹ • (U+W)) = 0
      rw [B_smul, hmp', mul_zero]
    · change B R (t⁻¹ • (U-W)) (t⁻¹ • (U-W)) = 1
      rw [B_smul, hmm', ← ht2]
      field_simp
  obtain ⟨hTq, hTd⟩ := trans_gram hQ hT
  have hN : Real.sqrt (B R u u * B R v v) = l*k := Real.sqrt_mul hBu.le _
  have hc : l*k*c = B R u v := by
    dsimp [c,U,W]; rw [B_smul]; field_simp
  refine ⟨T,hTd,?_,?_⟩
  · change |B R u v / 2| < Real.sqrt (B R u u * B R v v) / 2
    rw [hN, ← hc, abs_lt]
    constructor <;> nlinarith [mul_pos (mul_pos hl hk) hpp, mul_pos (mul_pos hl hk) hmm]
  · intro w
    constructor
    · rw [← hTq]
      simp [B, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
      ring
    · change _ = (Real.sqrt (B R u u * B R v v) / 2 + B R u v / 2)*_ -
        (Real.sqrt (B R u u * B R v v) / 2 - B R u v / 2)*_
      rw [hN, ← hc]
      have hp₁ : (T.mulVec w) 0 = s⁻¹*(l⁻¹*(u ⬝ᵥ w)+k⁻¹*(v ⬝ᵥ w)) := by
        simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two, U,W, smul_eq_mul]; ring
      have hp₂ : (T.mulVec w) 1 = t⁻¹*(l⁻¹*(u ⬝ᵥ w)-k⁻¹*(v ⬝ᵥ w)) := by
        simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two, U,W, smul_eq_mul]; ring
      have hcp : l*k/2+l*k*c/2 = l*k*(s*s)/4 := by rw [hs2]; ring
      have hcm : l*k/2-l*k*c/2 = l*k*(t*t)/4 := by rw [ht2]; ring
      rw [hp₁,hp₂,hcp,hcm]
      field_simp
      ring

lemma area_gen (u v : V) (Q : M) (hi : LinearIndependent ℝ ![u,v]) (hQ : Q.PosDef) :
    let m := B Q⁻¹ u v / 2
    let n := Real.sqrt (B Q⁻¹ u u * B Q⁻¹ v v) / 2
    let a := (1-m/n)/2
    volume {p : P | let w : V := ![p.1,p.2]; |(u ⬝ᵥ w)*(v ⬝ᵥ w)*(B Q w w)^2| ≤ 1} = ENNReal.ofReal
      (ProbabilityTheory.beta (1/2) (2/3) * (2*n) ^ (-(1/3):ℝ) * (hypergeometricTerm a + hypergeometricTerm (1-a)) / sqrt Q.det) := by
  intro m n a
  obtain ⟨T,hd,hn,hT⟩ := gram_region u v Q hi hQ
  change |m| < n at hn
  have hn₀ : 0 < n := (abs_nonneg m).trans_lt hn
  have hk : 0 < 2*n := by positivity
  have ha : a ∈ Ioo 0 1 := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hn
    have h₃ := (div_lt_one hn₀).2 h₂
    have h₄ := (lt_div_iff₀ hn₀).2 (by linarith : -1*n < m)
    exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hA : 2*n*(1-a) = n+m := by dsimp [a]; field_simp; ring
  have hB : 2*n*a = n-m := by dsimp [a]; field_simp
  have he : {p : P | let w : V := ![p.1,p.2]; |(u ⬝ᵥ w)*(v ⬝ᵥ w)*(B Q w w)^2| ≤ 1} =
      (ml T) ⁻¹' region a (2*n) := by
    ext p
    obtain ⟨h₁,h₂⟩ := hT ![p.1,p.2]
    change (u ⬝ᵥ ![p.1,p.2]) * (v ⬝ᵥ ![p.1,p.2]) = (n+m)*_ - (n-m)*_ at h₂
    simp only [mem_ofPred_eq, mem_preimage, region, ml_apply, h₁, h₂]
    rw [← hA, ← hB]
    ring_nf
  rw [he, ml_volume (abs_pos.mp (hd ▸ sqrt_pos.mpr hQ.det_pos)) _ (mregion _ _), hd, area_norm a (2*n) ha hk]
  exact (ENNReal.ofReal_div_of_pos (sqrt_pos.mpr hQ.det_pos)).symm

lemma area_ex :
    volume {p : P | |p.2 * (p.1 + 7 * p.2) * (p.1 ^ 2 + p.1 * p.2 + 7 * p.2 ^ 2) ^ 2| ≤ 1} =
      ENNReal.ofReal (ProbabilityTheory.beta (1 / 2) (2 / 3) * Real.rpow (28 / 27) (-(1 / 3)) *
        (hypergeometricTerm (1 / 28) + hypergeometricTerm (27 / 28)) / Real.sqrt (27 / 4)) := by
  let Q : M := !![1,1/2;1/2,7]
  let R : M := !![28/27,-2/27;-2/27,4/27]
  let u : V := ![0,1]
  let v : V := ![1,7]
  have hi : LinearIndependent ℝ ![u,v] := by
    rw [linearIndependent_fin2]
    change v ≠ 0 ∧ ∀ a : ℝ, a • v ≠ u
    constructor
    · intro h; have h' := congrFun h (0:Fin 2); norm_num [v] at h'
    · intro a h
      have h₁ := congrFun h (0:Fin 2)
      have h₂ := congrFun h (1:Fin 2)
      simp [u,v,smul_eq_mul] at h₁ h₂
      linarith
  have hform (w : V) : B Q w w = (w 0)^2 + w 0*w 1 + 7*(w 1)^2 := by
    simp [B,Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hQ : Q.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, conjTranspose_apply]
    · intro w hw
      change 0 < B Q w w
      rw [hform w]
      have he : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
        by_contra! hh
        apply hw
        ext i; fin_cases i
        · exact hh.1
        · exact hh.2
      rcases he with he | he
      · by_cases hz : w 1 = 0
        · simp [hz, sq_pos_of_ne_zero he]
        · nlinarith [sq_nonneg (w 0+w 1/2), sq_pos_of_ne_zero hz]
      · nlinarith [sq_nonneg (w 0+w 1/2), sq_pos_of_ne_zero he]
  have hiR : Q⁻¹ = R := by
    apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q,R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hd : Q.det = 27/4 := by norm_num [Q, Matrix.det_fin_two_of]
  have h₁ : B R u v / 2 = 13/27 := by norm_num [B,R,u,v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h₂ : sqrt (B R u u * B R v v) / 2 = 14/27 := by
    norm_num [B,R,u,v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    try rw [show (784/729:ℝ) = (28/27)^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 28/27)]
  have hE := area_gen u v Q hi hQ
  dsimp only at hE
  rw [hiR,h₁,h₂,hd] at hE
  norm_num at hE
  convert hE using 2
  all_goals first
    | (ext p; simp [hform,u,v])
    | (norm_num [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 27)])

end OMA.Area477

theorem OMA.solution : type_of% @OMA.S_mo_452477.main := by
  exact ⟨OMA.Area477.area_gen, OMA.Area477.area_ex⟩
