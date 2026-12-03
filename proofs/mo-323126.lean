import OMAStatements.S_mo_323126

open OMA.S_mo_323126
open scoped BigOperators ContDiff
namespace CylinderProof

noncomputable abbrev coord (i : Fin 2) : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
noncomputable def rad (p : Plane) : ℝ := p 0 ^ 2 + p 1 ^ 2
noncomputable def a (p : Plane) : ℝ := p 1 - (p 0 ^ 3 - p 0)
noncomputable def b (p : Plane) : ℝ := -p 0
noncomputable def speed (p : Plane) : ℝ := a p ^ 2 + b p ^ 2
noncomputable def met (p : PuncturedPlane) : MetricMatrix := Matrix.diagonal (fun _ => (rad p.val)⁻¹)
noncomputable def len (p : Plane) : ℝ := Real.sqrt (speed p / rad p)
noncomputable def da (p : Plane) : Plane →L[ℝ] ℝ := coord 1 - ((3 * p 0 ^ 2) • coord 0 - coord 0)
noncomputable def db : Plane →L[ℝ] ℝ := -coord 0

theorem op : IsOpen domain := by
  change IsOpen ({0}ᶜ : Set Plane)
  exact isClosed_singleton.isOpen_compl

theorem extend_eq {A : Type} [Zero A] (f : Plane → A) :
    Set.EqOn (inCoordinates (fun q => f q.val)) f domain := by
  intro p hp
  exact Subtype.val_injective.extend_apply (fun q : PuncturedPlane => f q.val) _ ⟨p, hp⟩

theorem dif_ext {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (p : PuncturedPlane) {f : Plane → A} {F : Plane →L[ℝ] A}
    (h : HasFDerivAt f F p.val) :
    fderivWithin ℝ (inCoordinates (fun q => f q.val)) domain p.val = F := by
  exact (h.hasFDerivWithinAt.congr (extend_eq f) (extend_eq f p.property)).fderivWithin
    (op.uniqueDiffWithinAt p.property)

theorem rad_pos (p : PuncturedPlane) : 0 < rad p.val := by
  have hp : p.val ≠ 0 := p.property
  by_contra! h
  apply hp
  unfold rad at h
  have h0 : p.val 0 = 0 := by nlinarith [sq_nonneg (p.val 0), sq_nonneg (p.val 1)]
  have h1 : p.val 1 = 0 := by nlinarith [sq_nonneg (p.val 0), sq_nonneg (p.val 1)]
  ext i
  fin_cases i <;> simp_all

theorem speed_pos (p : PuncturedPlane) : 0 < speed p.val := by
  by_contra! h
  unfold speed at h
  have h0 : a p.val = 0 := by nlinarith [sq_nonneg (a p.val), sq_nonneg (b p.val)]
  have h1 : b p.val = 0 := by nlinarith [sq_nonneg (a p.val), sq_nonneg (b p.val)]
  have hx : p.val 0 = 0 := neg_eq_zero.mp h1
  have hy : p.val 1 = 0 := by simpa [a, hx] using h0
  have := rad_pos p
  simp [rad, hx, hy] at this

@[simp] theorem coord_apply (i : Fin 2) (p : Plane) : coord i p = p i := rfl
theorem ha (p : Plane) : HasFDerivAt a (da p) p := by
  have h := (coord 1).hasFDerivAt.sub (((coord 0).hasFDerivAt (x := p)).pow 3 |>.sub (coord 0).hasFDerivAt)
  have he : da p = coord 1 - ((3 • (coord 0) p ^ (3 - 1)) • coord 0 - coord 0) := by
    norm_num [da, nsmul_eq_mul]
  rw [he]
  exact h

theorem hb (p : Plane) : HasFDerivAt b db p := (coord 0).hasFDerivAt.neg
theorem cd_rad : ContDiff ℝ ∞ rad := ((coord 0).contDiff.pow 2).add ((coord 1).contDiff.pow 2)
theorem cd_a : ContDiff ℝ ∞ a := (coord 1).contDiff.sub (((coord 0).contDiff.pow 3).sub (coord 0).contDiff)
theorem cd_b : ContDiff ℝ ∞ b := (coord 0).contDiff.neg
theorem cd_len (p : PuncturedPlane) : ContDiffAt ℝ ∞ len p.val := by
  apply ContDiffAt.sqrt
  · exact ((cd_a.pow 2).add (cd_b.pow 2)).contDiffAt.div cd_rad.contDiffAt (rad_pos p).ne'
  · exact (div_pos (speed_pos p) (rad_pos p)).ne'

theorem len_pos (p : PuncturedPlane) : 0 < len p.val := Real.sqrt_pos.2 (div_pos (speed_pos p) (rad_pos p))
theorem len_sq (p : PuncturedPlane) : len p.val ^ 2 = speed p.val / rad p.val :=
  Real.sq_sqrt (div_pos (speed_pos p) (rad_pos p)).le

theorem pair_met (p : PuncturedPlane) (v w : Plane) :
    metricPair (met p) v w = (v 0 * w 0 + v 1 * w 1) / rad p.val := by
  simp [metricPair, met, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]
  ring

theorem len_met (p : PuncturedPlane) (v : Plane) :
    metricLength (met p) v = Real.sqrt ((v 0 ^ 2 + v 1 ^ 2) / rad p.val) := by
  unfold metricLength
  rw [pair_met]
  simp only [pow_two]

@[simp] theorem vp0 (p : PuncturedPlane) : vanDerPol p 0 = a p.val := rfl
@[simp] theorem vp1 (p : PuncturedPlane) : vanDerPol p 1 = b p.val := rfl

theorem len_vp (p : PuncturedPlane) : metricLength (met p) (vanDerPol p) = len p.val := by
  simp [len_met, len, speed]

theorem sq_tan (p : PuncturedPlane) : unitTangent met p 0 ^ 2 + unitTangent met p 1 ^ 2 = rad p.val := by
  have hl := len_sq p
  have hr := (rad_pos p).ne'
  have hL := (len_pos p).ne'
  unfold speed at hl
  simp [unitTangent, len_vp, PiLp.smul_apply]
  field_simp
  linear_combination -(eq_div_iff hr).mp hl

theorem normal (p : PuncturedPlane) :
    unitNormal (met p) (unitTangent met p) = WithLp.toLp 2 ![-unitTangent met p 1, unitTangent met p 0] := by
  let t := unitTangent met p
  let w : Plane := WithLp.toLp 2 ![-((rad p.val)⁻¹ * t 1), (rad p.val)⁻¹ * t 0]
  change (metricLength (met p) _)⁻¹ • _ = _
  simp only [met, Matrix.mulVec_diagonal]
  change (metricLength (met p) w)⁻¹ • w = _
  have h : metricLength (met p) w = (rad p.val)⁻¹ := by
    rw [len_met]
    have he : (w 0 ^ 2 + w 1 ^ 2) / rad p.val = ((rad p.val)⁻¹)^2 := by
      change ((-((rad p.val)⁻¹ * t 1))^2 + ((rad p.val)⁻¹ * t 0)^2) / rad p.val = _
      rw [neg_sq, mul_pow, mul_pow, ←mul_add, add_comm (t 1 ^ 2), sq_tan p]
      exact mul_div_cancel_right₀ _ (rad_pos p).ne'
    rw [he, Real.sqrt_sq (inv_nonneg.mpr (rad_pos p).le)]
  rw [h]
  ext i
  fin_cases i <;> simp [w, PiLp.smul_apply, t] <;> field_simp [(rad_pos p).ne']

theorem pm (p : PuncturedPlane) (i j k : Fin 2) :
    partialMetric met p i j k = if j = k then -(2 * p.val i) / (rad p.val)^2 else 0 := by
  by_cases hjk : j = k
  · subst k
    unfold partialMetric
    simp only [met, Matrix.diagonal_apply_eq, ↓reduceIte]
    have hr : HasFDerivAt rad ((2 * p.val 0) • coord 0 + (2 * p.val 1) • coord 1) p.val := by
      have h := (((coord 0).hasFDerivAt (x := p.val)).pow 2 |>.add ((coord 1).hasFDerivAt.pow 2))
      change HasFDerivAt rad _ p.val at h
      simpa using h
    have hd := (hasFDerivAt_inv (rad_pos p).ne').comp p.val hr
    rw [dif_ext p (f := fun q => (rad q)⁻¹) hd]
    fin_cases i <;> norm_num [PiLp.single_apply, ContinuousLinearMap.toSpanSingleton_apply] <;> ring
  · unfold partialMetric
    simp only [met, Matrix.diagonal_apply_ne _ hjk, if_neg hjk]
    rw [dif_ext p (hasFDerivAt_const (c := (0 : ℝ)) (x := p.val))]
    rfl

theorem met_inv (p : PuncturedPlane) : (met p)⁻¹ = Matrix.diagonal (fun _ => rad p.val) := by
  apply Matrix.inv_eq_left_inv
  rw [met, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  simpa using mul_inv_cancel₀ (rad_pos p).ne'

theorem chr (p : PuncturedPlane) (v : Plane) (k : Fin 2) :
    (∑ i : Fin 2, ∑ j : Fin 2, christoffel met p k i j * v i * v j) =
      ((v 0 ^ 2 + v 1 ^ 2) * p.val k - 2 * (p.val 0 * v 0 + p.val 1 * v 1) * v k) / rad p.val := by
  have h := (rad_pos p).ne'
  fin_cases k
  · change _ = ((v 0 ^ 2 + v 1 ^ 2) * p.val 0 - 2 * (p.val 0 * v 0 + p.val 1 * v 1) * v 0) / rad p.val
    norm_num [christoffel, met_inv, pm, Fin.sum_univ_two, Matrix.diagonal_apply]
    field_simp
    ring
  · change _ = ((v 0 ^ 2 + v 1 ^ 2) * p.val 1 - 2 * (p.val 0 * v 0 + p.val 1 * v 1) * v 1) / rad p.val
    norm_num [christoffel, met_inv, pm, Fin.sum_univ_two, Matrix.diagonal_apply]
    field_simp
    ring

noncomputable def tn (p : Plane) : Plane := (len p)⁻¹ • WithLp.toLp 2 ![a p, b p]
noncomputable def pairMaps (A B : Plane →L[ℝ] ℝ) : Plane →L[ℝ] Plane :=
  A.smulRight (EuclideanSpace.single 0 1) + B.smulRight (EuclideanSpace.single 1 1)

@[simp] theorem pairMaps0 (A B : Plane →L[ℝ] ℝ) (v : Plane) : pairMaps A B v 0 = A v := by
  norm_num [pairMaps, PiLp.single_apply, PiLp.smul_apply]
@[simp] theorem pairMaps1 (A B : Plane →L[ℝ] ℝ) (v : Plane) : pairMaps A B v 1 = B v := by
  norm_num [pairMaps, PiLp.single_apply, PiLp.smul_apply]

theorem deriv_tan (p : PuncturedPlane) :
    ∃ B : Plane →L[ℝ] ℝ, ∀ v : Plane,
      (fderivWithin ℝ (inCoordinates (unitTangent met)) domain p.val v) 0 =
        B v * a p.val + (len p.val)⁻¹ * da p.val v ∧
      (fderivWithin ℝ (inCoordinates (unitTangent met)) domain p.val v) 1 =
        B v * b p.val + (len p.val)⁻¹ * db v := by
  let f : Plane → ℝ := fun q => (len q)⁻¹
  have hf : DifferentiableAt ℝ f p.val := ((cd_len p).inv (len_pos p).ne').differentiableAt (by simp)
  let B := fderiv ℝ f p.val
  let B0 := f p.val • da p.val + (a p.val) • B
  let B1 := f p.val • db + (b p.val) • B
  have hd : HasFDerivAt tn (pairMaps B0 B1) p.val := by
    rw [← hasFDerivWithinAt_univ]
    apply hasFDerivWithinAt_euclidean.mpr
    intro i
    fin_cases i
    · have he : (coord 0).comp (pairMaps B0 B1) = B0 := by ext v; simp
      change HasFDerivWithinAt (fun q => f q * a q) ((coord 0).comp (pairMaps B0 B1)) Set.univ p.val
      rw [he]
      exact (hf.hasFDerivAt.mul (ha p.val)).hasFDerivWithinAt
    · have he : (coord 1).comp (pairMaps B0 B1) = B1 := by ext v; simp
      change HasFDerivWithinAt (fun q => f q * b q) ((coord 1).comp (pairMaps B0 B1)) Set.univ p.val
      rw [he]
      exact (hf.hasFDerivAt.mul (hb p.val)).hasFDerivWithinAt
  have ht : unitTangent met = fun q => tn q.val := by
    funext q
    rw [unitTangent, len_vp]
    rfl
  rw [ht, dif_ext p hd]
  exact ⟨B, fun v => by simp [B0, B1, f, mul_comm, add_comm]⟩

theorem curv (p : PuncturedPlane) :
    signedGeodesicCurvature met p * metricLength (met p) (vanDerPol p) =
    (a p.val * db (vanDerPol p) - b p.val * da p.val (vanDerPol p)) / speed p.val -
      (p.val 0 * vanDerPol p 1 - p.val 1 * vanDerPol p 0) / rad p.val := by
  obtain ⟨B, hB⟩ := deriv_tan p
  let t := unitTangent met p
  let Dt := fderivWithin ℝ (inCoordinates (unitTangent met)) domain p.val
  obtain ⟨h0,h1⟩ := hB t
  have hT : t = (len p.val)⁻¹ • vanDerPol p := by simp [t, unitTangent, len_vp]
  have ht0 : t 0 = (len p.val)⁻¹ * a p.val := by rw [hT]; simp [PiLp.smul_apply]
  have ht1 : t 1 = (len p.val)⁻¹ * b p.val := by rw [hT]; simp [PiLp.smul_apply]
  unfold signedGeodesicCurvature
  change metricPair (met p) _ (unitNormal (met p) (unitTangent met p)) * _ = _
  rw [normal, pair_met, len_vp]
  change (((Dt t) 0 + (∑ i : Fin 2, ∑ j : Fin 2, christoffel met p 0 i j * t i * t j)) * (-t 1) +
    ((Dt t) 1 + (∑ i : Fin 2, ∑ j : Fin 2, christoffel met p 1 i j * t i * t j)) * t 0) / rad p.val * len p.val = _
  change (Dt t) 0 = _ at h0
  change (Dt t) 1 = _ at h1
  rw [chr, chr, show t 0 ^ 2 + t 1 ^ 2 = rad p.val from sq_tan p, h0, h1]
  have hda : da p.val t = (len p.val)⁻¹ * da p.val (vanDerPol p) := by rw [hT]; simp
  have hdb : db t = (len p.val)⁻¹ * db (vanDerPol p) := by rw [hT]; simp
  rw [hda, hdb, ht0, ht1, vp0, vp1]
  have hr := (rad_pos p).ne'
  have hl := (len_pos p).ne'
  have he : rad p.val * len p.val ^ 2 = speed p.val := by
    rw [mul_comm]
    exact (eq_div_iff hr).mp (len_sq p)
  rw [← he]
  field_simp
  ring

noncomputable def cone (p : Plane) : ℂ := Complex.ofReal (a p) + Complex.I * Complex.ofReal (b p)
noncomputable def ctwo (p : Plane) : ℂ := Complex.ofReal (p 1) + Complex.I * Complex.ofReal (p 0)
noncomputable def zz (p : Plane) : ℂ := cone p * ctwo p
noncomputable def angle (p : Plane) : ℝ := (Complex.log (zz p)).im

@[simp] theorem cone_re (p : Plane) : (cone p).re = a p := by simp [cone, Complex.mul_re]
@[simp] theorem cone_im (p : Plane) : (cone p).im = b p := by simp [cone, Complex.mul_im]
@[simp] theorem ctwo_re (p : Plane) : (ctwo p).re = p 1 := by simp [ctwo, Complex.mul_re]
@[simp] theorem ctwo_im (p : Plane) : (ctwo p).im = p 0 := by simp [ctwo, Complex.mul_im]

theorem slit (p : Plane) (hp : 0 < rad p) : zz p ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : (zz p).im = 0
  · left
    have he : (zz p).im = p 0 * (p 0 * (1 - p 0 ^ 2)) := by
      simp [zz, Complex.mul_im, a, b]
      ring
    have hh : p 0 ^ 3 - p 0 = 0 := by
      rw [he] at h
      rcases mul_eq_zero.mp h with hz | hz
      · simp [hz]
      rcases mul_eq_zero.mp hz with hz | hz
      · simp [hz]
      nlinarith [congrArg (fun r : ℝ => r * p 0) hz]
    simpa [zz, Complex.mul_re, a, b, hh, rad, pow_two, add_comm] using hp
  · exact Or.inr h

theorem cd_angle (p : Plane) (hp : 0 < rad p) : ContDiffAt ℝ ∞ angle p := by
  have hi : ContDiff ℝ ∞ (fun _ : Plane => Complex.I) := contDiff_const
  have h1 : ContDiff ℝ ∞ cone := (Complex.ofRealCLM.contDiff.comp cd_a).add (hi.mul (Complex.ofRealCLM.contDiff.comp cd_b))
  have h2 : ContDiff ℝ ∞ ctwo := (Complex.ofRealCLM.contDiff.comp (coord 1).contDiff).add (hi.mul (Complex.ofRealCLM.contDiff.comp (coord 0).contDiff))
  exact Complex.imCLM.contDiff.contDiffAt.comp p
    (((Complex.contDiffAt_log (slit p hp)).restrict_scalars ℝ).comp p (h1.mul h2).contDiffAt)

noncomputable def dc (A B : Plane →L[ℝ] ℝ) : Plane →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp A + Complex.I • Complex.ofRealCLM.comp B

theorem dcone (p : Plane) : HasFDerivAt cone (dc (da p) db) p := by
  exact (Complex.ofRealCLM.hasFDerivAt.comp p (ha p)).add
    ((Complex.ofRealCLM.hasFDerivAt.comp p (hb p)).const_mul Complex.I)

theorem dctwo (p : Plane) : HasFDerivAt ctwo (dc (coord 1) (coord 0)) p := by
  exact (Complex.ofRealCLM.hasFDerivAt.comp p (coord 1).hasFDerivAt).add
    ((Complex.ofRealCLM.hasFDerivAt.comp p (coord 0).hasFDerivAt).const_mul Complex.I)

@[simp] theorem dc_re (A B : Plane →L[ℝ] ℝ) (v : Plane) : (dc A B v).re = A v := by
  simp [dc, Complex.mul_re]
@[simp] theorem dc_im (A B : Plane →L[ℝ] ℝ) (v : Plane) : (dc A B v).im = B v := by
  simp [dc, Complex.mul_im]

theorem log_prod_alg (z w zD wD : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    (z * w)⁻¹ * (z * wD + w * zD) = z⁻¹ * zD + w⁻¹ * wD := by
  field_simp
  ring

theorem angle_deriv (p : Plane) (hp : 0 < rad p) (hv : 0 < speed p) :
    ∃ D : Plane →L[ℝ] ℝ, HasFDerivAt angle D p ∧ ∀ v : Plane,
      D v = (a p * db v - b p * da p v) / speed p - (p 0 * v 1 - p 1 * v 0) / rad p := by
  have hzz : zz p ≠ 0 := Complex.slitPlane_ne_zero (slit p hp)
  have hz : cone p ≠ 0 := fun h => hzz (by simp [zz, h])
  have hw : ctwo p ≠ 0 := fun h => hzz (by simp [zz, h])
  have hn1 : Complex.normSq (cone p) = speed p := by simp [Complex.normSq_apply, speed, pow_two]
  have hn2 : Complex.normSq (ctwo p) = rad p := by simp [Complex.normSq_apply, rad, pow_two, add_comm]
  have hd := Complex.imCLM.hasFDerivAt.comp p
    ((Complex.hasStrictFDerivAt_log_real (slit p hp)).hasFDerivAt.comp p ((dcone p).mul (dctwo p)))
  refine ⟨_, hd, fun v => ?_⟩
  simp only [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self,
    add_apply, smul_eq_mul, Complex.imCLM_apply, zz]
  rw [log_prod_alg _ _ _ _ hz hw]
  simp [Complex.mul_im, hn1, hn2]
  field_simp [hp.ne', hv.ne']
  ring

end CylinderProof

open CylinderProof

theorem OMA.solution : type_of% @OMA.S_mo_323126.main := by
  refine ⟨met, ?_, ?_, fun p => angle p.val, ?_, ?_⟩
  · intro i j
    let F : Plane → ℝ := fun p => if i = j then (rad p)⁻¹ else 0
    have hf : ContDiffOn ℝ ∞ F domain := by
      by_cases h : i = j
      · simp only [F, h, if_true]
        exact cd_rad.contDiffOn.inv (fun p hp => (rad_pos ⟨p, hp⟩).ne')
      · simpa [F, h] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Plane => (0 : ℝ)) domain)
    apply hf.congr
    intro p hp
    simpa only [met, Matrix.diagonal_apply, F] using (extend_eq F hp)
  · intro p
    exact Matrix.PosDef.diagonal (fun _ => inv_pos.mpr (rad_pos p))
  · apply ContDiffOn.congr _ (extend_eq angle)
    intro p hp
    exact (cd_angle p (rad_pos ⟨p, hp⟩)).contDiffWithinAt
  · intro p
    obtain ⟨D, hd, he⟩ := angle_deriv p.val (rad_pos p) (speed_pos p)
    rw [dif_ext p hd, he, curv p]