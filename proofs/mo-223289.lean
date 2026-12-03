import OMAStatements.S_mo_223289

open MeasureTheory Set intervalIntegral Real
open OMA.S_mo_223289
namespace OMA.DiskProof

abbrev E := EuclideanSpace ℝ (Fin 2)

lemma capIntegral (r t : ℝ) (hr : 0 < r) (ht : 0 ≤ t) (htr : t ≤ r) :
    (∫ x in t..r, 2 * sqrt (r ^ 2 - x ^ 2)) =
      r ^ 2 * arccos (t / r) - t * sqrt (r ^ 2 - t ^ 2) := by
  let F : ℝ → ℝ := fun x => x * sqrt (r ^ 2 - x ^ 2) - r ^ 2 * arccos (x / r)
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hD : ∀ x ∈ Ioo t r, HasDerivAt F (2 * sqrt (r ^ 2 - x ^ 2)) x := by
    rintro x ⟨hx, hxr⟩
    have hx0 : 0 < x := ht.trans_lt hx
    have hq : 0 < r ^ 2 - x ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hxr)
    have hq' : 0 < sqrt (r ^ 2 - x ^ 2) := sqrt_pos.2 hq
    have hs : 1 - (x / r) ^ 2 = (r ^ 2 - x ^ 2) / r ^ 2 := by field_simp
    have hs' : sqrt (1 - (x / r) ^ 2) = sqrt (r ^ 2 - x ^ 2) / r := by
      rw [hs, sqrt_div hq.le, sqrt_sq hr.le]
    have ha := (hasDerivAt_arccos (x := x / r) (by have := div_pos hx0 hr; linarith)
      (ne_of_lt ((div_lt_one hr).2 hxr))).comp x ((hasDerivAt_id x).div_const r)
    have hb := (hasDerivAt_id x).mul ((((hasDerivAt_id x).pow 2).const_sub (r ^ 2)).sqrt hq.ne')
    convert hb.sub (ha.const_mul (r ^ 2)) using 1 <;> try rfl
    change 2 * sqrt (r ^ 2 - x ^ 2) = 1 * sqrt (r ^ 2 - x ^ 2) + x * (-(2 * x ^ 1 * 1) / (2 * sqrt (r ^ 2 - x ^ 2))) - r ^ 2 * (-(1 / sqrt (1 - (x / r) ^ 2)) * (1 / r))
    rw [hs']
    field_simp [hr.ne', hq'.ne']
    nlinarith [sq_sqrt hq.le]
  have hI : IntervalIntegrable (fun x : ℝ => 2 * sqrt (r ^ 2 - x ^ 2)) volume t r :=
    (show Continuous (fun x : ℝ => 2 * sqrt (r ^ 2 - x ^ 2)) by fun_prop).intervalIntegrable _ _
  rw [integral_eq_sub_of_hasDerivAt_of_le htr hc.continuousOn hD hI]
  simp [F, hr.ne']

lemma capNonneg (r t : ℝ) (hr : 0 < r) (ht : 0 ≤ t) (htr : t ≤ r) :
    0 ≤ r ^ 2 * arccos (t / r) - t * sqrt (r ^ 2 - t ^ 2) := by
  rw [← capIntegral r t hr ht htr, integral_of_le htr]
  exact integral_nonneg (fun _ => by positivity)

noncomputable def cap (r t : ℝ) : Set ℂ := Metric.ball 0 r ∩ {z | t ≤ z.re}

lemma capArea (r t : ℝ) (hr : 0 < r) (ht : 0 ≤ t) (htr : t ≤ r) :
    volume (cap r t) = ENNReal.ofReal (r ^ 2 * arccos (t / r) - t * sqrt (r ^ 2 - t ^ 2)) := by
  let D : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < r ^ 2 ∧ t ≤ p.1}
  have hD : MeasurableSet D := (measurableSet_lt (show Measurable (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) by fun_prop) measurable_const).inter
    (measurableSet_le measurable_const measurable_fst)
  have hp : Complex.measurableEquivRealProd ⁻¹' D = cap r t := by
    ext z
    simp only [D, cap, mem_preimage, Complex.measurableEquivRealProd_apply, mem_ofPred_eq,
      mem_inter_iff, Metric.mem_ball, dist_zero_right]
    have h := sq_sqrt (show 0 ≤ z.re ^ 2 + z.im ^ 2 by positivity)
    rw [← Complex.norm_eq_sqrt_sq_add_sq] at h
    refine and_congr_left' ?_
    constructor <;> intro H <;> nlinarith [norm_nonneg z]
  rw [← hp, Complex.volume_preserving_equiv_real_prod.measure_preimage hD.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hD, ← capIntegral r t hr ht htr,
    integral_of_le htr, ← integral_Ico_eq_integral_Ioc]
  have hI : IntegrableOn (fun x : ℝ => 2 * sqrt (r ^ 2 - x ^ 2)) (Ico t r) :=
    (show Continuous (fun x : ℝ => 2 * sqrt (r ^ 2 - x ^ 2)) by fun_prop).integrableOn_Icc.mono_set Ico_subset_Icc_self
  rw [ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall (fun _ => by positivity)),
    ← lintegral_indicator measurableSet_Ico]
  apply lintegral_congr
  intro x
  change volume {y : ℝ | (x, y) ∈ D} = _
  by_cases hx : x ∈ Ico t r
  · have hx0 := ht.trans hx.1
    have hq : 0 < r ^ 2 - x ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < r + x by linarith)]
    have he : {y : ℝ | (x, y) ∈ D} = Ioo (-sqrt (r ^ 2 - x ^ 2)) (sqrt (r ^ 2 - x ^ 2)) := by
      ext y
      simp only [D, mem_ofPred_eq, mem_Ioo, hx.1, and_true]
      have hsq := sq_sqrt hq.le
      have hsn := sqrt_nonneg (r ^ 2 - x ^ 2)
      constructor
      · intro H
        constructor <;> nlinarith
      · intro H
        nlinarith [mul_pos (sub_pos.mpr H.2) (show 0 < sqrt (r ^ 2 - x ^ 2) + y by linarith)]
    rw [he, Real.volume_Ioo, indicator_of_mem hx]
    congr 1
    ring
  · rw [indicator_of_notMem hx]
    suffices {y : ℝ | (x, y) ∈ D} = ∅ by rw [this, measure_empty]
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    change x ^ 2 + y ^ 2 < r ^ 2 ∧ t ≤ x at hy
    apply hx
    exact ⟨hy.2, by nlinarith [ht.trans hy.2, sq_nonneg y]⟩

lemma overlapExpr (r s : ℝ) (hs : 0 ≤ s) (hsr : s ≤ 2 * r) :
    diskOverlap r s = 2 * (r ^ 2 * arccos ((s / 2) / r) - (s / 2) * sqrt (r ^ 2 - (s / 2) ^ 2)) := by
  unfold diskOverlap
  rw [if_pos ⟨hs, hsr⟩]
  have ht' : s / (2 * r) = (s / 2) / r := by ring
  have hsq : 4 * r ^ 2 - s ^ 2 = 4 * (r ^ 2 - (s / 2) ^ 2) := by ring
  rw [ht', hsq, sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show sqrt 4 = 2 by norm_num]
  ring

lemma overlapNonneg (r : ℝ) (hr : 0 < r) (s : ℝ) (hs : 0 ≤ s) : 0 ≤ diskOverlap r s := by
  by_cases h : s ≤ 2 * r
  · rw [overlapExpr r s hs h]
    exact mul_nonneg (by norm_num) (capNonneg r (s/2) hr (by positivity) (by linarith))
  · simp [diskOverlap, h]

lemma overlapAxis (r s : ℝ) (hr : 0 < r) (hs : 0 ≤ s) :
    volume (Metric.ball (0 : ℂ) r ∩ Metric.ball (s : ℂ) r) = ENNReal.ofReal (diskOverlap r s) := by
  by_cases hsr : s ≤ 2 * r
  · let t := s / 2
    let C := cap r t
    let f : ℂ → ℂ := fun z => (s : ℂ) - z
    let D := f ⁻¹' C
    have hC : MeasurableSet C := Metric.isOpen_ball.measurableSet.inter
      (measurableSet_le measurable_const Complex.continuous_re.measurable)
    have hf : MeasurePreserving f volume volume := by
      have H := (measurePreserving_add_left (volume : Measure ℂ) (s : ℂ)).comp
        (Measure.measurePreserving_neg (volume : Measure ℂ))
      simpa [f, Function.comp_def, sub_eq_add_neg] using H
    have hD : MeasurableSet D := hf.measurable hC
    have hE : Metric.ball (0 : ℂ) r ∩ Metric.ball (s : ℂ) r = C ∪ D := by
      ext z
      have h₁ := Complex.sq_norm z
      have h₂ := Complex.sq_norm ((s : ℂ) - z)
      rw [Complex.normSq_apply] at h₁ h₂
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub] at h₂
      have H : ‖z‖ < r ↔ ‖z‖ ^ 2 < r ^ 2 := by
        constructor <;> intro hx <;> nlinarith [norm_nonneg z]
      have H' : ‖(s : ℂ) - z‖ < r ↔ ‖(s : ℂ) - z‖ ^ 2 < r ^ 2 := by
        constructor <;> intro hx <;> nlinarith [norm_nonneg ((s : ℂ) - z)]
      simp only [C, D, f, cap, mem_union, mem_inter_iff, mem_preimage, mem_ofPred_eq,
        Metric.mem_ball, dist_eq_norm, sub_zero, Complex.sub_re, Complex.ofReal_re]
      rw [norm_sub_rev z (s : ℂ), H, H', h₁, h₂]
      change _ ↔ _ ∧ s / 2 ≤ z.re ∨ _ ∧ s / 2 ≤ s - z.re
      constructor
      · rintro ⟨h₃, h₄⟩
        rcases le_total (s / 2) z.re with h | h
        · exact Or.inl ⟨h₃, h⟩
        · exact Or.inr ⟨h₄, by linarith⟩
      · rintro (⟨h₃, h⟩ | ⟨h₄, h⟩)
        · exact ⟨h₃, by nlinarith [mul_nonneg hs (show 0 ≤ 2 * z.re - s by linarith)]⟩
        · exact ⟨by nlinarith [mul_nonneg hs (show 0 ≤ s - 2 * z.re by linarith)], h₄⟩
    have hline : volume {z : ℂ | z.re = t} = 0 := by
      let B := ({t} : Set ℝ) ×ˢ (univ : Set ℝ)
      have hB : MeasurableSet B := (measurableSet_singleton t).prod MeasurableSet.univ
      have hp : Complex.measurableEquivRealProd ⁻¹' B = {z : ℂ | z.re = t} := by
        ext z
        simp [B]
      rw [← hp, Complex.volume_preserving_equiv_real_prod.measure_preimage hB.nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod]
      simp
    have hcd : AEDisjoint volume C D := by
      change volume (C ∩ D) = 0
      refine measure_mono_null (fun z hz => ?_) hline
      have h₁ : t ≤ z.re := hz.1.2
      have h₂ : t ≤ (f z).re := hz.2.2
      simp only [f, Complex.sub_re, Complex.ofReal_re] at h₂
      change z.re = t
      dsimp [t] at *
      linarith
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have htr : t ≤ r := by dsimp [t]; linarith
    have hn := capNonneg r t hr ht htr
    rw [hE, measure_union₀ hD.nullMeasurableSet hcd]
    change volume (cap r t) + volume (f ⁻¹' C) = _
    rw [hf.measure_preimage hC.nullMeasurableSet]
    change volume (cap r t) + volume (cap r t) = _
    rw [capArea r t hr ht htr, ← ENNReal.ofReal_add hn hn, overlapExpr r s hs hsr]
    congr 1
    change _ = 2 * (r ^ 2 * arccos (t / r) - t * sqrt (r ^ 2 - t ^ 2))
    ring
  · have he : Metric.ball (0 : ℂ) r ∩ Metric.ball (s : ℂ) r = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
      have H := dist_triangle (0 : ℂ) z (s : ℂ)
      have H' : dist (0 : ℂ) (s : ℂ) = s := by
        rw [dist_comm, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
      rw [H', dist_comm (0 : ℂ) z] at H
      exact hsr (by linarith [Metric.mem_ball.mp hz.1, Metric.mem_ball.mp hz.2])
    simp [he, diskOverlap, hsr]

lemma rotate (z : ℂ) : ∃ e : ℂ ≃ₗᵢ[ℝ] ℂ, e z = ((‖z‖ : ℝ) : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨LinearIsometryEquiv.refl ℝ ℂ, by simp [hz]⟩
  let u : Circle := ⟨((‖z‖ : ℝ) : ℂ) / z, by
    change dist (((‖z‖ : ℝ) : ℂ) / z) 0 = 1
    rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]⟩
  refine ⟨rotation u, ?_⟩
  change (((‖z‖ : ℝ) : ℂ) / z) * z = _
  exact div_mul_cancel₀ _ hz

lemma align (v : E) : ∃ e : E ≃ₗᵢ[ℝ] ℂ, e v = ((‖v‖ : ℝ) : ℂ) := by
  let i := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨e, he⟩ := rotate (i v)
  exact ⟨i.trans e, he.trans (congrArg Complex.ofReal (i.norm_map v))⟩

lemma overlap (a b : E) (r : ℝ) (hr : 0 < r) :
    volume (Metric.ball a r ∩ Metric.ball b r) = ENNReal.ofReal (diskOverlap r (dist a b)) := by
  obtain ⟨e, he⟩ := align (b-a)
  let f : E → ℂ := fun z => e (z-a)
  have hmp : MeasurePreserving f volume volume := e.measurePreserving.comp (measurePreserving_sub_right volume a)
  let h := dist a b
  have hh : ‖b - a‖ = h := by rw [← dist_eq_norm, dist_comm]
  have hpre : f ⁻¹' (Metric.ball (0 : ℂ) r ∩ Metric.ball (h : ℂ) r) = Metric.ball a r ∩ Metric.ball b r := by
    ext z
    have h0 : dist (f z) 0 = dist z a := by
      dsimp [f]
      rw [dist_zero_right, e.norm_map, dist_eq_norm]
    have hb : dist (f z) (h : ℂ) = dist z b := by
      rw [← hh, ← he]
      dsimp [f]
      rw [e.dist_map]
      simp [dist_eq_norm]
    simp only [mem_preimage, mem_inter_iff, Metric.mem_ball, h0, hb]
  rw [← hpre, hmp.measure_preimage (Metric.isOpen_ball.measurableSet.inter Metric.isOpen_ball.measurableSet).nullMeasurableSet]
  exact overlapAxis r h hr dist_nonneg

lemma conv (a b : E) (r : ℝ) (S : Set ℝ) (hS : MeasurableSet S) :
    ((volume : Measure E).restrict (Metric.ball a r) |>.prod (volume.restrict (Metric.ball b r)))
      ((fun p : E × E => dist p.1 p.2) ⁻¹' S) =
    ∫⁻ z in (fun z : E => ‖z‖) ⁻¹' S, volume (Metric.ball (a-z) r ∩ Metric.ball b r) := by
  let A := Metric.ball a r
  let B := Metric.ball b r
  let T : Set (E × E) := {p | ‖p.1‖ ∈ S ∧ p.2 + p.1 ∈ A ∧ p.2 ∈ B}
  have hA : MeasurableSet A := Metric.isOpen_ball.measurableSet
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hT : MeasurableSet T := (hS.preimage (by fun_prop)).inter
    ((hA.preimage (by fun_prop)).inter (hB.preimage measurable_snd))
  have H := measurePreserving_sub_prod (volume : Measure E) (volume : Measure E)
  have hpre : (fun p : E × E => (p.1 - p.2, p.2)) ⁻¹' T =
      ((fun p : E × E => dist p.1 p.2) ⁻¹' S) ∩ (A ×ˢ B) := by
    ext p
    simp [T, dist_eq_norm]
  rw [Measure.prod_restrict, Measure.restrict_apply (hS.preimage (by fun_prop)),
    ← hpre, H.measure_preimage hT.nullMeasurableSet, Measure.prod_apply hT,
    ← lintegral_indicator (hS.preimage (by fun_prop))]
  apply lintegral_congr
  intro z
  by_cases hz : ‖z‖ ∈ S
  · rw [indicator_of_mem (show z ∈ (fun x : E => ‖x‖) ⁻¹' S from hz)]
    congr 1
    ext y
    change (‖z‖ ∈ S ∧ y + z ∈ A ∧ y ∈ B) ↔ _
    simp only [hz, true_and, A, B, mem_inter_iff, Metric.mem_ball, dist_eq_norm]
    rw [show y + z - a = y - (a - z) by abel]
  · rw [indicator_of_notMem (show z ∉ (fun x : E => ‖x‖) ⁻¹' S from hz)]
    simp [T, hz]

lemma normal (a b : E) (r : ℝ) (hr : 0 < r) :
    (ProbabilityTheory.cond volume (Metric.ball a r)).prod
      (ProbabilityTheory.cond volume (Metric.ball b r)) =
    (ENNReal.ofReal ((Real.pi * r ^ 2) ^ 2))⁻¹ •
      ((volume : Measure E).restrict (Metric.ball a r) |>.prod (volume.restrict (Metric.ball b r))) := by
  have hvol (c : E) : volume (Metric.ball c r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
    rw [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr.le, mul_comm]
  simp only [ProbabilityTheory.cond, hvol]
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← pow_two, ← ENNReal.inv_pow, ← ENNReal.ofReal_pow (by positivity : 0 ≤ Real.pi * r ^ 2)]

noncomputable def L (r : ℝ) (s : ℝ) : ℝ :=
  let t := min s (2 * r)
  2 * r ^ 2 * arccos (t / (2 * r)) - (t / 2) * sqrt (4 * r ^ 2 - t ^ 2)

lemma contL (r : ℝ) : Continuous (L r) := by
  unfold L
  fun_prop

lemma eqL (r s : ℝ) (hr : 0 < r) (hs : 0 ≤ s) : diskOverlap r s = L r s := by
  by_cases h : s ≤ 2 * r
  · simp [diskOverlap, L, hs, h]
  · have H : 2 * r ≠ 0 := by positivity
    simp [diskOverlap, L, h, min_eq_right (le_of_not_ge h), H, show 4 * r ^ 2 - (2 * r) ^ 2 = 0 by ring]

noncomputable def A (r h : ℝ) (p : ℝ × ℝ) : ℝ :=
  L r (sqrt (p.1 ^ 2 + h ^ 2 - 2 * p.1 * h * cos p.2))

lemma contA (r h : ℝ) : Continuous (A r h) := (contL r).comp (by fun_prop)

lemma polarNorm (x θ : ℝ) (hx : 0 ≤ x) :
    ‖Complex.measurableEquivRealProd.symm (polarCoord.symm (x, θ))‖ = x := by
  rw [polarCoord_symm_apply, Complex.measurableEquivRealProd_symm_apply,
    Complex.norm_eq_sqrt_sq_add_sq]
  change sqrt ((x * cos θ) ^ 2 + (x * sin θ) ^ 2) = x
  rw [show (x * cos θ) ^ 2 + (x * sin θ) ^ 2 = x ^ 2 by
    nlinarith [congrArg (fun t : ℝ => x ^ 2 * t) (cos_sq_add_sin_sq θ)], sqrt_sq hx]

lemma polarDist (x θ h : ℝ) :
    ‖Complex.measurableEquivRealProd.symm (polarCoord.symm (x, θ)) - (h : ℂ)‖ =
      sqrt (x ^ 2 + h ^ 2 - 2 * x * h * cos θ) := by
  rw [polarCoord_symm_apply, Complex.measurableEquivRealProd_symm_apply,
    Complex.norm_eq_sqrt_sq_add_sq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  congr 1
  nlinarith [congrArg (fun t : ℝ => x ^ 2 * t) (cos_sq_add_sin_sq θ)]

lemma angle (r h x : ℝ) (hr : 0 < r) (hx : 0 < x) :
    (ENNReal.ofReal ((Real.pi * r ^ 2) ^ 2))⁻¹ *
      (∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal x * ENNReal.ofReal (A r h (x,θ))) =
    distanceDensity r h x := by
  let f : ℝ → ℝ := fun θ => A r h (x, θ)
  have hc : Continuous f := (contA r h).comp (by fun_prop)
  have hnn : ∀ θ, 0 ≤ f θ := by
    intro θ
    dsimp [f, A]
    rw [← eqL _ _ hr (sqrt_nonneg _)]
    exact overlapNonneg r hr _ (sqrt_nonneg _)
  have hp : Function.Periodic f (2*Real.pi) := by
    intro θ
    simp [f, A, cos_add_two_pi]
  have hi : IntegrableOn f (Ioo (-Real.pi) Real.pi) := hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  change _ * (∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal x * ENNReal.ofReal (f θ)) = _
  rw [lintegral_const_mul _ (hc.measurable.ennreal_ofReal),
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnn),
    ← ENNReal.ofReal_mul hx.le, ← integral_Ioc_eq_integral_Ioo, ← integral_of_le (by linarith [pi_pos] : -Real.pi ≤ Real.pi)]
  have hp' := hp.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2*Real.pi = Real.pi by ring, zero_add] at hp'
  rw [hp']
  have hf : (∫ θ in (0:ℝ)..(2*Real.pi), f θ) =
      ∫ θ in (0:ℝ)..(2*Real.pi), diskOverlap r (sqrt (x^2+h^2-2*x*h*cos θ)) := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact (eqL _ _ hr (sqrt_nonneg _)).symm
  rw [hf]
  let C := (Real.pi * r ^ 2) ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  unfold distanceDensity
  rw [if_pos hx, ← ENNReal.ofReal_inv_of_pos hC, ← ENNReal.ofReal_mul (inv_nonneg.mpr hC.le)]
  congr 1
  change _ = (x / C) * _
  ring

lemma radial (v : E) (r : ℝ) (hr : 0 < r) (S : Set ℝ) (hS : MeasurableSet S) :
    (ENNReal.ofReal ((Real.pi * r ^ 2) ^ 2))⁻¹ *
      (∫⁻ z in (fun z : E => ‖z‖) ⁻¹' S, ENNReal.ofReal (L r ‖z-v‖)) =
    ∫⁻ x in S, distanceDensity r ‖v‖ x := by
  obtain ⟨e, he⟩ := align v
  let k := (ENNReal.ofReal ((Real.pi * r ^ 2) ^ 2))⁻¹
  let f : E → ENNReal := ((fun z : E => ‖z‖) ⁻¹' S).indicator
    (fun z => ENNReal.ofReal (L r ‖z-v‖))
  have hf : Measurable f :=
    ((contL r).measurable.comp (by fun_prop)).ennreal_ofReal.indicator (hS.preimage (by fun_prop))
  let c := Complex.measurableEquivRealProd
  let i : ℝ × ℝ → E := fun p => e.symm (c.symm p)
  have hi : MeasurePreserving i volume volume := e.symm.measurePreserving.comp
    (Complex.volume_preserving_equiv_real_prod.symm c)
  let g : ℝ × ℝ → ENNReal := fun p => k * f (i p)
  have hg : Measurable g := measurable_const.mul (hf.comp hi.measurable)
  have hm : Measurable (fun z : E => k * f z) := measurable_const.mul hf
  have hpmeas : Measurable (fun p : ℝ × ℝ => polarCoord.symm p) := by
    simp only [polarCoord_symm_apply]
    fun_prop
  change k * (∫⁻ z in (fun z : E => ‖z‖) ⁻¹' S, ENNReal.ofReal (L r ‖z-v‖)) = _
  rw [← lintegral_indicator (hS.preimage (by fun_prop))]
  change k * (∫⁻ z, f z) = _
  rw [← lintegral_const_mul _ hf, ← hi.lintegral_comp hm]
  change (∫⁻ p, g p) = _
  rw [← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod]
  simp only [smul_eq_mul]
  have hpm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g (polarCoord.symm p)) :=
    measurable_fst.ennreal_ofReal.mul (hg.comp hpmeas)
  rw [setLIntegral_prod _ hpm.aemeasurable, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator hS]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hx]
    have hx' : 0 < x := hx
    have H (θ : ℝ) : ‖i (polarCoord.symm (x,θ))‖ = x := by
      change ‖e.symm (Complex.measurableEquivRealProd.symm (polarCoord.symm (x,θ)))‖ = x
      rw [e.symm.norm_map]
      exact polarNorm x θ hx'.le
    have H' (θ : ℝ) : ‖i (polarCoord.symm (x,θ)) - v‖ =
        sqrt (x ^ 2 + ‖v‖ ^ 2 - 2 * x * ‖v‖ * cos θ) := by
      change ‖e.symm (c.symm (polarCoord.symm (x,θ))) - v‖ = _
      conv_lhs => rw [← e.symm_apply_apply v, ← map_sub, e.symm.norm_map, he]
      exact polarDist x θ ‖v‖
    by_cases hsx : x ∈ S
    · rw [indicator_of_mem hsx, ← angle r ‖v‖ x hr hx']
      have hm' : Measurable (fun θ : ℝ => ENNReal.ofReal x * ENNReal.ofReal (A r ‖v‖ (x,θ))) :=
        measurable_const.mul (((contA r ‖v‖).comp (by fun_prop)).measurable.ennreal_ofReal)
      rw [← lintegral_const_mul _ hm']
      apply lintegral_congr
      intro θ
      have hs' : i (polarCoord.symm (x,θ)) ∈ (fun z : E => ‖z‖) ⁻¹' S := by
        change ‖i (polarCoord.symm (x,θ))‖ ∈ S
        rwa [H]
      change ENNReal.ofReal x * (k * f (i (polarCoord.symm (x,θ)))) = _
      rw [show f (i (polarCoord.symm (x,θ))) = ENNReal.ofReal (A r ‖v‖ (x,θ)) by
        dsimp only [f]; rw [indicator_of_mem hs', H']; rfl]
      dsimp only [k]
      ac_rfl
    · rw [indicator_of_notMem hsx]
      calc
        _ = ∫⁻ θ in Ioo (-Real.pi) Real.pi, (0 : ENNReal) := by
          apply lintegral_congr
          intro θ
          have hs' : i (polarCoord.symm (x,θ)) ∉ (fun z : E => ‖z‖) ⁻¹' S := by
            change ‖i (polarCoord.symm (x,θ))‖ ∉ S
            rwa [H]
          change ENNReal.ofReal x * (k * f (i (polarCoord.symm (x,θ)))) = 0
          have hf0 : f (i (polarCoord.symm (x,θ))) = 0 := indicator_of_notMem hs' _
          rw [hf0, mul_zero, mul_zero]
        _ = 0 := by simp
  · rw [indicator_of_notMem hx]
    by_cases hsx : x ∈ S
    · rw [indicator_of_mem hsx, distanceDensity, if_neg (show ¬ 0 < x from hx)]
    · rw [indicator_of_notMem hsx]

end OMA.DiskProof

open OMA.DiskProof

theorem OMA.solution : type_of% @OMA.S_mo_223289.main := by
  intro a b r hr
  ext S hS
  rw [Measure.map_apply (by fun_prop) hS, normal a b r hr, Measure.smul_apply,
    conv a b r S hS, withDensity_apply _ hS]
  have h (z : E) : volume (Metric.ball (a-z) r ∩ Metric.ball b r) =
      ENNReal.ofReal (L r ‖z-(a-b)‖) := by
    rw [overlap (a-z) b r hr, dist_eq_norm, eqL _ _ hr (norm_nonneg _)]
    rw [← norm_neg ((a-z)-b)]
    congr 3
    abel
  simp_rw [h, dist_eq_norm]
  exact radial (a-b) r hr S hS