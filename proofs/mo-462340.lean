import OMAStatements.S_mo_462340

open OMA.S_mo_462340 MeasureTheory Set Topology Filter
open scoped ContDiff ENNReal Manifold BigOperators

namespace OMA
universe v
abbrev E := Coord 2
def box (r : ℝ) : Set E := univ.pi (fun _ => Ioo 0 r)
abbrev N (r : ℝ) := ULift.{v} ↥(box r)
def incl {r : ℝ} (x : N r) : E := x.down.val
lemma box_open (r : ℝ) : IsOpen (box r) := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
lemma in_box {r : ℝ} {x : E} (hx : x ∈ box r) (i : Fin 2) : 0 < x i ∧ x i < r := hx i (mem_univ i)
lemma range_incl (r : ℝ) : range (@incl r) = box r := by
  ext z
  exact ⟨fun ⟨x, hx⟩ => hx ▸ x.down.property, fun h => ⟨⟨⟨z,h⟩⟩,rfl⟩⟩
lemma incl_open (r : ℝ) : IsOpenEmbedding (@incl r) :=
  (box_open r).isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding
instance (r : ℝ) : SecondCountableTopology (N r) := (incl_open r).isEmbedding.secondCountableTopology
noncomputable instance (r : ℝ) [Nonempty (N r)] : ChartedSpace E (N r) := (incl_open r).singletonChartedSpace
instance (r : ℝ) [Nonempty (N r)] : IsManifold (𝓘(ℝ, E)) ∞ (N r) where
  compatible := (incl_open r).singleton_hasGroupoid _ |>.compatible
instance (r : ℝ) : MeasurableSpace (N r) := borel _
instance (r : ℝ) : BorelSpace (N r) := ⟨rfl⟩
lemma chart (r : ℝ) [Nonempty (N r)] (x : N r) : chartAt E x = (incl_open r).toOpenPartialHomeomorph incl := rfl
lemma chart_source (r : ℝ) [Nonempty (N r)] (x : N r) : (chartAt E x).source = univ := rfl
lemma chart_target (r : ℝ) [Nonempty (N r)] (x : N r) : (chartAt E x).target = box r := by
  rw [chart, IsOpenEmbedding.toOpenPartialHomeomorph_target, range_incl]
lemma incl_chart (r : ℝ) [Nonempty (N r)] (x : N r) : ⇑(chartAt E x) = incl := rfl
lemma chart_inv {r : ℝ} [Nonempty (N r)] (x : N r) {z : E} (hz : z ∈ box r) : incl ((chartAt E x).symm z) = z := by
  rw [← incl_chart r x]; exact (chartAt E x).right_inv (by rwa [chart_target])
lemma incl_smooth (r : ℝ) [Nonempty (N r)] : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (@incl r) :=
  contMDiff_isOpenEmbedding (incl_open r)
lemma coord_hasDeriv {r : ℝ} [Nonempty (N r)] (x : N r) {z : E} (hz : z ∈ box r) :
    HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E x).symm z (ContinuousLinearMap.id ℝ E) := by
  have ht : z ∈ (chartAt E x).target := by rwa [chart_target]
  refine ⟨(chartAt E x).symm.continuousOn.continuousAt ((chartAt E x).open_target.mem_nhds ht), ?_⟩
  have he : extChartAt (𝓘(ℝ, E)) ((chartAt E x).symm z) = (chartAt E x).extend (𝓘(ℝ, E)) := by rw [extChartAt, chart, chart]
  have hEq : writtenInExtChartAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) z (chartAt E x).symm =ᶠ[𝓝 z] id := by
    filter_upwards [(box_open r).mem_nhds hz] with w hw
    rw [writtenInExtChartAt, he]
    change incl ((chartAt E x).symm w) = w
    exact chart_inv x hw
  change HasFDerivWithinAt _ _ _ z
  exact ((hasFDerivAt_id z).congr_of_eventuallyEq hEq).hasFDerivWithinAt
lemma coord_deriv {r : ℝ} [Nonempty (N r)] (x : N r) {z : E} (hz : z ∈ box r) :
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E x).symm z = ContinuousLinearMap.id ℝ E :=
  (coord_hasDeriv x hz).mfderiv
noncomputable def pr (i : Fin 2) : E →L[ℝ] ℝ := ContinuousLinearMap.proj i
noncomputable def flat {r : ℝ} [Nonempty (N r)] : MetricField 2 (N r) :=
  fun _ => ∑ i : Fin 2, (pr i).smulRight (pr i)
lemma flat_apply {r : ℝ} [Nonempty (N r)] (x : N r) (a b : E) :
    flat x a b = ∑ i : Fin 2, a i * b i := by
  change (∑ i : Fin 2, (pr i).smulRight (pr i)) a b = _
  simp [pr, smul_eq_mul]
lemma flat_coord {r : ℝ} [Nonempty (N r)] (x : N r) {z : E} (hz : z ∈ box r) :
    coordMetric flat x z = (1 : Coefficients 2) := by
  ext i j
  have hD (k : Fin 2) : (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E x).symm z) (Pi.single k 1) = (Pi.single k (1 : ℝ) : E) :=
    congrArg (fun f : E →L[ℝ] E => f (Pi.single k 1)) (coord_deriv x hz)
  change flat ((chartAt E x).symm z) ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E x).symm z) (Pi.single i 1)) ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E x).symm z) (Pi.single j 1)) = _
  have heq := congrArg₂ (fun a b : E => flat ((chartAt E x).symm z) a b) (hD i) (hD j)
  refine heq.trans ((flat_apply _ _ _).trans ?_)
  simp only [Pi.single_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j <;> simp [h]
  · intro b _ hbi
    simp [hbi]
  · simp
lemma flat_smooth {r : ℝ} [Nonempty (N r)] : IsSmoothMetric (flat (r := r)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x a b
    exact (flat_apply x a b).trans ((Finset.sum_congr rfl (fun i _ => mul_comm (a i) (b i))).trans (flat_apply x b a).symm)
  · intro x a ha
    have ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    calc
      0 < ∑ i : Fin 2, a i * a i :=
        Finset.sum_pos' (fun j _ => mul_self_nonneg (a j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
      _ = flat x a a := (flat_apply x a a).symm
  · intro x i j
    refine (contDiffOn_const (c := (1 : Coefficients 2) i j)).congr ?_
    intro z hz
    rw [flat_coord x (show z ∈ box r by simpa only [chart_target] using hz)]
lemma pd_eq {f k : E → ℝ} {z : E} (h : f =ᶠ[𝓝 z] k) (i : Fin 2) :
    partialCoord i f z = partialCoord i k z := by
  unfold partialCoord
  rw [h.fderiv_eq]
lemma flat_christ {r : ℝ} [Nonempty (N r)] (x : N r) {z : E} (hz : z ∈ box r) (i j k : Fin 2) :
    christoffel (coordMetric flat x) k i j z = 0 := by
  have hh (a b c : Fin 2) : partialCoord a (fun w => coordMetric flat x w b c) z = 0 := by
    have ee : (fun w => coordMetric flat x w b c) =ᶠ[𝓝 z] fun _ => (1 : Coefficients 2) b c := by
      filter_upwards [(box_open r).mem_nhds hz] with w hw using congrArg (fun A : Coefficients 2 => A b c) (flat_coord x hw)
    rw [pd_eq ee]
    simp [partialCoord]
  simp [christoffel, hh]
lemma flat_ricci {r : ℝ} [Nonempty (N r)] (x : N r) : ricciNorm flat x = 0 := by
  have hx : incl x ∈ box r := x.down.property
  have hh (a b c d : Fin 2) : partialCoord a (christoffel (coordMetric flat x) b c d) (incl x) = 0 := by
    have ee : christoffel (coordMetric flat x) b c d =ᶠ[𝓝 (incl x)] fun _ => 0 := by
      filter_upwards [(box_open r).mem_nhds hx] with w hw using flat_christ x hw c d b
    rw [pd_eq ee]
    simp [partialCoord]
  have hRic : coordRicci (coordMetric flat x) (incl x) = 0 := by
    ext i j
    simp [coordRicci, hh, flat_christ x hx]
  change tensorNorm (coordMetric flat x (incl x)) (coordRicci (coordMetric flat x) (incl x)) = 0
  simp [hRic, tensorNorm]
lemma incl_meas (r : ℝ) : MeasurableEmbedding (@incl r) := (incl_open r).measurableEmbedding
noncomputable def vol (r : ℝ) : Measure (N r) := Measure.comap incl volume
lemma flat_vol {r : ℝ} [Nonempty (N r)] : IsRiemannianVolume (flat (r := r)) (vol r) := by
  intro x
  dsimp only
  rw [chart_source, Measure.restrict_univ, incl_chart, vol, (incl_meas r).map_comap, range_incl, chart_target]
  calc
    _ = (volume.restrict (box r)).withDensity 1 := withDensity_one.symm
    _ = _ := by
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem (box_open r).measurableSet] with z hz
      simp [flat_coord x hz]
lemma vol_box (r : ℝ) (hr : 0 ≤ r) : vol r univ = ENNReal.ofReal (r^2) := by
  rw [vol, (incl_meas r).comap_apply, image_univ, range_incl, box, Real.volume_pi_Ioo]
  simpa [pow_two] using (ENNReal.ofReal_mul hr (q := r)).symm

lemma box_balls {r : ℝ} [Nonempty (N r)] (hr : r ≤ 1/4) (x : N r) {R : ℝ≥0∞} (hR : 1 ≤ R) :
    metricBall flat x R = univ := by
  refine eq_univ_of_forall fun y => ?_
  let I := Icc (0 : ℝ) 1
  let d : E := incl y - incl x
  let a : ℝ → E := fun t => incl x + t • d
  let c : E → N r := (chartAt E x).symm
  have hx : incl x ∈ box r := x.down.property
  have hy : incl y ∈ box r := y.down.property
  have hMap : MapsTo a I (box r) := by
    intro t ht i _
    have ht' : 0 ≤ t ∧ t ≤ 1 := ht
    have XX := in_box hx i
    have YY := in_box hy i
    change 0 < incl x i + t * (incl y i - incl x i) ∧ incl x i + t * (incl y i - incl x i) < r
    constructor
    · by_cases h : incl x i ≤ incl y i
      · nlinarith [mul_nonneg ht'.1 (sub_nonneg.mpr h)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht'.2) (sub_nonneg.mpr (le_of_not_ge h))]
    · by_cases h : incl x i ≤ incl y i
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht'.2) (sub_nonneg.mpr h)]
      · nlinarith [mul_nonneg ht'.1 (sub_nonneg.mpr (le_of_not_ge h))]
  have hC' : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) 1 c (range (@incl r)) :=
    contMDiffOn_isOpenEmbedding_symm (incl_open r)
  have hC : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) 1 c (box r) :=
    hC'.mono (fun _ hz => by rwa [range_incl])
  have ha : ContDiff ℝ 1 a := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hCurve := hC.comp ha.contMDiff.contMDiffOn hMap
  have hStart : c (a 0) = x := by
    have h := (chartAt E x).left_inv (mem_chart_source E x)
    simpa [a, c, incl_chart] using h
  have hEnd : c (a 1) = y := by
    have h := (chartAt E x).left_inv (show y ∈ (chartAt E x).source by simp)
    simpa [a, d, c, incl_chart] using h
  have hSpeed (t : ℝ) (ht : t ∈ I) :
      mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (c ∘ a) I t 1 = d := by
    have hf : HasDerivAt a d t := by
      simpa [a] using ((hasDerivAt_id t).smul_const d).const_add (incl x)
    have hm := (coord_hasDeriv x (hMap ht)).comp t hf.hasFDerivAt.hasMFDerivAt
    have hm' := hm.hasMFDerivWithinAt (s := I)
    have hU : UniqueMDiffWithinAt (𝓘(ℝ, ℝ)) I t :=
      (uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num) t ht).uniqueMDiffWithinAt
    refine (congrArg (fun l : ℝ →L[ℝ] E => l 1) (hm'.mfderivWithin hU)).trans ?_
    change (1 : ℝ) • d = d
    exact one_smul ℝ d
  have hLen : curveLength flat (c ∘ a) ≤ ENNReal.ofReal (1/2) := by
    unfold curveLength
    calc
      _ ≤ ∫⁻ t in I, ENNReal.ofReal (1/2) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with t ht
        have hval : flat ((c ∘ a) t) (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (c ∘ a) I t 1)
            (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (c ∘ a) I t 1) = ∑ i : Fin 2, d i * d i :=
          (congrArg₂ (fun b e : E => flat ((c ∘ a) t) b e) (hSpeed t ht) (hSpeed t ht)).trans (flat_apply _ _ _)
        apply ENNReal.ofReal_le_ofReal
        refine (congrArg Real.sqrt hval).trans_le ?_
        apply (Real.sqrt_le_iff).2
        refine ⟨by norm_num, ?_⟩
        rw [Fin.sum_univ_two]
        have hB (i : Fin 2) : d i * d i ≤ (1/4:ℝ)^2 := by
          have XX := in_box hx i
          have YY := in_box hy i
          change (incl y i - incl x i) * (incl y i - incl x i) ≤ _
          have h1 : (0:ℝ) ≤ 1/4 - (incl y i - incl x i) := by linarith
          have h2 : (0:ℝ) ≤ 1/4 + (incl y i - incl x i) := by linarith
          nlinarith [mul_nonneg h1 h2]
        nlinarith [hB 0, hB 1]
      _ = _ := by simp [I, Real.volume_Icc]
  change sInf _ < R
  refine lt_of_le_of_lt (sInf_le ?_) (hLen.trans_lt (lt_of_lt_of_le ?_ hR))
  · exact ⟨c ∘ a, hStart, hEnd, hCurve, rfl⟩
  · norm_num

noncomputable def q (z : E) : ℝ := (z 0 ^ 2 - z 1 ^ 2) * (1/2)
noncomputable def rad (z : E) : ℝ := Real.sqrt (z 0 ^ 2 + z 1 ^ 2)
noncomputable def radD (z : E) : E →L[ℝ] ℝ :=
  (1 / (2 * rad z)) • (((2 : ℕ) • (z 0 ^ (2-1))) • pr 0 + ((2 : ℕ) • (z 1 ^ (2-1))) • pr 1)
lemma q_smooth : ContDiff ℝ ∞ q :=
  (((pr 0).contDiff.pow 2).sub ((pr 1).contDiff.pow 2)).mul contDiff_const
lemma pd_eval {f : E → ℝ} {D : E →L[ℝ] ℝ} {z : E} (h : HasFDerivAt f D z) (i : Fin 2) :
    partialCoord i f z = D (Pi.single i 1) := by
  unfold partialCoord
  rw [h.fderiv]
lemma pd_q0 : partialCoord 0 q = fun z => z 0 := by
  funext z
  have h := HasFDerivAt.mul_const ((((pr 0).hasFDerivAt (x := z)).pow 2).sub (((pr 1).hasFDerivAt (x := z)).pow 2)) (1/2)
  rw [pd_eval (show HasFDerivAt q _ z from h)]
  norm_num [pr, Pi.single_apply, smul_eq_mul, two_nsmul]
  ring
lemma pd_q1 : partialCoord 1 q = fun z => -z 1 := by
  funext z
  have h := HasFDerivAt.mul_const ((((pr 0).hasFDerivAt (x := z)).pow 2).sub (((pr 1).hasFDerivAt (x := z)).pow 2)) (1/2)
  rw [pd_eval (show HasFDerivAt q _ z from h)]
  norm_num [pr, Pi.single_apply, smul_eq_mul, two_nsmul]
  ring
lemma pd_q2 (z : E) (i j : Fin 2) : partialCoord i (partialCoord j q) z =
    if i = j then (if i = 0 then 1 else -1) else 0 := by
  have H0 : partialCoord i (fun w => w 0) z = Pi.single (M := fun _ => ℝ) i 1 0 :=
    pd_eval ((pr 0).hasFDerivAt (x := z)) i
  have H1 : partialCoord i (fun w => -w 1) z = -Pi.single (M := fun _ => ℝ) i 1 1 :=
    pd_eval ((pr 1).hasFDerivAt (x := z)).neg i
  fin_cases j
  · change partialCoord i (partialCoord 0 q) z = _
    rw [pd_q0, H0]
    fin_cases i <;> norm_num [Pi.single_apply]
  · change partialCoord i (partialCoord 1 q) z = _
    rw [pd_q1, H1]
    fin_cases i <;> norm_num [Pi.single_apply]
lemma rad_sq (z : E) : rad z ^ 2 = z 0 ^ 2 + z 1 ^ 2 := Real.sq_sqrt (by positivity)
lemma rad_pos (z : E) (h : 0 < z 0) : 0 < rad z := Real.sqrt_pos.2 (by positivity)
lemma rad_deriv (z : E) (hz : 0 < z 0) : HasFDerivAt rad (radD z) z := by
  have h := (((pr 0).hasFDerivAt (x := z)).pow 2).add (((pr 1).hasFDerivAt (x := z)).pow 2)
  exact h.sqrt (show z 0 ^ 2 + z 1 ^ 2 ≠ 0 by positivity)
lemma pd_rad (z : E) (hz : 0 < z 0) (i : Fin 2) : partialCoord i rad z = z i / rad z := by
  rw [pd_eval (rad_deriv z hz)]
  have hn := (rad_pos z hz).ne'
  fin_cases i <;> norm_num [radD, pr, Pi.single_apply, smul_eq_mul, two_nsmul] <;> field_simp
lemma pd_rad2 (z : E) (hz : 0 < z 0) (i : Fin 2) :
    partialCoord i (partialCoord i rad) z = (rad z - z i * (z i / rad z)) / (rad z)^2 := by
  have hh : (partialCoord i rad) =ᶠ[𝓝 z] fun w => w i * (rad w)⁻¹ := by
    filter_upwards [(isOpen_lt continuous_const (pr 0).continuous).mem_nhds hz] with w hw
    rw [pd_rad w hw, div_eq_mul_inv]
  have hn := (rad_pos z hz).ne'
  have hi := (hasDerivAt_inv hn).comp_hasFDerivAt z (rad_deriv z hz)
  have h := ((pr i).hasFDerivAt (x := z)).mul hi
  rw [pd_eq hh, pd_eval (show HasFDerivAt (fun w => w i * (rad w)⁻¹) _ z from h)]
  have hh' := (pd_eval (rad_deriv z hz) i).symm.trans (pd_rad z hz i)
  simp only [smul_apply, add_apply, smul_eq_mul, hh', Function.comp_apply]
  simp [pr]
  field_simp
  ring
lemma pd_rad_trace (z : E) (hz : 0 < z 0) :
    (∑ i, partialCoord i (partialCoord i rad) z) = 1 / rad z := by
  have hn := (rad_pos z hz).ne'
  rw [Fin.sum_univ_two, pd_rad2 z hz, pd_rad2 z hz]
  field_simp
  nlinarith [rad_sq z]

lemma chart_pd {r : ℝ} [Nonempty (N r)] (x : N r) (f : E → ℝ) {z : E} (hz : z ∈ box r) (j : Fin 2) :
    partialCoord j (fun w => f (incl ((chartAt E x).symm w))) z = partialCoord j f z := by
  apply pd_eq
  filter_upwards [(box_open r).mem_nhds hz] with w hw
  rw [chart_inv x hw]
lemma flat_hess {r : ℝ} [Nonempty (N r)] (x : N r) (f : E → ℝ) (i j : Fin 2) :
    coordHessian (coordMetric flat x) (fun w => (f ∘ incl) ((chartAt E x).symm w)) (incl x) i j =
      partialCoord i (partialCoord j f) (incl x) := by
  have hx : incl x ∈ box r := x.down.property
  simp only [coordHessian, Matrix.of_apply, flat_christ x hx, zero_mul, Finset.sum_const_zero, sub_zero]
  apply pd_eq
  filter_upwards [(box_open r).mem_nhds hx] with w hw
  exact chart_pd x f hw j
lemma mat_inv : (1 : Coefficients 2)⁻¹ = 1 := by simp
lemma flat_lap {r : ℝ} [Nonempty (N r)] (x : N r) (f : E → ℝ) :
    laplaceBeltrami flat (f ∘ incl) x = ∑ i, partialCoord i (partialCoord i f) (incl x) := by
  have hx : incl x ∈ box r := x.down.property
  change Matrix.trace ((coordMetric flat x (incl x))⁻¹ * coordHessian (coordMetric flat x) (fun w => (f ∘ incl) ((chartAt E x).symm w)) (incl x)) = _
  rw [flat_coord x hx, mat_inv, one_mul]
  exact Finset.sum_congr rfl (fun i _ => flat_hess x f i i)
lemma grad_q {r : ℝ} [Nonempty (N r)] (x : N r) : gradNorm flat (q ∘ incl) x = rad (incl x) := by
  have hx : incl x ∈ box r := x.down.property
  change Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ((coordMetric flat x (incl x))⁻¹) i j *
    partialCoord i (fun w => q (incl ((chartAt E x).symm w))) (incl x) *
    partialCoord j (fun w => q (incl ((chartAt E x).symm w))) (incl x)) = _
  rw [flat_coord x hx, mat_inv]
  simp only [chart_pd x q hx, Matrix.one_apply, Fin.sum_univ_two, pd_q0, pd_q1, rad]
  congr 1
  norm_num
  ring
lemma hess_q {r : ℝ} [Nonempty (N r)] (x : N r) : hessianNorm flat (q ∘ incl) x = Real.sqrt 2 := by
  have hx : incl x ∈ box r := x.down.property
  change tensorNorm (coordMetric flat x (incl x)) (coordHessian (coordMetric flat x)
    (fun w => (q ∘ incl) ((chartAt E x).symm w)) (incl x)) = _
  rw [flat_coord x hx]
  simp only [tensorNorm, mat_inv, flat_hess x q, pd_q2, Matrix.one_apply, Fin.sum_univ_two]
  norm_num
lemma lap_q {r : ℝ} [Nonempty (N r)] (x : N r) : laplaceBeltrami flat (q ∘ incl) x = 0 := by
  rw [flat_lap, Fin.sum_univ_two, pd_q2, pd_q2]
  norm_num
lemma lap_grad_q {r : ℝ} [Nonempty (N r)] (x : N r) : laplaceGradNorm flat (q ∘ incl) x = 1 / rad (incl x) := by
  have h : gradNorm flat (q ∘ @incl r) = rad ∘ @incl r := funext grad_q
  have hx : 0 < incl x 0 := (in_box x.down.property 0).1
  unfold laplaceGradNorm
  rw [h, if_neg (show (rad ∘ incl) x ≠ 0 from (rad_pos _ hx).ne'), flat_lap, pd_rad_trace _ hx]
lemma rad_bound {r : ℝ} {z : E} (hz : z ∈ box r) : rad z ^ 2 ≤ 2 * r^2 := by
  rw [rad_sq]
  have H (i : Fin 2) : z i ^ 2 ≤ r^2 := by
    have hh := in_box hz i
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.2.le) (show 0 ≤ r + z i by linarith)]
  linarith [H 0, H 1]
end OMA

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462340.main) := by
  intro h
  obtain ⟨ε, hε, hh⟩ := h 2 (by norm_num) (1/2) (by norm_num)
  let r : ℝ := min (ε/128) (1/4)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hsmall : r ≤ 1/4 := min_le_right ..
  have hεr : 4 * r^2 < ε := by
    have hrε : r ≤ ε/128 := min_le_left ..
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hsmall)]
  let x : OMA.N r := ⟨⟨fun _ => r/2, by intro i _; exact ⟨by linarith, by linarith⟩⟩⟩
  let : Nonempty (OMA.N r) := ⟨x⟩
  have hric (y : OMA.N r) : ricciNorm OMA.flat y ≤ ε := by rw [OMA.flat_ricci]; exact hε.le
  specialize hh (OMA.N r) OMA.flat (OMA.vol r) OMA.flat_smooth OMA.flat_vol hric x (OMA.q ∘ OMA.incl) 2 (by norm_num)
  dsimp only at hh
  rw [OMA.box_balls hsmall x (show (1 : ℝ≥0∞) ≤ 2 by norm_num), OMA.box_balls hsmall x le_rfl,
    Measure.restrict_univ] at hh
  have hg (y : OMA.N r) : gradNorm OMA.flat (OMA.q ∘ OMA.incl) y ≤ 1 := by
    rw [OMA.grad_q]
    have hb := OMA.rad_bound (show OMA.incl y ∈ OMA.box r from y.down.property)
    have hp := OMA.rad_pos (OMA.incl y) (OMA.in_box y.down.property 0).1
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hsmall)]
  have hdev : (∫⁻ y, ENNReal.ofReal |gradNorm OMA.flat (OMA.q ∘ OMA.incl) y - 1| ∂OMA.vol r) < ENNReal.ofReal ε := by
    calc
      _ ≤ ∫⁻ _ : OMA.N r, (1 : ℝ≥0∞) ∂OMA.vol r := by
        apply lintegral_mono
        intro y
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        rw [abs_of_nonpos (sub_nonpos.mpr (hg y)), OMA.grad_q]
        have hp := OMA.rad_pos (OMA.incl y) (OMA.in_box y.down.property 0).1
        linarith
      _ = ENNReal.ofReal (r^2) := by simp [OMA.vol_box r hr.le]
      _ < _ := ENNReal.ofReal_lt_ofReal_iff hε |>.2 (by nlinarith)
  have hhess : (∫⁻ y, ENNReal.ofReal (hessianNorm OMA.flat (OMA.q ∘ OMA.incl) y ^ (2 * 2 : ℕ)) ∂OMA.vol r) < ENNReal.ofReal ε := by
    have H : Real.sqrt 2 ^ (2 * 2 : ℕ) = 4 := by
      rw [pow_mul, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    simp only [OMA.hess_q, H, lintegral_const, OMA.vol_box r hr.le]
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
    exact ENNReal.ofReal_lt_ofReal_iff hε |>.2 hεr
  obtain ⟨hint, hlt⟩ := hh (OMA.q_smooth.contMDiff.comp (OMA.incl_smooth r)).contMDiffOn
     (fun y _ => OMA.lap_q y) (fun y _ => hg y) hdev hhess
  rw [integrableOn_univ] at hint
  have hfin : OMA.vol r univ < ⊤ := by rw [OMA.vol_box r hr.le]; exact ENNReal.ofReal_lt_top
  let : IsFiniteMeasure (OMA.vol r) := ⟨hfin⟩
  have hi : Integrable (fun _ : OMA.N r => (1 : ℝ) / (2*r^2)) (OMA.vol r) := integrable_const _
  have hle := integral_mono hi hint (fun y => show 1 / (2*r^2) ≤ laplaceGradNorm OMA.flat (OMA.q ∘ OMA.incl) y ^ 2 from by
    rw [OMA.lap_grad_q, div_pow, one_pow]
    exact one_div_le_one_div_of_le (pow_pos (OMA.rad_pos _ (OMA.in_box y.down.property 0).1) 2) (OMA.rad_bound y.down.property))
  have hv : (∫ _ : OMA.N r, (1 : ℝ) / (2*r^2) ∂OMA.vol r) = 1/2 := by
    rw [integral_const, Measure.real, OMA.vol_box r hr.le, ENNReal.toReal_ofReal (sq_nonneg r), smul_eq_mul]
    field_simp
  rw [hv] at hle
  exact (not_lt_of_ge hle) hlt