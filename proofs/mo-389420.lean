import OMAStatements.S_mo_389420

open MeasureTheory Set
open scoped ComplexOrder Convolution
open OMA.S_mo_389420
namespace OMA.RP
abbrev E := Space 1
noncomputable def P (u : ℝ) : ℝ := (4 * Real.pi * u) ^ (-(1 : ℝ) / 2)

lemma kp (u : ℝ) (z : E) (hu : 0 < u) : 0 < heatKernel 1 u z := by
  unfold heatKernel
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

lemma kb (u : ℝ) (z : E) (hu : 0 < u) : ‖heatKernel 1 u z‖ ≤ P u := by
  rw [Real.norm_of_nonneg (kp u z hu).le]
  have hx : Real.exp (-(‖z‖ ^ 2) / (4 * u)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  unfold heatKernel P
  simp only [Nat.cast_one]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) hx

lemma ki : IntegrableOn (fun u => Real.exp (-u) * P u) (Ioi 0) := by
  have hg := (Real.GammaIntegral_convergent (s := 1/2) (by norm_num)).const_mul ((4 * Real.pi) ^ (-(1 : ℝ) / 2))
  apply hg.congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  rw [P, Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) hu'.le]
  have hh : (1 / 2 - 1 : ℝ) = -(1 : ℝ) / 2 := by ring
  rw [hh]
  ring

lemma km : Measurable (fun p : ℝ × E => heatKernel 1 p.1 p.2) := by
  unfold heatKernel
  simp only [Nat.cast_one]
  apply Measurable.mul
  · exact (show Measurable (fun p : ℝ × E => 4 * Real.pi * p.1) by fun_prop).pow_const (-(1 : ℝ) / 2)
  · fun_prop

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def H (f : E → F) (u : ℝ) (x : E) : F :=
  ∫ y, heatKernel 1 u (x-y) • f y

noncomputable def R (f : E → F) (x : E) : F :=
  ∫ u in Ioi (0 : ℝ), Real.exp (-u) • H f u x

lemma hb {f : E → F} (hfi : Integrable f) (x : E) {u : ℝ} (hu : 0 < u) :
    ‖H f u x‖ ≤ P u * ∫ y, ‖f y‖ := by
  unfold H
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hfi.norm.const_mul (P u))
  filter_upwards with y
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (kb u (x-y) hu) (norm_nonneg _)

lemma rb {f : E → F} (hfi : Integrable f) (x : E) :
    ‖R f x‖ ≤ (∫ u in Ioi (0 : ℝ), Real.exp (-u) * P u) * ∫ y, ‖f y‖ := by
  unfold R
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (ki.mul_const (∫ y, ‖f y‖))
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb hfi x hu) (Real.exp_pos _).le

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

lemma hm (f : E → F) (hf : Continuous f) : Measurable (fun p : ℝ × E => H f p.1 p.2) := by
  have hk : Measurable (fun p : (ℝ × E) × E => (p.1.1, p.1.2 - p.2)) := by fun_prop
  exact (((km.comp hk).smul (hf.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

lemma rm (f : E → F) (hf : Continuous f) : Measurable (R f) := by
  have hh : Measurable (fun p : E × ℝ => H f p.2 p.1) := (hm f hf).comp measurable_swap
  exact (((Real.continuous_exp.measurable.comp measurable_snd.neg).smul hh).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable

lemma hi {f : E → F} (hf : Continuous f) (hfi : Integrable f) (x : E) {u : ℝ} (hu : 0 < u) :
    Integrable (fun y => heatKernel 1 u (x-y) • f y) := by
  apply (hfi.norm.const_mul (P u)).mono'
  · have hh : Measurable (fun y : E => (u, x - y)) := by fun_prop
    exact ((km.comp hh).smul hf.measurable).aestronglyMeasurable
  · filter_upwards with y
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (kb u (x-y) hu) (norm_nonneg _)

lemma ri {f : E → F} (hf : Continuous f) (hfi : Integrable f) (x : E) :
    IntegrableOn (fun u => Real.exp (-u) • H f u x) (Ioi 0) := by
  apply (ki.mul_const (∫ y, ‖f y‖)).mono'
  · have mm : Measurable (fun u : ℝ => (u,x)) := by fun_prop
    have hh : Measurable (fun u : ℝ => H f u x) := (hm f hf).comp mm
    exact ((Real.continuous_exp.measurable.comp measurable_id.neg).smul hh).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb hfi x hu) (Real.exp_pos _).le

lemma resolvent_eq (f : E → ℂ) (x : E) : S_mo_389420.resolvent f x = R f x := by
  unfold S_mo_389420.resolvent R H
  simp only [convolution_lsmul_swap]

set_option maxHeartbeats 800000 in
lemma rp {f : E → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y)
    (hpos : ∃ y, 0 < f y) (x : E) : 0 < R f x := by
  have hp (u : ℝ) (hu : 0 < u) : 0 < H f u x := by
    obtain ⟨y, hy⟩ := hpos
    change 0 < ∫ z, heatKernel 1 u (x-z) * f z
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := y)
    · refine Continuous.mul ?_ hf
      unfold heatKernel
      fun_prop
    · exact hc.mul_left
    · intro z
      exact mul_nonneg (kp u (x-z) hu).le (hn z)
    · exact (mul_pos (kp u (x-y) hu) hy).ne'
  unfold R
  rw [integral_pos_iff_support_of_nonneg_ae _ (ri hf (hf.integrable_of_hasCompactSupport hc) x)]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun u => Real.exp (-u) • H f u x) := by
      intro u hu
      exact (mul_pos (Real.exp_pos _) (hp u hu)).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.restrict_apply measurableSet_Ioi, inter_self]
    exact isOpen_Ioi.measure_pos volume ⟨1, by norm_num⟩
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
    exact (mul_pos (Real.exp_pos _) (hp u hu)).le

lemma rmap (L : ℂ →L[ℝ] ℝ) {f : E → ℂ} (hf : Continuous f) (hfi : Integrable f) (x : E) :
    L (R f x) = R (fun y => L (f y)) x := by
  unfold R
  rw [← L.integral_comp_comm (ri hf hfi x)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  simp only [map_smul]
  congr 1
  unfold H
  rw [← L.integral_comp_comm (hi hf hfi x hu)]
  simp only [map_smul]

abbrev hd : 0 < (1 : ℕ) := Nat.one_pos
noncomputable def center (a : ℝ) : E := EuclideanSpace.single 0 a
noncomputable def bump (a : ℝ) : ContDiffBump (center a) := ⟨1/8, 1/4, by norm_num, by norm_num⟩

lemma normcoord (x : E) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

lemma reflect (x : E) : timeReflection hd x = -x := by
  apply PiLp.ext
  intro i
  have hi' : i = 0 := Subsingleton.elim _ _
  subst i
  simp [timeReflection]
  ring

lemma bpos (a : ℝ) : 0 < bump a (center a) := by
  apply (bump a).pos_of_mem_ball
  exact Metric.mem_ball_self (bump a).rOut_pos

lemma distcenter (a : ℝ) (x : E) : dist x (center a) = |x 0 - a| := by
  rw [dist_eq_norm, normcoord]
  simp [center]

lemma bsupp {a : ℝ} (ha : (1/4 : ℝ) < a) : tsupport (bump a : E → ℝ) ⊆ ↑(positiveHalfSpace hd) := by
  rw [(bump a).tsupport_eq]
  intro x hx
  have h : dist x (center a) ≤ (1/4 : ℝ) := hx
  rw [distcenter, abs_le] at h
  change 0 < x 0
  linarith [h.1]

lemma bn (a : ℝ) (ha : (1/4 : ℝ) ≤ a) (x : E) (hx : bump a (-x) ≠ 0) :
    ‖x‖ ∈ Icc (a-1/4) (a+1/4) := by
  have h : -x ∈ Function.support (bump a : E → ℝ) := hx
  rw [(bump a).support_eq] at h
  have h' : dist (-x) (center a) < (1/4 : ℝ) := h
  rw [distcenter, abs_lt] at h'
  simp only [PiLp.neg_apply] at h'
  have hx' : x 0 ≤ 0 := by linarith [h'.1]
  rw [normcoord, abs_of_nonpos hx']
  constructor <;> linarith [h'.1, h'.2]

noncomputable def f : E → ℂ := fun x => (bump 1 x : ℝ) + (bump 3 x : ℝ) * Complex.I

lemma fc : ContDiff ℝ (↑(⊤ : ℕ∞)) f := by
  unfold f
  have h1 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (↑(bump 1 x) : ℂ)) := Complex.ofRealCLM.contDiff.comp ((bump 1).contDiff (n := ⊤))
  have h3 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (↑(bump 3 x) : ℂ)) := Complex.ofRealCLM.contDiff.comp ((bump 3).contDiff (n := ⊤))
  exact h1.add (h3.mul contDiff_const)

lemma bf (a : ℝ) : tsupport (fun x => (↑(bump a x) : ℂ)) = tsupport (bump a : E → ℝ) := by
  unfold tsupport
  congr 1
  ext x
  simp [Function.mem_support]

lemma fsub : tsupport f ⊆ tsupport (bump 1 : E → ℝ) ∪ tsupport (bump 3 : E → ℝ) := by
  unfold f
  refine (tsupport_add _ _).trans ?_
  rw [bf]
  refine union_subset_union_right _ ?_
  rw [← bf]
  exact tsupport_mul_subset_left

noncomputable def test : TestFunction (positiveHalfSpace hd) ℂ ⊤ :=
  ⟨f, fc, ((bump 1).hasCompactSupport.union (bump 3).hasCompactSupport).of_isClosed_subset isClosed_closure fsub,
    fsub.trans (union_subset (bsupp (by norm_num)) (bsupp (by norm_num)))⟩

lemma test_eq (x : E) : test x = f x := rfl

lemma fi : Integrable f := test.continuous.integrable_of_hasCompactSupport test.hasCompactSupport

lemma rre (x : E) : (R f x).re = R (bump 1 : E → ℝ) x := by
  change Complex.reCLM (R f x) = _
  rw [rmap Complex.reCLM fc.continuous fi]
  congr 1
  funext y
  change (f y).re = _
  simp [f, Complex.mul_re]

lemma rim (x : E) : (R f x).im = R (bump 3 : E → ℝ) x := by
  change Complex.imCLM (R f x) = _
  rw [rmap Complex.imCLM fc.continuous fi]
  congr 1
  funext y
  change (f y).im = _
  simp [f, Complex.mul_im]

noncomputable def J (w : E → ℝ) (x : E) : ℂ := inner ℂ (R f x) (w x • f (-x))
noncomputable def T (w : E → ℝ) (a b : ℝ) (x : E) : ℝ := R (bump a : E → ℝ) x * (w x * bump b (-x))

lemma weighted_integrable (r v : E → ℂ) (w : E → ℝ) (hw : Continuous w) (hv : Continuous v)
    (hvcs : HasCompactSupport v) (hr : Measurable r) (C : ℝ) (hbound : ∀ x, ‖r x‖ ≤ C) :
    Integrable (fun x => inner ℂ (r x) (w x • v (-x))) := by
  let g : E → ℂ := fun x => w x • v (-x)
  have hg : Continuous g := hw.smul (hv.comp continuous_neg)
  have hc : HasCompactSupport (fun x : E => v (-x)) := hvcs.comp_homeomorph (Homeomorph.neg E)
  have hgc : HasCompactSupport g := by
    change HasCompactSupport (w • (fun x : E => v (-x)))
    exact hc.smul_left
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  have hm' : Measurable (fun x => (starRingEnd ℂ) (r x)) := Complex.continuous_conj.measurable.comp hr
  have hnorm (x : E) : ‖(starRingEnd ℂ) (r x)‖ ≤ C := by simpa using hbound x
  change Integrable (fun x => inner ℂ (r x) (g x))
  simp only [RCLike.inner_apply']
  exact hgi.bdd_mul hm'.aestronglyMeasurable (Filter.Eventually.of_forall hnorm)

lemma Ji (w : E → ℝ) (hw : Continuous w) : Integrable (J w) :=
  weighted_integrable (R f) f w hw fc.continuous test.hasCompactSupport (rm f fc.continuous) _ (rb fi)

set_option maxHeartbeats 1000000 in
lemma Ti (w : E → ℝ) (hw : Continuous w) (a b : ℝ) : Integrable (T w a b) := by
  have hg : Continuous (fun x : E => w x * bump b (-x)) := hw.mul ((bump b).continuous.comp continuous_neg)
  have hc : HasCompactSupport (fun x : E => bump b (-x)) := (bump b).hasCompactSupport.comp_homeomorph (Homeomorph.neg E)
  have hgi : Integrable (fun x : E => w x * bump b (-x)) := hg.integrable_of_hasCompactSupport hc.mul_left
  exact hgi.bdd_mul (rm _ (bump a).continuous).aestronglyMeasurable (Filter.Eventually.of_forall (rb ((bump a).continuous.integrable_of_hasCompactSupport (bump a).hasCompactSupport)))

lemma Jim (w : E → ℝ) (x : E) : (J w x).im = T w 1 3 x - T w 3 1 x := by
  unfold J T
  rw [RCLike.inner_apply', Complex.real_smul, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    rre, rim, Complex.mul_im, Complex.mul_re]
  simp [f, Complex.mul_re, Complex.mul_im]
  ring

lemma eqints (w : E → ℝ) (hw : Continuous w) (hz : (∫ x, J w x).im = 0) :
    ∫ x, T w 1 3 x = ∫ x, T w 3 1 x := by
  have he := integral_im (Ji w hw)
  change (∫ x, (J w x).im) = (∫ x, J w x).im at he
  rw [hz] at he
  simp_rw [Jim] at he
  rw [integral_sub (Ti w hw 1 3) (Ti w hw 3 1)] at he
  exact sub_eq_zero.mp he

noncomputable def W (x : E) : ℝ := 1 + ‖x‖

lemma Rpos (a : ℝ) (x : E) : 0 < R (bump a : E → ℝ) x :=
  rp (bump a).continuous (bump a).hasCompactSupport (bump a).nonneg' ⟨center a, bpos a⟩ x

lemma Tpos : 0 < ∫ x, T (fun _ => 1) 1 3 x := by
  have hnn : 0 ≤ᵐ[volume] T (fun _ => 1) 1 3 := Filter.Eventually.of_forall (fun x =>
    mul_nonneg (Rpos 1 x).le (mul_nonneg zero_le_one ((bump 3).nonneg' _)))
  rw [integral_pos_iff_support_of_nonneg_ae hnn (Ti _ continuous_const _ _)]
  let U : Set E := {x | 0 < bump 3 (-x)}
  have hU : IsOpen U := isOpen_lt continuous_const ((bump 3).continuous.comp continuous_neg)
  have neU : U.Nonempty := ⟨-center 3, by simpa [U] using bpos 3⟩
  apply (hU.measure_pos volume neU).trans_le (measure_mono ?_)
  intro x hx
  exact (mul_pos (Rpos 1 x) (mul_pos zero_lt_one hx)).ne'

lemma Tupper (x : E) : T W 3 1 x ≤ 3 * T (fun _ => 1) 3 1 x := by
  by_cases hb' : bump 1 (-x) = 0
  · simp [T, hb']
  have hnorm := (bn 1 (by norm_num) x hb').2
  have hW : W x ≤ 3 := by unfold W; linarith
  simpa [T, mul_left_comm] using mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hW ((bump 1).nonneg' (-x))) (Rpos 3 x).le

lemma Tlower (x : E) : (7/2 : ℝ) * T (fun _ => 1) 1 3 x ≤ T W 1 3 x := by
  by_cases hb' : bump 3 (-x) = 0
  · simp [T, hb']
  have hnorm := (bn 3 (by norm_num) x hb').1
  have hW : (7/2 : ℝ) ≤ W x := by unfold W; linarith
  simpa [T, mul_left_comm] using mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hW ((bump 3).nonneg' (-x))) (Rpos 1 x).le

lemma pairing (s : ℝ) : reflectedPairing hd s (fun x => test x) = ∫ x, J (fun x => Real.rpow (W x) s) x := by
  unfold reflectedPairing J W
  simp only [test_eq, resolvent_eq, reflect]

end OMA.RP

open OMA.RP
set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389420.main) := by
  intro h
  have z (s : ℝ) := (Complex.nonneg_iff.mp (h 1 hd s test)).2.symm
  simp only [pairing] at z
  have h0 : (fun x => Real.rpow (W x) 0) = (fun _ => (1 : ℝ)) := funext (fun x => Real.rpow_zero (W x))
  have h1 : (fun x => Real.rpow (W x) 1) = W := funext (fun x => Real.rpow_one (W x))
  have z0 := z 0
  have z1 := z 1
  rw [h0] at z0
  rw [h1] at z1
  have cw : Continuous W := continuous_const.add continuous_norm
  have e0 := eqints _ continuous_const z0
  have e1 := eqints W cw z1
  have u := integral_mono (Ti W cw 3 1) ((Ti _ continuous_const 3 1).const_mul 3) Tupper
  have l := integral_mono ((Ti _ continuous_const 1 3).const_mul (7/2)) (Ti W cw 1 3) Tlower
  rw [integral_const_mul] at u l
  linarith [Tpos]