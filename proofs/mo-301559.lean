import OMAStatements.S_mo_301559

open MeasureTheory Filter
open scoped ContDiff Topology
open OMA.S_mo_301559

namespace OMA.Mo301559

abbrev E := RSpace 3

noncomputable def a (t : ℝ) : ℝ := expNegInvGlue t + expNegInvGlue (-t)
noncomputable def b (t : ℝ) : ℝ := ∫ u in 0..t, 2 * |u|
noncomputable def f (x : E) : E := WithLp.toLp 2 ![b (x 0), a (x 0) * x 1, a (x 0) * x 2]
noncomputable def J (x : E) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * |x 0|, 0, 0; deriv a (x 0) * x 1, a (x 0), 0; deriv a (x 0) * x 2, 0, a (x 0)]

noncomputable def U : TopologicalSpace.Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

noncomputable abbrev pr (i : Fin 3) : E →L[ℝ] ℝ := EuclideanSpace.proj i

lemma smooth_a : ContDiff ℝ ∞ a :=
  expNegInvGlue.contDiff.add (expNegInvGlue.contDiff.comp contDiff_neg)

lemma smooth_a' : ContDiff ℝ ∞ (deriv a) := (contDiff_infty_iff_deriv.mp smooth_a).2

lemma hb (t : ℝ) : HasDerivAt b (2 * |t|) t := by
  have h : Continuous (fun u : ℝ => 2 * |u|) := continuous_const.mul continuous_abs
  exact (intervalIntegral.integral_hasStrictDerivAt_right (h.intervalIntegrable 0 t)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt).hasDerivAt

lemma continuous_f : Continuous f := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  have hbc : Continuous b := continuous_iff_continuousAt.mpr fun t => (hb t).continuousAt
  fin_cases i
  · exact hbc.comp (pr 0).continuous
  · exact (smooth_a.continuous.comp (pr 0).continuous).mul (pr 1).continuous
  · exact (smooth_a.continuous.comp (pr 0).continuous).mul (pr 2).continuous

lemma continuous_J (i j : Fin 3) : Continuous fun x => J x i j := by
  have h0 := (pr 0).continuous
  have h1 := (pr 1).continuous
  have h2 := (pr 2).continuous
  have ha := smooth_a.continuous.comp h0
  have ha' := smooth_a'.continuous.comp h0
  fin_cases i <;> fin_cases j
  all_goals first | exact continuous_const | exact continuous_const.mul h0.abs | exact ha | exact ha'.mul h1 | exact ha'.mul h2

noncomputable def L (x : E) (i : Fin 3) : E →L[ℝ] ℝ := ![
  (2 * |x 0|) • pr 0,
  (a (x 0)) • pr 1 + (x 1 * deriv a (x 0)) • pr 0,
  (a (x 0)) • pr 2 + (x 2 * deriv a (x 0)) • pr 0 ] i

lemma df (x : E) (i : Fin 3) : HasFDerivAt (fun y => f y i) (L x i) x := by
  have h0 := (pr 0).hasFDerivAt (x := x)
  have ha := (smooth_a.differentiable (by simp) (x 0)).hasDerivAt.comp_hasFDerivAt x h0
  fin_cases i
  · exact (hb (x 0)).comp_hasFDerivAt x h0
  · exact (ha.mul (pr 1).hasFDerivAt).congr_fderiv (by simp [L, smul_smul])
  · exact (ha.mul (pr 2).hasFDerivAt).congr_fderiv (by simp [L, smul_smul])

lemma df_entry (x : E) (i j : Fin 3) :
    fderiv ℝ (fun y => f y i) x (EuclideanSpace.basisFun (Fin 3) ℝ j) = J x i j := by
  rw [(df x i).fderiv]
  fin_cases i <;> fin_cases j <;>
    simp [L, J, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, EuclideanSpace.single, mul_comm]

noncomputable def ab (t : ℝ) : ℝ := 2 * t * (expNegInvGlue t - expNegInvGlue (-t))

lemma abs_mul_a (t : ℝ) : 2 * |t| * a t = ab t := by
  rcases le_or_gt 0 t with ht | ht
  · simp [a, ab, abs_of_nonneg ht, expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr ht)]
  · simp [a, ab, abs_of_neg ht, expNegInvGlue.zero_of_nonpos ht.le]

lemma minors_aux (i i' j j' : Fin 3) (hi : i < i') (hj : j < j') :
    ContDiff ℝ ∞ (fun x => J x i j * J x i' j' - J x i j' * J x i' j) := by
  have ha := smooth_a.comp (pr 0).contDiff
  have ha' := smooth_a'.comp (pr 0).contDiff
  have hab : ContDiff ℝ ∞ ab :=
    (contDiff_const.mul contDiff_id).mul (expNegInvGlue.contDiff.sub (expNegInvGlue.contDiff.comp contDiff_neg))
  have hab0 := hab.comp (pr 0).contDiff
  fin_cases i <;> fin_cases i' <;> norm_num at hi
  all_goals fin_cases j <;> fin_cases j' <;> norm_num at hj
  all_goals simp [J, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, abs_mul_a]
  all_goals first | exact contDiff_const | exact hab0 | exact ha.mul ha | exact (ha'.mul (pr 1).contDiff).mul ha | exact ((ha.mul (ha'.mul (pr 2).contDiff))).neg

lemma minors (r c : Fin 2 ↪o Fin 3) : ContDiff ℝ ∞ (fun x => ((J x).submatrix r c).det) := by
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply]
  exact minors_aux _ _ _ _ (r.strictMono (by decide)) (c.strictMono (by decide))

lemma det_pos : ∀ᵐ x ∂(volume.restrict (U : Set E)), 0 < (J x).det := by
  have hv : ∀ᵐ x : E ∂volume, x 0 ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    change volume ((pr 0).toLinearMap.ker : Set E) = 0
    apply Measure.addHaar_submodule
    intro h
    have hmem : EuclideanSpace.basisFun (Fin 3) ℝ 0 ∈ (pr 0).toLinearMap.ker := by rw [h]; trivial
    have hh : (EuclideanSpace.basisFun (Fin 3) ℝ 0 : E) 0 = 0 := hmem
    simp [EuclideanSpace.single] at hh
  filter_upwards [ae_restrict_of_ae hv] with x hx
  have ha : 0 < a (x 0) := by
    rcases lt_or_gt_of_ne hx with h | h
    · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _) (expNegInvGlue.pos_of_pos (neg_pos.mpr h))
    · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos h) (expNegInvGlue.nonneg _)
  simp [J, Matrix.det_fin_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  positivity

lemma int_full (w : E → ℝ) (hw : ∀ x ∉ (U : Set E), w x = 0) :
    (∫ x in (U : Set E), w x) = ∫ x, w x := by
  rw [← integral_indicator U.isOpen.measurableSet]
  congr 1
  funext x
  by_cases hx : x ∈ (U : Set E)
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx, hw x hx]

lemma ibp (i j : Fin 3) (φ : TestFunction U ℝ ⊤) :
    (∫ x in (U : Set E), f x i * fderiv ℝ (φ : E → ℝ) x (EuclideanSpace.basisFun (Fin 3) ℝ j)) =
    -(∫ x in (U : Set E), J x i j * φ x) := by
  let v : E := EuclideanSpace.basisFun (Fin 3) ℝ j
  have hφ : ContDiff ℝ ∞ (φ : E → ℝ) := φ.contDiff
  have hfc : Continuous (fun x => f x i) := (pr i).continuous.comp continuous_f
  have hdc : Continuous (fun x => fderiv ℝ (φ : E → ℝ) x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have he : (fun x => fderiv ℝ (fun y => f y i) x v * φ x) = fun x => J x i j * φ x :=
    funext fun x => congrArg (fun r => r * φ x) (df_entry x i j)
  change (∫ x in (U : Set E), f x i * fderiv ℝ (φ : E → ℝ) x v) = _
  have hi₁ : Integrable (fun x => f x i * fderiv ℝ (φ : E → ℝ) x v) volume :=
    (hfc.mul hdc).integrable_of_hasCompactSupport (φ.hasCompactSupport.fderiv_apply ℝ v).mul_left
  have hi₂ : Integrable (fun x => J x i j * φ x) volume :=
    ((continuous_J i j).mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have hi₃ : Integrable (fun x => f x i * φ x) volume :=
    (hfc.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  rw [int_full _ (fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ (fun hs => hx (φ.tsupport_subset hs)), zero_apply, mul_zero]),
    int_full _ (fun x hx => by
      have hz : φ x = 0 := by
        by_contra hn
        exact hx (φ.tsupport_subset (subset_tsupport _ hn))
      rw [hz, mul_zero])]
  have hi₂' : Integrable (fun x => fderiv ℝ (fun y => f y i) x v * φ x) volume := he ▸ hi₂
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₂' hi₁ hi₃
    (fun x _ => (df x i).differentiableAt) (fun x _ => hφ.differentiable (by simp) x)
  simpa only [he] using h

lemma on_ball {F : Type} [NormedAddCommGroup F] (u : E → F) (hu : Continuous u) :
    MemLp u 1 (volume.restrict (U : Set E)) := by
  apply memLp_one_iff_integrable.mpr
  exact (hu.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 1)).mono_set Metric.ball_subset_closedBall

lemma sob : IsSobolevWithJacobian U 1 f J := by
  exact ⟨on_ball f continuous_f,
    fun i j => ⟨(continuous_J i j).measurable, on_ball _ (continuous_J i j), ibp i j⟩⟩

lemma not_smooth (g : E → E) (hg : ContDiffOn ℝ ∞ g (U : Set E))
    (he : g =ᵐ[volume.restrict (U : Set E)] f) : False := by
  have ho : IsOpen (U : Set E) := U.isOpen
  have heq := Measure.eqOn_of_ae_eq he hg.continuousOn continuous_f.continuousOn
    (by rw [ho.interior_eq]; exact subset_closure)
  have h0 : (0 : E) ∈ (U : Set E) := Metric.mem_ball_self zero_lt_one
  have hu : ∀ᶠ x in 𝓝 (0 : E), x ∈ (U : Set E) := ho.mem_nhds h0
  have hf : ContDiffAt ℝ ∞ f 0 :=
    (hg.contDiffAt (ho.mem_nhds h0)).congr_of_eventuallyEq
      (hu.mono fun x hx => (heq hx).symm)
  let v : E := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hline : ContDiff ℝ ∞ (fun t : ℝ => t • v) := contDiff_id.smul contDiff_const
  have hf' : ContDiffAt ℝ ∞ f ((0 : ℝ) • v) := by simpa using hf
  have hcomp : ContDiffAt ℝ ∞ (f ∘ (fun t : ℝ => t • v)) 0 :=
    ContDiffAt.comp (g := f) (f := fun t : ℝ => t • v) 0 hf' hline.contDiffAt
  have hc : ContDiffAt ℝ ∞ (fun t : ℝ => f (t • v) 0) 0 :=
    ContDiffAt.comp (g := pr 0) (f := f ∘ (fun t : ℝ => t • v)) 0
      (pr 0).contDiff.contDiffAt hcomp
  have heq' : (fun t : ℝ => f (t • v) 0) = b := by
    funext t
    change b ((t • v) 0) = b t
    congr 1
    simp [v, EuclideanSpace.single]
  have hbs : ContDiffAt ℝ ∞ b 0 := heq' ▸ hc
  have hd : ContDiffAt ℝ 1 (deriv b) 0 := hbs.derivWithin (by
    rw [← WithTop.coe_one, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr le_top)
  have hbad := hd.differentiableAt (by simp)
  rw [show deriv b = fun t => 2 * |t| from funext fun t => (hb t).deriv] at hbad
  have hm : DifferentiableAt ℝ (fun t : ℝ => (1 / 2 : ℝ) * (2 * |t|)) 0 :=
    (differentiableAt_const (c := (1 / 2 : ℝ))).mul hbad
  have habs : (fun t : ℝ => (1 / 2 : ℝ) * (2 * |t|)) = abs := by
    funext t
    ring
  exact not_differentiableAt_abs_zero (habs ▸ hm)

end OMA.Mo301559

open OMA.Mo301559 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301559.main) := by
  intro h
  obtain ⟨g, hg, he⟩ := h 3 2 (by decide) (by decide) (by decide)
    (Or.inr ⟨1, by decide⟩) U 1 le_rfl f J sob det_pos
    (fun r c => ⟨_, (minors r c).contDiffOn, Filter.EventuallyEq.rfl⟩)
  exact not_smooth g hg he