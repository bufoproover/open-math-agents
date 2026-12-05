import OMAStatements.S_mo_298375

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ENNReal

namespace OMA.S_mo_298375

abbrev T := Set.Icc (0 : ℝ) 1
instance auxBorel (E : Type) [TopologicalSpace E] : BorelSpace C(T, E) := ⟨rfl⟩

abbrev disk : Set ℂ := Metric.ball 0 1

noncomputable def sample : Measure ℂ := (volume disk)⁻¹ • volume.restrict disk

instance sample_prob : IsProbabilityMeasure sample := by
  constructor
  rw [sample, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (ne_of_gt (Metric.measure_ball_pos volume _ zero_lt_one))
    measure_ball_lt_top.ne

lemma sample_iso (e : ℂ ≃ₗᵢ[ℝ] ℂ) : MeasurePreserving e sample sample := by
  have h : (e : ℂ → ℂ) ⁻¹' disk = disk := by
    ext z
    simp [disk, Metric.mem_ball, dist_zero_right]
  have hr := e.measurePreserving.restrict_preimage (s := disk) Metric.isOpen_ball.measurableSet
  rw [h] at hr
  exact hr.smul_measure _

lemma exists_reflection (c : ℂ) : ∃ e : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ z, c * e z = conj (c * z) := by
  by_cases h : c = 0
  · exact ⟨LinearIsometryEquiv.refl ℝ ℂ, by simp [h]⟩
  · have hn : ‖conj c / c‖ = 1 := by rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr h)]
    let a : Circle := ⟨conj c / c, by simpa only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, Metric.mem_sphere, dist_zero_right] using hn⟩
    refine ⟨Complex.conjLIE.trans (rotation a), fun z => ?_⟩
    simp only [LinearIsometryEquiv.trans_apply, rotation_apply, Complex.conjLIE_apply, map_mul]
    change c * (conj c / c * conj z) = conj c * conj z
    rw [← mul_assoc, mul_div_cancel₀ _ h]

noncomputable def planar {d : ℕ} (i j : Fin d) (z : ℂ) (k : Fin d) : ℝ :=
  (if k = i then z.re else 0) + (if k = j then z.im else 0)

lemma continuous_planar {d : ℕ} (i j : Fin d) : Continuous (planar i j) := by
  apply continuous_pi
  intro k
  unfold planar
  exact (by split <;> fun_prop : Continuous fun z : ℂ => if k = i then z.re else 0).add
    (by split <;> fun_prop : Continuous fun z : ℂ => if k = j then z.im else 0)

noncomputable def curve {d : ℕ} (i j : Fin d) (s : ℝ) (z : ℂ) : C(T, Fin d → ℝ) :=
  ⟨fun t => planar i j (z + ((s * (t : ℝ) : ℝ) : ℂ) * Complex.I * z),
    (continuous_planar i j).comp (by fun_prop)⟩

lemma continuous_curve {d : ℕ} (i j : Fin d) (s : ℝ) : Continuous (curve i j s) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℂ × T =>
    planar i j (p.1 + ((s * (p.2 : ℝ) : ℝ) : ℂ) * Complex.I * p.1))
  exact (continuous_planar i j).comp (by fun_prop)

lemma proj_val {d : ℕ} (w : Fin d → ℝ) (f : C(T, Fin d → ℝ)) (t : T) :
    proj w f t = ∑ k, w k * f t k := rfl

lemma continuous_proj {d : ℕ} (w : Fin d → ℝ) : Continuous (proj w) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [proj_val]
  change Continuous (fun p : C(T, Fin d → ℝ) × T => ∑ k, w k * p.1 p.2 k)
  fun_prop

lemma proj_curve {d : ℕ} (i j : Fin d) (w : Fin d → ℝ) (s : ℝ) (z : ℂ) (t : T) :
    proj w (curve i j s z) t =
      ((⟨w i, -(w j)⟩ : ℂ) * z).re - s * (t : ℝ) * ((⟨w i, -(w j)⟩ : ℂ) * z).im := by
  rw [proj_val]
  change (∑ k, w k * planar i j (z + ((s * (t : ℝ) : ℝ) : ℂ) * Complex.I * z) k) = _
  simp [planar, mul_add, Finset.sum_add_distrib, mul_ite, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]
  ring

lemma proj_curves {d : ℕ} (i j : Fin d) (w : Fin d → ℝ) :
    Measure.map (proj w ∘ curve i j 1) sample =
    Measure.map (proj w ∘ curve i j (-1)) sample := by
  let c : ℂ := ⟨w i, -(w j)⟩
  obtain ⟨e, he⟩ := exists_reflection c
  have heq : (proj w ∘ curve i j 1) ∘ e = proj w ∘ curve i j (-1) := by
    funext z
    apply ContinuousMap.ext
    intro t
    simp only [Function.comp_apply, proj_curve]
    change (c * e z).re - 1 * (t : ℝ) * (c * e z).im =
      (c * z).re - (-1) * (t : ℝ) * (c * z).im
    rw [he]
    simp only [Complex.conj_re, Complex.conj_im]
    ring
  rw [← heq, ← Measure.map_map ((continuous_proj w).comp (continuous_curve i j 1)).measurable
    (sample_iso e).measurable, (sample_iso e).map_eq]

lemma curve_i {d : ℕ} {i j : Fin d} (hij : i ≠ j) (s : ℝ) (z : ℂ) (t : T) :
    curve i j s z t i = z.re - s * (t : ℝ) * z.im := by
  change planar i j (z + ((s * (t : ℝ) : ℝ) : ℂ) * Complex.I * z) i = _
  simp [planar, hij, Complex.add_re, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]

lemma curve_j {d : ℕ} {i j : Fin d} (hij : i ≠ j) (s : ℝ) (z : ℂ) (t : T) :
    curve i j s z t j = z.im + s * (t : ℝ) * z.re := by
  change planar i j (z + ((s * (t : ℝ) : ℝ) : ℂ) * Complex.I * z) j = _
  simp [planar, Ne.symm hij, Complex.add_im, Complex.mul_re, Complex.mul_im]

lemma curve_laws_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    Measure.map (curve i j 1) sample ≠ Measure.map (curve i j (-1)) sample := by
  intro eqLaw
  let A : Set C(T, Fin d → ℝ) := {f | f 1 j ≠ f 0 j - f 0 i}
  have hA : IsOpen A := (isClosed_eq (by fun_prop) (by fun_prop)).isOpen_compl
  have hplus := hA.preimage (continuous_curve i j 1)
  have hminus : curve i j (-1) ⁻¹' A = ∅ := by
    ext z
    simp [A, curve_i hij, curve_j hij, sub_eq_add_neg]
  have hNonempty : ((curve i j 1 ⁻¹' A) ∩ disk).Nonempty := by
    refine ⟨((1 / 2 : ℝ) : ℂ), ?_, ?_⟩
    · norm_num [A, curve_i hij, curve_j hij]
    · norm_num [disk, Metric.mem_ball, dist_zero_right, Complex.norm_real]
  have hpos : 0 < sample (curve i j 1 ⁻¹' A) := by
    rw [sample, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hplus.measurableSet]
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.inv_pos.mpr measure_ball_lt_top.ne,
      (hplus.inter Metric.isOpen_ball).measure_pos volume hNonempty⟩
  have heq := congrArg (fun m : Measure C(T, Fin d → ℝ) => m A) eqLaw
  change Measure.map (curve i j 1) sample A = Measure.map (curve i j (-1)) sample A at heq
  rw [Measure.map_apply (continuous_curve i j 1).measurable hA.measurableSet,
    Measure.map_apply (continuous_curve i j (-1)).measurable hA.measurableSet,
    hminus, measure_empty] at heq
  exact hpos.ne' heq

end OMA.S_mo_298375

open OMA.S_mo_298375

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298375.main) := by
  intro h
  let i : Fin 2 := 0
  let j : Fin 2 := 1
  have hp : ∀ w : Fin 2 → ℝ, IdentDistrib (fun z => proj w (curve i j 1 z))
      (fun z => proj w (curve i j (-1) z)) sample sample := by
    intro w
    exact ⟨((continuous_proj w).comp (continuous_curve i j 1)).measurable.aemeasurable,
      ((continuous_proj w).comp (continuous_curve i j (-1))).measurable.aemeasurable,
      proj_curves i j w⟩
  have he := h 2 le_rfl ℂ ℂ sample sample sample_prob sample_prob (curve i j 1)
    (curve i j (-1)) (continuous_curve i j 1).measurable (continuous_curve i j (-1)).measurable hp
  exact curve_laws_ne (by decide : i ≠ j) he.map_eq
