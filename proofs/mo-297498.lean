import OMAStatements.S_mo_297498
import Mathlib.Probability.Independence.InfinitePi

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IntegralCounter

abbrev T := ↥unitInterval
abbrev Path := T → ℝ
abbrev Samples := {f : Path // Set.Countable {t | f t ≠ f 0}}
abbrev pathOf (w : Samples) : Path := w.val

abbrev countSpace : MeasurableSpace Path where
  MeasurableSet' A := ∃ s : Set T, s.Countable ∧
    ∀ f g : Path, (∀ t ∈ s, f t = g t) → (f ∈ A ↔ g ∈ A)
  measurableSet_empty := ⟨∅, countable_empty, by simp⟩
  measurableSet_compl := by
    rintro A ⟨s, hs, h⟩
    exact ⟨s, hs, fun f g he => not_congr (h f g he)⟩
  measurableSet_iUnion := by
    intro A hA
    choose s hs h using hA
    refine ⟨⋃ n, s n, countable_iUnion hs, ?_⟩
    intro f g he
    simp only [mem_iUnion]
    exact exists_congr fun n => h n f g (fun t ht => he t (mem_iUnion.2 ⟨n, ht⟩))

lemma countSpace_le : (inferInstance : MeasurableSpace Path) ≤ countSpace := by
  change (⨆ t : T, MeasurableSpace.comap (fun f : Path => f t) inferInstance) ≤ countSpace
  apply iSup_le
  intro t A hA
  obtain ⟨B, _, rfl⟩ := hA
  refine ⟨{t}, countable_singleton t, ?_⟩
  intro f g he
  change f t ∈ B ↔ g t ∈ B
  rw [he t (mem_singleton t)]

lemma trace_nonempty {A : Set Path} (hA : MeasurableSet A) (h : A.Nonempty) :
    ∃ w : Samples, pathOf w ∈ A := by
  classical
  obtain ⟨s, hs, hdep⟩ := countSpace_le A hA
  obtain ⟨f, hf⟩ := h
  let g : Path := fun t => if t ∈ insert 0 s then f t else f 0
  have h0 : g 0 = f 0 := by simp [g]
  have hg : Set.Countable {t | g t ≠ g 0} := by
    apply (hs.insert 0).mono
    intro t ht
    by_contra hn
    apply ht
    change (if t ∈ insert 0 s then f t else f 0) = g 0
    rw [if_neg hn, h0]
  refine ⟨⟨g, hg⟩, (hdep f g (fun t ht => ?_)).1 hf⟩
  change f t = (if t ∈ insert 0 s then f t else f 0)
  rw [if_pos (mem_insert_of_mem 0 ht)]

lemma pathOf_meas : Measurable pathOf := measurable_subtype_coe

lemma trace_caratheodory (μ : Measure Path) :
    (inferInstance : MeasurableSpace Samples) ≤
      (OuterMeasure.comap pathOf μ.toOuterMeasure).caratheodory := by
  intro S hS
  obtain ⟨A, hA, rfl⟩ := hS
  change ∀ B : Set Samples, _
  intro B
  change (OuterMeasure.comap pathOf μ.toOuterMeasure) B =
    (OuterMeasure.comap pathOf μ.toOuterMeasure) (B ∩ pathOf ⁻¹' A) +
    (OuterMeasure.comap pathOf μ.toOuterMeasure) (B \ pathOf ⁻¹' A)
  simp only [OuterMeasure.comap_apply, Set.image_inter_preimage, Set.image_sdiff_preimage]
  exact (measure_inter_add_sdiff (pathOf '' B) hA).symm

noncomputable def trace (μ : Measure Path) : Measure Samples :=
  (OuterMeasure.comap pathOf μ.toOuterMeasure).toMeasure (trace_caratheodory μ)

lemma map_trace (μ : Measure Path) : Measure.map pathOf (trace μ) = μ := by
  ext A hA
  rw [Measure.map_apply pathOf_meas hA, trace, toMeasure_apply _ _ (pathOf_meas hA),
    OuterMeasure.comap_apply]
  change μ (pathOf '' (pathOf ⁻¹' A)) = μ A
  let B := pathOf '' (pathOf ⁻¹' A)
  have hBA : B ⊆ A := by rintro _ ⟨w, hw, rfl⟩; exact hw
  have hsub : A ⊆ toMeasurable μ B := by
    intro f hf
    by_contra hn
    obtain ⟨w, hw, hnot⟩ := trace_nonempty (hA.diff (measurableSet_toMeasurable μ B))
      ⟨f, hf, hn⟩
    exact hnot (subset_toMeasurable μ B ⟨w, hw, rfl⟩)
  refine le_antisymm (measure_mono hBA) ?_
  simpa only [measure_toMeasurable] using (measure_mono (μ := μ) hsub)

noncomputable def signs : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ)

instance : IsProbabilityMeasure signs where
  measure_univ := by
    simp only [signs, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two

lemma signs_integrable (f : ℝ → ℝ) : Integrable f signs := by
  have hi (a : ℝ) : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (f := f) (a := a) (by simp)).smul_measure (by simp)
  exact (hi 1).add_measure (hi (-1))

lemma signs_integral (f : ℝ → ℝ) : (∫ x, f x ∂signs) = (f 1 + f (-1)) / 2 := by
  have hi (a : ℝ) : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (f := f) (a := a) (by simp)).smul_measure (by simp)
  rw [signs, integral_add_measure (hi 1) (hi (-1))]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

noncomputable def law : Measure Path := Measure.infinitePi (fun _ : T => signs)

instance : IsProbabilityMeasure law := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : T => signs)))

noncomputable def P : Measure Samples := trace law

lemma map_P : Measure.map pathOf P = law := map_trace law

instance probP : IsProbabilityMeasure P where
  measure_univ := by
    have h := congrArg (fun μ : Measure Path => μ univ) map_P
    simpa [Measure.map_apply pathOf_meas MeasurableSet.univ] using h

lemma eval_meas (t : T) : Measurable (fun w : Samples => pathOf w t) :=
  (measurable_pi_apply t).comp pathOf_meas

lemma eval_map (t : T) : Measure.map (fun w : Samples => pathOf w t) P = signs := by
  change Measure.map (Function.eval t ∘ pathOf) P = signs
  rw [← Measure.map_map (measurable_pi_apply t) pathOf_meas, map_P]
  exact (measurePreserving_eval_infinitePi (fun _ : T => signs) t).map_eq

lemma eval_indep : iIndepFun (fun t (w : Samples) => pathOf w t) P := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map eval_meas).2
  rw [map_P, show (fun t : T => Measure.map (fun w : Samples => pathOf w t) P) = (fun _ => signs) from funext eval_map]
  rfl

lemma eval_moments (t : T) : OMA.S_mo_297498.CenteredUnit P (fun w => pathOf w t) := by
  have hi (f : ℝ → ℝ) : Integrable (fun w : Samples => f (pathOf w t)) P := by
    have h : Integrable f (Measure.map (fun w : Samples => pathOf w t) P) := by
      rw [eval_map]
      exact signs_integrable f
    exact h.comp_aemeasurable (eval_meas t).aemeasurable
  have h (f : ℝ → ℝ) (hf : Measurable f) :
      (∫ w : Samples, f (pathOf w t) ∂P) = (f 1 + f (-1)) / 2 := by
    rw [← integral_map (eval_meas t).aemeasurable hf.aestronglyMeasurable, eval_map, signs_integral]
  refine ⟨hi id, hi (fun x => x ^ 2), ?_, ?_⟩
  · simpa using h id measurable_id
  · have htwo := h (fun x : ℝ => x ^ 2) (measurable_id.pow_const 2)
    norm_num at htwo
    exact htwo

lemma path_ae (w : Samples) : pathOf w =ᵐ[(volume : Measure T)] fun _ => pathOf w 0 := by
  rw [Filter.EventuallyEq, ae_iff]
  exact w.property.measure_zero _

lemma path_int (w : Samples) : Integrable (pathOf w) (volume : Measure T) :=
  (integrable_const (pathOf w 0)).congr (path_ae w).symm

lemma integral_meas : Measurable (fun w : Samples => ∫ t, pathOf w t ∂(volume : Measure T)) := by
  convert eval_meas 0 using 1
  funext w
  exact integral_eq_const (path_ae w)

end IntegralCounter

open IntegralCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297498.main) := by
  intro h
  exact h Samples inferInstance P probP pathOf pathOf pathOf_meas pathOf_meas
    eval_moments eval_indep rfl
    (fun w => ⟨(path_int w).aemeasurable.nullMeasurable, path_int w⟩) integral_meas
