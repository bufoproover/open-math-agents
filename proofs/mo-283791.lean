import OMAStatements.S_mo_283791

namespace OMA.S_mo_283791

open MeasureTheory Set
open scoped ENNReal

def cutSquare : Set (ℝ × ℝ) := Ioo 0 (1 / 2 : ℝ) ×ˢ Ioo 0 (1 / 2 : ℝ)

def lowerCutHalf : Set (ℝ × ℝ) := cutSquare ∩ {p | p.2 < p.1}

noncomputable def shiftCut (p : ℝ × ℝ) : ℝ × ℝ := p + (0, -(1 / 2))

lemma lowerCutHalf_meas : MeasurableSet lowerCutHalf :=
  (measurableSet_Ioo.prod measurableSet_Ioo).inter (measurableSet_lt measurable_snd measurable_fst)

lemma cutSwap_preserves : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
  Measure.measurePreserving_swap

lemma shiftCut_preserves : MeasurePreserving shiftCut volume volume :=
  measurePreserving_add_right volume (0, -(1 / 2))

lemma triangleCuts_partition : triangleCuts = shiftCut ⁻¹' lowerCutHalf ∪
    Prod.swap ⁻¹' (shiftCut ⁻¹' lowerCutHalf) := by
  ext p
  obtain ⟨x, y⟩ := p
  simp only [triangleCuts, lowerCutHalf, cutSquare, shiftCut, mem_ofPred_eq, mem_Icc, mem_Ioo, mem_union,
    mem_preimage, mem_inter_iff, mem_prod, Prod.fst_add, Prod.snd_add, Prod.swap_prod_mk, add_zero]
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · rintro ⟨_, _, ha, hb, hc⟩
      left
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, by linarith⟩
    · rintro (⟨⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩, hh⟩ | ⟨⟨⟨hy₀, hy₁⟩, ⟨hx₀, hx₁⟩⟩, hh⟩)
      · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
      · exfalso; linarith
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · rintro ⟨_, _, ha, hb, hc⟩
      right
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, by linarith⟩
    · rintro (⟨⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩, hh⟩ | ⟨⟨⟨hy₀, hy₁⟩, ⟨hx₀, hx₁⟩⟩, hh⟩)
      · exfalso; linarith
      · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩

lemma diagCuts_null : volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  change (volume.prod volume) {p : ℝ × ℝ | p.1 = p.2} = 0
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have h (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
    ext y
    simp [eq_comm]
  simp [h]

lemma lowerCutDouble : volume lowerCutHalf + volume lowerCutHalf = (1 / 4 : ℝ≥0∞) := by
  let U := lowerCutHalf ∪ Prod.swap ⁻¹' lowerCutHalf
  let D := {p : ℝ × ℝ | p.1 = p.2}
  have hs : U ⊆ cutSquare := by
    rintro p (h | h)
    · exact h.1
    · exact ⟨h.1.2, h.1.1⟩
  have hc : cutSquare ⊆ U ∪ D := by
    intro p hp
    rcases lt_trichotomy p.2 p.1 with h | h | h
    · exact Or.inl (Or.inl ⟨hp, h⟩)
    · exact Or.inr h.symm
    · exact Or.inl (Or.inr ⟨⟨hp.2, hp.1⟩, h⟩)
  have he : volume U = volume cutSquare := le_antisymm (measure_mono hs) (by
    calc
      volume cutSquare ≤ volume (U ∪ D) := measure_mono hc
      _ ≤ volume U + volume D := measure_union_le _ _
      _ = volume U := by rw [show volume D = 0 from diagCuts_null, add_zero])
  have hd : Disjoint lowerCutHalf (Prod.swap ⁻¹' lowerCutHalf) := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact (asymm (show p.2 < p.1 from hp.2)) (show p.1 < p.2 from hq.2)
  have hm : volume U = volume lowerCutHalf + volume lowerCutHalf := by
    dsimp [U]
    rw [measure_union hd (lowerCutHalf_meas.preimage cutSwap_preserves.measurable),
      cutSwap_preserves.measure_preimage lowerCutHalf_meas.nullMeasurableSet]
  rw [← hm, he]
  change (volume.prod volume) (Ioo 0 (1 / 2 : ℝ) ×ˢ Ioo 0 (1 / 2 : ℝ)) = _
  rw [Measure.prod_prod, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  norm_num [ENNReal.ofReal_div_of_pos]

end OMA.S_mo_283791

open OMA.S_mo_283791 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_283791.main := by
  have hM := lowerCutHalf_meas.preimage shiftCut_preserves.measurable
  have hd : Disjoint (shiftCut ⁻¹' lowerCutHalf) (Prod.swap ⁻¹' (shiftCut ⁻¹' lowerCutHalf)) := by
    apply Set.disjoint_left.mpr
    intro p h h'
    have h₁ : p.1 < 1 / 2 := by simpa [shiftCut] using h.1.1.2
    have h₂ : 0 < p.1 + -(1 / 2) := h'.1.2.1
    linarith
  rw [triangleCuts_partition, measure_union hd (hM.preimage cutSwap_preserves.measurable),
    cutSwap_preserves.measure_preimage hM.nullMeasurableSet,
    shiftCut_preserves.measure_preimage lowerCutHalf_meas.nullMeasurableSet]
  exact lowerCutDouble