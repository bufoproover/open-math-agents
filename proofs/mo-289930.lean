import OMAStatements.S_mo_289930

open MeasureTheory

lemma OMA.mo289930_const_of_map {α : Type*} [MeasurableSpace α] [Subsingleton α]
    {ν : Measure α} {f : α → ℝ} (hf : Measurable f)
    (h : Measure.map f ν ({1} : Set ℝ) = 1) (a : α) : f a = 1 := by
  by_contra hn
  have he : f ⁻¹' ({1} : Set ℝ) = ∅ := by
    ext b
    have hab : b = a := Subsingleton.elim b a
    simp [hab, hn]
  rw [Measure.map_apply hf (measurableSet_singleton 1), he, measure_empty] at h
  exact zero_ne_one h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289930.main) := by
  intro h
  obtain ⟨s, _, hs, hx⟩ := @h PUnit inferInstance (Measure.dirac PUnit.unit)
    inferInstance (fun _ => 1) (fun _ => 1) measurable_const measurable_const
    (fun _ => zero_lt_one) (fun _ => zero_lt_one) (fun _ => le_rfl)
  obtain ⟨f, g, z, hf, hg, _, hfm, hgm, hz, heq⟩ := hx
  have hu : PUnit.unit ∈ s := by
    by_contra hn
    have hu : sᶜ = Set.univ := by
      ext a
      have ha : a = PUnit.unit := Subsingleton.elim a PUnit.unit
      simp [ha, hn]
    rw [hu, measure_univ] at hs
    exact one_ne_zero hs
  let a : s := ⟨PUnit.unit, hu⟩
  have hfa := OMA.mo289930_const_of_map hf (by
    rw [hfm, Measure.map_apply measurable_const (measurableSet_singleton 1)]
    simp) a
  have hga := OMA.mo289930_const_of_map hg (by
    rw [hgm, Measure.map_apply measurable_const (measurableSet_singleton 1)]
    simp) a
  have ha := heq a
  have hza := hz a
  linarith
