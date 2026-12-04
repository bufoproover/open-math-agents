import OMAStatements.S_mo_257710

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_257710.main := by
  intro X Y mY f hf
  letI : MeasurableSpace X := MeasurableSpace.comap f mY
  have hm : Measurable f := by
    intro A hA
    exact MeasurableSpace.measurableSet_comap.mpr ⟨A, hA, rfl⟩
  have himage (A : Set Y) : f '' (f ⁻¹' A) = A := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
    · intro y hy
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨x, hy, rfl⟩
  have hsat (B : Set X) (hB : MeasurableSet B) :
      MeasurableSet (f '' B) ∧ f ⁻¹' (f '' B) = B := by
    obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
    rw [himage]
    exact ⟨hA, rfl⟩
  let e : {A : Set Y // MeasurableSet A} ≃ {B : Set X // MeasurableSet B} :=
    { toFun := fun A => ⟨f ⁻¹' A.val, hm A.property⟩
      invFun := fun B => ⟨f '' B.val, (hsat B.val B.property).1⟩
      left_inv := fun A => Subtype.ext (himage A.val)
      right_inv := fun B => Subtype.ext (hsat B.val B.property).2 }
  refine ⟨⟨e, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_⟩, ?_⟩
  · intro A
    exact Set.preimage_iUnion
  · intro μ A
    exact Measure.map_apply hm A.property
  · let g : Y → X := fun y => Classical.choose (hf y)
    have hg (y : Y) : f (g y) = y := Classical.choose_spec (hf y)
    have hpre (B : Set X) (hB : MeasurableSet B) : g ⁻¹' B = f '' B := by
      obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
      rw [himage]
      ext y
      change f (g y) ∈ A ↔ y ∈ A
      rw [hg]
    have hgm : Measurable g := by
      intro B hB
      rw [hpre B hB]
      exact (hsat B hB).1
    refine ⟨Measure.map g, ?_, ?_, ?_⟩
    · intro ν B hB
      rw [Measure.map_apply hgm hB, hpre B hB]
    · intro μ
      apply Measure.ext
      intro B hB
      change Measure.map g (Measure.map f μ) B = μ B
      rw [Measure.map_apply hgm hB, hpre B hB,
        Measure.map_apply hm (hsat B hB).1, (hsat B hB).2]
    · intro ν
      apply Measure.ext
      intro A hA
      change Measure.map f (Measure.map g ν) A = ν A
      rw [Measure.map_apply hm hA, Measure.map_apply hgm (hm hA),
        hpre _ (hm hA), himage]
