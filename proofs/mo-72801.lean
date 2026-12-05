import OMAStatements.S_mo_72801

theorem OMA.solution : type_of% @OMA.S_mo_72801.main := by
  intro x₁ x₂ y₁ y₂ hx hy
  have h₁₂ : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have h₂₁ : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  refine ⟨?_, ?_, ?_, ?_, sub_ne_zero.mpr hy⟩ <;>
    field_simp [h₁₂, h₂₁] <;> ring
