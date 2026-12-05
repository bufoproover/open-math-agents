import OMAStatements.S_mo_273748

theorem OMA.solution : type_of% @OMA.S_mo_273748.main := by
  intro G _ _
  exact AddCommGroup.equiv_directSum_zmod_of_finite G
