import OMAStatements.S_mo_407264

open OMA.S_mo_407264

lemma objective_neg_input (h : ℝ → ℝ) (l : ℝ) (z : ℂ) :
    objective h (-l) z = objective h l (-z) := by
  simp [objective, pow_two]

theorem OMA.solution : type_of% @OMA.S_mo_407264.main := by
  intro h l
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨-z, (objective_neg_input h l z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨-z, by rw [objective_neg_input, neg_neg]⟩
