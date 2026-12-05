import OMAStatements.S_oeis_a178791

open OMA.S_oeis_a178791

lemma OMA.a178791_mean_five : a 5 = 57449 := by
  decide

lemma OMA.a178791_symbol_five : legendreSym 3 5 = -1 := by
  rw [legendreSym.eq_neg_one_iff]
  rintro ⟨x, hx⟩
  fin_cases x <;> revert hx <;> decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a178791.main) := by
  intro h
  have hc : Int.ModEq ((5 : ℤ) ^ 3) (a 5) ((5 : ℤ) * legendreSym 3 5) :=
    h.2.1 5 (by norm_num) (by decide)
  rw [OMA.a178791_mean_five, OMA.a178791_symbol_five] at hc
  have hbad : ¬ Int.ModEq ((5 : ℤ) ^ 3) 57449 ((5 : ℤ) * (-1)) := by
    decide
  exact hbad hc
