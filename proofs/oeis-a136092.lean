import OMAStatements.S_oeis_a136092

open OMA.S_oeis_a136092

lemma a_at_zero : a 0 = 1 := by
  classical
  have hz : InChamber 0 := by
    change (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 0
    simp
  change walks 0 = 1
  unfold walks
  apply Finset.card_eq_one.mpr
  refine ⟨default, ?_⟩
  ext s
  have hs : s = default := by
    funext i
    exact Fin.elim0 i
  subst s
  simp
  rw [if_pos hz]
  simp
  funext i
  exact Fin.elim0 i

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a136092.main) := by
  intro h
  have h₀ := h.1 0
  rw [a_at_zero] at h₀
  norm_num [Finset.sum_range_succ, Nat.factorial] at h₀
