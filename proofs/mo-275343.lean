import OMAStatements.S_mo_275343

open scoped BigOperators

lemma OMA.even_det_of_even_column_sums {n : ℕ} (r : Fin n)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ j, Even (∑ i : Fin n, A i j)) : Even A.det := by
  classical
  choose b hb using h
  have hrow : (∑ i : Fin n, (1 : ℤ) • A i) = (2 : ℤ) • b := by
    funext j
    change (∑ i : Fin n, (1 : ℤ) • (fun k : Fin n => A i k)) j = 2 * b j
    simp only [one_smul, Finset.sum_apply]
    rw [hb j, two_mul]
  have hd := Matrix.det_updateRow_sum A r (fun _ => (1 : ℤ))
  rw [hrow, one_smul, Matrix.det_updateRow_smul] at hd
  refine ⟨(A.updateRow r b).det, ?_⟩
  omega

theorem OMA.solution : type_of% @OMA.S_mo_275343.main := by
  intro n hn A h
  obtain ⟨k, hk⟩ := OMA.even_det_of_even_column_sums ⟨0, hn⟩ A h
  constructor <;> omega
