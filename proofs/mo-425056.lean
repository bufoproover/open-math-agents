import OMAStatements.S_mo_425056

open scoped BigOperators

lemma OMA.sum_triangle_425056 (N : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 0 N, ∑ k ∈ Finset.Icc 0 n, f n k) =
      ∑ k ∈ Finset.Icc 0 N, ∑ n ∈ Finset.Icc k N, f n k := by
  apply Finset.sum_comm'
  intro n k
  simp only [Finset.mem_Icc]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_425056.main := by
  intro K s hs
  apply congrArg (fun z : ℂ => (1 / (s - 1)) * z)
  simp_rw [Finset.mul_sum]
  refine (OMA.sum_triangle_425056 (K + 1) (fun n k =>
    (1 / ((n : ℂ) + 1)) * ((Nat.choose n k : ℂ) *
      ((-1 : ℂ) ^ k / Complex.cpow ((k : ℂ) + 1) (s - 1))))).trans ?_
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro n hn
  simp only [div_eq_mul_inv, one_mul, Complex.cpow_eq_pow,
    show (1 : ℂ) - s = -(s - 1) by ring, Complex.cpow_neg]
  ring
