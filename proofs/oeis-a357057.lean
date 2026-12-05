import OMAStatements.S_oeis_a357057

open OMA.S_oeis_a357057

lemma term_first : term 1 = 3 := by decide

lemma term_third : term 3 = 3 := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a357057.main) := by
  rintro ⟨m, p, hp, _, h⟩
  have h0 : term 1 = p 0 := by
    simpa [blockStart, primeStart] using (h 0).1
  have h1 : term 3 = p 1 := by
    cases m with
    | zero => simpa [blockStart, primeStart] using (h 1).1
    | succ m =>
      simpa [blockStart, primeStart] using (h 0).2.2 0 (Nat.succ_pos m)
  have hlt := hp (show 0 < 1 by decide)
  rw [← h0, ← h1, term_first, term_third] at hlt
  exact (lt_irrefl _ hlt)
