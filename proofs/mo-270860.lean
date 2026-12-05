import OMAStatements.S_mo_270860

theorem OMA.solution : type_of% @OMA.S_mo_270860.main := by
  intro a b ha lam h
  dsimp only
  constructor
  · intro hv
    have h0 := congrFun hv (0 : Fin 2)
    exact (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha)) (by simpa using h0)
  · funext i
    fin_cases i
    · simp [OMA.S_mo_270860.M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    · simp [OMA.S_mo_270860.M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      calc
        _ = Complex.I ^ 2 * ((a : ℂ) * (b : ℂ)) := by ring
        _ = lam * lam := by rw [← pow_two, h, Complex.I_sq]; ring
