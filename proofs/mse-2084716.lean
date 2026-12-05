import OMAStatements.S_mse_2084716

namespace OMA2084716

open OMA.S_mse_2084716

lemma facTwo (m : ℕ) : ((m+2).factorial : ℚ) =
    ((m:ℚ)+2)*((m:ℚ)+1)*(m.factorial : ℚ) := by
  rw [show m+2 = (m+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ m]
  push_cast
  ring

lemma facThree (m : ℕ) : ((m+3).factorial : ℚ) =
    ((m:ℚ)+3)*((m:ℚ)+2)*((m:ℚ)+1)*(m.factorial : ℚ) := by
  rw [show m+3 = (m+2)+1 by omega, Nat.factorial_succ, Nat.cast_mul, facTwo m]
  push_cast
  ring

lemma aFormula (n : ℕ) : aTerm n =
    2 * (n.factorial : ℚ) * ((2*n).factorial : ℚ) / ((3*n+2).factorial : ℚ) := by
  induction n with
  | zero => norm_num [aTerm, Nat.factorial_succ]
  | succ n ih =>
    rw [aTerm, ih, show 2*(n+1) = 2*n+2 by omega,
      show 3*(n+1)+2 = (3*n+2)+3 by omega, facTwo (2*n), facThree (3*n+2),
      Nat.factorial_succ n]
    push_cast
    field_simp (disch := positivity) <;> ring

lemma bFormula (n : ℕ) : bTerm n =
    3 * (n.factorial : ℚ) * ((2*n+2).factorial : ℚ) / ((3*n+3).factorial : ℚ) := by
  induction n with
  | zero => norm_num [bTerm, Nat.factorial_succ]
  | succ n ih =>
    rw [bTerm, ih, show 2*(n+1)+2 = (2*n+2)+2 by omega,
      show 3*(n+1)+3 = (3*n+3)+3 by omega, facTwo (2*n+2), facThree (3*n+3),
      Nat.factorial_succ n]
    push_cast
    field_simp (disch := positivity) <;> ring

lemma bChoose (n : ℕ) : bTerm n =
    3 / (((n+1 : ℕ) : ℚ) * (Nat.choose (3*(n+1)) (n+1) : ℚ)) := by
  rw [bFormula, Nat.cast_choose ℚ (show n+1 ≤ 3*(n+1) by omega),
    show 3*(n+1)-(n+1) = 2*n+2 by omega, show 3*(n+1) = 3*n+3 by omega,
    Nat.factorial_succ n]
  push_cast
  field_simp (disch := positivity)

end OMA2084716

theorem OMA.solution : type_of% @OMA.S_mse_2084716.main := by
  intro n
  exact ⟨OMA2084716.aFormula n, OMA2084716.bChoose n⟩
