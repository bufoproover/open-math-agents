import OMAStatements.S_mo_402233
import Mathlib.NumberTheory.Real.GoldenRatio

namespace OMA.S_mo_402233

lemma shifted_power (k : ℕ) (hk : 1 ≤ k) : φ ^ (k + 1) = F k * φ + F (k - 1) := by
  have h : k - 1 + 1 = k := by omega
  unfold F
  rw [h, mul_comm (↑(Nat.fib (k + 1)) : ℝ)]
  exact (Real.goldenRatio_mul_fib_succ_add_fib k).symm

end OMA.S_mo_402233

open OMA.S_mo_402233

theorem OMA.solution : type_of% @OMA.S_mo_402233.main := by
  constructor
  · intro h
    have h₁ : φ = φ + 1 := by
      simpa [F, Nat.fib_add_two] using h 1 (le_refl 1)
    linarith
  · exact shifted_power
