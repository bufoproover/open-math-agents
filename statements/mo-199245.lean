import Mathlib

/-!
# Periodic points in C^2

Source: https://mathoverflow.net/questions/199245
Credit: @bufoproover

Consider the corrected map `f(x, y) = (y² - 2, xy - 2)` on `ℂ × ℂ`.
For each positive integer `n`, are there only finitely many points that
return to themselves after `n` applications of `f`? The expected answer
is yes. Each distinct point is counted once, and its least positive
period need only divide `n`, not equal `n`.
-/

namespace OMA.S_mo_199245

noncomputable def f (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.2 ^ 2 - 2, p.1 * p.2 - 2)

def Claim : Prop := ∀ n : ℕ, 0 < n →
    Set.Finite {p : ℂ × ℂ | Function.IsPeriodicPt f n p}


theorem main : Claim := by
  sorry

end OMA.S_mo_199245
