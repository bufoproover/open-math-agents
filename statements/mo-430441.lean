import Mathlib

/-!
# A minimal semigroup generating subset of the additive reals

Source: https://mathoverflow.net/questions/430441
Credit: @bufoproover

Does there exist a subset S of the real numbers that generates all of ℝ under
addition, but such that no proper subset of S does? Generation uses nonempty
finite sums of elements of S, with repetitions allowed. The empty sum is not
admitted, so zero must also be represented by a nonempty sum. A proper subset
of S is a subset of S that is not equal to S.

The negative answer is stated as follows: every subset of ℝ that generates ℝ
under addition has a proper subset that also generates ℝ under addition.
-/

namespace OMA.S_mo_430441

theorem main :
    ∀ S : Set ℝ, AddSubsemigroup.closure S = ⊤ →
      ∃ T : Set ℝ, T ⊆ S ∧ T ≠ S ∧ AddSubsemigroup.closure T = ⊤ := by
  sorry

end OMA.S_mo_430441
