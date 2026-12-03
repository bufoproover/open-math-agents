import Mathlib

/-!
# Pattern Avoidance in Poset Permutations

Source: https://mathoverflow.net/questions/212683
Credit: @bufoproover

A permutation of an n-element poset P lists each element exactly once, in any
order. It is represented by a bijection from `Fin n` to P, so positions are
indexed from 0 through n - 1. A pattern occurs if a subsequence at strictly
increasing positions has the same strict order relations as the pattern for
every ordered pair of entries. A permutation avoids a pattern if it has no
such subsequence. `Av_P(π)` counts each permutation avoiding π once.

The pattern poset consists of {1}, {2}, and {1,2}, ordered by inclusion.
Thus an occurrence of {1}{1,2}{2} is an increasing triple of positions whose
first and last entries are incomparable and both strictly below the middle
entry. An occurrence of {1}{2}{1,2} has incomparable first and middle entries,
both strictly below the last entry.

Is `Av_P({1}{1,2}{2}) ≤ Av_P({1}{2}{1,2})` for every finite poset P?
The assertion is affirmative, with no lower bound on the size of P.
-/

namespace OMA.S_mo_212683

def avoidsTopMiddle {P : Type*} [PartialOrder P] {n : ℕ}
    (σ : Fin n ≃ P) : Prop :=
  ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧
    σ i < σ j ∧ σ k < σ j ∧ ¬ (σ i ≤ σ k ∨ σ k ≤ σ i)

def avoidsTopLast {P : Type*} [PartialOrder P] {n : ℕ}
    (σ : Fin n ≃ P) : Prop :=
  ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧
    σ i < σ k ∧ σ j < σ k ∧ ¬ (σ i ≤ σ j ∨ σ j ≤ σ i)

theorem main : ∀ (P : Type*) [PartialOrder P] [Finite P],
    Nat.card {σ : Fin (Nat.card P) ≃ P // avoidsTopMiddle σ} ≤
      Nat.card {σ : Fin (Nat.card P) ≃ P // avoidsTopLast σ} := by
  sorry

end OMA.S_mo_212683
