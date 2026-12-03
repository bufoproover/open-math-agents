import Mathlib

/-!
# Optimal way to group points in the plane into clusters

Source: https://mathoverflow.net/questions/375222
Credit: @bufoproover

Let d be a strictly decreasing sequence of real numbers in (0, 1), indexed
by the positive integers. For C > 2, the sequence has the C-grouping
property if every nonempty finite subset S of the closed unit disc in ℂ
has a nonempty subset T of centers, possibly equal to S, with the following
properties. Writing m for the number of centers, any two distinct centers
are at Euclidean distance at least C d_m, and each point of S is at
distance at most d_m from exactly one center.

For every given C ≥ 3, can one find a C-grouping sequence that does not
decay exponentially? Here this means that no A > 0 and 0 < q < 1 give
d_k ≤ A q^k for all k ≥ 1. The source mentions a stretched-exponential
lower bound as an example, not a requirement. Going further, for every
given C ≥ 3, can one find a C-grouping sequence with a polynomial lower
bound A k^(-β) ≤ d_k for some A > 0 and β > 0 and all k ≥ 1?

The reciprocal lower-bound sub-question asks whether there is any choice
of C ≥ 3 and a C-grouping sequence with A/k ≤ d_k for some A > 0 and all
k ≥ 1. The source expects a negative answer to this last question and
gives no expected answer to the first two, which are stated affirmatively.
The value d_0 is unused.
-/

namespace OMA.S_mo_375222

def IsGroupingSequence (C : ℝ) (d : ℕ → ℝ) : Prop :=
  2 < C ∧
  StrictAntiOn d (Set.Ici (1 : ℕ)) ∧
  (∀ k : ℕ, 1 ≤ k → 0 < d k ∧ d k < 1) ∧
  ∀ S : Finset ℂ, S.Nonempty →
    (∀ z ∈ S, z ∈ Metric.closedBall (0 : ℂ) 1) →
    ∃ T : Finset ℂ, T ⊆ S ∧ T.Nonempty ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → C * d T.card ≤ dist x y) ∧
      (∀ z ∈ S, ∃! x : ℂ, x ∈ T ∧ dist z x ≤ d T.card)

theorem main :
    (∀ C : ℝ, 3 ≤ C →
      ∃ d : ℕ → ℝ, IsGroupingSequence C d ∧
        ¬ (∃ A q : ℝ, 0 < A ∧ 0 < q ∧ q < 1 ∧
          ∀ k : ℕ, 1 ≤ k → d k ≤ A * q ^ k)) ∧
    (∀ C : ℝ, 3 ≤ C →
      ∃ d : ℕ → ℝ, IsGroupingSequence C d ∧
        ∃ A β : ℝ, 0 < A ∧ 0 < β ∧
          ∀ k : ℕ, 1 ≤ k → A * Real.rpow (k : ℝ) (-β) ≤ d k) ∧
    ¬ (∃ (C : ℝ) (d : ℕ → ℝ), 3 ≤ C ∧ IsGroupingSequence C d ∧
      ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 1 ≤ k → A / (k : ℝ) ≤ d k) := by
  sorry

end OMA.S_mo_375222
