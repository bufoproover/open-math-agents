import Mathlib

/-!
# Closed-form solution of a linear programming question

Source: https://mathoverflow.net/questions/234889
Credit: @bufoproover

For a positive integer J, fix row sums r and column sums c that are realized
by at least one real J by J probability matrix. Both indices run from 0
through J − 1. Consider all matrices P with entries in [0, 1], total sum 1,
row sums r, and column sums c. No independence assumption is imposed.
Find closed-form expressions for the minimum and maximum of Δ, the sum of
P k l over k > l minus the sum over k < l. Each extremum must be attained
by a feasible matrix, and diagonal entries contribute to neither sum.

When J = 1 both values are zero. For J ≥ 2, use the finite bounds of
Lu, Zhang, and Ding, Theorem 1 (arXiv:1907.10287). The pairs are indexed
by 1 ≤ j ≤ J − 1 and 1 ≤ m ≤ J − j. For each pair, the upper-bound
expression is the sum of r from j through J − 1, plus the sum of r from
j + m through J − 1, plus the sum of c from 0 through j − 2, minus the
sum of c from j + m − 1 through J − 1. Empty sums are zero. The maximum
of Δ is the minimum of these expressions. The minimum of Δ is the
maximum of their negatives with r and c interchanged.
-/

namespace OMA.S_mo_234889

open scoped BigOperators

def probabilityMatrices {J : ℕ} (r c : Fin J → ℝ) :
    Set (Matrix (Fin J) (Fin J) ℝ) :=
  {P | (∀ k l, P k l ∈ Set.Icc (0 : ℝ) 1) ∧
    (∑ k : Fin J, ∑ l : Fin J, P k l) = 1 ∧
    (∀ k, (∑ l : Fin J, P k l) = r k) ∧
    (∀ l, (∑ k : Fin J, P k l) = c l)}

noncomputable def delta {J : ℕ} (P : Matrix (Fin J) (Fin J) ℝ) : ℝ :=
  (∑ k : Fin J, (Finset.univ.filter (fun l : Fin J => l < k)).sum (P k)) -
  (∑ k : Fin J, (Finset.univ.filter (fun l : Fin J => k < l)).sum (P k))

def boundPairs (J : ℕ) : Finset (Fin J × Fin J) :=
  Finset.univ.filter (fun q => 1 ≤ q.1.val ∧ 1 ≤ q.2.val ∧ q.1.val + q.2.val ≤ J)

noncomputable def upperTerm {J : ℕ} (r c : Fin J → ℝ) (j m : ℕ) : ℝ :=
  (Finset.univ.filter (fun k : Fin J => j ≤ k.val)).sum r +
  (Finset.univ.filter (fun k : Fin J => j + m ≤ k.val)).sum r +
  (Finset.univ.filter (fun l : Fin J => l.val < j - 1)).sum c -
  (Finset.univ.filter (fun l : Fin J => j + m - 1 ≤ l.val)).sum c

theorem main :
    ∀ (J : ℕ) (r c : Fin J → ℝ), (probabilityMatrices r c).Nonempty →
      let values := delta '' probabilityMatrices r c
      let pairs : Set (Fin J × Fin J) := ↑(boundPairs J)
      let lower : ℝ :=
        if 1 < J then
          sSup ((fun q : Fin J × Fin J => -upperTerm c r q.1.val q.2.val) '' pairs)
        else 0
      let upper : ℝ :=
        if 1 < J then
          sInf ((fun q : Fin J × Fin J => upperTerm r c q.1.val q.2.val) '' pairs)
        else 0
      IsLeast values lower ∧ IsGreatest values upper := by
  sorry

end OMA.S_mo_234889
