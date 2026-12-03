import Mathlib

/-!
# Set of discontinuities for Thomae's function in ℝ²

Source: https://mathoverflow.net/questions/375255
Credit: @bufoproover

Let I = [0,1]. Determine the exact sets of discontinuities on I × I for
the two functions in the linked integrability questions. Denominators
are positive and are taken after reducing each fraction to lowest terms.

* Part A (Spivak, Calculus on Manifolds, Exercise 3-7): If x is rational
  and y = p/q is rational, the value at (x,y) is 1/q. Otherwise it is
  zero. The endpoints 0 and 1 count as rationals with denominator 1.
* Part B: If x = m/n and y = p/q are both rational and strictly between
  0 and 1, the value at (x,y) is 1/n + 1/q. If either coordinate is
  irrational or is 0 or 1, the value is zero.

The question asks whether the discontinuities are exactly the points
with two rational coordinates, or whether the sequential test gives
larger sets. For Part A, rational x approaching 1/√2 with y fixed at
1/2 gives values 1/2, whereas the value at the limit is zero.

Continuity is taken relative to the closed square, including on its
edges and at its corners. With R = ℚ ∩ [0,1] and S = ℚ ∩ (0,1), where
rationals are viewed as reals, the exact sets to establish are I × R
for Part A and (S × I) ∪ (I × S) for Part B.
-/

namespace OMA.S_mo_375255

noncomputable def partA (z : ℝ × ℝ) : ℝ := by
  classical
  exact
    if h : (∃ a : ℚ, (a : ℝ) = z.1) ∧ (∃ b : ℚ, (b : ℝ) = z.2) then
      1 / (Rat.den (Classical.choose h.2) : ℝ)
    else 0

noncomputable def partB (z : ℝ × ℝ) : ℝ := by
  classical
  exact
    if h : z.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ z.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
        (∃ a : ℚ, (a : ℝ) = z.1) ∧ (∃ b : ℚ, (b : ℝ) = z.2) then
      1 / (Rat.den (Classical.choose h.2.2.1) : ℝ) +
        1 / (Rat.den (Classical.choose h.2.2.2) : ℝ)
    else 0

theorem main :
    let I := unitInterval
    let Q := Set.range (fun q : ℚ => (q : ℝ))
    let R := Q ∩ I
    let S := Q ∩ Set.Ioo (0 : ℝ) 1
    let square := Set.prod I I
    ({z ∈ square | ¬ ContinuousWithinAt partA square z} = Set.prod I R) ∧
      ({z ∈ square | ¬ ContinuousWithinAt partB square z} =
        Set.prod S I ∪ Set.prod I S) := by
  sorry

end OMA.S_mo_375255
