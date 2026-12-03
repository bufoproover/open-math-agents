import Mathlib

/-!
# A strange planar set and the Continuum Hypothesis

Source: https://mathoverflow.net/questions/293843
Credit: @bufoproover

A real number is abnormal if some digit from 0 through 9 occurs only
finitely often in its decimal expansion. We use the fractional part of
its absolute value, with index 0 denoting the first digit after the
decimal point. The digit at index n is obtained by multiplying that
fractional part by 10^(n+1), taking the floor, and reducing modulo 10.
Thus terminating decimals are continued with zeros rather than nines.
A digit occurs infinitely often if it occurs at arbitrarily large indices.

A triangle in the Euclidean plane is abnormal if at least one of its
three unoriented interior angles, measured in radians and divided by 2π,
is abnormal. Triangles have three distinct, noncollinear vertices.

The source observes that under the Continuum Hypothesis, transfinite
induction gives a set M such that no three points of M form an abnormal
triangle and every point of the plane either belongs to M or is the
midpoint of two points of M. For a point outside M, the two midpoint
endpoints must be distinct. Does such a set exist in ZFC, without
assuming the Continuum Hypothesis? The statement asserts that it does.
-/

namespace OMA.S_mo_293843

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def Abnormal (x : ℝ) : Prop :=
  ¬ (∀ d : Fin 10, ∀ N : ℕ, ∃ n : ℕ,
    N ≤ n ∧ Real.digits (Int.fract (abs x)) 10 n = d)

def AbnormalTriangle (t : Affine.Triangle ℝ Plane) : Prop :=
  Abnormal (EuclideanGeometry.angle (t.points 2) (t.points 0) (t.points 1) / (2 * Real.pi)) ∨
  Abnormal (EuclideanGeometry.angle (t.points 0) (t.points 1) (t.points 2) / (2 * Real.pi)) ∨
  Abnormal (EuclideanGeometry.angle (t.points 1) (t.points 2) (t.points 0) / (2 * Real.pi))

theorem main :
    ∃ M : Set Plane,
      (∀ t : Affine.Triangle ℝ Plane, Set.range t.points ⊆ M → ¬ AbnormalTriangle t) ∧
      (∀ p : Plane, p ∈ M ∨ ∃ a ∈ M, ∃ b ∈ M, p = midpoint ℝ a b) := by
  sorry

end OMA.S_mo_293843
