import Mathlib

/-!
# Convex spherical neighborhood in Alexandrov spaces

Source: https://mathoverflow.net/questions/380483
Credit: @bufoproover

Let X be an Alexandrov space of curvature at least k, where k is real. Does
every point p of X admit a radius r > 0 for which the open ball B(p,r) is
geodesically convex? There is no upper bound on the radius. Geodesic convexity
means that for every pair x, y in the ball, possibly equal, at least one
minimizing geodesic from x to y lies entirely in the ball. Such a geodesic is
represented by an isometry from the closed real interval [0, dist x y] into X
with endpoints x and y. The statement below gives the negative answer. ([mathoverflow.net](https://mathoverflow.net/questions/380483/convex-spherical-neighborhood-in-alexandrov-spaces))

An Alexandrov space here is a complete length metric space satisfying
four-point comparison from below, with no finite-dimensionality or local
compactness assumption. The length condition asks for paths from x to y of
length less than dist x y + ε for every real ε > 0, using total variation
on [0,1] as path length. For any quadruple p, x, y, z, the three comparison
angles at p for (x,y), (y,z), and (z,x) must sum to at most 2π whenever all
three are defined. The angles are measured in radians in the two-dimensional
constant-curvature k model. An angle is tested only when both adjacent side
lengths are positive and, if k > 0, the triangle perimeter is strictly less
than 2π/√k. No perimeter restriction applies when k ≤ 0. ([math.utoronto.ca](https://www.math.utoronto.ca/vtk/the-defs-CBB.pdf))
-/

namespace OMA.S_mo_380483

def ComparisonAngleDefined {X : Type*} [MetricSpace X]
    (k : ℝ) (p x y : X) : Prop :=
  p ≠ x ∧ p ≠ y ∧
    (k ≤ 0 ∨ dist p x + dist p y + dist x y < 2 * Real.pi / Real.sqrt k)

noncomputable def comparisonAngle {X : Type*} [MetricSpace X]
    (k : ℝ) (p x y : X) : ℝ :=
  let a := dist p x
  let b := dist p y
  let c := dist x y
  if 0 < k then
    let s := Real.sqrt k
    Real.arccos
      ((Real.cos (s * c) - Real.cos (s * a) * Real.cos (s * b)) /
        (Real.sin (s * a) * Real.sin (s * b)))
  else if k < 0 then
    let s := Real.sqrt (-k)
    Real.arccos
      ((Real.cosh (s * a) * Real.cosh (s * b) - Real.cosh (s * c)) /
        (Real.sinh (s * a) * Real.sinh (s * b)))
  else
    Real.arccos ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b))

def IsAlexandrovAtLeast (X : Type*) [MetricSpace X] (k : ℝ) : Prop :=
  CompleteSpace X ∧
    (∀ (x y : X) (ε : ℝ), 0 < ε →
      ∃ γ : Path x y,
        eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) Set.univ <
          ENNReal.ofReal (dist x y + ε)) ∧
    (∀ p x y z : X,
      ComparisonAngleDefined k p x y →
      ComparisonAngleDefined k p y z →
      ComparisonAngleDefined k p z x →
      comparisonAngle k p x y + comparisonAngle k p y z + comparisonAngle k p z x ≤
        2 * Real.pi)

def GeodesicallyConvex {X : Type*} [MetricSpace X] (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s,
    ∃ γ : Set.Icc (0 : ℝ) (dist x y) → X,
      Isometry γ ∧
        γ ⟨0, le_rfl, dist_nonneg⟩ = x ∧
        γ ⟨dist x y, dist_nonneg, le_rfl⟩ = y ∧
        Set.range γ ⊆ s

theorem main :
    ¬ (∀ (X : Type*) [MetricSpace X] (k : ℝ), IsAlexandrovAtLeast X k →
      ∀ p : X, ∃ r : ℝ, 0 < r ∧ GeodesicallyConvex (Metric.ball p r)) := by
  sorry

end OMA.S_mo_380483
