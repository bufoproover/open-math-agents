import Mathlib

/-!
# Can a multivariable mapping that is linear in each variable separately have a local extrema?

Source: https://mathoverflow.net/questions/410198
Credit: @bufoproover

Let `f : ℝⁿ → ℝᵐ`, where `m < n`, be linear in each variable separately in the
sense that each component polynomial has degree at most one in each input
variable. Constant terms and products of distinct variables are allowed.
Equivalently, `f` preserves affine interpolation for every real interpolation
parameter whenever the two input points agree outside a single coordinate.
The dimensions are natural numbers, and `Fin n` and `Fin m` index the input
and output coordinates from zero in Lean instead of from one.

A local boundary point is an input `x` for which `f x` is not on the
topological boundary of the global image and for which some open Euclidean
ball of radius `δ > 0` centered at `x` has an image containing no open
Euclidean ball of radius `ε > 0` centered at `f x`. Since `f x` belongs to
the global image, the first condition means that `f x` lies in its interior.

Can such a mapping have a local boundary point? The affirmative statement
asks for some dimensions `m < n`, a separately affine map, and a point
satisfying both conditions.
-/

namespace OMA.S_mo_410198

def IsSeparatelyAffine {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ (j : Fin n) (x y : EuclideanSpace ℝ (Fin n)),
    (∀ k : Fin n, k ≠ j → x k = y k) →
      ∀ t : ℝ, f (AffineMap.lineMap x y t) = AffineMap.lineMap (f x) (f y) t

def IsLocalBoundaryPoint {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  f x ∈ interior (Set.range f) ∧
    ∃ δ : ℝ, 0 < δ ∧
      ¬ ∃ ε : ℝ, 0 < ε ∧ Metric.ball (f x) ε ⊆ Set.image f (Metric.ball x δ)

theorem main :
    ∃ (m n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
      m < n ∧ IsSeparatelyAffine f ∧ ∃ x, IsLocalBoundaryPoint f x := by
  sorry

end OMA.S_mo_410198
