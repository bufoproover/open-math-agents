import Mathlib

/-!
# Surface Area of a Superellipsoid

Source: https://mathoverflow.net/questions/349306
Credit: @bufoproover

The source motivates the question by referring to a Gamma-function calculation
for the supersphere x^n + y^n + z^n = 1. It asks for the surface area of
x^m + y^n + z^p = 1 with distinct exponents, and more generally of
(x/a)^m + (y/b)^n + (z/c)^p = 1 with distinct semiaxes and distinct exponents.

The coordinates x, y, z have indices 0, 1, 2 in real Euclidean three-space.
The exponents m, n, p are positive reals, and the semiaxes a, b, c are
positive reals. Each chain of inequalities denoting distinctness is read as
pairwise distinctness. The semiaxes are all 1 in the unscaled case. Each
coordinate ratio is taken in absolute value before raising it to its real
power, so the equations agree with those as written for even integer exponents.
Surface area means two-dimensional Euclidean Hausdorff measure, normalized to
agree with Lebesgue measure on a plane.

An exact quadrature counts as an answer here; no closed-form evaluation is
required. Over the planar domain where x > 0, y > 0, and
r = 1 - (x/a)^m - (y/b)^n > 0, the positive height is f(x,y) = c * r^(1/p).
The full surface area is eight times the Lebesgue integral over this domain
of sqrt(1 + f_x^2 + f_y^2).
-/

namespace OMA.S_mo_349306

open MeasureTheory

def superellipsoid (a b c m n p : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | Real.rpow |v 0 / a| m + Real.rpow |v 1 / b| n +
    Real.rpow |v 2 / c| p = 1}

noncomputable def heightBase (a b m n : ℝ) (q : ℝ × ℝ) : ℝ :=
  1 - Real.rpow (q.1 / a) m - Real.rpow (q.2 / b) n

def positiveDomain (a b m n : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ 0 < q.2 ∧ 0 < heightBase a b m n q}

noncomputable def areaDensity (a b c m n p : ℝ) (q : ℝ × ℝ) : ℝ :=
  let k := (c / p) * Real.rpow (heightBase a b m n q) (1 / p - 1)
  let u := k * (m / a) * Real.rpow (q.1 / a) (m - 1)
  let v := k * (n / b) * Real.rpow (q.2 / b) (n - 1)
  Real.sqrt (1 + u ^ 2 + v ^ 2)

theorem main : ∀ (a b c m n p : ℝ),
    0 < a → 0 < b → 0 < c →
    0 < m → 0 < n → 0 < p →
    (m ≠ n ∧ n ≠ p ∧ m ≠ p) →
    ((a = 1 ∧ b = 1 ∧ c = 1) ∨ (a ≠ b ∧ b ≠ c ∧ a ≠ c)) →
    Measure.euclideanHausdorffMeasure 2 (superellipsoid a b c m n p) =
      8 * (∫⁻ q in positiveDomain a b m n,
        ENNReal.ofReal (areaDensity a b c m n p q) ∂volume) := by
  sorry

end OMA.S_mo_349306
