import Mathlib

/-!
# Singular integral operator

Source: https://mathoverflow.net/questions/355645
Credit: @bufoproover

Let K be a classical Calderón–Zygmund convolution kernel on ℝ³ and let f
be a smooth real-valued function on ℝ³. Let 0 < a < 2 and 0 < b < 2 be
real exponents. At every x, assume |f(x)| ≤ 1 / (1 + r)^a and
‖∇f(x)‖ ≤ 1 / (1 + r)^b, where r = √(x₁² + x₂²). The horizontal
coordinates x₁ and x₂ have Lean indices 0 and 1. The gradient norm is
the operator norm of the Fréchet derivative. No decay in the vertical
coordinate is assumed.

The source gives the pointwise estimate |Tf(x)| ≤ c₀ / (1 + r)^d for
every real d < min(a,b) and explicitly accepts a proof of sharpness as
a complete answer. The theorem below states that endpoint sharpness
question affirmatively: for some allowed pair a, b, there is a single
kernel K and a single function f for which Tf exists everywhere but
no positive constant c₀ independent of x gives the estimate at
d = min(a,b). The pair need not be prescribed, and K and f are fixed
before testing all choices of c₀.

Only if a sharpness proof is not obtained does the source ask whether
one can instead improve the estimate, for example to d = (a + b) / 2,
or obtain a useful improvement by changing the gradient decay
assumption or adding another condition such as second derivative
decay. Those follow-up questions are not additional requirements on
the endpoint sharpness statement.

Here a classical kernel is real-valued and C¹ off the origin, with
|K(z)| ≤ C / ‖z‖³ and ‖DK(z)‖ ≤ C / ‖z‖⁴ there for some C > 0,
and with zero Lebesgue integral over every annulus s < ‖z‖ < t
with 0 < s < t. Its value at the origin is immaterial. The integral
Tf(x) is the principal value: integrate K(x − y) f(y) with respect to
Lebesgue measure over ‖x − y‖ > ε and take the limit as ε tends to zero
through positive values. Each positive-radius truncation must be
absolutely integrable.
-/

namespace OMA.S_mo_355645

open MeasureTheory
open scoped ContDiff

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def horizontalRadius (x : E3) : ℝ :=
  Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2)

def IsClassicalCZKernel (K : E3 → ℝ) : Prop :=
  ContDiffOn ℝ 1 K {z : E3 | z ≠ 0} ∧
  (∃ C : ℝ, 0 < C ∧ ∀ z : E3, z ≠ 0 →
    |K z| ≤ C / ‖z‖ ^ 3 ∧ ‖fderiv ℝ K z‖ ≤ C / ‖z‖ ^ 4) ∧
  (∀ s t : ℝ, 0 < s → s < t →
    (∫ z in {z : E3 | s < ‖z‖ ∧ ‖z‖ < t}, K z ∂volume) = 0)

def HasPrincipalValue (K f : E3 → ℝ) (x : E3) (v : ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε →
    IntegrableOn (fun y => K (x - y) * f y) {y : E3 | ε < ‖x - y‖} volume) ∧
  Filter.Tendsto
    (fun ε : ℝ => ∫ y in {y : E3 | ε < ‖x - y‖}, K (x - y) * f y ∂volume)
    (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds v)

theorem main :
    ∃ (a b : ℝ) (K f Tf : E3 → ℝ),
      0 < a ∧ a < 2 ∧ 0 < b ∧ b < 2 ∧
      IsClassicalCZKernel K ∧
      ContDiff ℝ ∞ f ∧
      (∀ x : E3, |f x| ≤ 1 / Real.rpow (1 + horizontalRadius x) a) ∧
      (∀ x : E3, ‖fderiv ℝ f x‖ ≤ 1 / Real.rpow (1 + horizontalRadius x) b) ∧
      (∀ x : E3, HasPrincipalValue K f x (Tf x)) ∧
      (∀ c₀ : ℝ, 0 < c₀ → ∃ x : E3,
        c₀ / Real.rpow (1 + horizontalRadius x) (min a b) < |Tf x|) := by
  sorry

end OMA.S_mo_355645
