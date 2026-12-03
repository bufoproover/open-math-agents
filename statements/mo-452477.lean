import Mathlib

/-!
# Evaluation of a certain area

Source: https://mathoverflow.net/questions/452477
Credit: @bufoproover

Evaluate the area of the region of all `(x, y) ∈ ℝ²` satisfying
`|L₁(x, y) L₂(x, y) F(x, y)²| ≤ 1`, where `L₁` and `L₂` are linearly
independent real linear forms and `F` is a positive definite quadratic form.
In particular, evaluate it for `L₁(x, y) = y`, `L₂(x, y) = x + 7y`, and
`F(x, y) = x² + xy + 7y²`. The source notes that without the square on `F`,
the analogous evaluation can be given in terms of elliptic integrals.

Area means two-dimensional Lebesgue measure on `ℝ × ℝ`. The vector `w`
of coordinates of `(x, y)` has indices `0, 1` in that order. The linear
forms are represented by coefficient vectors `u, v`, and the quadratic
form is `wᵀ Q w` with `Q` symmetric positive definite.

The evaluation is stated as an exact equality with a finite special-function
expression. Put `R = Q⁻¹`, `m = (uᵀ R v)/2`,
`n = √((uᵀ R u)(vᵀ R v))/2`, and `a = (1 - m/n)/2`.
The expression is `B(1/2, 2/3) (2n)^(-1/3) (H(a) + H(1-a)) / √det(Q)`,
where `B` is the Euler beta function and `H(z) = z^(1/6) ₂F₁(1/2, 1/2; 7/6; z)`.
Fractional powers are real powers, square roots are nonnegative, and the
Gauss hypergeometric series starts at index `0` and is used at arguments
in `(0, 1)`. In the specified example `n = 14/27`, `det(Q) = 27/4`, and
the two hypergeometric arguments are `1/28` and `27/28`.
-/

namespace OMA.S_mo_452477

open MeasureTheory

noncomputable def hypergeometricTerm (z : ℝ) : ℝ :=
  Real.rpow z (1 / 6) *
    ordinaryHypergeometric (𝕂 := ℝ) (1 / 2) (1 / 2) (7 / 6) z

theorem main :
    (∀ (u v : Fin 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ),
      LinearIndependent ℝ ![u, v] → Q.PosDef →
      let R : Matrix (Fin 2) (Fin 2) ℝ := Q⁻¹
      let m := dotProduct u (R.mulVec v) / 2
      let n := Real.sqrt (dotProduct u (R.mulVec u) * dotProduct v (R.mulVec v)) / 2
      let a := (1 - m / n) / 2
      volume {p : ℝ × ℝ |
        let w : Fin 2 → ℝ := ![p.1, p.2]
        |dotProduct u w * dotProduct v w * (dotProduct w (Q.mulVec w)) ^ 2| ≤ 1} =
        ENNReal.ofReal
          (ProbabilityTheory.beta (1 / 2) (2 / 3) * Real.rpow (2 * n) (-(1 / 3)) *
            (hypergeometricTerm a + hypergeometricTerm (1 - a)) / Real.sqrt Q.det)) ∧
    volume {p : ℝ × ℝ |
      |p.2 * (p.1 + 7 * p.2) * (p.1 ^ 2 + p.1 * p.2 + 7 * p.2 ^ 2) ^ 2| ≤ 1} =
      ENNReal.ofReal
        (ProbabilityTheory.beta (1 / 2) (2 / 3) * Real.rpow (28 / 27) (-(1 / 3)) *
          (hypergeometricTerm (1 / 28) + hypergeometricTerm (27 / 28)) /
            Real.sqrt (27 / 4)) := by
  sorry

end OMA.S_mo_452477
