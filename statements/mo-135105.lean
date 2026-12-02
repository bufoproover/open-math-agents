import Mathlib

/-!
# interpolation with derivative of rational fraction

Source: https://mathoverflow.net/questions/135105
Credit: @bufoproover

Let `P, Q` be coprime complex polynomials, and let `A, B` be coprime
complex polynomials such that `A / B = (P / Q)'` as rational functions.
Both denominators are nonzero polynomials. Set `n = deg A`, where the
degree is finite, so `A` is nonzero. Choose arbitrary distinct complex
nodes `z_i`, indexed by `0 ≤ i ≤ n`, with `Q(z_i) ≠ 0`, and write
`a_i = (P / Q)'(z_i)`.

For every `ε > 0`, must there be a `δ > 0` such that every family of
complex values `ã_i` with `∑_{i=0}^n |a_i - ã_i| < δ` is realized by
complex polynomials `P̃, Q̃` of the same degrees as `P, Q`, respectively,
with combined coefficient error less than `ε`? The coefficient error
sums the absolute differences from index zero through the original
degree of each polynomial. A solution must have `Q̃(z_i) ≠ 0` and
`(P̃ / Q̃)'(z_i) = ã_i` at every node. The rational-function identity
and the interpolation equations are written using the quotient rule
with denominators cleared.
-/

namespace OMA.S_mo_135105

open scoped BigOperators

noncomputable def quotientDerivativeNumerator (P Q : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.derivative P * Q - P * Polynomial.derivative Q

def Claim : Prop :=
    ∀ (P Q A B : Polynomial ℂ) (n : ℕ) (z : Fin (n + 1) → ℂ),
      IsCoprime P Q → IsCoprime A B →
      Q ≠ 0 → B ≠ 0 →
      A * Q ^ 2 = B * quotientDerivativeNumerator P Q →
      A.degree = (n : WithBot ℕ) →
      Function.Injective z → (∀ i, Q.eval (z i) ≠ 0) →
      let a : Fin (n + 1) → ℂ := fun i =>
        (quotientDerivativeNumerator P Q).eval (z i) / (Q.eval (z i)) ^ 2
      ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ a₁ : Fin (n + 1) → ℂ, (∑ i, ‖a i - a₁ i‖) < δ →
            ∃ P₁ Q₁ : Polynomial ℂ,
              P₁.degree = P.degree ∧ Q₁.degree = Q.degree ∧
              ((∑ j ∈ Finset.range (P.natDegree + 1), ‖P₁.coeff j - P.coeff j‖) +
                (∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q₁.coeff j - Q.coeff j‖) < ε) ∧
              ∀ i, Q₁.eval (z i) ≠ 0 ∧
                (quotientDerivativeNumerator P₁ Q₁).eval (z i) =
                  a₁ i * (Q₁.eval (z i)) ^ 2


theorem main : Claim := by
  sorry

end OMA.S_mo_135105
