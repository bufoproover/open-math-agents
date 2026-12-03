import Mathlib

/-!
# Matrices in SL(2, ℂ) with characteristic polynomial defined over a subring

Source: https://mathoverflow.net/questions/253356
Credit: @bufoproover

For which unital subrings R of ℂ does the following hold: whenever A and B
belong to SL(2, ℂ) and A, B, and AB all have trace in R, the same conjugator
takes A and B into SL(2, R)? The source asks in particular about ℤ, ℚ, and
number fields embedded in ℂ. There is no irreducibility assumption.

Rows and columns are indexed by Fin 2, with indices 0 and 1. Matrices over R
are included into complex matrices entrywise. The conjugator is taken in
SL(2, ℂ): any invertible complex conjugator can be scaled to determinant one
without changing its action by conjugation.

The classification is stated as an arithmetic criterion on R. Its fraction
field inside ℂ must be all of ℂ, and every triple x, y, z in R must satisfy
the displayed solvability test over R. The first three equations prescribe
determinants one and traces x, y, z for the two matrices and their product.
When x² + y² + z² − xyz = 4, the last three equations additionally require a
commuting representative of the triple. This is a condition on the arithmetic
test, not a restriction on the pairs in the original question.
-/

namespace OMA.S_mo_253356

def HasSimultaneousDescent (R : Subring ℂ) : Prop :=
  ∀ A B : Matrix.SpecialLinearGroup (Fin 2) ℂ,
    Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ) ∈ R →
    Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℂ) ∈ R →
    Matrix.trace ((A * B : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) ∈ R →
    ∃ (P : Matrix.SpecialLinearGroup (Fin 2) ℂ)
      (A₀ B₀ : Matrix.SpecialLinearGroup (Fin 2) R),
      (↑(P * A * P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) =
        (A₀ : Matrix (Fin 2) (Fin 2) R).map (fun r : R => (r : ℂ)) ∧
      (↑(P * B * P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) =
        (B₀ : Matrix (Fin 2) (Fin 2) R).map (fun r : R => (r : ℂ))

theorem main :
    ∀ R : Subring ℂ,
      HasSimultaneousDescent R ↔
        (∀ t : ℂ, ∃ p q : R, q ≠ 0 ∧ t = (p : ℂ) / (q : ℂ)) ∧
        (∀ x y z : R, ∃ a b c d e f : R,
          a * (x - a) - b * c = 1 ∧
          d * (y - d) - e * f = 1 ∧
          a * d + b * f + c * e + (x - a) * (y - d) = z ∧
          (x ^ 2 + y ^ 2 + z ^ 2 - x * y * z = 4 →
            b * f = c * e ∧
            (2 * a - x) * e = (2 * d - y) * b ∧
            (2 * a - x) * f = (2 * d - y) * c)) := by
  sorry

end OMA.S_mo_253356
