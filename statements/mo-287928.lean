import Mathlib

/-!
# Find eigenvalues with given multiplicity in presence of errors

Source: https://mathoverflow.net/questions/287928
Credit: @bufoproover

Let A₀ be a real symmetric 3 × 3 matrix whose eigenvalues, counted with
algebraic multiplicity, are μ₀, μ₀, and ν₀, with μ₀ ≠ ν₀. The observed
matrix A = A₀ + ΔA is also real symmetric and has three distinct eigenvalues
λ₁, λ₂, and λ₃. Can the average of λ₁ and λ₂ be justified as a best
approximation to the original repeated eigenvalue μ₀?

Rows and columns are indexed by Fin 3. The eigenvalue labels do not impose a
sort order. The small-error scenario is expressed by taking λ₁ and λ₂ to
be a closest pair in absolute difference, allowing ties, without imposing a
separate bound on ΔA.

The optimality criterion is to minimize the squared Frobenius distance from A,
the sum of the squared entrywise differences, over all real symmetric 3 × 3
matrices with a repeated eigenvalue. Repetition means algebraic multiplicity
at least two, so matrices with a triple eigenvalue are also admissible. The
answer is affirmative in this sense: there is a minimizing matrix whose
repeated eigenvalue is (λ₁ + λ₂) / 2.
-/

namespace OMA.S_mo_287928

open scoped Matrix.Norms.Frobenius

theorem main :
    ∀ (A0 A dA : Matrix (Fin 3) (Fin 3) ℝ) (mu0 nu0 lam1 lam2 lam3 : ℝ),
      A0.IsSymm →
      mu0 ≠ nu0 →
      A0.charpoly = (Polynomial.X - Polynomial.C mu0) ^ 2 *
        (Polynomial.X - Polynomial.C nu0) →
      A = A0 + dA →
      A.IsSymm →
      A.charpoly = (Polynomial.X - Polynomial.C lam1) *
        (Polynomial.X - Polynomial.C lam2) * (Polynomial.X - Polynomial.C lam3) →
      lam1 ≠ lam2 →
      lam1 ≠ lam3 →
      lam2 ≠ lam3 →
      abs (lam1 - lam2) ≤ abs (lam1 - lam3) →
      abs (lam1 - lam2) ≤ abs (lam2 - lam3) →
      ∃ B : Matrix (Fin 3) (Fin 3) ℝ,
        B.IsSymm ∧
        2 ≤ Polynomial.rootMultiplicity ((lam1 + lam2) / 2) B.charpoly ∧
        ∀ C : Matrix (Fin 3) (Fin 3) ℝ,
          C.IsSymm →
          (∃ t : ℝ, 2 ≤ Polynomial.rootMultiplicity t C.charpoly) →
          ‖B - A‖ ^ 2 ≤ ‖C - A‖ ^ 2 := by
  sorry

end OMA.S_mo_287928
