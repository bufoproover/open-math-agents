import Mathlib

/-!
# Conditions on an n × n Hermitian matrix such that its extremal eigenvectors have equal magnitude entries

Source: https://mathoverflow.net/questions/286608
Credit: @bufoproover

Find necessary and sufficient conditions on a general n × n Hermitian matrix A
for every eigenvector corresponding to the maximum or minimum eigenvalue of A
to have pairwise equal entry magnitudes.

The matrix has complex entries and positive size n = m + 1, with rows and columns
indexed by Fin (m + 1) starting at zero. The real eigenvalues are ordered from
largest to smallest, with multiplicity, and the two endpoints need not be
distinct. An eigenvector is nonzero and need not be normalized. Magnitudes are
compared between coordinates of the same vector, and the condition applies to
every eigenvector at either endpoint, not just to a chosen eigenbasis.

The criterion uses only the matrix: write p(t) = det(tI − A). At each endpoint r,
require that r be a simple root of p and that, for every index j, the determinant
of rI minus the principal submatrix obtained by deleting row and column j be
p′(r) / n. The empty determinant is 1 when n = 1.
-/

namespace OMA.S_mo_286608

theorem main :
    ∀ (m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
      (hA : A.IsHermitian),
    let e : Fin (m + 1) → ℝ := fun k =>
      hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (m + 1)).symm k)
    let endpoint : ℝ → Prop := fun r => r = e 0 ∨ r = e (Fin.last m)
    let p := A.charpoly
    (∀ r : ℝ, endpoint r →
      ∀ v : Fin (m + 1) → ℂ,
        Module.End.HasEigenvector (Matrix.toLin' A) (r : ℂ) v →
          ∀ i j : Fin (m + 1), ‖v i‖ = ‖v j‖) ↔
    (∀ r : ℝ, endpoint r →
      let d := p.derivative.eval (r : ℂ)
      p.IsRoot (r : ℂ) ∧ d ≠ 0 ∧
        ∀ j : Fin (m + 1),
          Matrix.det
            ((r : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
              A.submatrix j.succAbove j.succAbove) =
            d / ((m + 1 : ℕ) : ℂ)) := by
  sorry

end OMA.S_mo_286608
